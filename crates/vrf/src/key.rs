use backend::{KoalaBear, PrimeCharacteristicRing, PrimeField32};
use utils::poseidon16_compress;
use zeroize::Zeroize;

use crate::input::pack_bytes_3;

// ── Domain separation constants ──────────────────────────────────────────────
//
// Each is a distinct near-prime field element. They exceed 2^24, so they cannot
// appear in any 3-byte-per-field-element encoding of external byte data.
// They do not collide with leanSig tweak separators (0x00/0x01/0x02), leanMultisig
// Logup domain seps (0/1/2), or SNARK_DOMAIN_SEP (max 2,063,844,858).
// See vrf/FINDINGS.md §0e for the full collision analysis.

/// Domain tag for the first Poseidon input when deriving `vrf_sk` from a leanSig seed.
/// Canonical value: `p - 1 = 2,130,706,432`.
pub const DOMAIN_VRF_INPUT: KoalaBear = KoalaBear::new(0x7f00_0000);

/// Domain tag for the key-commitment hash `pk_vrf = Poseidon1([vrf_sk, DOMAIN_VRF_PK, 0×14])[0]`.
/// Canonical value: `p - 2 = 2,130,706,431`.
pub const DOMAIN_VRF_PK: KoalaBear = KoalaBear::new(0x7eff_ffff);

/// Domain tag for the seed-derivation hash `vrf_sk = Poseidon1([seed_fe(11), DOMAIN_VRF_DERIVE, 0×4])[0]`.
/// Canonical value: `p - 3 = 2,130,706,430`.
pub const DOMAIN_VRF_DERIVE: KoalaBear = KoalaBear::new(0x7eff_fffe);

// ── VrfSecretKey ─────────────────────────────────────────────────────────────

/// A VRF secret key: a single KoalaBear field element derived from the leanSig seed.
///
/// Security: `vrf_sk` is computationally indistinguishable from a uniformly random
/// field element under Poseidon1 being a PRF (Zhandry 2012 QROM). The 4-byte struct
/// itself is zeroized on drop. `vrf_prove` additionally zeroizes the copy placed in
/// the zkVM hints map; however, transient copies inside `lean_prover`'s execution
/// traces are not scrubbed — see `vrf_prove` for the full security note.
#[derive(Clone)]
pub struct VrfSecretKey(pub(crate) KoalaBear);

impl core::fmt::Debug for VrfSecretKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_tuple("VrfSecretKey").field(&"[REDACTED]").finish()
    }
}

impl Zeroize for VrfSecretKey {
    fn zeroize(&mut self) {
        // Zeroize the 4-byte Montgomery representation via volatile writes.
        let bytes: &mut [u8] = unsafe {
            std::slice::from_raw_parts_mut(&mut self.0 as *mut KoalaBear as *mut u8, 4)
        };
        bytes.zeroize();
    }
}

impl Drop for VrfSecretKey {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl VrfSecretKey {
    /// Derive `vrf_sk` from a 32-byte leanSig seed.
    ///
    /// `vrf_sk = poseidon16_compress([seed_fe[0..11], DOMAIN_VRF_DERIVE, 0, 0, 0, 0])[0]`
    ///
    /// The 32-byte seed is packed into 11 field elements using 3-bytes-per-element
    /// (little-endian). Combined with `DOMAIN_VRF_DERIVE` at position 11 and four
    /// zero-padding elements, this fills the 16-element Poseidon state exactly.
    pub fn from_leansig_seed(seed: &[u8; 32]) -> Self {
        // Pack 32 bytes → 11 field elements (3 bytes each; last group is 2 bytes + 0 pad).
        let seed_fe = pack_bytes_3(seed);
        debug_assert_eq!(seed_fe.len(), 11);

        let mut state = [KoalaBear::ZERO; 16];
        state[..11].copy_from_slice(&seed_fe);
        state[11] = DOMAIN_VRF_DERIVE;
        // state[12..16] stay ZERO

        let compressed = poseidon16_compress(state);
        Self(compressed[0])
    }

    /// Compute the VRF public key commitment.
    ///
    /// `pk_vrf = poseidon16_compress([vrf_sk, DOMAIN_VRF_PK, 0×14])[0]`
    ///
    /// Security: binding under Poseidon1 collision resistance.
    pub fn public_key(&self) -> VrfPublicKey {
        let mut state = [KoalaBear::ZERO; 16];
        state[0] = self.0;
        state[1] = DOMAIN_VRF_PK;
        // state[2..16] stay ZERO
        let compressed = poseidon16_compress(state);
        VrfPublicKey(compressed[0])
    }
}

// ── VrfPublicKey ─────────────────────────────────────────────────────────────

/// A VRF public key commitment: a single KoalaBear field element.
///
/// This is the on-chain registered commitment. Validators register `pk_vrf`
/// alongside their leanSig public key at milestone I*.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VrfPublicKey(pub(crate) KoalaBear);

impl VrfPublicKey {
    /// Serialise to 32 bytes (canonical KoalaBear value, little-endian, zero-padded).
    pub fn to_bytes32(self) -> [u8; 32] {
        let mut out = [0u8; 32];
        let canonical = self.0.as_canonical_u32();
        out[..4].copy_from_slice(&canonical.to_le_bytes());
        out
    }

    /// Deserialise from 32 bytes. Fails if the value is >= p.
    pub fn from_bytes32(bytes: &[u8; 32]) -> Option<Self> {
        let word = u32::from_le_bytes(bytes[..4].try_into().unwrap());
        if word >= KoalaBear::ORDER_U32 {
            return None;
        }
        // Verify the rest is zero-padded.
        if bytes[4..].iter().any(|&b| b != 0) {
            return None;
        }
        Some(Self(KoalaBear::new(word)))
    }
}
