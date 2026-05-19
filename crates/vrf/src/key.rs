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

/// Domain tag for the key-commitment hash `pk_vrf = compress([vrf_sk, DOMAIN_VRF_PK, 0^7])`.
/// Canonical value: `p - 2 = 2,130,706,431`.
pub const DOMAIN_VRF_PK: KoalaBear = KoalaBear::new(0x7eff_ffff);

/// Domain tag for the seed-derivation hash `vrf_sk = compress([seed_fe(11), DOMAIN_VRF_DERIVE, 0^4])`.
/// Canonical value: `p - 3 = 2,130,706,430`.
pub const DOMAIN_VRF_DERIVE: KoalaBear = KoalaBear::new(0x7eff_fffe);

/// Domain tag for the inner hash `m = compress([encode_vrf_input, DOMAIN_VRF_EVAL])` in C-II eval.
/// Canonical value: `p - 4 = 2,130,706,429`.
pub const DOMAIN_VRF_EVAL: KoalaBear = KoalaBear::new(0x7eff_fffd);

// ── VrfSecretKey ─────────────────────────────────────────────────────────────

/// A VRF secret key: 8 KoalaBear field elements derived from the leanSig seed.
///
/// Security: `vrf_sk` is computationally indistinguishable from a uniformly random
/// 8-tuple of field elements under Poseidon1 being a PRF (Zhandry 2012 QROM). The
/// 32-byte struct is zeroized on drop. `vrf_prove` additionally zeroizes the copy
/// placed in the zkVM hints map; however, transient copies inside `lean_prover`'s
/// execution traces are not scrubbed — see `vrf_prove` for the full security note.
/// Provides ~124 bits of quantum security matching the leanMultisig security level.
#[derive(Clone)]
pub struct VrfSecretKey(pub(crate) [KoalaBear; 8]);

impl core::fmt::Debug for VrfSecretKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_tuple("VrfSecretKey").field(&"[REDACTED]").finish()
    }
}

impl Zeroize for VrfSecretKey {
    fn zeroize(&mut self) {
        // Zeroize all 32 bytes (8 × 4) of the Montgomery representation via volatile writes.
        let bytes: &mut [u8] = unsafe {
            std::slice::from_raw_parts_mut(self.0.as_mut_ptr().cast::<u8>(), 32)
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
    /// Derive `vrf_sk` from a 32-byte leanSig seed (Construction II).
    ///
    /// `vrf_sk = poseidon16_compress([seed_fe[0..11], DOMAIN_VRF_DERIVE, 0^4])`
    ///
    /// Returns the full 8-element output of `poseidon16_compress`. The 32-byte seed
    /// is packed into 11 field elements using 3-bytes-per-element (little-endian).
    /// Combined with `DOMAIN_VRF_DERIVE` at position 11 and four zero-padding elements,
    /// this fills the 16-element Poseidon state exactly.
    pub fn from_leansig_seed(seed: &[u8; 32]) -> Self {
        // Pack 32 bytes → 11 field elements (3 bytes each; last group is 2 bytes + 0 pad).
        let seed_fe = pack_bytes_3(seed);
        debug_assert_eq!(seed_fe.len(), 11);

        let mut state = [KoalaBear::ZERO; 16];
        state[..11].copy_from_slice(&seed_fe);
        state[11] = DOMAIN_VRF_DERIVE;
        // state[12..16] stay ZERO

        let compressed = poseidon16_compress(state);
        Self(compressed)
    }

    /// Compute the VRF public key commitment (Construction II).
    ///
    /// `pk_vrf = poseidon16_compress([vrf_sk[0..8], DOMAIN_VRF_PK, 0^7])`
    ///
    /// Returns all 8 output elements. Security: binding under Poseidon1 collision resistance.
    pub fn public_key(&self) -> VrfPublicKey {
        let mut state = [KoalaBear::ZERO; 16];
        state[0..8].copy_from_slice(&self.0);
        state[8] = DOMAIN_VRF_PK;
        // state[9..16] stay ZERO
        let compressed = poseidon16_compress(state);
        VrfPublicKey(compressed)
    }
}

// ── VrfPublicKey ─────────────────────────────────────────────────────────────

/// A VRF public key commitment: 8 KoalaBear field elements (32 bytes).
///
/// This is the on-chain registered commitment. Validators register `pk_vrf`
/// alongside their leanSig public key at milestone I*.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VrfPublicKey(pub(crate) [KoalaBear; 8]);

impl VrfPublicKey {
    /// Serialise to 32 bytes: 8 elements × 4 bytes each, little-endian, packed sequentially.
    pub fn to_bytes32(self) -> [u8; 32] {
        let mut out = [0u8; 32];
        for i in 0..8 {
            let canonical = self.0[i].as_canonical_u32();
            out[i * 4..(i + 1) * 4].copy_from_slice(&canonical.to_le_bytes());
        }
        out
    }

    /// Deserialise from 32 bytes. Fails if any of the 8 u32 values is >= p.
    pub fn from_bytes32(bytes: &[u8; 32]) -> Option<Self> {
        let mut elems = [KoalaBear::ZERO; 8];
        for i in 0..8 {
            let word = u32::from_le_bytes(bytes[i * 4..(i + 1) * 4].try_into().unwrap());
            if word >= KoalaBear::ORDER_U32 {
                return None;
            }
            elems[i] = KoalaBear::new(word);
        }
        Some(Self(elems))
    }
}
