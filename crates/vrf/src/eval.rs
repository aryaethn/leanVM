use backend::{KoalaBear, PrimeCharacteristicRing, PrimeField32};
use utils::poseidon16_compress;

use crate::input::encode_vrf_input;
use crate::key::{DOMAIN_VRF_EVAL, VrfSecretKey};

/// The pseudorandom output of the VRF: 8 KoalaBear field elements (32 bytes).
///
/// `y = poseidon16_compress([vrf_sk[0..8], m[0..8]])` where
/// `m = poseidon16_compress([encode_vrf_input(slot, randao_mix), DOMAIN_VRF_EVAL])`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VrfOutput(pub(crate) [KoalaBear; 8]);

impl VrfOutput {
    /// Serialise to 32 bytes: 8 elements × 4 bytes each, little-endian, packed sequentially.
    pub fn to_bytes32(self) -> [u8; 32] {
        let mut out = [0u8; 32];
        for i in 0..8 {
            out[i * 4..(i + 1) * 4].copy_from_slice(&self.0[i].as_canonical_u32().to_le_bytes());
        }
        out
    }

    /// Deserialise from 32 bytes. Returns `None` if any of the 8 u32 values is >= p.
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

/// Evaluate the VRF using Construction II: two-phase Poseidon computation.
///
/// Phase 1 (inner hash): `m = poseidon16_compress([encode_vrf_input[0..8],
///   encode_vrf_input[8..15], DOMAIN_VRF_EVAL])`
///
/// Phase 2 (outer hash): `y = poseidon16_compress([vrf_sk[0..8], m[0..8]])`
///
/// Both the prover and verifier agree on this deterministic computation.
/// The prover additionally produces a proof that this was computed correctly
/// without revealing `vrf_sk`.
pub fn vrf_eval(sk: &VrfSecretKey, slot: u64, randao_mix: &[u8; 32]) -> VrfOutput {
    let input = encode_vrf_input(slot, randao_mix); // [KoalaBear; 15]

    // Phase 1: m = compress([encode_vrf_input[0..8], encode_vrf_input[8..15], DOMAIN_VRF_EVAL])
    let mut m_state = [KoalaBear::ZERO; 16];
    m_state[0..15].copy_from_slice(&input);
    m_state[15] = DOMAIN_VRF_EVAL;
    let m = poseidon16_compress(m_state); // [KoalaBear; 8]

    // Phase 2: y = compress([vrf_sk[0..8], m[0..8]])
    let mut y_state = [KoalaBear::ZERO; 16];
    y_state[0..8].copy_from_slice(&sk.0);
    y_state[8..16].copy_from_slice(&m);
    let y = poseidon16_compress(y_state); // [KoalaBear; 8]

    VrfOutput(y)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::key::VrfSecretKey;

    fn make_sk(seed: &[u8; 32]) -> VrfSecretKey {
        VrfSecretKey::from_leansig_seed(seed)
    }

    #[test]
    fn eval_is_deterministic() {
        let sk = make_sk(&[1u8; 32]);
        let y1 = vrf_eval(&sk, 100, &[0u8; 32]);
        let y2 = vrf_eval(&sk, 100, &[0u8; 32]);
        assert_eq!(y1, y2);
    }

    #[test]
    fn eval_changes_with_slot() {
        let sk = make_sk(&[1u8; 32]);
        let y1 = vrf_eval(&sk, 100, &[0u8; 32]);
        let y2 = vrf_eval(&sk, 101, &[0u8; 32]);
        assert_ne!(y1, y2);
    }

    #[test]
    fn eval_changes_with_mix() {
        let sk = make_sk(&[1u8; 32]);
        let y1 = vrf_eval(&sk, 100, &[0u8; 32]);
        let mut mix = [0u8; 32];
        mix[0] = 1;
        let y2 = vrf_eval(&sk, 100, &mix);
        assert_ne!(y1, y2);
    }

    #[test]
    fn eval_changes_with_key() {
        let sk1 = make_sk(&[1u8; 32]);
        let sk2 = make_sk(&[2u8; 32]);
        let y1 = vrf_eval(&sk1, 100, &[0u8; 32]);
        let y2 = vrf_eval(&sk2, 100, &[0u8; 32]);
        assert_ne!(y1, y2);
    }

    #[test]
    fn output_roundtrip_bytes32() {
        let sk = make_sk(&[42u8; 32]);
        let y = vrf_eval(&sk, 999_999, &[0xdeu8; 32]);
        let bytes = y.to_bytes32();
        let y2 = VrfOutput::from_bytes32(&bytes).unwrap();
        assert_eq!(y, y2);
    }

    #[test]
    fn output_from_bytes32_rejects_overflow() {
        // p = 0x7f000001; any element >= p in any of the 8 positions should be rejected
        let mut bytes = [0u8; 32];
        bytes[..4].copy_from_slice(&0x7f00_0001u32.to_le_bytes());
        assert!(VrfOutput::from_bytes32(&bytes).is_none());
    }

    #[test]
    fn output_from_bytes32_rejects_overflow_in_later_element() {
        let mut bytes = [0u8; 32];
        // Put a valid value in element 0, overflow in element 3 (bytes 12..16)
        bytes[12..16].copy_from_slice(&0x7f00_0001u32.to_le_bytes());
        assert!(VrfOutput::from_bytes32(&bytes).is_none());
    }
}
