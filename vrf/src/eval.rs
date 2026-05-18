use backend::{KoalaBear, PrimeCharacteristicRing, PrimeField32};
use utils::poseidon16_compress;

use crate::input::encode_vrf_input;
use crate::key::VrfSecretKey;

/// The pseudorandom output of the VRF: a single KoalaBear field element.
///
/// `y = poseidon16_compress([vrf_sk, encode_vrf_input(slot, randao_mix)])[0]`
///
/// The full 16-element Poseidon state is `[vrf_sk, input[0..15]]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VrfOutput(pub(crate) KoalaBear);

impl VrfOutput {
    /// Serialise to 32 bytes (canonical KoalaBear value, little-endian, zero-padded).
    pub fn to_bytes32(self) -> [u8; 32] {
        let mut out = [0u8; 32];
        out[..4].copy_from_slice(&self.0.as_canonical_u32().to_le_bytes());
        out
    }

    /// Deserialise from 32 bytes. Returns `None` if the value is >= p or padding is nonzero.
    pub fn from_bytes32(bytes: &[u8; 32]) -> Option<Self> {
        let word = u32::from_le_bytes(bytes[..4].try_into().unwrap());
        if word >= KoalaBear::ORDER_U32 {
            return None;
        }
        if bytes[4..].iter().any(|&b| b != 0) {
            return None;
        }
        Some(Self(KoalaBear::new(word)))
    }

    /// Return the raw field element value.
    pub fn as_field_element(self) -> KoalaBear {
        self.0
    }
}

/// Evaluate the VRF: compute `y = poseidon16_compress([vrf_sk, encode_vrf_input(slot, mix)])[0]`.
///
/// This is the deterministic computation that both the prover and verifier agree on.
/// The prover additionally produces a proof that this was computed correctly without
/// revealing `vrf_sk`.
pub fn vrf_eval(sk: &VrfSecretKey, slot: u64, randao_mix: &[u8; 32]) -> VrfOutput {
    let input = encode_vrf_input(slot, randao_mix);

    let mut state = [KoalaBear::ZERO; 16];
    state[0] = sk.0;
    state[1..16].copy_from_slice(&input);

    let compressed = poseidon16_compress(state);
    VrfOutput(compressed[0])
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
        // p = 0x7f000001; any value >= p should be rejected
        let mut bytes = [0u8; 32];
        bytes[..4].copy_from_slice(&0x7f000001u32.to_le_bytes());
        assert!(VrfOutput::from_bytes32(&bytes).is_none());
    }

    #[test]
    fn output_from_bytes32_rejects_nonzero_padding() {
        let sk = make_sk(&[1u8; 32]);
        let y = vrf_eval(&sk, 0, &[0u8; 32]);
        let mut bytes = y.to_bytes32();
        bytes[5] = 1;
        assert!(VrfOutput::from_bytes32(&bytes).is_none());
    }
}
