use backend::{KoalaBear, PrimeCharacteristicRing};

use crate::key::DOMAIN_VRF_INPUT;

/// Pack bytes into KoalaBear field elements, 3 bytes per element (little-endian).
///
/// Each group of 3 bytes is packed as `b[0] | b[1]<<8 | b[2]<<16`. The last
/// group is zero-padded if `bytes.len()` is not divisible by 3. The result
/// always fits in a field element because 3 bytes = 24 bits < log2(p) ≈ 30.9 bits.
pub fn pack_bytes_3(bytes: &[u8]) -> Vec<KoalaBear> {
    bytes
        .chunks(3)
        .map(|chunk| {
            let b0 = chunk[0] as u32;
            let b1 = chunk.get(1).copied().unwrap_or(0) as u32;
            let b2 = chunk.get(2).copied().unwrap_or(0) as u32;
            KoalaBear::new(b0 | (b1 << 8) | (b2 << 16))
        })
        .collect()
}

/// Encode the VRF input as 15 KoalaBear field elements.
///
/// Layout:
/// ```text
/// [0]      DOMAIN_VRF_INPUT  (= p-1, domain separator)
/// [1..=3]  slot encoded as 3 field elements (8 bytes, little-endian, 3 bytes each)
/// [4..=14] randao_mix encoded as 11 field elements (32 bytes, 3 bytes each)
/// ```
///
/// The slot is treated as an 8-byte little-endian value packed 3-bytes-per-FE,
/// yielding ceil(8/3) = 3 elements (last element carries only 2 bytes, high byte=0).
///
/// The 32-byte randao_mix is packed 3-bytes-per-FE yielding ceil(32/3) = 11 elements
/// (last element carries only 2 bytes, high byte=0).
pub fn encode_vrf_input(slot: u64, randao_mix: &[u8; 32]) -> [KoalaBear; 15] {
    let slot_bytes = slot.to_le_bytes(); // 8 bytes
    let slot_fes = pack_bytes_3(&slot_bytes); // 3 elements
    let mix_fes = pack_bytes_3(randao_mix); // 11 elements

    debug_assert_eq!(slot_fes.len(), 3);
    debug_assert_eq!(mix_fes.len(), 11);

    let mut out = [KoalaBear::ZERO; 15];
    out[0] = DOMAIN_VRF_INPUT;
    out[1..4].copy_from_slice(&slot_fes);
    out[4..15].copy_from_slice(&mix_fes);
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use backend::PrimeField32;

    #[test]
    fn pack_empty() {
        assert!(pack_bytes_3(&[]).is_empty());
    }

    #[test]
    fn pack_single_byte() {
        let v = pack_bytes_3(&[0xab]);
        assert_eq!(v.len(), 1);
        assert_eq!(v[0].as_canonical_u32(), 0xab);
    }

    #[test]
    fn pack_three_bytes() {
        let v = pack_bytes_3(&[0x01, 0x02, 0x03]);
        assert_eq!(v.len(), 1);
        // little-endian: 0x01 | 0x02<<8 | 0x03<<16 = 0x030201
        assert_eq!(v[0].as_canonical_u32(), 0x03_02_01);
    }

    #[test]
    fn pack_four_bytes_two_fes() {
        let v = pack_bytes_3(&[0x01, 0x02, 0x03, 0x04]);
        assert_eq!(v.len(), 2);
        assert_eq!(v[0].as_canonical_u32(), 0x03_02_01);
        assert_eq!(v[1].as_canonical_u32(), 0x04);
    }

    #[test]
    fn pack_32_bytes_is_11_fes() {
        let v = pack_bytes_3(&[0u8; 32]);
        assert_eq!(v.len(), 11);
    }

    #[test]
    fn encode_vrf_input_layout() {
        let slot = 0x01_02_03_04_05_06_07_08u64;
        let mix = [0xaau8; 32];
        let fes = encode_vrf_input(slot, &mix);
        assert_eq!(fes.len(), 15);
        // first element is domain tag
        assert_eq!(fes[0], DOMAIN_VRF_INPUT);
        // slot le bytes: 08 07 06 05 04 03 02 01
        // fes[1] = 08 | 07<<8 | 06<<16 = 0x060708
        assert_eq!(fes[1].as_canonical_u32(), 0x06_07_08);
    }

    #[test]
    fn encode_vrf_input_zero_slot_zero_mix() {
        let fes = encode_vrf_input(0, &[0u8; 32]);
        assert_eq!(fes[0], DOMAIN_VRF_INPUT);
        // All slot/mix bytes are 0 → all other FEs should be 0
        for fe in &fes[1..] {
            assert_eq!(fe.as_canonical_u32(), 0);
        }
    }

    #[test]
    fn pack_values_fit_in_field() {
        // Maximum 3-byte value is 0xffffff = 16,777,215 < p = 2,130,706,433
        let v = pack_bytes_3(&[0xff, 0xff, 0xff]);
        assert_eq!(v[0].as_canonical_u32(), 0xff_ff_ff);
    }
}
