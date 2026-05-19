/// Uniqueness tests: the circuit rejects inconsistent witness/public-input combinations.
///
/// These tests check that a proof generated with (sk, slot, mix) does NOT verify
/// under a different public-key, slot, mix, or output — even if the proof is
/// well-formed. This is the "uniqueness" / "unforgeability" property of the VRF.
use vrf::{VrfPublicKey, VrfSecretKey, vrf_eval, vrf_prove, vrf_verify};

fn make_keypair(seed_byte: u8) -> (VrfSecretKey, VrfPublicKey) {
    let seed = [seed_byte; 32];
    let sk = VrfSecretKey::from_leansig_seed(&seed);
    let pk = sk.public_key();
    (sk, pk)
}

/// Two different secret keys must produce different outputs for the same input.
#[test]
fn different_keys_different_outputs() {
    let (sk1, _) = make_keypair(0x10);
    let (sk2, _) = make_keypair(0x11);
    let slot = 42u64;
    let mix = [0u8; 32];
    let y1 = vrf_eval(&sk1, slot, &mix);
    let y2 = vrf_eval(&sk2, slot, &mix);
    assert_ne!(y1, y2, "different keys must give different outputs");
}

/// The same key must produce different outputs for different inputs.
#[test]
fn same_key_different_inputs_different_outputs() {
    let (sk, _) = make_keypair(0x20);
    let mix = [0u8; 32];
    let y0 = vrf_eval(&sk, 0, &mix);
    let y1 = vrf_eval(&sk, 1, &mix);
    let y2 = vrf_eval(&sk, u64::MAX, &mix);
    assert_ne!(y0, y1);
    assert_ne!(y0, y2);
    assert_ne!(y1, y2);
}

/// A proof made for (pk_A, slot, mix) must not verify under pk_B.
/// The wrong public key gives a different public_input[0], so the circuit
/// cannot satisfy both the pk_vrf constraint and the witness.
#[test]
fn proof_does_not_verify_under_different_public_key() {
    let (sk, pk_a) = make_keypair(0x30);
    let (_, pk_b) = make_keypair(0x31);
    let slot = 1u64;
    let mix = [0x12u8; 32];

    let (y, proof) = vrf_prove(&sk, pk_a, slot, &mix).unwrap();
    assert!(
        vrf_verify(pk_b, slot, &mix, &y, &proof).is_err(),
        "proof must not verify under a different public key"
    );
}

/// The output is uniquely determined: there is at most one valid y for each
/// (pk, slot, mix). Trying to verify with the output from a different slot
/// must fail.
#[test]
fn output_uniqueness() {
    let (sk, pk) = make_keypair(0x40);
    let mix = [0u8; 32];

    let (y100, proof100) = vrf_prove(&sk, pk, 100, &mix).unwrap();
    let (y101, _) = vrf_prove(&sk, pk, 101, &mix).unwrap();

    assert_ne!(y100, y101);

    // Proof for slot 100 with output from slot 101 must fail.
    assert!(
        vrf_verify(pk, 100, &mix, &y101, &proof100).is_err(),
        "wrong output must not verify"
    );
}
