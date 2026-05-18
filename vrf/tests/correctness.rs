/// Correctness tests for the VRF: prove/verify round-trip, determinism, and
/// key/input sensitivity.
use vrf::{VrfPublicKey, VrfSecretKey, vrf_eval, vrf_prove, vrf_verify};

fn seed(b: u8) -> [u8; 32] {
    [b; 32]
}

fn make_keypair(b: u8) -> (VrfSecretKey, VrfPublicKey) {
    let sk = VrfSecretKey::from_leansig_seed(&seed(b));
    let pk = sk.public_key();
    (sk, pk)
}

#[test]
fn prove_verify_round_trip() {
    let (sk, pk) = make_keypair(1);
    let slot = 42u64;
    let mix = [0xabu8; 32];
    let (y, proof) = vrf_prove(&sk, pk, slot, &mix).expect("prove failed");
    vrf_verify(pk, slot, &mix, &y, &proof).expect("verify failed");
}

#[test]
fn proof_is_deterministic_in_output() {
    let (sk, pk) = make_keypair(2);
    let slot = 1_000_000u64;
    let mix = [0u8; 32];
    let (y1, _) = vrf_prove(&sk, pk, slot, &mix).unwrap();
    let (y2, _) = vrf_prove(&sk, pk, slot, &mix).unwrap();
    assert_eq!(y1, y2);
}

#[test]
fn output_matches_eval() {
    let (sk, pk) = make_keypair(3);
    let slot = 999u64;
    let mix = [0x5au8; 32];
    let y_eval = vrf_eval(&sk, slot, &mix);
    let (y_prove, proof) = vrf_prove(&sk, pk, slot, &mix).unwrap();
    assert_eq!(y_eval, y_prove);
    vrf_verify(pk, slot, &mix, &y_prove, &proof).unwrap();
}

#[test]
fn verify_rejects_wrong_output() {
    let (sk, pk) = make_keypair(4);
    let slot = 7u64;
    let mix = [0u8; 32];
    let (y, proof) = vrf_prove(&sk, pk, slot, &mix).unwrap();

    // tamper: use output from a different evaluation
    let wrong_y = vrf_eval(&sk, slot + 1, &mix);
    assert_ne!(y, wrong_y);
    let result = vrf_verify(pk, slot, &mix, &wrong_y, &proof);
    assert!(result.is_err());
}

#[test]
fn verify_rejects_wrong_public_key() {
    let (sk, pk) = make_keypair(5);
    let (_, wrong_pk) = make_keypair(6);
    let slot = 1u64;
    let mix = [0u8; 32];
    let (y, proof) = vrf_prove(&sk, pk, slot, &mix).unwrap();
    let result = vrf_verify(wrong_pk, slot, &mix, &y, &proof);
    assert!(result.is_err());
}

#[test]
fn verify_rejects_wrong_slot() {
    let (sk, pk) = make_keypair(7);
    let slot = 100u64;
    let mix = [0u8; 32];
    let (y, proof) = vrf_prove(&sk, pk, slot, &mix).unwrap();
    let result = vrf_verify(pk, slot + 1, &mix, &y, &proof);
    assert!(result.is_err());
}

#[test]
fn verify_rejects_wrong_mix() {
    let (sk, pk) = make_keypair(8);
    let slot = 200u64;
    let mix = [0u8; 32];
    let mut wrong_mix = mix;
    wrong_mix[0] = 1;
    let (y, proof) = vrf_prove(&sk, pk, slot, &mix).unwrap();
    let result = vrf_verify(pk, slot, &wrong_mix, &y, &proof);
    assert!(result.is_err());
}

#[test]
fn verify_rejects_tampered_proof() {
    let (sk, pk) = make_keypair(9);
    let slot = 300u64;
    let mix = [0u8; 32];
    let (y, proof) = vrf_prove(&sk, pk, slot, &mix).unwrap();
    // Flip a byte in the proof transcript
    let mut bad_bytes = proof.as_bytes().to_vec();
    let mid = bad_bytes.len() / 2;
    bad_bytes[mid] ^= 0xff;
    let bad_proof = vrf::VrfProof::from_bytes(bad_bytes);
    let result = vrf_verify(pk, slot, &mix, &y, &bad_proof);
    assert!(result.is_err());
}
