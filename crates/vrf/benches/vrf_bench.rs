use criterion::{Criterion, criterion_group, criterion_main};
use vrf::{VrfSecretKey, vrf_eval, vrf_prove, vrf_verify};

fn bench_eval(c: &mut Criterion) {
    let seed = [0x42u8; 32];
    let sk = VrfSecretKey::from_leansig_seed(&seed);
    let mix = [0xabu8; 32];

    c.bench_function("vrf_eval_cii", |b| {
        b.iter(|| vrf_eval(&sk, 1_000_000u64, &mix))
    });
}

fn bench_prove(c: &mut Criterion) {
    let seed = [0x42u8; 32];
    let sk = VrfSecretKey::from_leansig_seed(&seed);
    let pk = sk.public_key();
    let mix = [0xabu8; 32];

    c.bench_function("vrf_prove_cii", |b| {
        b.iter(|| vrf_prove(&sk, pk, 1_000_000u64, &mix).unwrap())
    });
}

fn bench_verify(c: &mut Criterion) {
    let seed = [0x42u8; 32];
    let sk = VrfSecretKey::from_leansig_seed(&seed);
    let pk = sk.public_key();
    let mix = [0xabu8; 32];
    let (y, proof) = vrf_prove(&sk, pk, 1_000_000u64, &mix).unwrap();

    c.bench_function("vrf_verify_cii", |b| {
        b.iter(|| vrf_verify(pk, 1_000_000u64, &mix, &y, &proof).unwrap())
    });
}

fn bench_proof_size(c: &mut Criterion) {
    let seed = [0x42u8; 32];
    let sk = VrfSecretKey::from_leansig_seed(&seed);
    let pk = sk.public_key();
    let mix = [0xabu8; 32];
    let (_, proof) = vrf_prove(&sk, pk, 1_000_000u64, &mix).unwrap();
    println!("VRF proof size: {} bytes", proof.as_bytes().len());

    // This is not a time benchmark but it ensures the size is printed.
    c.bench_function("vrf_proof_size_bytes_cii", |b| {
        b.iter(|| proof.as_bytes().len())
    });
}

criterion_group!(benches, bench_eval, bench_prove, bench_verify, bench_proof_size);
criterion_main!(benches);
