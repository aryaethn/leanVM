# vrf

Post-Quantum Verifiable Random Function (VRF) for Ethereum RANDAO, built on top of leanMultisig.

This crate is the reference implementation for a proposed EIP that replaces the BLS-based RANDAO VRF ([EIP-7998](https://github.com/ethereum/EIPs/pull/9316)) at the post-quantum milestone L\*. At L\*, BLS keys are retired; this construction migrates RANDAO's security to the hash-based (Poseidon1 + WHIR) infrastructure already present in leanMultisig.

## Construction

```text
vrf_sk  = Poseidon1([seed_fe[0..11], DOMAIN_VRF_DERIVE, 0×4])[0]
pk_vrf  = Poseidon1([vrf_sk, DOMAIN_VRF_PK, 0×14])[0]
y       = Poseidon1([vrf_sk, encode_vrf_input(slot, randao_mix)])[0]
π       = WHIR_Prove(witness: vrf_sk,
                     statement: pk_vrf is correct ∧ y is correct)
```

All `Poseidon1` calls use `poseidon16_compress` (Davies-Meyer, width 16, KoalaBear field `p = 2³¹ − 2²⁴ + 1`, S-box degree 3). The VRF input is encoded as 15 field elements using 3-bytes-per-element little-endian packing. See [`FINDINGS.md`](FINDINGS.md) for the full parameter derivation.

## API

```rust
use vrf::{VrfSecretKey, vrf_prove, vrf_verify};

// Key derivation from existing leanSig seed
let sk = VrfSecretKey::from_leansig_seed(&seed_bytes);
let pk = sk.public_key();

// Prove
let (output, proof) = vrf_prove(&sk, pk, slot, &randao_mix)?;

// Verify (no secret key needed)
vrf_verify(pk, slot, &randao_mix, &output, &proof)?;
```

Validators register `pk_vrf` alongside their leanSig public key. The proposer calls `vrf_prove` once per slot; the beacon chain verifies with `vrf_verify`.

## Benchmarks

Machine: MacBook Air (Apple M2, 8 cores, 8 GB), Rust 1.88.0, `target-cpu=native`.

| Operation | Time | Notes |
| --------- | ---- | ----- |
| `vrf_eval` | 1.79 µs | PRF evaluation only (2× Poseidon16) |
| `vrf_prove` | 57.9 ms | Full WHIR proof generation |
| `vrf_verify` | 16.8 ms | Proof verification |
| Proof size | 115 KB | WHIR rate 1/4 (`log_inv_rate = 2`) |

See [`BENCHMARK_RESULTS.md`](BENCHMARK_RESULTS.md) for full details and WHIR configuration.

## Security

- **Pseudorandomness**: in the QROM, under Poseidon1 being a quantum-secure PRF (Zhandry 2012).
- **Uniqueness**: from Poseidon1 collision resistance. No chain-extension attack is possible.
- **Proof soundness**: WHIR + Fiat-Shamir in the ROM, ≈124 bits (same parameters as XMSS aggregation).

The secret key `vrf_sk` is a single KoalaBear field element. It is zeroized from memory on drop.
