# vrf

Post-Quantum Verifiable Random Function (VRF) for Ethereum RANDAO, built on top of leanMultisig.

This crate is the reference implementation for a proposed EIP that replaces the BLS-based RANDAO VRF ([EIP-7998](https://github.com/ethereum/EIPs/pull/9316)) at the post-quantum milestone L\*. At L\*, BLS keys are retired; this construction migrates RANDAO's security to the hash-based (Poseidon1 + WHIR) infrastructure already present in leanMultisig.

Companion paper: [*Post-Quantum RANDAO: A Hash-Based Verifiable Random Function for Ethereum's Consensus Layer*](pq_vrf_ethereum.pdf) (AryaEthn, draft May 2026). Security proofs and formal bounds for the claims summarised below. Discussion: [ethresear.ch](https://ethresear.ch/t/randao-breaks-at-l-a-post-quantum-vrf-for-ethereum/24906).

## Construction II

```text
vrf_sk  = compress([seed_fe[0..11], DOMAIN_VRF_DERIVE, 0^4])       ∈ F_p^8
pk_vrf  = compress([vrf_sk[0..8],   DOMAIN_VRF_PK,     0^7])       ∈ F_p^8
m       = compress([encode_vrf_input(slot, randao_mix), DOMAIN_VRF_EVAL])  ∈ F_p^8
y       = compress([vrf_sk[0..8],   m[0..8]])                       ∈ F_p^8
π       = WHIR_Prove(witness:   vrf_sk (8 FEs),
                     statement: pk_vrf correct ∧ y correct,
                     public input: 31 FEs = pk_vrf[8] ‖ input[15] ‖ y[8])
```

All `compress` calls use `poseidon16_compress` (Davies-Meyer, width 16, KoalaBear field
`p = 2³¹ − 2²⁴ + 1`, S-box degree 3). The VRF input is encoded as 15 field elements using
3-bytes-per-element little-endian packing. See [`FINDINGS.md`](FINDINGS.md) for the full
parameter derivation.

Domain separation constants (all > 2²⁴, cannot appear in 3-byte-packed data):

| Constant | Value |
|----------|-------|
| `DOMAIN_VRF_INPUT` | `p − 1 = 2,130,706,432` |
| `DOMAIN_VRF_PK` | `p − 2 = 2,130,706,431` |
| `DOMAIN_VRF_DERIVE` | `p − 3 = 2,130,706,430` |
| `DOMAIN_VRF_EVAL` | `p − 4 = 2,130,706,429` |

The 8-element secret key provides ~248 bits of classical security and ~124 bits of quantum
security, matching the leanMultisig security level.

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

Validators register `pk_vrf` (32 bytes) alongside their leanSig public key. The proposer
calls `vrf_prove` once per slot; the beacon chain verifies with `vrf_verify`.

## Serialisation

| Value | Encoding |
|-------|----------|
| `pk_vrf` | 8 × 4 bytes little-endian = 32 bytes |
| `y` | 8 × 4 bytes little-endian = 32 bytes |
| proof `π` | ~116 KB (WHIR, `postcard` serialised) |

## Benchmarks

Machine: MacBook Air (Apple M2, 8 cores, 8 GB), Rust 1.88.0, `target-cpu=native`.

| Operation | Time | Notes |
| --------- | ---- | ----- |
| `vrf_eval` | 3.71 µs | PRF evaluation only (2× Poseidon16 compress) |
| `vrf_prove` | 81.4 ms | Full WHIR proof generation |
| `vrf_verify` | 19.2 ms | Proof verification |
| Proof size | 116 KB | WHIR rate 1/4 (`log_inv_rate = 2`) |

See [`BENCHMARK_RESULTS.md`](BENCHMARK_RESULTS.md) for full details, WHIR configuration,
and the preserved C-I prototype numbers.

## Security

- **Pseudorandomness**: in the QROM, under Poseidon1 being a quantum-secure PRF (Zhandry 2012).
- **Uniqueness**: from Poseidon1 collision resistance. No chain-extension attack is possible.
- **Proof soundness**: WHIR + Fiat-Shamir in the ROM, ≈124 bits (same parameters as XMSS aggregation).

The 8-element secret key `vrf_sk` is zeroized from memory on drop. `vrf_prove` additionally
scrubs the copy placed in the `hints` map after proving. See the `vrf_prove` doc comment for a
precise account of residual key copies inside `lean_prover` internals that cannot be scrubbed
from this crate.
