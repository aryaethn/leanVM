# VRF Benchmark Results

Measured on **2026-05-19** using `cargo bench -p vrf` (release profile, native CPU).

## Machine

| Property | Value |
|----------|-------|
| Model | MacBook Air (Apple M2) |
| Chip | Apple M2 |
| Cores | 8 (4 Performance + 4 Efficiency) |
| RAM | 8 GB |
| Toolchain | risc0 (rustc 1.94.1-dev, 2026-04-09) |
| Profile | `bench` (= release, `target-cpu=native`) |

## WHIR configuration

| Parameter | Value |
|-----------|-------|
| `VRF_LOG_INV_RATE` | 2 (rate 1/4) |
| Security level | ≈124 bits |
| Proof system | WHIR + SuperSpartan AIR |

## Results

| Operation | Time (median) | 95% CI |
|-----------|:---:|--------|
| `vrf_eval` (Poseidon only) | **1.79 µs** | [1.750 µs, 1.850 µs] |
| `vrf_prove` (full ZK proof) | **57.9 ms** | [56.1 ms, 59.8 ms] |
| `vrf_verify` | **16.8 ms** | [16.76 ms, 16.94 ms] |

| Property | Value |
|----------|-------|
| Proof size | **115 KB** (118,016 bytes) |

## Notes

- `vrf_eval` is the raw PRF evaluation (2× Poseidon16 compress). This is the marginal cost
  per slot for a proposer who has already derived `vrf_sk`.
- `vrf_prove` includes one `vrf_eval` call and full WHIR trace generation and proof.
- `vrf_verify` does not require `vrf_sk`; it checks the 17-element public statement against
  the serialised proof blob.
- Proof size is serialised via `postcard`. The proof contains WHIR polynomial commitments
  and IOP transcripts; it does not grow with the number of validators.
- Increasing `VRF_LOG_INV_RATE` from 2 to 3 or 4 reduces proof size at the cost of longer
  prove time; the current setting (rate 1/4) is a good balance for on-chain transmission.

## Comparison with BLS (EIP-7998 baseline)

| Metric | BLS (EIP-7998) | PQ-VRF (this EIP) |
|--------|:-:|:-:|
| Prove | ~1 ms | ~58 ms |
| Verify | ~1 ms | ~17 ms |
| Proof size | ~96 bytes | ~115 KB |
| PQ-secure? | No | Yes |

The higher prove and verify times are inherent to the zero-knowledge proof system.
The proposer calls `vrf_prove` once per slot; on a 12-second slot this is negligible.
On-chain verification cost is dominated by calldata (~115 KB × gas/byte); full
on-chain ZK verification is out of scope for this EIP (the beacon chain executes the
verify off-chain during attestation aggregation).
