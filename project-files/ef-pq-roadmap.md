# Ethereum Foundation Post-Quantum Roadmap

**Sources**: pq.ethereum.org, ethereum.org/roadmap/future-proofing/quantum-resistance, ePrint 2025/055, ePrint 2025/1332, github.com/leanEthereum
**Last verified**: May 2026

---

## Threat model summary

**What Shor's algorithm breaks**:
- secp256k1 / ECDSA: discrete log on an elliptic curve (user account signatures)
- BLS12-381: discrete log and pairing inversion (validator signatures, KZG commitments)
- KZG polynomial commitments: powers-of-tau trusted setup
- Pairing-based SNARKs (Groth16, PLONK with KZG)

**What survives quantum computing**:
- Hash function one-wayness and collision resistance: Grover halves effective security (256-bit output -> 128-bit PQ security). Survivable by parameter choice.
- STARK-based proof systems: security reduces to hash collision resistance. Post-quantum safe.
- Lattice problems (LWE, SIS, MLWE): no known polynomial-time quantum algorithm. Believed PQ secure.

**Timeline**: Google Quantum AI (March 2026) estimates breaking 256-bit ECC requires ~1,200 logical qubits. Google's internal migration deadline: 2029. NIST plans to deprecate ECDSA by 2030 and disallow by 2035.

---

## Four vulnerable areas (Vitalik's February 2026 taxonomy)

### 1. Consensus-layer BLS signatures
- Used by ~1 million validators for attestations and block proposals
- Replaced by: leanXMSS (hash-based, Poseidon2)
- Aggregation gap: hash-based signatures have no native aggregation; solved by SNARK-based aggregation (leanMultisig)
- Target: milestone L*

### 2. KZG polynomial commitments (data availability)
- Used in EIP-4844 blobs
- Short-term mitigation: existing trusted setup is safe if done correctly before quantum computers arrive
- Long-term replacement: STARK-based commitments (FRI) or lattice-based commitments. Still being researched.
- Target: milestone M*

### 3. User account signatures (ECDSA/secp256k1)
- Every EOA uses ECDSA
- Approach: account abstraction (EIP-8141, targeting Hegota hard fork in late 2026) lets individual accounts switch to PQ schemes without protocol-wide migration
- Candidate schemes: ML-DSA (Dilithium), Falcon, SPHINCS+
- Target: milestone J* (precompiles), then gradual user adoption

### 4. Application-layer ZK-proofs
- Pairing-based SNARKs (Groth16, PLONK) are vulnerable
- STARKs are already hash-based and post-quantum safe
- Natural ecosystem migration to STARKs is already happening in L2s
- Target: organic adoption, milestone J*

---

## Milestone map

| Fork | Milestone | Layer | What changes |
|---|---|---|---|
| I* | PQ key registry | Consensus | Validators register leanSig public keys alongside BLS keys |
| J* | PQ sig precompiles | Execution | EVM precompiles for PQ signature verification; EIP-8141 AA |
| L* | PQ attestations + leanVM | Consensus + Data | Validators use leanSig for attestations; leanMultisig aggregation active |
| M* | PQ sig aggregation + PQ blobs | Execution + Data | Full PQ aggregation; BLS retired; KZG replacement for blobs |
| Long term | Full PQ consensus | All layers | PQ transactions, PQ sampling, full migration |

**Target**: Core PQ infrastructure complete ~2029. Full ecosystem migration takes additional years.

**Current status (May 2026)**: Devnet-4 running with 10+ client teams (Lighthouse, Grandine, Zeam, Ream Labs, PierTwo). First hard fork upgrades (I* and J*) targeting Hegota, expected late 2026.

---

## leanSig: the hash-based signature scheme

**Paper**: ePrint 2025/055 -- "Hash-Based Multi-Signatures for Post-Quantum Ethereum" by Justin Drake, Dmitry Khovratovich, Mikhail Kudinov, Benedikt Wagner.
**Technical note**: ePrint 2025/1332 -- "Technical Note: LeanSig for Post-Quantum Ethereum" (instantiation with incomparable encodings from CRYPTO 2025 paper).
**Implementation**: github.com/leanEthereum/leanSig (Rust); github.com/blockblaz/hash-zig (Zig, wire-compatible)

### Architecture

leanSig is a generalized XMSS scheme. Core primitives:

**WOTS+ with incomparable encodings**:
- Standard WOTS+ encodes a message as a vector of integers `(b_1, ..., b_l)` and signs by revealing hash chain elements at positions `b_i`.
- The non-uniqueness problem: an adversary seeing a signature at position `b_i` can extend chains to compute signatures for positions `b_i' > b_i`, creating valid signatures for different messages. This breaks XMSS-based VRF uniqueness (see hash-vrf-prior-art.md).
- **Incomparable encoding fix**: an encoding scheme is incomparable if for any two distinct messages, their encodings are incomparable under the componentwise partial order. Under an incomparable encoding, no valid signature for one message can be derived from a valid signature for a different message by chain extension.
- leanSig uses the framework from CRYPTO 2025 (ePrint 2025/889, Khovratovich-Kudinov-Wagner) for optimal incomparable encodings.

**Merkle tree over WOTS+ public keys**:
- Standard XMSS structure: 2^h WOTS+ key pairs; Merkle tree with root as the public key.
- Signature includes: WOTS+ signature + Merkle authentication path (h hash values).
- leanSig key lifetimes: 2^8, 2^18, 2^32 signatures per key.
  - 2^18 ~ 262,144 attestations: roughly 2-3 years of validator operation.
  - 2^32: extremely long-lived, high key generation cost.

**Hash function**: Poseidon2
- An algebraic hash function designed for SNARK/STARK efficiency.
- Round function: additions and power-map S-boxes (x -> x^d) over a prime field.
- Low arithmetic constraint count inside a STARK circuit. This is the critical property enabling leanMultisig.
- Instantiated over KoalaBear field (see leanMultisig section).
- Standard model security proof in ePrint 2025/055 (at cost of larger hash digests). ROM/QROM security is the practical instantiation but lacks the same conservative guarantees.

**Key derivation**: The leanSig signing key is a seed. All WOTS+ private keys are derived from this seed via the ShakePRF with domain separation. The Merkle tree public key is deterministically computed from the seed.

**Signature size**: ~3,000 bytes (versus 96 bytes for BLS). This is the bandwidth problem that leanMultisig solves.

**Key generation cost**: Expensive for large trees (2^18 or 2^32). The leanSig implementation provides benchmarks; key generation for 2^18 takes seconds to minutes depending on hardware.

**Security model**: Standard model proof under second-preimage resistance of the hash function. No discrete log, no pairing, no lattice.

---

## leanMultisig / leanVM: STARK-based aggregation

**Repository**: github.com/leanEthereum/leanMultisig
**Architecture**: Cairo-inspired minimal zkVM

### The aggregation problem

1 million validators * 3,000 bytes/signature = ~3 GB per slot. This is infeasible. BLS aggregation (one point addition per signature) collapses this to 96 bytes. Hash-based signatures have no equivalent algebraic property.

### The STARK solution

Rather than mathematically combining signatures, prove that all signatures are valid using a STARK proof. Publish only the proof on-chain.

Architecture:
1. Validators sign with leanSig, producing ~3,000-byte signatures.
2. An aggregator collects all signatures and runs leanMultisig.
3. leanMultisig produces a STARK proof that all n signatures verify against their public keys.
4. Only the STARK proof (~125 KB, independent of n) is submitted to the consensus layer.
5. On-chain verifier checks the STARK. Compression ratio: ~250x.

**Recursive composition**: leanMultisig supports recursive proofs (a STARK whose verification circuit is itself provable by another STARK). This enables unbounded aggregation via a tree of proofs with constant final verification cost.

### Technical parameters

- **Field**: KoalaBear prime `p = 125 * 2^25 + 1 = 4,194,967,297`
  - 31-bit prime
  - Large 2-adic valuation (power of 2 divides p-1), enabling efficient NTT-based polynomial multiplication inside the STARK.
  - Also used by Plonky3 and recent STARK-friendly systems.
- **Security**: ~124 bits of provable security (Johnson bound + degree-5 extension of KoalaBear).
  - Note: the README flags this is not at 128 bits. "128 bits requires bigger hash digests (8 KoalaBears = 248 bits)." This is a known parameter choice tradeoff.
- **QROM gap**: "A security analysis in the ROM / QROM is not the most conservative. In particular, ePrint 2025/055's security proof holds in the standard model (at the cost of bigger hash digests)." The STARK uses Fiat-Shamir, whose QROM security for this specific instantiation has not been formally established. This is an acknowledged open problem.

### Benchmarks

- Aggregates 1,550 XMSS signatures in a single proof (from README).
- Recursive composition benchmarks available: aggregating N previously aggregated proofs each containing 700 XMSS signatures.

---

## leanSpec: the executable Python specification

**Repository**: github.com/leanEthereum/leanSpec
**Language**: Python
**Status**: Active, 10+ client teams use it as reference
**Open issues**: 7 issues tagged "need help" as of May 2026

leanSpec is the authoritative protocol specification for lean consensus. All client implementations (Lighthouse, Zeam, Ream, Lantern, Qlean, etc.) validate against it. Changes to the beacon state transition, key registry, attestation processing, etc. are specified here first.

---

## Key personnel (EF PQ team)

- **Justin Drake**: co-author of ePrint 2025/055 (leanSig); consensus researcher
- **Dmitry Khovratovich**: co-author of ePrint 2025/055 and ePrint 2025/1332; CRYPTO 2025 paper
- **Mikhail Kudinov**: co-author of ePrint 2025/055 and ePrint 2025/1332
- **Benedikt Wagner**: co-author of ePrint 2025/055 and ePrint 2025/1332; CRYPTO 2025 paper
- **Will Corcoran**: EF PQ team public-facing researcher; contact listed at pq.ethereum.org: will@ethereum.org
- **Thomas Coratger**: leads EF PQ team

---

## Vitalik's statement on RANDAO and hash-based replacement

From ethresear.ch (November 2025):
> "AA as a protocol-level feature. We need to de-enshrine ECDSA from the protocol fully. BLS-based RANDAO can easily be replaced with hash-based, in fact hash-based was the original proposal."

This confirms: (1) the gap is known, (2) hash-based is the expected direction, (3) no one has filled it yet.
