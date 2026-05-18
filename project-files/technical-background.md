# Technical Background

This file documents the cryptographic and engineering primitives directly relevant to the PQ VRF construction. It is the reference for implementation decisions and security arguments.

---

## ERRATA (Session 002, May 2026)

The following corrections were identified by reading the leanSig and leanMultisig source repositories directly. Sections below that contain errors are marked with **[ERRATA]**.

**E1 -- Hash function: Poseidon1, not Poseidon2 (unconfirmed).** The leanSig README explicitly states "using Poseidon1." Our project files consistently said Poseidon2. leanSpec has a `subspecs/poseidon2/` directory, so leanSpec may use Poseidon2 while leanSig uses Poseidon1. The distinction affects S-box exponent, round constants, and MDS matrix. The Poseidon variant used in the leanMultisig circuit (the one relevant to our VRF proof) must be confirmed from `crates/` in leanMultisig before the EIP specifies the PRF. Flagged as Q-Poseidon in open-questions.md.

**E2 -- Proof system: WHIR/SuperSpartan, not FRI-based STARK.** leanMultisig uses WHIR (multilinear polynomial commitment, ePrint 2024/1586) with SuperSpartan and Logup, not a FRI-based STARK. The "FRI proximity proof" language elsewhere in this file is incorrect. Arguments about Fiat-Shamir security that cite FRI-specific properties must be restated for WHIR's multilinear setting.

**E3 -- S-box exponent may be alpha=5, not alpha=7.** leanMultisig README references "degree 5 extension of KoalaBear," suggesting alpha=5. Our notes said alpha=7. Must be confirmed from source.

**E4 -- Proven security is 123 bits, not 128.** leanMultisig explicitly states "123 bits of provable security, given by Johnson bound + degree 5 extension of KoalaBear." 128 bits would require >8 field elements per digest (marked as a TODO in their README). EIP security claims must match this.

**E5 -- KoalaBear prime needs confirmation.** Our notes say p = 125 * 2^25 + 1 = 4,194,967,297. The standard KoalaBear prime in Plonky3 is p = 2^31 - 2^24 + 1 = 2,130,706,433. These are different. Must be confirmed from leanMultisig's Plonky3 configuration.

**E6 -- Performance benchmarks are from M4 Max, not M2.** The published benchmarks are from an M4 Max 48GB (CPU only): 800 XMSS/s at WHIR rate 1/2 (proof 355 KiB proven / 188 KiB conjectured), 700 XMSS/s at WHIR rate 1/4 (proof 229 KiB proven / 130 KiB conjectured). These are not directly comparable to M2 MacBook performance, which remains to be benchmarked.

---

## Poseidon (variant TBC) **[ERRATA: E1, E3]**

### What it is

Poseidon2 is an algebraic hash function designed for zero-knowledge proof systems, specifically STARKs and SNARKs. It is a refinement of Poseidon (Grassi et al., USENIX Security 2021).

### Construction

Let `p` be a prime (the field modulus) and `t` be the state width (number of field elements). Poseidon2 operates as a sponge hash over `F_p^t`.

The permutation consists of:
1. **Full rounds** (at start and end): apply the S-box `x -> x^d` to every element, then apply a full MDS matrix multiplication.
2. **Partial rounds** (in the middle): apply the S-box to only one element, then apply a partial MDS matrix multiplication.

The exponent `d` is chosen as the smallest integer making `x -> x^d` a bijection over `F_p` (typically `d = 3` for `p = 2 mod 3`, `d = 5` otherwise, or `d = 7`).

The key security property: the number of algebraic degree-`d` constraints per output bit is much lower than a non-algebraic hash function like SHA3. This translates directly to fewer STARK constraints.

### Instantiation in leanSig/leanMultisig **[ERRATA: E1, E3, E4, E5]**

- **Field**: KoalaBear -- prime to be confirmed. Candidate values: p = 2^31 - 2^24 + 1 = 2,130,706,433 (standard Plonky3 KoalaBear) or p = 125 * 2^25 + 1 = 4,194,967,297. Must be read from leanMultisig's Plonky3 dependency.
- **State width**: configurable; leanSig uses parameters tuned for performance
- **S-box**: `x -> x^alpha` where alpha is 5 or 7 -- to be confirmed. leanMultisig references "degree 5 extension of KoalaBear."
- **Poseidon variant**: Poseidon1 per leanSig README; leanSpec uses a `poseidon2/` subspec. The variant used in the leanMultisig VRF circuit is the authoritative one and must be confirmed from source.
- **Security**: 123 bits provable (Johnson bound + degree-alpha extension of KoalaBear), per leanMultisig README. 128 bits is marked as a TODO requiring >8 field elements per digest.

### Why KoalaBear

The KoalaBear prime `p = 125 * 2^25 + 1` has a large 2-adic valuation (`v_2(p-1) = 25`). This means the multiplicative group `(Z/pZ)*` has a large subgroup of 2-power order, enabling efficient Number Theoretic Transform (NTT) based polynomial multiplication. NTTs are the core operation in FRI-based STARKs. This makes leanMultisig's STARK arithmetic extremely efficient over this field.

### STARK-friendliness quantified

Poseidon2 requires roughly 25-30 arithmetic constraints per hash call in a KoalaBear STARK. SHA3-256, by contrast, requires tens of thousands of constraints (due to XOR, rotation, and non-algebraic operations). The ~1000x reduction in constraint count is what makes leanMultisig feasible.

### Domain separation convention (to be confirmed against leanSig)

leanSig uses ShakePRF for domain-separated key derivation alongside Poseidon2 for tree hashing. The exact domain separation convention for external inputs (like VRF inputs) must be confirmed from the leanSig source code before specifying the VRF EIP. See open-questions.md Q2.

---

## leanSig key structure

### Key hierarchy

```
leanSig_seed (uniform random 32 bytes)
    |
    +-- ShakePRF(seed, "WOTS_KEY", i, j) --> WOTS+ private key for leaf i, chain j
    |
    +-- ShakePRF(seed, "TREE") --> Merkle tree computation seed
    |
    +-- (if derived VRF key) Poseidon2(seed || "VRF-DOMAIN") --> vrf_sk
```

Note: the exact domain tags and derivation paths must be verified from the leanSig Rust source (leanEthereum/leanSig, specifically `src/signature/generalized_xmss`). The above is the conceptual structure, not a specification.

### Public key

The leanSig public key is the root of the Merkle tree built over all `2^h` WOTS+ public keys, using Poseidon2 as the hash function at each tree node.

At milestone I*, validators register this public key on the beacon chain alongside their existing BLS public key.

### Signature structure

A leanSig signature consists of:
1. WOTS+ signature: the hash chain values at the positions determined by the incomparable encoding of the message.
2. Leaf index: which WOTS+ key pair was used.
3. Merkle authentication path: `h` Poseidon2 hash values proving the leaf is in the registered tree.

Total size: approximately 3,000 bytes for h=18 parameters.

### Key lifetime management

The signer maintains a state counter `i` (the next unused leaf index). This is the statefulness requirement. For validators:
- The Ethereum beacon chain itself provides an ordering guarantee: each slot is unique. The validator state database must track the current XMSS index.
- leanSpec handles the state management at the protocol level. Validators must not roll back their state (e.g., restore from an old backup) without protocol-level protection.

---

## The leanMultisig zkVM circuit **[ERRATA: E2]**

### What the circuit proves

For a set of n validator attestations `{(pk_i, msg_i, sig_i)}_{i=1..n}`, leanMultisig produces a STARK proof that:

For all `i in {1..n}`:
- `sig_i` is a valid leanSig signature on `msg_i` under `pk_i`.
- `pk_i` is registered in the validator registry (Merkle membership proof).
- `msg_i` corresponds to the expected attestation data for the slot.

The proof is a STARK over KoalaBear, using Poseidon2 as the hash function in both the WOTS+ chain verification and the Merkle authentication path verification.

### Circuit structure (conceptual)

```
For each validator i:
    1. Decompose msg_i into field elements (KoalaBear encoding)
    2. Apply incomparable encoding to get (b_1, ..., b_l)
    3. For j = 1..l: verify hash chain: iterate Poseidon2 (w - b_j) times from sig_i[j] and check against pk_i.wots_pubkey[j]
    4. Verify Merkle authentication path: for each level of the tree, compute Poseidon2(left, right) and check against next level
    5. Check root equals pk_i
    6. Check pk_i is in the validator registry (another Merkle proof)
```

The VRF extension adds:

```
For the block proposer:
    7. Compute vrf_sk_commitment = Poseidon2(vrf_sk || DOMAIN_VRF_PK)
    8. Check vrf_sk_commitment equals registered pk_vrf (or matches leanSig seed derivation)
    9. Compute vrf_output = Poseidon2(vrf_sk || vrf_input)
    10. Include vrf_output in the statement
```

Steps 7-10 add approximately 2-3 Poseidon2 calls to the circuit, which is negligible compared to the hundreds of Poseidon2 calls for signature verification.

### Fiat-Shamir and the QROM gap **[ERRATA: E2]**

leanMultisig is a multilinear interactive oracle proof made non-interactive via the Fiat-Shamir transform. The proving system is WHIR (ePrint 2024/1586) with SuperSpartan and Logup -- not FRI. The prover:
1. Commits to the multilinear extension of the execution trace over KoalaBear.
2. Queries the random oracle to derive challenge values for the sumcheck and WHIR proximity argument.
3. Produces a WHIR proximity proof (multilinear, not FRI univariate).

The VM design is inspired by Cairo. WHIR uses "polynomial stacking" to reduce proof size relative to univariate polynomial commitment schemes.

Security in the ROM: standard (Fiat-Shamir applied to the WHIR IOP). Security in the QROM: the leanMultisig README does not establish this. The QROM Fiat-Shamir concern (Don-Fehr-Majenz-Schaffner loss) applies to WHIR as it does to FRI. For the EIP, claim ROM security and note QROM as a conjecture -- consistent with the leanMultisig project's own position.

**For the EIP**: Claim ROM security. State QROM as a conjecture. This is what leanSig itself does and is the honest position.

---

## VRF input encoding: byte-to-field-element decomposition **[ERRATA: E1, E5]**

The VRF input is the pair `(slot, prev_epoch_randao_mix)` carried over from EIP-7998. It is NOT encoded via `hash_tree_root` (that would require SHA2 in the circuit, prohibitively expensive). Instead, the raw bytes are decomposed directly into field elements.

**Chosen approach (Session 002): 3 bytes per field element (24-bit packing)**

Since 2^24 < p for any plausible KoalaBear prime (both 2,130,706,433 and 4,194,967,297 exceed 2^24 = 16,777,216), packing 3 bytes per field element is always safe, injective, and requires no range checks in the circuit.

Layout:
- `slot` (uint64, 8 bytes): 3 field elements (3 + 3 + 2 bytes, with 0x00 padding on the last)
- `prev_epoch_randao_mix` (Bytes32, 32 bytes): 11 field elements (10 groups of 3 + 1 group of 2, with 0x00 padding)
- Domain tag: 1 field element (derived from the EIP number once assigned, or from fixed string `"PQ-VRF-INPUT-v1"`)
- Total VRF input: 15 field elements

All byte packing is little-endian (consistent with Ethereum's encoding convention for integers).

**What this avoids**: encoding through `hash_tree_root` would introduce SHA2 into the Poseidon-based circuit. The 3-byte packing is simple to specify, easy to verify, and adds no constraints beyond the Poseidon calls themselves.

**Pending confirmation**: the exact field element bit width should be verified against leanMultisig's Plonky3 field configuration (see E5). The approach is correct regardless, but the exact prime p determines the maximum safe packing density.

---

## Proof sizes and timing (reference numbers) **[ERRATA: E2, E6]**

From leanMultisig README benchmarks (M4 Max 48GB, CPU only, May 2026):

- **XMSS aggregation** (1400 signatures):
  - WHIR rate 1/2: 800 XMSS/s, proof 355 KiB (proven) / 188 KiB (conjectured)
  - WHIR rate 1/4: 700 XMSS/s, proof 229 KiB (proven) / 130 KiB (conjectured)
- **Recursion** (2-to-1, WHIR rate 1/4): 0.75s proven, 0.57s conjectured
- **Compression ratio**: ~250x versus individual signatures (per EF documentation)
- **M2 MacBook benchmarks**: not yet run; a contribution item from Session 001.

Note: the proof system is WHIR (multilinear), not FRI. Proof sizes above reflect the current WHIR implementation.

**The 12-second slot window**: Ethereum slots are 12 seconds. The aggregation proof is produced by the aggregator, not the block proposer. The proposer's cost is: compute `y = Poseidon(vrf_sk || x)` (one hash call, sub-millisecond) and supply the STARK witness values for their VRF statement. The aggregator proves the VRF statement alongside attestation verification in the same circuit. The VRF extension adds 2-3 Poseidon calls, negligible against the hundreds needed for XMSS verification.

---

## XMSS uniqueness: why it fails and why our construction avoids it

### The failure

WOTS+ chains: `pk = H^w(sk)`. Signing message `m` encoded as `(b_1, ..., b_l)` produces signature `(H^{b_1}(sk_1), ..., H^{b_l}(sk_l))`.

For the checksum mechanism to prevent forgery, WOTS+ adds a checksum vector. But the encoding `(b_1, ..., b_l)` is not injective over messages, and the chain structure allows:

Given signature `s_j = H^{b_j}(sk_j)`, compute `H^{b_j' - b_j}(s_j) = H^{b_j'}(sk_j)` for any `b_j' > b_j`.

This is the chain extension attack. It does not give full forgery (the checksum prevents it in well-designed schemes), but it breaks the formal definition of unique signatures because the same key can produce multiple valid signatures for different messages without the prover choosing.

### Why our construction is immune

In the PRF-commitment VRF, `y = Poseidon2(vrf_sk || x)`. There is no hash chain. There is no chain extension. The output is a single hash evaluation. Finding a second valid output requires finding `vrf_sk'` such that:
- `Poseidon2(vrf_sk' || x) = y` (preimage attack on Poseidon2: infeasible)
- or `Poseidon2(vrf_sk' || DOMAIN_VRF_PK) = pk_vrf` and `Poseidon2(vrf_sk' || x) != y` (collision in the key commitment: infeasible)

Uniqueness reduces to collision resistance of Poseidon2. The WOTS+ chain structure is not involved.
