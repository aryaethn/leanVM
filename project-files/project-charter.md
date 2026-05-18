# Project Charter: Post-Quantum VRF for Ethereum RANDAO

## One-line goal

Draft and submit an EIP proposing a post-quantum successor to EIP-7998, replacing the BLS-based RANDAO VRF with a hash-based VRF compatible with Ethereum's leanXMSS/leanSig infrastructure.

## Context

EIP-7998, co-authored by Aryaethn (@aryaethn) and Alberto La Rocca (@71104), proposes turning Ethereum's `randao_reveal` into a per-slot VRF by having the block proposer sign `SSZ((prev_epoch_randao_mix, slot))` with their BLS key. This strengthens RANDAO's bias resistance and enables Single Secret Leader Election (SSLE).

The Ethereum Foundation's Post-Quantum (PQ) roadmap, formally launched in January 2026, replaces BLS validator signatures with leanXMSS (a generalized XMSS scheme using Poseidon2, from ePrint 2025/055) at milestone L* (targeting 2027-2028). At that milestone, EIP-7998 as written becomes cryptographically obsolete: the BLS key it depends on will no longer exist.

No EIP currently addresses this gap. Vitalik Buterin stated on ethresear.ch (November 2025): "BLS-based RANDAO can easily be replaced with hash-based, in fact hash-based was the original proposal." This is both a signal that the gap is recognized and that no one has filled it.

## What success looks like

1. An ethresear.ch post presenting the construction, receiving substantive engagement from the EF PQ team and the broader Ethereum research community.
2. A draft EIP submitted to the ethereum/EIPs repository, referencing EIP-7998 as its predecessor, targeting the L* milestone.
3. The EIP is technically sound: construction is specified completely, security properties are stated clearly with assumptions, backwards compatibility is addressed.
4. Optionally: a companion academic paper formalizing the security proof, submitted to a workshop or conference (FC 2027, IEEE S&P 2027, or similar).

## What this project is not

- This is not a lattice-based construction. The EF PQ roadmap is hash-based. The decision to align with that direction is made and closed.
- This is not a from-scratch VRF scheme. The construction reuses leanSig infrastructure. Novel cryptography is limited to the VRF derivation and its formal security argument.
- This is not a replacement for leanSig. The VRF uses leanSig keys; it does not propose changing leanSig.
- This is not an academic paper as primary deliverable. The EIP is primary. The paper is optional and secondary.

## Non-goals

- Designing a distributed VRF (DVRF). EIP-7998 is a single-validator VRF. The PQ successor is also single-validator.
- Addressing the KZG commitment vulnerability. That is a separate roadmap item.
- Addressing EOA/ECDSA migration. That is the EIP-8141 track.

## Key constraints

- Construction must be compatible with Poseidon2 and the KoalaBear field, as used in leanSig and leanMultisig.
- The VRF proof must be integrable with or at minimum not conflicting with leanMultisig's STARK aggregation.
- The construction must avoid the X-VRF uniqueness flaw (FC 2024): no reliance on WOTS+ or XMSS signature uniqueness.
- The EIP must be implementable with leanSig keys already registered at milestone I*.
- Proving time must fit within the 12-second Ethereum slot window.

## Authorship intent

Aryaethn is the primary author. Alberto La Rocca may be invited as co-author, given co-authorship of EIP-7998. Collaboration with the EF PQ team is desirable but not required before submission.

## Current status

**Phase**: Research and design. No draft text written. No architectural decisions made beyond the choice of direction.

**Next milestone**: Resolve the key management open question (see `open-questions.md`, item 1), then write the ethresear.ch post.
