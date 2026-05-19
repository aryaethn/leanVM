//! Post-Quantum VRF for Ethereum RANDAO — Construction II.
//!
//! This crate implements a PRF-commitment Verifiable Random Function (VRF) built
//! on top of leanMultisig's Poseidon1 and WHIR infrastructure. It is the reference
//! implementation for the EIP that replaces EIP-7998 (BLS-based RANDAO VRF) at the
//! Ethereum post-quantum milestone L*.
//!
//! # Construction II
//!
//! ```text
//! vrf_sk  = compress([seed_fe(11), DOMAIN_VRF_DERIVE, 0^4])        ∈ F_p^8
//! pk_vrf  = compress([vrf_sk, DOMAIN_VRF_PK, 0^7])                  ∈ F_p^8
//! m       = compress([encode_vrf_input(slot, randao_mix), DOMAIN_VRF_EVAL])  ∈ F_p^8
//! y       = compress([vrf_sk, m])                                    ∈ F_p^8
//! pi      = WHIR_Prove(witness: vrf_sk (8 FEs),
//!                      statement: pk_vrf correct AND y correct,
//!                      public input: 31 FEs = pk_vrf[8] || input[15] || y[8])
//! ```
//!
//! All `compress` calls use `poseidon16_compress` (Davies-Meyer, width 16,
//! KoalaBear field, S-box degree 3). See `vrf/FINDINGS.md` for confirmed parameters.
//!
//! The 8-element secret key provides ~248 bits of classical security and ~124 bits
//! of quantum security, matching the leanMultisig security level.
//!
//! # Security model
//!
//! - **Pseudorandomness**: in the QROM, under Poseidon1 being a quantum random oracle
//!   (Zhandry 2012). The output is indistinguishable from uniform by any QPT adversary
//!   who does not know `vrf_sk`.
//! - **Uniqueness**: from Poseidon1 collision resistance. No chain-extension attack is
//!   possible (unlike WOTS+-based constructions). See `project-files/technical-background.md`.
//! - **Proof soundness**: from WHIR + Fiat-Shamir in the ROM (≈124 bits).
//!
//! # Usage
//!
//! ```rust,ignore
//! use vrf::{VrfSecretKey, vrf_prove, vrf_verify};
//!
//! let seed = [0u8; 32]; // from leanSig seed
//! let sk = VrfSecretKey::from_leansig_seed(&seed);
//! let pk = sk.public_key();
//! let slot = 1_000_000u64;
//! let mix = [0u8; 32];
//!
//! let (output, proof) = vrf_prove(&sk, pk, slot, &mix).unwrap();
//! vrf_verify(pk, slot, &mix, &output, &proof).unwrap();
//! ```

pub mod error;
pub mod eval;
pub mod input;
pub mod key;

mod circuit;
mod proof;

pub use error::VrfError;
pub use eval::{VrfOutput, vrf_eval};
pub use input::encode_vrf_input;
pub use key::{DOMAIN_VRF_DERIVE, DOMAIN_VRF_EVAL, DOMAIN_VRF_INPUT, DOMAIN_VRF_PK, VrfPublicKey, VrfSecretKey};
pub use circuit::init_vrf_bytecode;
pub use proof::{VrfProof, vrf_prove, vrf_verify};
