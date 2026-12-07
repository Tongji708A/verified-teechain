# Verified Teechain Asynchronous TEE Off-Chain Payment Channels in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-teechain/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-teechain/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Teechain: A Secure Payment Network with Asynchronous Blockchain Access* by Joshua Lind, Oded Naor, Ittay Eyal, Florian Kelbert, Emin Gün Sirer, and Peter Pietzuch (27th ACM Symposium on Operating Systems Principles — SOSP 2019, pp. 63–79), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Teechain** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact Off-Chain Collateral Conservation & Non-Overdraft (`ChannelBalanceConservation.lean`)**: Proves every approved enclave transfer `amt ≤ bal_sender` preserves `(bal_sender - amt) + (bal_recv + amt) = totalCollateral` and `0 ≤ bal_sender'`, `0 ≤ bal_recv'`.
- **`(f + 1)`-TEE Committee Crash Liveness (`CommitteeChainReplication.lean`)**: Proves `f + 1` chain-replicated attested enclaves retain `≥ 1` live up-to-date settlement signer under `≤ f` permanent host/SGX failures (`unlike 1-TEE channels that brick collateral if the enclave motherboard burns out`!).
- **Zero-Timelock Multi-Hop Conservation (`MultiHopAtomicSettlement.lean`)**: Proves multi-hop `(A → H → B)` preserves global sum `bal_A + bal_H_left + bal_H_right + bal_B` with net hub delta `= 0` (`-amt + amt = 0`).
- **Congested-Blockchain HTLC Expiry vs. Teechain Asynchronous Safety Counterexample (`TeechainSoundnessExtractor.lean`)**: Machine-checks why synchronous payment channels (`Lightning`/`Raiden`) lose funds when censorship/congestion delays dispute inclusion `t_confirm > T_timelock`, whereas Teechain requires **zero bounded-delay assumptions on the underlying blockchain**!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Teechain's off-chain TEE treasury invariant: collateral deposit `D_A + D_B` locked inside enclave-controlled 2-of-2 / threshold Bitcoin address satisfies `bal_A + bal_B = D_A + D_B ∧ bal_A ≥ 0 ∧ bal_B ≥ 0` across arbitrarily many sub-millisecond off-chain payments with **ZERO blockchain liveness/timelock assumptions**! | `tee_payment_strictly_conserves_total_collateral`, `tee_payment_preserves_nonnegative_balances`, `overdraft_attempt_rejected_leaving_balances_unchanged`, `bidirectional_roundtrip_payment_restores_exact_initial_balances`, `single_settlement_tx_closes_million_offchain_payments` | [`ChannelBalanceConservation.lean`](VerifiedTeechain/ChannelBalanceConservation.lean) |
| Teechain's `f + 1` enclave chain-replication committee (`Head → ... → Tail`): tolerating `f` permanent SGX hardware/power crashes (`n = f + 1` crash-fault-tolerant TEEs, since attested SGX enclaves do not equivocate!) so funds are NEVER frozen when a counterparty's CPU dies! | `tail_ack_implies_at_least_one_surviving_enclave_holds_committed_state`, `attested_crash_stop_enclaves_save_2f_nodes_vs_3f_plus_1_bft`, `unacked_in_flight_crash_prefix_monotonic`, `monotonic_settlement_nonce_prevents_double_close`, `collateral_pool_shared_across_K_channels_inside_committee` | [`CommitteeChainReplication.lean`](VerifiedTeechain/CommitteeChainReplication.lean) |
| Teechain's instant multi-hop routed payment (`Alice → Hub → Bob`) transferring `amt` atomically across consecutive enclave channels without HTLC timelock cascades (`0` block-delay lockup vs Lightning's `k · Δ_CLTV` multi-day lockup!) | `two_hop_atomic_transfer_conserves_four_party_total_funds`, `intermediary_hub_net_liquidity_unchanged`, `teechain_zero_cltv_timelock_cascade_vs_k_hop_htlc`, `routing_fee_conservation_with_hub_commission`, `insufficient_outbound_hub_liquidity_aborts_both_hops_cleanly` | [`MultiHopAtomicSettlement.lean`](VerifiedTeechain/MultiHopAtomicSettlement.lean) |
| SOSP'19 motivation counterexample: **Lightning Network / HTLC Blockchain-Congestion Stale-State Theft**! When Bitcoin mempool congestion delays honest watchtower justice/refund tx beyond synchronous timeout `T_dispute` (`txInclusionBlock > T_dispute`), a malicious counterparty steals funds in Lightning — whereas Teechain's TEE-held exclusive signing key **NEVER signs stale states at ANY block height `t ∈ ℕ` (`asynchronous blockchain safety`)**!! | `synchronous_htlc_channel_loses_funds_when_mempool_congestion_exceeds_dispute_window`, `teechain_asynchronous_settlement_immune_to_arbitrary_blockchain_confirmation_delay`, `unreplicated_single_tee_channel_permanently_freezes_funds_on_1_hardware_crash`, `replicated_3_tee_committee_survives_2_simultaneous_motherboard_failures` | [`TeechainSoundnessExtractor.lean`](VerifiedTeechain/TeechainSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Eliminating Synchronous Blockchain Timelock Assumptions (`Why Lightning Needs Bounded Mempool Delay While Teechain Works Over Asynchronous Blockchains!`) ([`TeechainSoundnessExtractor.lean`](VerifiedTeechain/TeechainSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: In Lightning/HTLC payment channels, every prior channel state `(bal_A^{(old)}, bal_B^{(old)})` is a **valid raw Bitcoin transaction** held by the counterparty! Safety relies purely on a race: the victim MUST get a revocation penalty transaction mined before block `T_dispute`. During fee spikes / `51%` censorship (`t_mine > T_dispute`), the thief wins!
   - **Our Solution**: In Teechain, counterparties NEVER receive raw Bitcoin signatures on intermediate states — only the attested enclave committee holds the UTXO signing key, and only signs a **single** monotonic final settlement tx! Thus even if Bitcoin stalls for `10,000` blocks (`arbitrary asynchronous delay`), stale states simply **do not exist as valid Bitcoin transactions**!
2. **Why `f + 1` Attested TEEs Suffice Instead of `3f + 1` BFT Replicas ([`CommitteeChainReplication.lean`](VerifiedTeechain/CommitteeChainReplication.lean))**:
   - **Open Problem During Verification**: General Byzantine consensus requires `3f + 1` nodes; why does Teechain's committee need only `f + 1`?
   - **Our Solution**: Hardware-attested SGX code obeys crash-stop / omission semantics (unless broken by side-channels), so sending every state transition along the `f + 1` chain before the `Tail` emits an ACK guarantees at least `1` surviving enclave has committed every ACKed payment!

## Scope

This repository mechanizes Teechain's collateral balance conservation, `(f + 1)`-TEE chain-replication ACK durability, zero-timelock multi-hop atomic routing, and congested-mempool HTLC timeout-theft counterexamples.

## Axiom Audit

[`VerifiedTeechain/Audit/Axioms.lean`](VerifiedTeechain/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedTeechain/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_teechain,
  author       = {Xu, Hao},
  title        = {{Verified Teechain}: A {Lean~4} Formalization of Asynchronous-Blockchain Collateralized TEE Payment Channels, Committee Chain-Replication Crash Tolerance Without Synchrony Timelocks, Multi-Hop Atomic Balance Conservation, and Lightning-Style Congested-Mempool HTLC-Expiry Theft Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-teechain}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Teechain: A Secure Payment Network with Asynchronous Blockchain Access* by Joshua Lind, Oded Naor, Ittay Eyal, Florian Kelbert, Emin Gün Sirer, and Peter Pietzuch (27th ACM Symposium on Operating Systems Principles — SOSP 2019, pp. 63–79). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
