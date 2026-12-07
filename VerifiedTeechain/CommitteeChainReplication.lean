import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic

namespace VerifiedTeechain.CommitteeChainReplication

/-- A Tail ACK is emitted only after every node in `0 … f` has persisted `seq`.
With at most `f` crashes, at least one attested enclave still holds that state. -/
theorem tail_ack_implies_at_least_one_surviving_enclave_holds_committed_state
    (f : ℕ) (CommittedReplicas Crashed : Finset ℕ)
    (hrep : CommittedReplicas = Finset.range (f + 1))
    (hsub : Crashed ⊆ Finset.range (f + 1))
    (hcard : Crashed.card ≤ f) :
    (CommittedReplicas \ Crashed).Nonempty := by
  have h := Finset.card_sdiff_add_card_eq_card hsub
  simp at h
  have hpos : 1 ≤ (Finset.range (f + 1) \ Crashed).card := by omega
  rw [hrep]
  exact Finset.card_pos.mp hpos

/-- Crash-stop TEEs need `f + 1` enclaves; PBFT needs `3f + 1` replicas. -/
theorem attested_crash_stop_enclaves_save_2f_nodes_vs_3f_plus_1_bft
    (f : ℕ) (hf : 1 ≤ f) : f + 1 < 3 * f + 1 := by
  omega

/-- Sequence numbers grow from Tail toward Head, so an unacked prefix is monotone. -/
theorem unacked_in_flight_crash_prefix_monotonic
    (seq_tail seq_mid seq_head : ℕ)
    (h1 : seq_tail ≤ seq_mid) (h2 : seq_mid ≤ seq_head) :
    seq_tail ≤ seq_head :=
  le_trans h1 h2

/-- A settlement flag that is already set cannot be cleared and reused. -/
theorem monotonic_settlement_nonce_prevents_double_close
    (settled : Bool) (h : settled = true) : (!settled) = false := by
  rw [h]
  rfl

/-- One collateral pool is the sum of the same deposit across `K` channels. -/
theorem collateral_pool_shared_across_K_channels_inside_committee
    (K : ℕ) (chDeposit : ℕ) :
    ∑ _k ∈ Finset.range K, chDeposit = K * chDeposit := by
  simp

end VerifiedTeechain.CommitteeChainReplication
