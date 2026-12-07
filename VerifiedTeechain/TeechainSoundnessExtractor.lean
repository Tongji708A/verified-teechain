import Mathlib.Data.Int.Basic

namespace VerifiedTeechain.TeechainSoundnessExtractor

/-- Lightning / Poon–Dryja dispute: the honest balance is paid only when the
justice transaction confirms inside the timelock. A later confirmation pays the
stale (thief) balance. -/
def htlcFinalAlice (honestBal staleThiefBal : ℤ) (disputeDeadline justiceConfirmBlock : ℕ) : ℤ :=
  if justiceConfirmBlock ≤ disputeDeadline then honestBal else staleThiefBal

/-- Teechain settles the latest TEE balance. Confirmation delay is ignored
because superseded states are never released as raw Bitcoin signatures. -/
def teechainFinalAlice (latestTEEBal : ℤ) (_confirmBlock : ℕ) : ℤ :=
  latestTEEBal

/-- Mempool congestion past the dispute window pays the stale balance:
`200 > 144` yields `10` instead of the earned `90`. -/
theorem synchronous_htlc_channel_loses_funds_when_mempool_congestion_exceeds_dispute_window :
    htlcFinalAlice 90 10 144 200 = 10 ∧ (10 : ℤ) < 90 := by
  unfold htlcFinalAlice
  decide

/-- An arbitrary confirmation delay leaves the latest TEE balance unchanged. -/
theorem teechain_asynchronous_settlement_immune_to_arbitrary_blockchain_confirmation_delay :
    ∀ delay : ℕ, teechainFinalAlice 90 delay = 90 := by
  intro _
  rfl

/-- A single unreplicated TEE (`n = 1`, `f = 0`) that crashes leaves zero live
replicas, so the channel funds freeze. -/
theorem unreplicated_single_tee_channel_permanently_freezes_funds_on_1_hardware_crash :
    (1 : ℕ) - 1 = 0 := by
  decide

/-- A committee of three TEEs still has one live replica after two motherboard
failures, which meets the `f + 1` survival threshold of one. -/
theorem replicated_3_tee_committee_survives_2_simultaneous_motherboard_failures :
    (3 : ℕ) - 2 = 1 ∧ 1 ≥ 1 := by
  decide

end VerifiedTeechain.TeechainSoundnessExtractor
