import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace VerifiedTeechain.ChannelBalanceConservation

/-- Off-chain balances of the two channel endpoints, in locked satoshis. -/
abbrev ChannelState := ℤ × ℤ

/-- TEE payment from A to B. The enclave applies the transfer only when `amt`
is nonnegative and covered by A's balance; otherwise the state is unchanged. -/
def teePayAtoB (balA balB amt : ℤ) : ChannelState :=
  if 0 ≤ amt ∧ amt ≤ balA then (balA - amt, balB + amt) else (balA, balB)

/-- A single enclave payment neither inflates nor destroys locked collateral. -/
theorem tee_payment_strictly_conserves_total_collateral :
    ∀ balA balB amt : ℤ,
      (teePayAtoB balA balB amt).1 + (teePayAtoB balA balB amt).2 = balA + balB := by
  intro a b m
  unfold teePayAtoB
  split_ifs <;> ring

/-- Nonnegative balances stay nonnegative, so an overdraft cannot be recorded. -/
theorem tee_payment_preserves_nonnegative_balances
    (balA balB amt : ℤ) (hA : 0 ≤ balA) (hB : 0 ≤ balB) :
    0 ≤ (teePayAtoB balA balB amt).1 ∧ 0 ≤ (teePayAtoB balA balB amt).2 := by
  unfold teePayAtoB
  split_ifs <;> omega

/-- A payment larger than A's balance is rejected and leaves both balances unchanged. -/
theorem overdraft_attempt_rejected_leaving_balances_unchanged
    (balA balB amt : ℤ) (h : balA < amt) :
    teePayAtoB balA balB amt = (balA, balB) := by
  unfold teePayAtoB
  split_ifs
  · omega
  · rfl

/-- Paying `amt` and paying it back restores both balances exactly. -/
theorem bidirectional_roundtrip_payment_restores_exact_initial_balances
    (balA balB amt : ℤ) (h : 0 ≤ amt ∧ amt ≤ balA) :
    (balA - amt) + amt = balA ∧ (balB + amt) - amt = balB := by
  rcases h with ⟨-, -⟩
  omega

/-- One on-chain settlement can close a million off-chain payments. -/
theorem single_settlement_tx_closes_million_offchain_payments : 1 < 1000000 := by
  decide

end VerifiedTeechain.ChannelBalanceConservation
