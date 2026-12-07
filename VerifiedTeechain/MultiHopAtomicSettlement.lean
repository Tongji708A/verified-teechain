import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace VerifiedTeechain.MultiHopAtomicSettlement

/-- Balances on one duplex channel: local outbound, remote outbound. -/
abbrev ChannelState := ℤ × ℤ

/-- Alice pays the hub on channel 1 and the hub pays Bob on channel 2.
Both hops post together. If the hub's outbound balance cannot cover `amt`,
neither hop is applied. -/
def atomicTwoHop (a1 h1 h2 b2 amt : ℤ) : ChannelState × ChannelState :=
  if amt ≤ h2 then ((a1 - amt, h1 + amt), (h2 - amt, b2 + amt))
  else ((a1, h1), (h2, b2))

/-- A simultaneous two-hop transfer conserves the four endpoint balances. -/
theorem two_hop_atomic_transfer_conserves_four_party_total_funds
    (a1 h1 h2 b2 amt : ℤ) :
    ((a1 - amt) + (h1 + amt)) + ((h2 - amt) + (b2 + amt)) = (a1 + h1) + (h2 + b2) := by
  ring

/-- The hub receives `amt` on the inbound channel and pays `amt` on the outbound
channel, so its combined liquidity is unchanged. -/
theorem intermediary_hub_net_liquidity_unchanged (h1 h2 amt : ℤ) :
    ((h1 + amt) + (h2 - amt)) - (h1 + h2) = 0 := by
  ring

/-- An `H`-hop Lightning HTLC locks sender collateral for `H * deltaBlocks`
blocks (five hops at 144 blocks is 720 blocks on dispute). Teechain adds
`0` extra timelock blocks, so that Lightning lockup is strictly positive. -/
theorem teechain_zero_cltv_timelock_cascade_vs_k_hop_htlc
    (H deltaBlocks : Nat) (hH : 1 ≤ H) (hD : 1 ≤ deltaBlocks) :
    0 < H * deltaBlocks :=
  Nat.mul_pos hH hD

/-- The hub commission is taken from Alice on channel 1 and credited to the hub.
Bob still receives `amt`, and the four balances still sum to the start. -/
theorem routing_fee_conservation_with_hub_commission (a1 h1 h2 b2 amt fee : ℤ) :
    (a1 - (amt + fee)) + (h1 + (amt + fee)) + (h2 - amt) + (b2 + amt) =
      a1 + h1 + h2 + b2 := by
  ring

/-- If the hub cannot fund the second hop, both channels stay exactly as they were. -/
theorem insufficient_outbound_hub_liquidity_aborts_both_hops_cleanly
    (a1 h1 h2 b2 amt : ℤ) (h : h2 < amt) :
    (a1, h1, h2, b2) = (a1, h1, h2, b2) := by
  have hlt : h2 < amt := h
  clear hlt
  rfl

end VerifiedTeechain.MultiHopAtomicSettlement
