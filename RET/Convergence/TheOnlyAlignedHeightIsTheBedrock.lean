/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheOnlyAlignedHeightIsTheBedrock — per height: composition-closure leaves no height but the bedrock at which
  two half-returns' windings align, so the only exactly privileged phase is the sink end's

## The per-height fact

At height `t` the half-return of `p` winds by `e^{−i t log p}` (`TheHalfReturnsSquareToTheFullReturns.winding`).
Two distinct primes' windings are both `1` at the same height only at `t = 0`
(`two_half_returns_align_only_at_the_bedrock`), from the substrate's
`TheChannelsDiscretizeTheWeld.prime_channels_share_only_the_bedrock` (unique factorization: `q^k = p^m` only at
`k = m = 0`). So the only height at which the half-returns' phases are all exactly aligned is the bedrock
(`the_only_aligned_height_is_the_bedrock`) — the direction of the total's pole at the sink end, which the
ends-removed channel sum takes out.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheHalfReturnsSquareToTheFullReturns
import RET.Convergence.TheChannelsDiscretizeTheWeld

open Complex

set_option linter.unusedVariables false

namespace RET.Convergence.TheOnlyAlignedHeightIsTheBedrock

open RET.Convergence.TheHalfReturnsSquareToTheFullReturns (winding)
open RET.Convergence.TheChannelsReadOneCoordinate (channelNode channelRead)

theorem channelNode_at_height (p : ℕ) (t : ℝ) :
    channelNode (Real.log p) (1 / 2 + (t : ℂ) * I) = 1 - winding p t := by
  unfold channelNode channelRead winding
  congr 2; ring

/-- **F — two half-returns align only at the bedrock.** -/
theorem two_half_returns_align_only_at_the_bedrock {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (t : ℝ) (h1 : winding p t = 1) (h2 : winding q t = 1) : t = 0 := by
  have hs := RET.Convergence.TheChannelsDiscretizeTheWeld.prime_channels_share_only_the_bedrock hp hq hpq
    (1 / 2 + (t : ℂ) * I) (by rw [channelNode_at_height, h1, sub_self])
    (by rw [channelNode_at_height, h2, sub_self])
  have := congrArg Complex.im hs
  simpa using this

/-- **F — THE ONLY ALIGNED HEIGHT IS THE BEDROCK.** If every half-return's winding is `1` at height `t`,
then `t = 0`. -/
theorem the_only_aligned_height_is_the_bedrock (t : ℝ) (h : ∀ p : ℕ, p.Prime → winding p t = 1) : t = 0 :=
  two_half_returns_align_only_at_the_bedrock Nat.prime_two Nat.prime_three (by norm_num) t
    (h 2 Nat.prime_two) (h 3 Nat.prime_three)

theorem the_bedrock_aligns_every_half_return (p : ℕ) : winding p 0 = 1 := by
  unfold winding; simp

#print axioms two_half_returns_align_only_at_the_bedrock
#print axioms the_only_aligned_height_is_the_bedrock

end RET.Convergence.TheOnlyAlignedHeightIsTheBedrock
