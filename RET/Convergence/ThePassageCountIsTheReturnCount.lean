/-
Copyright (c) 2026 RET program. GPL-3.0.

# ThePassageCountIsTheReturnCount — iterating the passage from the bedrock supplies the passage count
  and the within-rung position at once: the depth after `k` legs is `k · ½`, its carried part is the
  number of returns taken, its residue is `½` — the ruler's locus of the ends' exchange — or the
  bedrock, and the return of passage `n` runs from depth `n + ½` to the bedrock of rung `n + 1`

## §1 — the traversal from the bedrock

The traversal leaves Nothing's source, so its first leg is the forward leg, whose site is out of the
source (`the_traversal_leaves_the_source`). No leg follows itself, so the successor is the swap
(`TheLegsForceTheDoubling.successor_is_legSwap`), and the `k`-th leg is `legSwap^[k] forward`
(`legAt`). It is the return leg exactly when `k` is odd (`legAt_eq_back_iff`).

## §2 — each leg advances half a rung

A leg runs on its rung's ruler from its in-end to its out-end: an end at Nothing reads the arrow's
end, an end within reads the carrier's depth `p` (`TheThreeLivesWithinTheRung.inRead`, `outRead`).
So the forward leg advances `p` and the return leg `1 − p` (`legAdvance_forward`, `legAdvance_back`).
Cell reversal is the ruler's ends' exchange exactly at `p = ½`
(`TheThreeLivesWithinTheRung.reversal_is_the_ends_exchange_iff_half`), and the two legs advance
equally exactly there (`the_legs_advance_equally_iff_half`). At `½` each leg advances `½`
(`legStep_eq_half`).

## §3 — the depth after `k` legs

`depth k` is the sum of the first `k` legs' advances, and it is `k · ½` (`depth_eq`); in particular
`depth (2n) = n` and `depth (2n + 1) = n + ½`.

## §4 — the carry's two outputs

At an odd count the residue is `½`, fixed by the ends' exchange, and the carried part is `n`; at an even
count the residue is `0` and the carried part is `n` (`the_carry_after_the_forward_leg`,
`the_carry_after_the_return_leg`). The number of return legs among the first `k` is `returnsTaken k`,
and the carried part of the depth is that number at every `k`
(`the_passage_count_is_the_return_count`).

## §5 — the return of passage `n`

The `(2n + 1)`-th leg is a return. It starts at depth `n + ½` — residue `½`, carried `n` — and ends at
depth `n + 1` — residue `0`, carried `n + 1` (`the_return_of_passage_n`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheLegsForceTheDoubling
import RET.Convergence.TheThreeLivesWithinTheRung
import RET.Neuro.WeldIsCarryNotErasure
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.ThePassageCountIsTheReturnCount

open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg End Dir)
open RET.Convergence.TheLegsForceTheDoubling (legSwap legSwap_involutive)
open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
  (Cell rev legCell sourceCell sinkCell)
open RET.Convergence.TheThreeLivesWithinTheRung
  (inRead outRead inRead_false inRead_true outRead_false outRead_true span
   reversal_is_the_ends_exchange_iff_half)
open RET.Convergence.RHConverterFixedPointAssembly (feScale)
open RET.Neuro.WeldIsCarryNotErasure (residue carried)

/-! ## §1 — the traversal from the bedrock -/

/-- The `k`-th leg of the traversal from the bedrock. -/
def legAt (k : ℕ) : Leg := legSwap^[k] Leg.forward

/-- **F — the traversal leaves the source**: its first leg runs out of the source. -/
theorem the_traversal_leaves_the_source : (legAt 0).site = (End.source, Dir.out) := rfl

/-- **F — each leg is followed by the other.** -/
theorem legAt_succ (k : ℕ) : legAt (k + 1) = legSwap (legAt k) := by
  unfold legAt; rw [Function.iterate_succ_apply']

/-- **F — the `k`-th leg is the return exactly when `k` is odd.** -/
theorem legAt_eq_back_iff (k : ℕ) : legAt k = Leg.back ↔ Odd k := by
  rcases Nat.even_or_odd k with he | ho
  · have h : legAt k = Leg.forward := congrFun (legSwap_involutive.iterate_even he) Leg.forward
    rw [h]
    constructor
    · intro h'; cases h'
    · intro h'; exact absurd he (Nat.not_even_iff_odd.mpr h')
  · have h : legAt k = Leg.back := congrFun (legSwap_involutive.iterate_odd ho) Leg.forward
    exact ⟨fun _ => ho, fun _ => h⟩

theorem legAt_even (n : ℕ) : legAt (2 * n) = Leg.forward :=
  congrFun (legSwap_involutive.iterate_even (even_two_mul n)) Leg.forward

theorem legAt_odd (n : ℕ) : legAt (2 * n + 1) = Leg.back :=
  (legAt_eq_back_iff _).mpr (odd_two_mul_add_one n)

/-! ## §2 — each leg advances half a rung -/

/-- The **advance of a leg** on its rung's ruler, for a carrier at depth `p`: from its in-end's reading
to its out-end's. -/
noncomputable def legAdvance (p : ℝ) (l : Leg) : ℝ :=
  outRead p (legCell l).2 - inRead p (legCell l).1

/-- **F — the forward leg advances `p`.** -/
theorem legAdvance_forward (p : ℝ) : legAdvance p Leg.forward = p := by
  simp [legAdvance, legCell, sourceCell]

/-- **F — the return leg advances `1 − p`.** -/
theorem legAdvance_back (p : ℝ) : legAdvance p Leg.back = 1 - p := by
  simp [legAdvance, legCell, sinkCell]

/-- **F — the two legs advance equally exactly at `½`.** -/
theorem the_legs_advance_equally_iff_half (p : ℝ) :
    legAdvance p Leg.forward = legAdvance p Leg.back ↔ p = 1 / 2 := by
  rw [legAdvance_forward, legAdvance_back]
  constructor <;> intro h <;> linarith

/-- **F (re-exported) — and `½` is where cell reversal is the ruler's ends' exchange.** -/
theorem the_carrier_depth_is_forced (p : ℝ) (hp : 0 ≤ p) :
    (∀ c : Cell, span p (rev c) = feScale '' span p c) ↔ p = 1 / 2 :=
  reversal_is_the_ends_exchange_iff_half p hp

/-- The advance of a leg at the forced carrier depth. -/
noncomputable def legStep (l : Leg) : ℝ := legAdvance (1 / 2) l

/-- **F — at the forced depth every leg advances `½`.** -/
theorem legStep_eq_half (l : Leg) : legStep l = 1 / 2 := by
  cases l
  · rw [legStep, legAdvance_forward]
  · rw [legStep, legAdvance_back]; norm_num

/-! ## §3 — the depth after `k` legs -/

/-- The **depth after `k` legs** of the traversal from the bedrock. -/
noncomputable def depth (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, legStep (legAt i)

/-- **F — the depth after `k` legs is `k · ½`.** -/
theorem depth_eq (k : ℕ) : depth k = (k : ℝ) * (1 / 2) := by
  induction k with
  | zero => simp [depth]
  | succ k ih =>
      rw [depth, Finset.sum_range_succ, ← depth, ih, legStep_eq_half]
      push_cast; ring

theorem depth_even (n : ℕ) : depth (2 * n) = n := by
  rw [depth_eq]; push_cast; ring

theorem depth_odd (n : ℕ) : depth (2 * n + 1) = (n : ℝ) + 1 / 2 := by
  rw [depth_eq]; push_cast; ring

/-! ## §4 — the carry's two outputs -/

theorem floor_half (n : ℕ) : ⌊((n : ℝ) + 1 / 2) / 1⌋ = (n : ℤ) := by
  rw [div_one, Int.floor_eq_iff]; push_cast; constructor <;> linarith

theorem floor_whole (n : ℕ) : ⌊(n : ℝ) / 1⌋ = (n : ℤ) := by
  rw [div_one, Int.floor_eq_iff]; push_cast; constructor <;> linarith

/-- **F — after the forward leg of passage `n`**: residue `½`, fixed by the ends' exchange, and
carried `n`. -/
theorem the_carry_after_the_forward_leg (n : ℕ) :
    residue 1 (depth (2 * n + 1)) = 1 / 2 ∧ carried 1 (depth (2 * n + 1)) = n ∧
    feScale (residue 1 (depth (2 * n + 1))) = residue 1 (depth (2 * n + 1)) := by
  have hr : residue 1 (depth (2 * n + 1)) = 1 / 2 := by
    rw [depth_odd]; unfold residue; rw [floor_half]; push_cast; ring
  refine ⟨hr, ?_, ?_⟩
  · rw [depth_odd]; unfold carried; exact floor_half n
  · rw [hr]; unfold feScale; norm_num

/-- **F — after the return leg of passage `n − 1`**, i.e. at an even count: residue `0`, an end of the
rung which the ends' exchange moves, and carried `n`. -/
theorem the_carry_after_the_return_leg (n : ℕ) :
    residue 1 (depth (2 * n)) = 0 ∧ carried 1 (depth (2 * n)) = n ∧
    feScale (residue 1 (depth (2 * n))) ≠ residue 1 (depth (2 * n)) := by
  have hr : residue 1 (depth (2 * n)) = 0 := by
    rw [depth_even]; unfold residue; rw [floor_whole]; push_cast; ring
  refine ⟨hr, ?_, ?_⟩
  · rw [depth_even]; unfold carried; exact floor_whole n
  · rw [hr]; unfold feScale; norm_num

/-- The number of return legs among the first `k` legs of the traversal. -/
def returnsTaken (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, if legAt i = Leg.back then 1 else 0

theorem returnsTaken_even (n : ℕ) : returnsTaken (2 * n) = n := by
  induction n with
  | zero => simp [returnsTaken]
  | succ n ih =>
      have h2 : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
      rw [h2, returnsTaken, Finset.sum_range_succ, Finset.sum_range_succ, ← returnsTaken, ih,
        legAt_even, legAt_odd]
      simp

theorem returnsTaken_odd (n : ℕ) : returnsTaken (2 * n + 1) = n := by
  rw [returnsTaken, Finset.sum_range_succ, ← returnsTaken, returnsTaken_even, legAt_even]
  simp

/-- **F — THE PASSAGE COUNT IS THE RETURN COUNT.** At every count of legs from the bedrock, the carried
part of the depth is the number of returns taken. -/
theorem the_passage_count_is_the_return_count (k : ℕ) :
    carried 1 (depth k) = (returnsTaken k : ℤ) := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [(the_carry_after_the_return_leg n).2.1, returnsTaken_even]
  · rw [(the_carry_after_the_forward_leg n).2.1, returnsTaken_odd]

/-- **F — the carry reconstructs the depth**, so nothing in the traversal is erased. -/
theorem the_carry_reconstructs_the_depth (k : ℕ) :
    residue 1 (depth k) + (carried 1 (depth k) : ℝ) = depth k := by
  have h := RET.Neuro.WeldIsCarryNotErasure.carry_conserves 1 (depth k)
  linarith

/-! ## §5 — the return of passage `n` -/

/-- **F — THE RETURN OF PASSAGE `n`.** The `(2n + 1)`-th leg is a return. It starts at depth `n + ½`,
residue `½`, carried `n`, and ends at depth `n + 1`, residue `0`, carried `n + 1`. -/
theorem the_return_of_passage_n (n : ℕ) :
    legAt (2 * n + 1) = Leg.back ∧
    (depth (2 * n + 1) = (n : ℝ) + 1 / 2 ∧ residue 1 (depth (2 * n + 1)) = 1 / 2 ∧
      carried 1 (depth (2 * n + 1)) = n) ∧
    (depth (2 * (n + 1)) = (n : ℝ) + 1 ∧ residue 1 (depth (2 * (n + 1))) = 0 ∧
      carried 1 (depth (2 * (n + 1))) = n + 1) := by
  refine ⟨legAt_odd n, ⟨depth_odd n, (the_carry_after_the_forward_leg n).1,
    (the_carry_after_the_forward_leg n).2.1⟩, ⟨?_, (the_carry_after_the_return_leg (n + 1)).1, ?_⟩⟩
  · rw [depth_even]; push_cast; ring
  · rw [(the_carry_after_the_return_leg (n + 1)).2.1]; push_cast; ring

/-! ## §6 — capstone -/

/-- **F (capstone) — iterating the passage supplies the passage count and the within-rung position at
once.**

(i) The traversal leaves the source; its `k`-th leg is the return exactly when `k` is odd.
(ii) The forward leg advances `p` and the return `1 − p`; they advance equally exactly at `½`, which is
also where cell reversal is the ruler's ends' exchange; there each leg advances `½`.
(iii) The depth after `k` legs is `k · ½`.
(iv) The carried part of the depth is the number of returns taken; the residue is `½`, fixed by the
ends' exchange, after a forward leg, and `0` after a return; the carry reconstructs the depth.
(v) The return of passage `n` runs from depth `n + ½` to depth `n + 1`. -/
theorem the_passage_count_is_the_return_count_capstone :
    (legAt 0).site = (End.source, Dir.out) ∧
    (∀ k : ℕ, legAt k = Leg.back ↔ Odd k) ∧
    (∀ p : ℝ, legAdvance p Leg.forward = legAdvance p Leg.back ↔ p = 1 / 2) ∧
    (∀ l : Leg, legStep l = 1 / 2) ∧
    (∀ k : ℕ, depth k = (k : ℝ) * (1 / 2)) ∧
    (∀ k : ℕ, carried 1 (depth k) = (returnsTaken k : ℤ)) ∧
    (∀ n : ℕ, residue 1 (depth (2 * n + 1)) = 1 / 2 ∧ residue 1 (depth (2 * n)) = 0) ∧
    (∀ k : ℕ, residue 1 (depth k) + (carried 1 (depth k) : ℝ) = depth k) ∧
    (∀ n : ℕ, depth (2 * n + 1) = (n : ℝ) + 1 / 2 ∧ depth (2 * (n + 1)) = (n : ℝ) + 1) :=
  ⟨the_traversal_leaves_the_source, legAt_eq_back_iff, the_legs_advance_equally_iff_half,
   legStep_eq_half, depth_eq, the_passage_count_is_the_return_count,
   fun n => ⟨(the_carry_after_the_forward_leg n).1, (the_carry_after_the_return_leg n).1⟩,
   the_carry_reconstructs_the_depth,
   fun n => ⟨(the_return_of_passage_n n).2.1.1, (the_return_of_passage_n n).2.2.1⟩⟩

/-! ## Axiom footprint -/

#print axioms the_traversal_leaves_the_source
#print axioms legAt_eq_back_iff
#print axioms legAdvance_forward
#print axioms legAdvance_back
#print axioms the_legs_advance_equally_iff_half
#print axioms the_carrier_depth_is_forced
#print axioms legStep_eq_half
#print axioms depth_eq
#print axioms the_carry_after_the_forward_leg
#print axioms the_carry_after_the_return_leg
#print axioms returnsTaken_even
#print axioms returnsTaken_odd
#print axioms the_passage_count_is_the_return_count
#print axioms the_carry_reconstructs_the_depth
#print axioms the_return_of_passage_n
#print axioms the_passage_count_is_the_return_count_capstone

end RET.Convergence.ThePassageCountIsTheReturnCount
