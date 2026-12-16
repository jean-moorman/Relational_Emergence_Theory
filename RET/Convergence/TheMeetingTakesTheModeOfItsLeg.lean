/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheMeetingTakesTheModeOfItsLeg — two sides reading one span from its two ends are exchanged by
  `k ↦ 2g − k` on the span's legs, and that exchange fixes exactly one leg position for every span; the
  meeting there is landed by a leg, and the ends' exchange of the rung reinforces at the meeting's
  residue exactly when that leg is the forward one; read on rungs instead of legs, the exchange
  `n ↦ g − n` fixes a rung exactly when the meeting leg is the return

## §1 — the exchange of the two sides

A span of `g` rungs is `2g` legs (`depth_eq`). Read from its two ends, a leg position `k` and the
position `2g − k` are one position; the exchange fixes `k` exactly when `k = g`
(`legExchange_fixed_iff`), so it fixes exactly one leg position for every `g`
(`legExchange_has_one_fixed_point`).

## §2 — the mode of the meeting

The meeting is after `g` legs from either end. With `g = m + 1`, the leg that lands it is `legAt m`. The
residue there is `½` and the ends' exchange `σ ↦ 1 − σ` reinforces at it exactly when that leg is the
forward one, and the residue is `0` and the exchange does not reinforce exactly when that leg is the
return (`the_meeting_reinforces_iff_forward`, `meeting_residue`).

## §3 — the rung reading

On rungs the exchange is `n ↦ g − n`; it fixes a rung exactly when the meeting leg is the return
(`rung_fixed_iff_return`). The carried part at the meeting is the number of returns taken
(`meeting_carried`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.ThePassageCountIsTheReturnCount
import RET.Convergence.TheCollapseReinforcesExactlyOnTheWeld
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheMeetingTakesTheModeOfItsLeg

open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)
open RET.Convergence.ThePassageCountIsTheReturnCount
  (legAt legAt_even legAt_odd depth depth_eq returnsTaken the_passage_count_is_the_return_count
   the_carry_after_the_forward_leg the_carry_after_the_return_leg)
open RET.Convergence.RHConverterFixedPointAssembly (feScale)
open RET.Neuro.WeldIsCarryNotErasure (residue carried)
open RET.Convergence.TheCollapseReinforcesExactlyOnTheWeld (ReinforcingLocus)

/-! ## §1 — the exchange of the two sides -/

/-- The **exchange of the two sides** on a span of `g` rungs, read on its `2g` legs. -/
def legExchange (g k : ℤ) : ℤ := 2 * g - k

/-- **F — the exchange fixes a leg position exactly at `g`.** -/
theorem legExchange_fixed_iff (g k : ℤ) : legExchange g k = k ↔ k = g := by
  unfold legExchange; omega

/-- **F — FOR EVERY SPAN THE EXCHANGE FIXES EXACTLY ONE LEG POSITION.** -/
theorem legExchange_has_one_fixed_point (g : ℤ) : ∃! k : ℤ, legExchange g k = k :=
  ⟨g, (legExchange_fixed_iff g g).mpr rfl, fun k hk => (legExchange_fixed_iff g k).mp hk⟩

/-- **F — the exchange is an involution.** -/
theorem legExchange_involutive (g k : ℤ) : legExchange g (legExchange g k) = k := by
  unfold legExchange; ring

/-- **F — and the span's legs are twice its rungs**: the depth after `2g` legs is `g`. -/
theorem span_legs (g : ℕ) : depth (2 * g) = g := by
  rw [depth_eq]; push_cast; ring

/-! ## §2 — the mode of the meeting -/

/-- **F — THE MEETING TAKES THE MODE OF ITS LEG.** After `m + 1` legs, the ends' exchange of the rung
reinforces at the residue exactly when the `(m + 1)`-th leg is the forward leg. -/
theorem the_meeting_reinforces_iff_forward (m : ℕ) :
    feScale (residue 1 (depth (m + 1))) = residue 1 (depth (m + 1)) ↔ legAt m = Leg.forward := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' m
  · have h := the_carry_after_the_forward_leg n
    rw [legAt_even]
    exact ⟨fun _ => rfl, fun _ => h.2.2⟩
  · have h := the_carry_after_the_return_leg (n + 1)
    have e : 2 * n + 1 + 1 = 2 * (n + 1) := by ring
    rw [legAt_odd, e]
    exact ⟨fun hf => absurd hf h.2.2, fun hb => by cases hb⟩

/-- **F — the meeting's residue is `½` after the forward leg and `0` after the return.** -/
theorem meeting_residue (m : ℕ) :
    (legAt m = Leg.forward → residue 1 (depth (m + 1)) = 1 / 2) ∧
    (legAt m = Leg.back → residue 1 (depth (m + 1)) = 0) := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' m
  · refine ⟨fun _ => (the_carry_after_the_forward_leg n).1, fun h => ?_⟩
    rw [legAt_even] at h; cases h
  · have e : 2 * n + 1 + 1 = 2 * (n + 1) := by ring
    refine ⟨fun h => ?_, fun _ => ?_⟩
    · rw [legAt_odd] at h; cases h
    · rw [e]; exact (the_carry_after_the_return_leg (n + 1)).1

/-- **F — in the reinforcing-locus vocabulary**: the meeting residue lies in the ends' exchange's
reinforcing locus exactly when the meeting leg is the forward leg. -/
theorem meeting_in_the_reinforcing_locus_iff (m : ℕ) :
    (∃ x : ReinforcingLocus feScale, x.1 = residue 1 (depth (m + 1))) ↔ legAt m = Leg.forward := by
  rw [← the_meeting_reinforces_iff_forward]
  constructor
  · rintro ⟨⟨x, hx⟩, rfl⟩; exact hx
  · intro h; exact ⟨⟨_, h⟩, rfl⟩

/-! ## §3 — the rung reading -/

/-- **F — ON RUNGS THE EXCHANGE FIXES A RUNG EXACTLY WHEN THE MEETING LEG IS THE RETURN.** -/
theorem rung_fixed_iff_return (m : ℕ) :
    (∃ n : ℤ, ((m : ℤ) + 1) - n = n) ↔ legAt m = Leg.back := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [legAt_even]
    constructor
    · rintro ⟨j, hj⟩; push_cast at hj; omega
    · intro h; cases h
  · rw [legAt_odd]
    exact ⟨fun _ => rfl, fun _ => ⟨(n : ℤ) + 1, by push_cast; ring⟩⟩

/-- **F — the carried part at the meeting is the number of returns taken.** -/
theorem meeting_carried (m : ℕ) :
    carried 1 (depth (m + 1)) = (returnsTaken (m + 1) : ℤ) :=
  the_passage_count_is_the_return_count (m + 1)

/-! ## §4 — capstone -/

/-- **F (capstone) — the meeting takes the mode of its leg.**

(i) On a span's legs the exchange of its two sides is an involution fixing exactly one leg position,
for every span.
(ii) At the meeting, the ends' exchange of the rung reinforces exactly when the leg landing the meeting
is the forward leg; the residue is then `½`, and it is `0` after the return.
(iii) On rungs the exchange fixes a rung exactly when that leg is the return.
(iv) The carried part at the meeting is the number of returns taken. -/
theorem the_meeting_takes_the_mode_of_its_leg :
    (∀ g : ℤ, (∃! k : ℤ, legExchange g k = k) ∧ ∀ k, legExchange g (legExchange g k) = k) ∧
    (∀ m : ℕ, feScale (residue 1 (depth (m + 1))) = residue 1 (depth (m + 1)) ↔
      legAt m = Leg.forward) ∧
    (∀ m : ℕ, (legAt m = Leg.forward → residue 1 (depth (m + 1)) = 1 / 2) ∧
      (legAt m = Leg.back → residue 1 (depth (m + 1)) = 0)) ∧
    (∀ m : ℕ, (∃ n : ℤ, ((m : ℤ) + 1) - n = n) ↔ legAt m = Leg.back) ∧
    (∀ m : ℕ, carried 1 (depth (m + 1)) = (returnsTaken (m + 1) : ℤ)) :=
  ⟨fun g => ⟨legExchange_has_one_fixed_point g, legExchange_involutive g⟩,
   the_meeting_reinforces_iff_forward, meeting_residue, rung_fixed_iff_return, meeting_carried⟩

/-! ## Axiom footprint -/

#print axioms legExchange_has_one_fixed_point
#print axioms the_meeting_reinforces_iff_forward
#print axioms meeting_residue
#print axioms meeting_in_the_reinforcing_locus_iff
#print axioms rung_fixed_iff_return
#print axioms meeting_carried
#print axioms the_meeting_takes_the_mode_of_its_leg

end RET.Convergence.TheMeetingTakesTheModeOfItsLeg
