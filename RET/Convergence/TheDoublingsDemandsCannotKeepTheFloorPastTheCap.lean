/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheDoublingsDemandsCannotKeepTheFloorPastTheCap — for every code-depth `n ≥ 3`, no product on
  `rung (n + 1)` meeting `TheDoublingProductIsForced.Demands` keeps both floors; the doubling's own
  product meets the demands at every depth; at code-depth `4` no product meets the norm demands

**Depth count: code-depth** (seed `ℤ` = 0, η = 1, ν = 2, σ = 3).

The rungs, the floor and its depths are `TheDoublingKeepsItsFloorExactlyToItsBreak`. This module adds
the statements that need `TheDoublingProductIsForced` and `TheDoublingCannotKeepTheFloorPastTheBreak`:

* `demands_floor_restricts`: a product on `rung (n + 1)` meeting the demands and the left floor keeps the
  floor on the old half, which multiplies as `rung n`;
* `no_forced_floor_past_the_cap`: so past code-depth `3` none keeps both floors — at `n = 3` by
  `TheDoublingCannotKeepTheFloorPastTheBreak`, above it because `rung n` has lost the floor;
* `the_doubling_meets_the_demands`: the doubling's own product meets the demands at every depth, so the
  product does not stop; the floor does;
* `no_norm_reading_at_four`: at code-depth `4` no product meets the norm demands.

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheDoublingKeepsItsFloorExactlyToItsBreak
import RET.Convergence.TheDoublingCannotKeepTheFloorPastTheBreak

set_option linter.unusedVariables false

namespace RET.Convergence.TheDoublingsDemandsCannotKeepTheFloorPastTheCap

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (StarConj conj CD OO)
open RET.Convergence.TheDoublingProductIsForced (Demands LeftFloor RightFloor)
open RET.Convergence.HopfStemFromDoublingDepth (hopfStem)
open RET.Convergence.TheDoublingKeepsItsFloorExactlyToItsBreak

/-! ## §1 — no product meeting the demands keeps both floors past the cap, at any depth -/

/-- **F — a product on the doubled rung meeting the demands and the left floor keeps the floor on the
old half**, which multiplies as the rung below. -/
theorem demands_floor_restricts {n : ℕ} (mul : (rung (n + 1)).carrier → (rung (n + 1)).carrier →
    (rung (n + 1)).carrier) (hd : Demands (rung n).one mul) (hl : LeftFloor mul) :
    KeepsFloor n := by
  intro x y
  have h := hl (⟨x, 0⟩ : CD (rung n).carrier) ⟨y, 0⟩
  rw [hd.old_half, hd.old_half, hd.old_half, hd.old_half] at h
  exact congrArg CD.re h

/-- **F — PAST THE CAP NO PRODUCT MEETING THE DOUBLING'S DEMANDS KEEPS BOTH FLOORS**, at every depth:
at the first doubling past the cap by `TheDoublingCannotKeepTheFloorPastTheBreak`, above it because
the old half would keep a floor that the rung below has lost. -/
theorem no_forced_floor_past_the_cap (n : ℕ) (hn : 3 ≤ n)
    (mul : (rung (n + 1)).carrier → (rung (n + 1)).carrier → (rung (n + 1)).carrier)
    (hd : Demands (rung n).one mul) (hl : LeftFloor mul) (hr : RightFloor mul) : False := by
  rcases Nat.eq_or_lt_of_le hn with h3 | h4
  · subst h3
    exact RET.Convergence.TheDoublingCannotKeepTheFloorPastTheBreak.the_floor_cannot_be_kept_past_the_break
      mul hd hl hr
  · exact absurd ((keepsFloor_iff n).mp (demands_floor_restricts mul hd hl)) (by omega)

/-- **F — at every depth the doubling's own product meets them.** -/
theorem the_doubling_meets_the_demands (n : ℕ) :
    Demands (rung n).one (fun x y : (rung (n + 1)).carrier => x * y) :=
  RET.Convergence.TheDoublingProductIsForced.cd_demands (rung n).one (rung n).one_mul
    (rung n).mul_one (rung n).conj_one

/-- **F — at code-depth `4` no product meets the norm demands**
(`TheDoublingCannotKeepTheFloorPastTheBreak.no_norm_reading_past_the_break`). -/
theorem no_norm_reading_at_four (mul : (rung 4).carrier → (rung 4).carrier → (rung 4).carrier) :
    ¬ RET.Convergence.TheDoublingProductIsForcedByItsNormReading.NormDemands
      RET.Convergence.TheDoublingCannotKeepTheFloorPastTheBreak.oneOO
      RET.Convergence.TheDoublingCannotKeepTheFloorPastTheBreak.rcS
      RET.Convergence.TheDoublingCannotKeepTheFloorPastTheBreak.ambS mul :=
  RET.Convergence.TheDoublingCannotKeepTheFloorPastTheBreak.no_norm_reading_past_the_break mul

/-! ## §2 — capstone -/

/-- **F (capstone) — the doubling keeps its floor exactly to its break.** The floor and the division
property hold exactly at code-depths `≤ 3` and associativity at `≤ 2`; the next depth keeps the floor
exactly when this one associates; one depth bounds the floor depths; at every depth the doubling's own
product meets the doubling's demands, while past code-depth `3` no product meeting them keeps both floors; the floor depths are four, with stems `0, 1, 3, 7`. -/

theorem the_doubling_keeps_its_floor_exactly_to_its_break :
    (∀ n, KeepsFloor n ↔ n ≤ 3) ∧
    (∀ n, KeepsDivision n ↔ n ≤ 3) ∧
    (∀ n, Associates n ↔ n ≤ 2) ∧
    (∀ n, KeepsFloor (n + 1) ↔ Associates n) ∧
    (∃! c : ℕ, (∀ n, KeepsFloor n ↔ n ≤ c) ∧ ¬ Associates c ∧ ∀ m < c, Associates m) ∧
    (∀ n, Demands (rung n).one (fun x y : (rung (n + 1)).carrier => x * y)) ∧
    (∀ n, 3 ≤ n → ¬ ∃ mul : (rung (n + 1)).carrier → (rung (n + 1)).carrier →
      (rung (n + 1)).carrier, Demands (rung n).one mul ∧ LeftFloor mul ∧ RightFloor mul) ∧
    Fintype.card FloorDepth = 4 ∧
    hopfStem '' {n | KeepsFloor n} = ({0, 1, 3, 7} : Set ℕ) :=
  ⟨keepsFloor_iff, keepsDivision_iff, associates_iff, the_next_keeps_the_floor_iff_this_associates,
   the_cap_is_unique, the_doubling_meets_the_demands,
   fun n hn ⟨mul, hd, hl, hr⟩ => no_forced_floor_past_the_cap n hn mul hd hl hr,
   card_floorDepth, floor_stems⟩

#print axioms no_forced_floor_past_the_cap
#print axioms the_doubling_meets_the_demands
#print axioms the_doubling_keeps_its_floor_exactly_to_its_break



#print axioms no_norm_reading_at_four
#print axioms demands_floor_restricts

end RET.Convergence.TheDoublingsDemandsCannotKeepTheFloorPastTheCap
