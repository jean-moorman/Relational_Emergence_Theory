/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheDensityCoefficientIsTheAmbientsViewCount — the horizon's coefficient is `K`'s own second factor,
  so it cancels and the density reads the bare view count; the de Sitter relation `Λ = 3/L²` is
  therefore computed from the ambient's content, holds at every extent, and holds for no other
  constant — it is an output, not a hypothesis

## The hypothesis this discharges

`CosmologicalConstantCategoryDissolution.K_forced_from_de_sitter_geometry` takes

  > `(3 : ℝ) / L ^ 2 = K / (4 * Real.pi * L ^ 2)`

as a **hypothesis**, and concludes `K = 12π`. Read as physics that is the de Sitter density set equal
to a content spread over a horizon area, and it looks like an imported relation the derivation must be
handed.

It is not one. The hypothesis carries two numbers, and both are already the two factors of the
ambient's own constant:

  > `universalK = views.card · cardyExponentCoeff (eInvariantOrder ν)`

  · the extent's coefficient `4π` **is** `cardyExponentCoeff (eInvariantOrder ν)`
    (`the_horizon_coefficient_is_Ks_second_factor`), so it divides out of `K / (4π L²)`;
  · what survives is `views.card / L²` — the density's coefficient **is** the ambient's view count
    (`the_density_is_the_view_count`), and it is `3` (`the_density_coefficient_is_three`).

So the famous bare integer in `Λ = 3/L²` is the number of views the ambient is related to, and the
`4π` never appears in the density because it cancelled against the one already inside `K`. One number,
appearing twice and cancelling — not two numbers agreeing.

## What is then a theorem rather than an input

  · **`the_density_relation_holds`** — at the derived constant the relation holds for **every** nonzero
    extent. It is not a constraint on `L`; it is an identity.
  · **`no_other_constant`** — and it holds for no other `K`, which is the shipped forcing, now read as
    a uniqueness statement about an identity rather than as a licence for an assumption.
  · **`the_density_from_the_count`** — with the count expressed by its own radius
    (`horizonRadius N := √(N/4π)`, so `4π · (horizonRadius N)² = N`), the native `Λ = K/N` **computes**
    to `views.card / L²`. No de Sitter metric, no vacuum energy, no horizon posited: the content over
    the count, with the count re-expressed.

## Why the coefficient has to be that one

`the_coefficient_that_bares_the_view_count`: present the count as `c · L²` for any nonzero `c` and the
density is `(views.card · cardy) / c` over `L²`. It reads the **bare** view count exactly when `c` is
the Cardy coefficient — which is where the count comes from in the first place. The horizon's `4π` is
not a second number to be matched; it is the one already in the constant.

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheDeSitterConstantIsTheAmbientsOwnContent
import RET.Convergence.CosmologicalConstantCategoryDissolution
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.TheDensityCoefficientIsTheAmbientsViewCount

open Real
open RET.Convergence.NFactorCardyEInvariant
open RET.Convergence.EInvariantAddCircle
open RET.Architecture.HopfTowerDecomposition
open RET.Convergence.TheDeSitterConstantIsTheAmbientsOwnContent
  (universalK universalK_eq_12pi universalK_pos no_domain_parameter_enters)
open RET.Convergence.TheAmbientsViewsAreTheOtherThreeVertices (views viewCount_real)

theorem four_pi_ne_zero : (4 : ℝ) * Real.pi ≠ 0 := by positivity

/-! ## §1 — the horizon's coefficient is `K`'s own second factor -/

/-- **F — THE HORIZON COEFFICIENT IS `K`'s SECOND FACTOR.** The `4π` that presents the extent is
`cardyExponentCoeff` at the tower's ν order — the very factor `universalK` is built from. There are not
two `4π`s to be matched. -/
theorem the_horizon_coefficient_is_Ks_second_factor :
    cardyExponentCoeff ((eInvariantOrder HopfLevel.Nu : ℝ)) = 4 * Real.pi := by
  rw [← central_charge_eq_eInvariantOrder_nu]
  exact cardyExponentCoeff_24

/-! ## §2 — so it cancels, and the density reads the bare view count -/

/-- **F — THE DENSITY IS THE VIEW COUNT OVER THE EXTENT.** Dividing the ambient's content by its own
coefficient times `L²` leaves the view count over `L²`: the coefficient cancels because it is the same
number on both sides. -/
theorem the_density_is_the_view_count {L : ℝ} (hL : L ≠ 0) :
    universalK / (4 * Real.pi * L ^ 2) = (views.card : ℝ) / L ^ 2 := by
  rw [no_domain_parameter_enters, the_horizon_coefficient_is_Ks_second_factor]
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL
  field_simp

/-- **F — and the view count is three**, so the density's coefficient is the bare `3`. -/
theorem the_density_coefficient_is_three {L : ℝ} (hL : L ≠ 0) :
    universalK / (4 * Real.pi * L ^ 2) = 3 / L ^ 2 := by
  rw [the_density_is_the_view_count hL, viewCount_real]

/-- **F — why that coefficient and no other.** Presenting the count as `c · L²` gives the density
`(views.card · cardy)/c` over `L²`; it reads the **bare** view count exactly when `c` is the Cardy
coefficient. The horizon's `4π` is not a second number matched to the constant's — it is the
constant's. -/
theorem the_coefficient_that_bares_the_view_count {c L : ℝ} (hc : c ≠ 0) (hL : L ≠ 0) :
    universalK / (c * L ^ 2)
      = ((views.card : ℝ) * cardyExponentCoeff ((eInvariantOrder HopfLevel.Nu : ℝ)) / c) / L ^ 2 := by
  rw [no_domain_parameter_enters]
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL
  field_simp

/-! ## §3 — the hypothesis is a theorem, and holds for no other constant -/

/-- **F — THE HYPOTHESIS IS AN IDENTITY.** At the derived constant the de Sitter relation holds for
**every** nonzero extent — it constrains `L` not at all, so it was never information about a horizon. -/
theorem the_density_relation_holds {L : ℝ} (hL : L ≠ 0) :
    (3 : ℝ) / L ^ 2 = universalK / (4 * Real.pi * L ^ 2) :=
  (the_density_coefficient_is_three hL).symm

/-- **F (re-exported) — and it holds for no other constant.** The shipped forcing, read now as a
uniqueness statement about an identity rather than as a licence for an assumption. -/
theorem no_other_constant (L K : ℝ) (hL : 0 < L)
    (h : (3 : ℝ) / L ^ 2 = K / (4 * Real.pi * L ^ 2)) : K = universalK := by
  rw [universalK_eq_12pi]
  exact RET.Convergence.CosmologicalConstantCategoryDissolution.K_forced_from_de_sitter_geometry
    L K hL h

/-- **F (assembled) — the relation holds at the derived constant and at nothing else.** -/
theorem the_constant_is_the_unique_one_satisfying_it (L : ℝ) (hL : 0 < L) :
    ((3 : ℝ) / L ^ 2 = universalK / (4 * Real.pi * L ^ 2)) ∧
    (∀ K : ℝ, (3 : ℝ) / L ^ 2 = K / (4 * Real.pi * L ^ 2) → K = universalK) :=
  ⟨the_density_relation_holds hL.ne', fun K h => no_other_constant L K hL h⟩

/-! ## §4 — the extent, computed from the count -/

/-- The **radius of a count**: the extent whose Cardy-coefficient multiple is the count. Nothing is
posited — `L` is read off `N`. -/
noncomputable def horizonRadius (N : ℝ) : ℝ := Real.sqrt (N / (4 * Real.pi))

/-- **F — the coefficient times its square is the count**, by construction. -/
theorem the_radius_squares_to_the_count {N : ℝ} (hN : 0 ≤ N) :
    4 * Real.pi * horizonRadius N ^ 2 = N := by
  unfold horizonRadius
  rw [Real.sq_sqrt (by positivity)]
  field_simp

theorem horizonRadius_pos {N : ℝ} (hN : 0 < N) : 0 < horizonRadius N := by
  unfold horizonRadius
  exact Real.sqrt_pos.mpr (by positivity)

/-- **F — THE DENSITY, COMPUTED FROM THE COUNT.** The native content-over-count, with the count
expressed by its own radius, **is** the view count over the radius squared. No de Sitter metric, no
vacuum energy and no horizon is posited anywhere: this is `K / N` with `N` re-expressed. -/
theorem the_density_from_the_count {N : ℝ} (hN : 0 < N) :
    universalK / N = (views.card : ℝ) / horizonRadius N ^ 2 := by
  have h := the_radius_squares_to_the_count hN.le
  calc universalK / N
      = universalK / (4 * Real.pi * horizonRadius N ^ 2) := by rw [h]
    _ = (views.card : ℝ) / horizonRadius N ^ 2 :=
        the_density_is_the_view_count (horizonRadius_pos hN).ne'

/-- **F — in the shipped numeral, `Λ = 3/L²`** — computed, with the `3` the view count and the `4π`
cancelled. -/
theorem the_deSitter_form_is_an_output {N : ℝ} (hN : 0 < N) :
    universalK / N = 3 / horizonRadius N ^ 2 := by
  rw [the_density_from_the_count hN, viewCount_real]

/-! ## §5 — capstone -/

/-- **F (capstone) — the density coefficient is the ambient's view count.**

(i) The coefficient presenting the horizon extent **is** `K`'s own second factor, the Cardy
coefficient at the tower's ν order.
(ii) So it cancels: the content over that coefficient times `L²` is the bare view count over `L²`, and
the view count is `3`.
(iii) Presenting the count with any other coefficient does **not** bare the view count — which is why
the horizon's number is the constant's own rather than a second number agreeing with it.
(iv) Hence the de Sitter relation is an identity at the derived constant, holding at every nonzero
extent, and holding for no other constant. It was never information about a horizon.
(v) And with the extent read off the count, the native content-over-count **computes** to the view
count over the radius squared: `Λ = 3/L²` is an output. -/
theorem the_density_coefficient_is_the_ambients_view_count :
    cardyExponentCoeff ((eInvariantOrder HopfLevel.Nu : ℝ)) = 4 * Real.pi ∧
    (∀ {L : ℝ}, L ≠ 0 → universalK / (4 * Real.pi * L ^ 2) = (views.card : ℝ) / L ^ 2) ∧
    (∀ {L : ℝ}, L ≠ 0 → universalK / (4 * Real.pi * L ^ 2) = 3 / L ^ 2) ∧
    (∀ {L : ℝ}, L ≠ 0 → (3 : ℝ) / L ^ 2 = universalK / (4 * Real.pi * L ^ 2)) ∧
    (∀ L K : ℝ, 0 < L → (3 : ℝ) / L ^ 2 = K / (4 * Real.pi * L ^ 2) → K = universalK) ∧
    (∀ {N : ℝ}, 0 ≤ N → 4 * Real.pi * horizonRadius N ^ 2 = N) ∧
    (∀ {N : ℝ}, 0 < N → universalK / N = (views.card : ℝ) / horizonRadius N ^ 2) ∧
    (∀ {N : ℝ}, 0 < N → universalK / N = 3 / horizonRadius N ^ 2) :=
  ⟨the_horizon_coefficient_is_Ks_second_factor,
   fun hL => the_density_is_the_view_count hL,
   fun hL => the_density_coefficient_is_three hL,
   fun hL => the_density_relation_holds hL,
   fun L K hL h => no_other_constant L K hL h,
   fun hN => the_radius_squares_to_the_count hN,
   fun hN => the_density_from_the_count hN,
   fun hN => the_deSitter_form_is_an_output hN⟩

/-! ## Axiom footprint -/

#print axioms the_horizon_coefficient_is_Ks_second_factor
#print axioms the_density_is_the_view_count
#print axioms the_density_coefficient_is_three
#print axioms the_coefficient_that_bares_the_view_count
#print axioms the_density_relation_holds
#print axioms no_other_constant
#print axioms the_constant_is_the_unique_one_satisfying_it
#print axioms the_radius_squares_to_the_count
#print axioms the_density_from_the_count
#print axioms the_deSitter_form_is_an_output
#print axioms the_density_coefficient_is_the_ambients_view_count

end RET.Convergence.TheDensityCoefficientIsTheAmbientsViewCount
