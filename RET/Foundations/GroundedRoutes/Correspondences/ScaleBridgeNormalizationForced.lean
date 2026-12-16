/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.Correspondences.ScaleBridgeNormalizationForced:
  a fixed point of a contraction is unique, and magnitude ratios do not depend on the normalization

* `free_normalization_forbidden`: if every real number is admissible, then `0` and `1` are both
  admissible and distinct.
* `normalization_unique_of_selfconsistent`: two fixed points of a map with Lipschitz constant `k < 1`
  coincide (`IRCTerminationSelfConsistency.self_consistent_scale_unique`).
* `scale_bridge_normalization_self_determined`: the two together.
* `magnitude_ratio_and_contraction_fixed_point_unique`: for a fixed point `A ≠ 0` of such a map,
  `physMagnitude A c₁ / physMagnitude A c₂ = e^{c₂ − c₁}` and every fixed point equals `A`.

The map `G` is a hypothesis here. On depths, `G d := rungDepth · d` (the presentation change `F` read on
native depth) is an instance, with fixed depth `0`, i.e. scale `1`:
`TheNormalizationIsTheCrossingsFixedPoint.the_depth_contraction_is_an_instance`. `F` itself does not meet the
hypothesis on scales.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Foundations.GroundedRoutes.Correspondences.ScaleBridgeMagnitudeMap
import RET.Convergence.IRCTerminationSelfConsistency
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.ScaleBridgeNormalizationForced

open RET.Foundations.GroundedRoutes.Correspondences.ScaleBridgeMagnitudeMap
open RET.Convergence.IRCTerminationSelfConsistency

/-- **F — if every real number is admissible, `0` and `1` are both admissible and distinct.** -/
theorem free_normalization_forbidden (admissible : ℝ → Prop) (hfree : ∀ A : ℝ, admissible A) :
    admissible 0 ∧ admissible 1 ∧ (0 : ℝ) ≠ 1 :=
  is_external_cutoff_underdetermined admissible hfree

/-- **F — two fixed points of a map with Lipschitz constant `k < 1` coincide.** -/
theorem normalization_unique_of_selfconsistent {G : ℝ → ℝ} {k : ℝ} (hk : k < 1)
    (hLip : ∀ x y, |G x - G y| ≤ k * |x - y|)
    {A1 A2 : ℝ} (h1 : A1 = G A1) (h2 : A2 = G A2) : A1 = A2 :=
  self_consistent_scale_unique hk hLip h1 h2

/-- **F — fixed points of a contraction coincide, and an everywhere-admissible predicate admits the
distinct values `0` and `1`.** -/
theorem scale_bridge_normalization_self_determined {G : ℝ → ℝ} {k : ℝ} (hk : k < 1)
    (hLip : ∀ x y, |G x - G y| ≤ k * |x - y|) :
    (∀ A1 A2 : ℝ, A1 = G A1 → A2 = G A2 → A1 = A2) ∧
    (∀ admissible : ℝ → Prop, (∀ A : ℝ, admissible A) →
      admissible 0 ∧ admissible 1 ∧ (0 : ℝ) ≠ 1) :=
  ⟨fun A1 A2 h1 h2 => normalization_unique_of_selfconsistent hk hLip h1 h2,
   free_normalization_forbidden⟩

/-- **F — THE FIXED POINT OF A CONTRACTION IS UNIQUE, AND MAGNITUDE RATIOS DO NOT DEPEND ON THE
NORMALIZATION.** For a fixed point `A ≠ 0` of a map with Lipschitz constant `k < 1`, magnitude ratios are
`e^{c₂ − c₁}` and every fixed point equals `A`. -/
theorem magnitude_ratio_and_contraction_fixed_point_unique {G : ℝ → ℝ} {k : ℝ} (hk : k < 1)
    (hLip : ∀ x y, |G x - G y| ≤ k * |x - y|)
    {A : ℝ} (hA0 : A ≠ 0) (hfix : A = G A) (c₁ c₂ : ℝ) :
    (physMagnitude A c₁ / physMagnitude A c₂ = Real.exp (c₂ - c₁)) ∧
    (∀ A' : ℝ, A' = G A' → A' = A) :=
  ⟨magnitude_ratio_eq_exp_diff A c₁ c₂ hA0,
   fun A' hA' => normalization_unique_of_selfconsistent hk hLip hA' hfix⟩

#print axioms scale_bridge_normalization_self_determined
#print axioms magnitude_ratio_and_contraction_fixed_point_unique

end RET.Foundations.GroundedRoutes.Correspondences.ScaleBridgeNormalizationForced
