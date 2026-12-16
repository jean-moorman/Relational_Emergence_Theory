/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheDeSitterConstantIsTheAmbientsOwnContent — `K` is the ambient's view count times the Cardy
  coefficient at the depth-two Hopf cardinality `hopfCard 2` (the ν e-invariant order); neither factor is indexed by a domain, so there is **one**
  constant and no identification between domains to license

## Why the constant lives here

Neither factor of `K` is domain-indexed, so there is one constant appearing once, and it belongs
upstream of every domain that reads it.

  > `universalK := (views.card : ℝ) * cardyExponentCoeff (hopfCard 2)`

  · **`views.card`** — the ambient's view count, the three trinary vertices it is related to;
  · **`hopfCard 2 = 24`** — the Hopf cardinality at doubling depth two, the Bernoulli denominator
    `denom(B₂/4)` (`HopfCardinalityFromBernoulli.hopfCard_nu`); it equals the ν-level e-invariant order
    `eInvariantOrder ν` (`hopfCard_two_eq_eInvariantOrder_nu`);
  · **`cardyExponentCoeff 24 = 4π`** — the coefficient at that order.

`universalK_def` states the definition; `no_domain_parameter_enters` states the same product with the
order written `eInvariantOrder ν`; neither takes a domain argument. `universalK_eq_12pi` evaluates it.

A domain is the ambient projected, and a projection changes neither how many views the ambient has nor
the order of the tower. So the same constant is read in every domain — not because two constants were
matched, but because there is one.

0-sorry, no `native_decide`.
-/

import RET.Convergence.NFactorCardyEInvariant
import RET.Convergence.HopfCardinalityFromBernoulli
import RET.Convergence.TheAmbientsViewsAreTheOtherThreeVertices
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.TheDeSitterConstantIsTheAmbientsOwnContent

open Real
open RET.Convergence.NFactorCardyEInvariant
open RET.Convergence.EInvariantAddCircle
open RET.Architecture.HopfTowerDecomposition
open RET.Convergence.HopfCardinalityFromBernoulli (hopfCard hopfCard_nu)

/-- **The de Sitter constant**: the ambient's view count times the Cardy coefficient at the Hopf
cardinality of doubling depth two. Neither factor takes a domain argument. -/
noncomputable def universalK : ℝ :=
  (RET.Convergence.TheAmbientsViewsAreTheOtherThreeVertices.views.card : ℝ) *
    cardyExponentCoeff ((hopfCard 2 : ℝ))

/-- **F — the definition**: the view count times the Cardy coefficient at `hopfCard 2`. -/
theorem universalK_def :
    universalK = (RET.Convergence.TheAmbientsViewsAreTheOtherThreeVertices.views.card : ℝ) *
      cardyExponentCoeff ((hopfCard 2 : ℝ)) := rfl

/-- **F — the depth-two Hopf cardinality is the ν e-invariant order**: both are `24`, the first as
the Bernoulli denominator `denom(B₂/4)`. -/
theorem hopfCard_two_eq_eInvariantOrder_nu : hopfCard 2 = eInvariantOrder HopfLevel.Nu := by
  rw [hopfCard_nu, eInvariantOrder_nu]

/-- **F — the constant IS that product, with the order written `eInvariantOrder ν`**: `K` is the
ambient's view count times the Cardy coefficient at the tower's ν order, and nothing else occurs in
it. -/
theorem no_domain_parameter_enters :
    universalK = (RET.Convergence.TheAmbientsViewsAreTheOtherThreeVertices.views.card : ℝ) *
      cardyExponentCoeff ((eInvariantOrder HopfLevel.Nu : ℝ)) := by
  rw [universalK_def, hopfCard_two_eq_eInvariantOrder_nu]

/-- **F — the constant is `12π`.** `3 · cardyExponentCoeff 24 = 3 · 4π`. -/
theorem universalK_eq_12pi : universalK = 12 * Real.pi := by
  rw [no_domain_parameter_enters, ← central_charge_eq_eInvariantOrder_nu, cardyExponentCoeff_24,
    RET.Convergence.TheAmbientsViewsAreTheOtherThreeVertices.viewCount_real]
  ring

/-- **F — its two factors, spelled out**: the ν e-invariant order is `24`, the Cardy coefficient there
is `4π`, and `K` is three of them. -/
theorem universalK_from_nu_einvariant :
    (24 : ℝ) = (eInvariantOrder HopfLevel.Nu : ℝ) ∧
    cardyExponentCoeff 24 = 4 * Real.pi ∧
    universalK = 3 * cardyExponentCoeff 24 := by
  refine ⟨central_charge_eq_eInvariantOrder_nu, cardyExponentCoeff_24, ?_⟩
  rw [no_domain_parameter_enters, ← central_charge_eq_eInvariantOrder_nu,
    RET.Convergence.TheAmbientsViewsAreTheOtherThreeVertices.viewCount_real]

/-- **F — the constant is positive.** -/
theorem universalK_pos : 0 < universalK := by
  rw [universalK_eq_12pi]; positivity

/-- **F — and non-zero**, so it divides. -/
theorem universalK_ne_zero : universalK ≠ 0 := universalK_pos.ne'

/-- **F (capstone) — the de Sitter constant is the ambient's own content.**

(i) `K` is the ambient's view count times the Cardy coefficient at the ν e-invariant order
(`= hopfCard 2`), and the expression takes no domain argument.
(ii) It evaluates to `12π`, the `24` being the tower's ν order and the `4π` the coefficient there.
(iii) It is positive, hence divides.

A domain is the ambient projected; a projection changes neither the view count nor the tower's order.
So every domain reads this constant — one constant, not two that agree. -/
theorem the_deSitter_constant_is_the_ambients_own_content :
    universalK = (RET.Convergence.TheAmbientsViewsAreTheOtherThreeVertices.views.card : ℝ) *
      cardyExponentCoeff ((eInvariantOrder HopfLevel.Nu : ℝ)) ∧
    universalK = 12 * Real.pi ∧
    universalK = 3 * cardyExponentCoeff 24 ∧
    0 < universalK :=
  ⟨no_domain_parameter_enters, universalK_eq_12pi, universalK_from_nu_einvariant.2.2,
   universalK_pos⟩

/-! ## Axiom footprint -/

#print axioms hopfCard_two_eq_eInvariantOrder_nu
#print axioms no_domain_parameter_enters
#print axioms universalK_eq_12pi
#print axioms universalK_from_nu_einvariant
#print axioms universalK_pos
#print axioms the_deSitter_constant_is_the_ambients_own_content

end RET.Convergence.TheDeSitterConstantIsTheAmbientsOwnContent
