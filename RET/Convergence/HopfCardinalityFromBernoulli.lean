/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.HopfCardinalityFromBernoulli: `hopfCard k`, the number of elements of the return
  loop's parity spectrum at code-depth `1` and the Bernoulli denominator `den(B_{2^{k-1}} / 2^k)` at
  every other code-depth, computed as `2`, `24`, `240` at code-depths `1, 2, 3`

Depths are code-depths: the seed is `0` and the three doublings are `1, 2, 3`.

`hopfCard k` is defined by cases: at `k = 1`, `Fintype.card OrientationSpectrum`, the number of
elements of the return loop's parity spectrum (`StemsAreTheReturnDegree`); at every other `k`, the
denominator of `B_{2^{k-1}} / 2^k` (Mathlib's `bernoulli`). The value `2` at `k = 1` is computed from
the parity spectrum (`hopfCard_eta`, through `card_orientationSpectrum`), and the two Bernoulli
values are computed: `den(B₂/4) = 24` (`hopfCard_nu`) and `den(B₄/8) = 240` (`hopfCard_sigma`).

The case split at `k = 1`, and the choice of the parity spectrum there, are rules of this definition:
the uniform Bernoulli formula would give `den(B₁/2) = 4` there (`bernoulli_formula_at_one`).

No theorem here relates `hopfCard` to a stable stem or to any order other than these denominators.

0-sorry, no `native_decide`.
-/

import Mathlib.NumberTheory.Bernoulli
import RET.Convergence.StemsAreTheReturnDegree

set_option linter.unusedVariables false

namespace RET.Convergence.HopfCardinalityFromBernoulli

/-! ## §1 — the function -/

open RET.Convergence.StemsAreTheReturnDegree (OrientationSpectrum card_orientationSpectrum)

/-- `hopfCard k`: at code-depth `1` the number of elements of the parity spectrum, and
`den(B_{2^{k-1}} / 2^k)` otherwise. -/
noncomputable def hopfCard (k : ℕ) : ℕ :=
  if k = 1 then Fintype.card OrientationSpectrum else (bernoulli (2 ^ (k - 1)) / ((2 : ℚ) ^ k)).den

/-! ## §2 — the values at code-depths `1, 2, 3` -/

/-- **F — at code-depth `1` the value is `2`**, computed from the parity spectrum
(`StemsAreTheReturnDegree.card_orientationSpectrum`). -/
theorem hopfCard_eta : hopfCard 1 = 2 := by
  rw [hopfCard, if_pos rfl, card_orientationSpectrum]

/-- **F — the Bernoulli formula at code-depth `1` would give `4`.** -/
theorem bernoulli_formula_at_one : (bernoulli (2 ^ (1 - 1)) / ((2 : ℚ) ^ 1)).den = 4 := by
  show (bernoulli 1 / ((2 : ℚ) ^ 1)).den = 4
  rw [bernoulli_one]
  norm_num <;> decide +kernel

/-- **F — at code-depth `2` it is `den(B₂/4) = 24`.** -/
theorem hopfCard_nu : hopfCard 2 = 24 := by
  show (bernoulli (2 ^ (2 - 1)) / ((2 : ℚ) ^ 2)).den = 24
  norm_num <;> decide +kernel

/-- **F — at code-depth `3` it is `den(B₄/8) = 240`.** -/
theorem hopfCard_sigma : hopfCard 3 = 240 := by
  show (bernoulli (2 ^ (3 - 1)) / ((2 : ℚ) ^ 3)).den = 240
  norm_num
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  decide +kernel

/-- **F (capstone) — the three values.** -/
theorem hopf_cards_generated : hopfCard 1 = 2 ∧ hopfCard 2 = 24 ∧ hopfCard 3 = 240 :=
  ⟨hopfCard_eta, hopfCard_nu, hopfCard_sigma⟩

#print axioms hopfCard_eta
#print axioms bernoulli_formula_at_one
#print axioms hopfCard_nu
#print axioms hopfCard_sigma
#print axioms hopf_cards_generated

end RET.Convergence.HopfCardinalityFromBernoulli
