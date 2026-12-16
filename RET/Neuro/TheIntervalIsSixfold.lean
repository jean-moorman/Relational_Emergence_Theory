/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheIntervalIsSixfold — "is the per-closure ratio φ or φ²" asks for one number where there
  are two coprime refinements; the interval is indexed by `ℤ/2 × ℤ/3`, `φ` is the step and `φ²` the
  orientation period, and the two burst sums are the two faces of one sixfold object

The question was posed as a fork — `φ` (one closure is half a systole) against `φ²`
(`IsolatedUnitSpikeTrain`'s `isi T₀ k := T₀ · φ^(2·levelDepth k)`) — with the suite scoring one and
reporting the other. That is a menu with two items and a selection, and the substrate that dissolves
it has been shipped the whole time.

## §1 — the question is register-blind

`one_closure_is_the_diagonal`: a closure advances **both** registers, once each. So "the per-closure
ratio" names a single number for an object with two coordinates, and any single answer has already
dropped one of them. That is the first half of the fallacy.

## §2 — and the index carries two coprime refinements

`ThreeModuliOneLattice` ships them: the **orientation** refinement `residue 2 x = 0` and the
**aspect** refinement `residue 3 x = 0`. They are independent (`refinements_independent` — `2` closes
one and not the other, `3` the reverse), they generate the unrefined step by Bézout
(`refinements_generate_closure`, `2·(−1) + 3·1 = 1`), and both are closed **exactly at six**
(`both_closed_iff_six`). `AmbientDeckIsSixfold` says the same on the deck: six quanta close it and
fewer do not.

So the closure index is `ℤ/6 = ℤ/2 × ℤ/3`, and asking which of two coprime refinements is *the*
period is the second half of the fallacy.

## §3 — every candidate factor is the factor of some period, and none is "the" ratio

  > per closure (the step) ......... `φ`      `factor_per_closure`
  > per orientation period (2) ..... `φ²`     `factor_per_orientation_period`
  > per aspect period (3) .......... `φ³`     `factor_per_aspect_period`
  > per full return (6) ............ `φ⁶`     `factor_per_full_return`

`neither_factor_is_the_ratio` assembles it: `φ ≠ φ²`, and both occur — of different counts. The fork
was comparing the step against the orientation period.

## §4 — and the two burst sums are the two faces of one identity

  > the aspect face, three terms at `φ²` — `1 + φ² + φ⁴ = 4φ²`   (`one_add_phiSq_add_phiFour`)
  > the sixfold join, six terms at `φ` — `1 + φ + φ² + φ³ + φ⁴ + φ⁵ = 4φ⁴`   (`sixfold_burst`)

Both are exact, and the second is proved here from `φ² = φ + 1` alone. `IsolatedUnitSpikeTrain`'s
`burst_period` is the first; the joint object's is the second, and it is `4φ⁴` — the same `4·(square)`
form one squaring up.

## §5 — so what `isi` is

`isi T₀ k := T₀ · φ^(2·(k % base))` carries the **aspect** refinement as its index (`k % 3`) and the
**orientation** refinement folded into its coefficient (the exponent `2`). Nothing in it is wrong;
it is one face of the sixfold object, stated at orientation resolution. The `φ`-per-closure reading
is the same ladder at the unrefined resolution. `the_two_readings_are_two_resolutions` states that
directly, so neither has to be selected.

## Honest scope

F (0-sorry, no `native_decide`): every theorem below. `sixfold_burst` is the one new arithmetic
statement; the refinement structure is re-exported.

What this does NOT do: it does not decide how many closures a spike is. That is a separate question
about the domain reading, and it is now the *only* thing left of the old fork — the factor and the
period are both settled, and neither depended on it.

No domain term occurs in any statement.
-/

import RET.Neuro.TheConversionIsThePitch
import RET.Neuro.ThreeModuliOneLattice
import RET.Neuro.AmbientDeckIsSixfold
import RET.Neuro.IsolatedUnitSpikeTrain
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheIntervalIsSixfold

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi systole systole_pos one_lt_phi)
open RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection (phi_pos)
open RET.Convergence.MutualForcingNoSelfMediation (phi_sq')
open RET.Neuro.WeldIsCarryNotErasure (base base_eq_three)
open RET.Neuro.ThreeModuliOneLattice
  (OrientationClosed AspectClosed refinements_independent refinements_generate_closure
   both_closed_iff_six)
open RET.Neuro.TheConversionIsThePitch (twistRung one_closure_is_the_diagonal)
open RET.Neuro.TheTwoParametersAreTwoForbiddenPartitions (half_systole_exponentiates_to_phi)

/-! ## §1 — the question is register-blind -/

/-- **F (re-exported) — a closure advances BOTH registers, once each.** So a single "per-closure
ratio" names one number for a two-coordinate object; whichever number is chosen, a coordinate has
been dropped. -/
theorem the_closure_advances_both_registers (x : RET.Neuro.TheCycleInstantiatedAtTheInnerLevels.Rung) :
    twistRung x = (x.1 + 1, x.2 + 1) :=
  one_closure_is_the_diagonal x

/-! ## §2 — two coprime refinements, joining exactly at six -/

/-- **F (re-exported) — the two refinements are independent.** `2` closes the orientation and not the
aspect; `3` the reverse. Neither is a coarsening of the other, so neither is *the* period. -/
theorem the_refinements_are_independent :
    (OrientationClosed 2 ∧ ¬ AspectClosed 2) ∧ (AspectClosed 3 ∧ ¬ OrientationClosed 3) :=
  refinements_independent

/-- **F (re-exported) — and together they generate the unrefined step**, by Bézout. -/
theorem the_refinements_generate_the_step : ∃ a b : ℤ, 2 * a + 3 * b = 1 :=
  refinements_generate_closure

/-- **F (re-exported) — both are closed exactly at six.** The closure index is therefore
`ℤ/6 = ℤ/2 × ℤ/3`, and picking one refinement as the period discards the other. -/
theorem both_refinements_close_at_six (x : ℝ) :
    (OrientationClosed x ∧ AspectClosed x) ↔ ∃ n : ℤ, x = (n : ℝ) * 6 :=
  both_closed_iff_six x

/-- **F (re-exported) — the deck says the same: six quanta close it and fewer do not.** -/
theorem the_deck_returns_at_six :
    6 * RET.Neuro.AmbientDeckIsSixfold.deckQuantum = 1 ∧
    (∀ k : ℕ, k < 6 → (k : ℝ) * RET.Neuro.AmbientDeckIsSixfold.deckQuantum < 1) :=
  ⟨RET.Neuro.AmbientDeckIsSixfold.six_quanta_close_the_deck,
   fun k hk => RET.Neuro.AmbientDeckIsSixfold.fewer_quanta_do_not_close k hk⟩

/-! ## §3 — every candidate factor is some period's factor -/

/-- **F — the factor per closure is `φ`.** One closure is half a systole. -/
theorem factor_per_closure : Real.exp (systole / 2) = phi :=
  half_systole_exponentiates_to_phi

/-- **F — the factor per ORIENTATION period is `φ²`.** Two closures. -/
theorem factor_per_orientation_period : Real.exp (2 * (systole / 2)) = phi ^ 2 := by
  have h : (2 : ℝ) * (systole / 2) = systole / 2 + systole / 2 := by ring
  rw [h, Real.exp_add, factor_per_closure]
  ring

/-- **F — the factor per ASPECT period is `φ³`.** Three closures. -/
theorem factor_per_aspect_period : Real.exp (3 * (systole / 2)) = phi ^ 3 := by
  have h : (3 : ℝ) * (systole / 2) = systole / 2 + (systole / 2 + systole / 2) := by ring
  rw [h, Real.exp_add, Real.exp_add, factor_per_closure]
  ring

/-- **F — and the factor per FULL RETURN is `φ⁶`.** Six closures, where both refinements close. -/
theorem factor_per_full_return : Real.exp (6 * (systole / 2)) = phi ^ 6 := by
  have h : (6 : ℝ) * (systole / 2)
      = 2 * (systole / 2) + (2 * (systole / 2) + 2 * (systole / 2)) := by ring
  rw [h, Real.exp_add, Real.exp_add, factor_per_orientation_period]
  ring

/-- **F — NEITHER FACTOR IS "THE" RATIO.** `φ` and `φ²` are distinct and both occur — one is the
step's factor and the other the orientation period's. The fork was comparing two different counts'
factors and asking which was correct. -/
theorem neither_factor_is_the_ratio :
    phi ≠ phi ^ 2 ∧
    Real.exp (systole / 2) = phi ∧
    Real.exp (2 * (systole / 2)) = phi ^ 2 ∧
    Real.exp (3 * (systole / 2)) = phi ^ 3 ∧
    Real.exp (6 * (systole / 2)) = phi ^ 6 := by
  refine ⟨?_, factor_per_closure, factor_per_orientation_period, factor_per_aspect_period,
    factor_per_full_return⟩
  intro h
  have h1 : (1 : ℝ) < phi := one_lt_phi
  nlinarith [h]

/-! ## §4 — the two burst sums are the two faces of one identity -/

/-- **F (re-exported) — the ASPECT face: three terms at factor `φ²`.** This is
`IsolatedUnitSpikeTrain`'s burst identity. -/
theorem aspect_face_burst : 1 + phi ^ 2 + phi ^ 4 = 4 * phi ^ 2 :=
  RET.Neuro.IsolatedUnitSpikeTrain.one_add_phiSq_add_phiFour

/-- **F — the SIXFOLD JOIN: six terms at factor `φ`, summing to `4φ⁴`.** From `φ² = φ + 1` alone:
`φ³ = 2φ+1`, `φ⁴ = 3φ+2`, `φ⁵ = 5φ+3`, so the sum is `8 + 12φ = 4(3φ+2) = 4φ⁴`. The same
`4·(square)` form as the aspect face, one squaring up. -/
theorem sixfold_burst :
    1 + phi + phi ^ 2 + phi ^ 3 + phi ^ 4 + phi ^ 5 = 4 * phi ^ 4 := by
  have h := phi_sq'
  linear_combination (phi ^ 3 - 2 * phi ^ 2 - 1) * h

/-- **F (assembled) — the two sums are two faces, both exact.** Neither supersedes the other: one is
the aspect refinement's burst, the other the joint object's. -/
theorem the_two_sums_are_two_faces :
    (1 + phi ^ 2 + phi ^ 4 = 4 * phi ^ 2) ∧
    (1 + phi + phi ^ 2 + phi ^ 3 + phi ^ 4 + phi ^ 5 = 4 * phi ^ 4) :=
  ⟨aspect_face_burst, sixfold_burst⟩

/-! ## §5 — what `isi` is: the aspect face at orientation resolution -/

/-- **F — `isi`'s index is the aspect refinement and its coefficient is the orientation one.**
`isi T₀ k = T₀ · φ^(2·(k % base))`: the `k % base` is the aspect refinement carried as an index, and
the exponent `2` is the orientation refinement folded into the factor. Both faces are present; the
definition simply does not carry them as two indices. -/
theorem isi_is_the_aspect_face_at_orientation_resolution (T₀ : ℝ) (k : ℕ) :
    RET.Neuro.IsolatedUnitSpikeTrain.isi T₀ k = T₀ * phi ^ (2 * (k % base)) := rfl

/-- **F — THE SYNTHESIS. The two readings are two resolutions of one ladder, not two candidates.**
The unrefined step's factor is `φ`; the orientation-refined step's is `φ²`; `isi` states the latter,
and states the aspect refinement as its period. Nothing has to be selected: the object is indexed by
`ℤ/2 × ℤ/3` and each reading names one of its faces. -/
theorem the_two_readings_are_two_resolutions :
    Real.exp (systole / 2) = phi ∧
    Real.exp (2 * (systole / 2)) = phi ^ 2 ∧
    (∀ (T₀ : ℝ) (k : ℕ),
      RET.Neuro.IsolatedUnitSpikeTrain.isi T₀ k = T₀ * phi ^ (2 * (k % base))) ∧
    (∀ x : ℝ, (OrientationClosed x ∧ AspectClosed x) ↔ ∃ n : ℤ, x = (n : ℝ) * 6) :=
  ⟨factor_per_closure, factor_per_orientation_period,
   isi_is_the_aspect_face_at_orientation_resolution, both_closed_iff_six⟩

/-! ## §6 — false variants, refuted -/

/-- **F — there is no single number that is both factors.** So "the per-closure ratio" has no
referent as posed: it is not that the answer is unknown, it is that the question names one number for
two counts. -/
theorem refutes_a_single_ratio : ¬ ∃ r : ℝ, r = phi ∧ r = phi ^ 2 := by
  rintro ⟨r, h1, h2⟩
  exact neither_factor_is_the_ratio.1 (h1.symm.trans h2)

/-- **F — the aspect period alone does not close both refinements.** `3` closes the aspect and not the
orientation, so period-3 is one face and not the return. -/
theorem refutes_period_three_alone : AspectClosed 3 ∧ ¬ OrientationClosed 3 :=
  refinements_independent.2

/-- **F — and the orientation period alone does not close both.** -/
theorem refutes_period_two_alone : OrientationClosed 2 ∧ ¬ AspectClosed 2 :=
  refinements_independent.1

/-- **F — the two burst sums are different numbers**, so neither identity is the other restated. -/
theorem refutes_one_burst_identity : 4 * phi ^ 2 ≠ 4 * phi ^ 4 := by
  intro h
  have h1 : (1 : ℝ) < phi := one_lt_phi
  have hs := phi_sq'
  have h4 : phi ^ 4 = (phi + 1) ^ 2 := by
    have e : phi ^ 4 = (phi ^ 2) ^ 2 := by ring
    rw [e, hs]
  rw [hs, h4] at h
  nlinarith [h1]

/-! ## §7 — capstone -/

/-- **F (capstone) — the interval is sixfold, and the fork was a menu.**

(i) A closure advances both registers, so a single per-closure ratio names one number for a
two-coordinate object.
(ii) The closure index carries two coprime refinements — orientation and aspect — independent, jointly
generating the step, and both closed exactly at six.
(iii) Each candidate factor is some period's factor: `φ` the step, `φ²` the orientation period, `φ³`
the aspect period, `φ⁶` the full return. `φ ≠ φ²` and both occur.
(iv) The two burst sums are the two faces of one form: `1 + φ² + φ⁴ = 4φ²` for the aspect face and
`1 + φ + φ² + φ³ + φ⁴ + φ⁵ = 4φ⁴` for the join.
(v) `isi` carries the aspect refinement as its index and the orientation refinement as its
coefficient, so it is one face stated at one resolution — and the `φ`-per-closure reading is the same
ladder unrefined. Neither is selected. -/
theorem the_interval_is_sixfold :
    ((OrientationClosed 2 ∧ ¬ AspectClosed 2) ∧ (AspectClosed 3 ∧ ¬ OrientationClosed 3)) ∧
    (∃ a b : ℤ, 2 * a + 3 * b = 1) ∧
    (∀ x : ℝ, (OrientationClosed x ∧ AspectClosed x) ↔ ∃ n : ℤ, x = (n : ℝ) * 6) ∧
    Real.exp (systole / 2) = phi ∧
    Real.exp (2 * (systole / 2)) = phi ^ 2 ∧
    Real.exp (3 * (systole / 2)) = phi ^ 3 ∧
    Real.exp (6 * (systole / 2)) = phi ^ 6 ∧
    phi ≠ phi ^ 2 ∧
    (1 + phi ^ 2 + phi ^ 4 = 4 * phi ^ 2) ∧
    (1 + phi + phi ^ 2 + phi ^ 3 + phi ^ 4 + phi ^ 5 = 4 * phi ^ 4) ∧
    (∀ (T₀ : ℝ) (k : ℕ),
      RET.Neuro.IsolatedUnitSpikeTrain.isi T₀ k = T₀ * phi ^ (2 * (k % base))) :=
  ⟨refinements_independent, refinements_generate_closure, both_closed_iff_six,
   factor_per_closure, factor_per_orientation_period, factor_per_aspect_period,
   factor_per_full_return, neither_factor_is_the_ratio.1, aspect_face_burst, sixfold_burst,
   isi_is_the_aspect_face_at_orientation_resolution⟩

/-! ## Axiom footprint -/

#print axioms the_closure_advances_both_registers
#print axioms the_refinements_are_independent
#print axioms the_refinements_generate_the_step
#print axioms both_refinements_close_at_six
#print axioms the_deck_returns_at_six
#print axioms factor_per_closure
#print axioms factor_per_orientation_period
#print axioms factor_per_aspect_period
#print axioms factor_per_full_return
#print axioms neither_factor_is_the_ratio
#print axioms aspect_face_burst
#print axioms sixfold_burst
#print axioms the_two_sums_are_two_faces
#print axioms isi_is_the_aspect_face_at_orientation_resolution
#print axioms the_two_readings_are_two_resolutions
#print axioms refutes_a_single_ratio
#print axioms refutes_period_three_alone
#print axioms refutes_period_two_alone
#print axioms refutes_one_burst_identity
#print axioms the_interval_is_sixfold

end RET.Neuro.TheIntervalIsSixfold
