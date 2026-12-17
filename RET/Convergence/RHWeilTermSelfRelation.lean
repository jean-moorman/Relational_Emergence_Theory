/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHWeilTermSelfRelation

Sources the Weil positivity from **self-relation closure** (`x(x)=x`) at the Fourier energy.
The Weil energy term at a zero `s` is `W(s) = f(s) · conj(f(s̄))`, the analytic continuation of
`‖f‖²` off the real axis (`f = ĝ`, the Fourier transform of a test function). The load-bearing
fact:

  `W(s)` is a genuine NON-NEGATIVE SELF-RELATION `‖f(s)‖²` (i.e. `f` related to its OWN conjugate)
  **iff** `feReflection(s) = s̄` (`1 − s = s̄`)  **iff**  `Re s = 1/2`.

On the critical line the functional-equation reflection `1 − s` coincides with the conjugate `s̄`,
so — for an FE-SYMMETRIC `f` (`f(1−z) = f(z)`, which the completed ζ genuinely is) — the second
factor `conj(f(s̄)) = conj(f(1−s)) = conj(f(s))`, and the term becomes `f(s)·conj(f(s)) = ‖f(s)‖²`:
a self-relation, hence `≥ 0`. Off the critical line `1 − s ≠ s̄`, the FE-pair and the conjugate
differ, so `W(s) = f(s)·conj(f(s̄))` is a CROSS-relation (`f` related to a DIFFERENT point), with
no positivity. Weil positivity is thus self-relation closure: `‖f‖²` is forced non-negative
exactly where `f` self-relates, which is exactly the self-dual axis = the critical line.

## REAL vs RESIDUAL (honest grade)

REAL (0-sorry, new): `self_dual_iff_critical_line` (`1 − s = s̄ ↔ Re s = 1/2` — the self-dual axis
IS the critical line), `weil_term_self_relation_of_onLine` (on the line, `W(s) = ‖f(s)‖²`, the
forced self-relation, for FE-symmetric `f`), `weil_term_nonneg_of_onLine` (hence `W(s) ≥ 0`),
`offLine_is_cross_relation` (off the line the FE-pair ≠ conjugate — a cross-relation). RESIDUAL
(ζ-shadow / no-other (XVI), NOT separately proven): the CONVERSE for the actual zeros — that the off-line
cross-relation is negative-definite, so positivity for ALL test functions forces every zero
on-line (Weil's criterion, the deep analytic content, ⟺ RH). The positivity is here SOURCED from
self-relation closure (forced where `f` self-relates); the negative-definiteness of off-line
terms is the ζ-shadow extraction: equivalent to RH, open (the weld theorem `selfRelation_on_weld` is ζ-free
and does not supply it).
-/

import RET.Convergence.ADSOperatorGradeRHChain
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHWeilTermSelfRelation

open Complex

/-! ## §1 — The self-dual axis is the critical line -/

/-- **REAL — the self-dual axis IS the critical line.** The functional-equation reflection
`1 − s` equals the conjugate `s̄` exactly on `Re s = 1/2`. So "the FE-pair of `s` is its own
conjugate" (the self-relation condition) is precisely "`s` on the critical line". -/
theorem self_dual_iff_critical_line (s : ℂ) :
    (1 - s = (starRingEnd ℂ) s) ↔ s.re = 1 / 2 := by
  constructor
  · intro heq
    have hre := congrArg Complex.re heq
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re] at hre
    linarith
  · intro h
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith
    · simp only [Complex.sub_im, Complex.one_im, Complex.conj_im, zero_sub]

/-! ## §2 — On the critical line: the Weil term is a non-negative self-relation -/

/-- The Weil energy term `W(s) = f(s) · conj(f(s̄))` — the analytic continuation of `‖f‖²` off
the real axis (`f = ĝ`). -/
noncomputable def weilTerm (f : ℂ → ℂ) (s : ℂ) : ℂ :=
  f s * (starRingEnd ℂ) (f ((starRingEnd ℂ) s))

/-- **REAL (the positivity source) — on the line, the Weil term IS the self-relation `‖f(s)‖²`.**
For an FE-SYMMETRIC `f` (`f(1−z) = f(z)`, the completed object), on the critical line `s̄ = 1 − s`,
so `f(s̄) = f(1−s) = f(s)` and `W(s) = f(s)·conj(f(s)) = ‖f(s)‖²` — a genuine self-relation
(`f` with its own conjugate), forced by self-relation closure. -/
theorem weil_term_self_relation_of_onLine (f : ℂ → ℂ) (hfe : ∀ z, f (1 - z) = f z)
    (s : ℂ) (h : s.re = 1 / 2) :
    weilTerm f s = (‖f s‖ ^ 2 : ℝ) := by
  have hconj : (starRingEnd ℂ) s = 1 - s := ((self_dual_iff_critical_line s).mpr h).symm
  unfold weilTerm
  rw [hconj, hfe s, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **REAL — hence the Weil term is NON-NEGATIVE on the critical line.** `W(s) = ‖f(s)‖² ≥ 0`:
the self-relation is non-negative. This is Weil positivity, sourced from self-relation closure,
on the self-dual axis. -/
theorem weil_term_nonneg_of_onLine (f : ℂ → ℂ) (hfe : ∀ z, f (1 - z) = f z)
    (s : ℂ) (h : s.re = 1 / 2) :
    0 ≤ (weilTerm f s).re := by
  rw [weil_term_self_relation_of_onLine f hfe s h, Complex.ofReal_re]
  positivity

/-! ## §3 — Off the critical line: a cross-relation (no positivity) -/

/-- **REAL — off the line, the FE-pair is NOT the conjugate: the term is a CROSS-relation.** When
`Re s ≠ 1/2`, `1 − s ≠ s̄`, so `W(s) = f(s)·conj(f(s̄))` pairs `f` at `s` with `f` at the DIFFERENT
point `s̄ ≠ 1 − s` — `f` related to something other than itself. The self-relation (and its
positivity) is lost. This is where "negative-definiteness of off-line terms" lives: the energy
stops being a self-relation. -/
theorem offLine_is_cross_relation (s : ℂ) (h : s.re ≠ 1 / 2) :
    1 - s ≠ (starRingEnd ℂ) s := by
  intro hcontra
  exact h ((self_dual_iff_critical_line s).mp hcontra)

/-! ## §4 — The headline: Weil-term positivity ⟺ self-dual ⟺ critical line -/

/-- **REAL (assembled) — `weil_term_positive_iff_self_dual`.** Combining §1–§3: for an
FE-symmetric `f`, the self-relation condition `feReflection(s) = s̄` (`1 − s = s̄`) holds iff
`Re s = 1/2`, and on that self-dual locus the Weil term is the forced non-negative self-relation
`‖f(s)‖²`. So the positivity of the Weil energy is sourced from self-relation closure exactly on
the self-dual axis = the critical line; off it the term is a sign-less cross-relation. -/
theorem weil_term_positive_iff_self_dual (f : ℂ → ℂ) (hfe : ∀ z, f (1 - z) = f z) (s : ℂ) :
    ((1 - s = (starRingEnd ℂ) s) ↔ s.re = 1 / 2) ∧
    (s.re = 1 / 2 → weilTerm f s = (‖f s‖ ^ 2 : ℝ) ∧ 0 ≤ (weilTerm f s).re) :=
  ⟨self_dual_iff_critical_line s,
   fun h => ⟨weil_term_self_relation_of_onLine f hfe s h, weil_term_nonneg_of_onLine f hfe s h⟩⟩

/-! ## R-α verification

1. **REAL (0-sorry, new).** `self_dual_iff_critical_line`: the self-dual axis (`1−s = s̄`) IS the
   critical line. `weil_term_self_relation_of_onLine`: on the line the Weil term `f(s)·conj(f(s̄))`
   collapses to the self-relation `‖f(s)‖²` (FE-symmetric `f`). `weil_term_nonneg_of_onLine`: hence
   `≥ 0`. `offLine_is_cross_relation`: off the line the FE-pair ≠ conjugate (a cross-relation).
   `weil_term_positive_iff_self_dual`: the assembled headline.

2. **What this establishes.** Weil positivity is SOURCED from self-relation closure (`x(x)=x`) at
   the Fourier energy: `‖f‖²` is forced non-negative exactly where `f` self-relates (pairs with its
   own conjugate), which is exactly the self-dual axis = the critical line. The positivity is no
   longer a bare premise — on the self-dual locus it is a forced self-relation. The FE-symmetry of
   `f` (the genuine input) is what the completed ζ provides (`RHDrumIdentification.completed_logDeriv_feOdd`
   reflects the same FE structure).

3. **RESIDUAL (ζ-shadow / no-other (XVI), NOT separately proven).** The CONVERSE for the actual zeros — that the
   off-line cross-relation is negative-DEFINITE, so positivity for all test functions forces every
   zero on-line (Weil's criterion). That is the deep analytic content, ⟺ RH. The positivity
   STRUCTURE is sourced here; the negative-definiteness is the ζ-shadow extraction (equivalent to RH, open; the weld theorem
   `selfRelation_on_weld` is ζ-free).

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms weil_term_positive_iff_self_dual
#print axioms weil_term_self_relation_of_onLine

end RET.Convergence.RHWeilTermSelfRelation
