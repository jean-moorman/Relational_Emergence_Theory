/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.BernoulliFlowU2LogPhase: the Mellin-step hinge

**The Bernoulli generating-function variable `t` IS the log-phase / rotation
parameter on the universal cover ℝ → U(1).** This module formalizes the
"Mellin-step hinge" of WS_Arithmetic-Correspondences (substrate origin:
`WS_Arithmetic-Correspondences_findings.md:1388-1392`): the exponential
generating function `t/(eᵗ−1) = Σ Bₙ tⁿ/n!` carries its EGF variable `t` as the
SAME real parameter that drives the cover/flow `coverπ : ℝ → U(1)` of
`RET.Convergence.UniversalCoverCarrier`. The shared `t ↔ −t` reflection
symmetry — phase-circle complex-conjugation (`z ↔ z̄`), the Move-5 ℤ/2 binary —
is the witness that forces only EVEN-index Bernoulli numbers (`m = 2k`), which is
the arithmetic feeding the von-Staudt–Clausen `(p−1) ∣ 2k` criterion and the "3"
in `24 = 8 × 3`.

## What is REAL (genuine theorem content, 0-sorry)

1. `coverπ_neg : coverπ (-t) = - coverπ t` — the reflection on the cover, from
   the additive structure of `coverπ` (`coverπ_add` + `coverπ_zero`).
2. `fourier_coverπ_neg : fourier n (coverπ (-t)) = (starRingEnd ℂ) (fourier n (coverπ t))`
   — reflection on the cover = complex conjugation of the phase mode
   (the `z ↔ z̄` phase-circle conjugation), via `fourier_coverπ` +
   `Complex.exp_conj`.
3. `bernoulli_odd_vanishes : 1 ≤ k → bernoulli (2*k+1) = 0` — the Move-5 reflection
   forces even Bernoulli (restating Mathlib's `bernoulli_eq_zero_of_odd`; the
   `t ↔ −t` antisymmetry of `t/(eᵗ−1) + t/2` is the underlying math content).

## What is STRUCTURAL-SHAPE (honest attestation, NOT a proof of interpretation)

The *interpretive identification* "the Bernoulli EGF variable and the cover/flow
parameter are the SAME ℝ governed by the SAME ℤ/2 (t ↦ −t)" is packaged in the
`MellinStepHinge` structure: its three lemma-fields are the REAL theorems
(1)–(3) above; its single `interpretation : Unit` field is an honest
structural-shape attestation that the identification (Bernoulli-variable =
log-phase-parameter) is asserted at the interpretive level, NOT proven here.

 0-sorry / 0-axiom; below the LMIL wall (classical `AddCircle` + Mathlib
`bernoulli`).
-/

import Mathlib.NumberTheory.Bernoulli
import RET.Convergence.UniversalCoverCarrier

namespace RET.Convergence.BernoulliFlowU2LogPhase

open RET.Convergence.RotationFlowEigenvalue
open RET.Convergence.UniversalCoverCarrier

/-! ## 1. The `t ↔ −t` reflection on the universal cover (REAL) -/

/-- **The reflection on the cover:** `coverπ (-t) = - coverπ t`. The cover map
`ℝ → U(1)` is a group homomorphism, so negation of the real parameter `t`
descends to negation (inversion) on the phase circle. This is the `t ↔ −t`
reflection — the Move-5 ℤ/2 binary — at the level of the cover/flow parameter. -/
theorem coverπ_neg (t : ℝ) : coverπ (-t) = - coverπ t := by
  have h : coverπ (-t) + coverπ t = 0 := by
    rw [← coverπ_add, neg_add_cancel, coverπ_zero]
  exact eq_neg_of_add_eq_zero_left h

/-! ## 2. Cover-reflection = phase-mode complex conjugation (REAL) -/

/-- **Reflection on the cover = complex conjugation of the phase mode.**
`fourier n (coverπ (-t)) = conj (fourier n (coverπ t))`. The `t ↦ −t`
reflection on the universal cover, carried down to the `n`-th Fourier mode,
acts by complex conjugation `z ↦ z̄` — exactly the phase-circle
complex-conjugation that is the Move-5 ℤ/2 binary on `U(1) ⊂ ℂ`. Proved from
`fourier_coverπ` (the eigenvalue `e^{2πint}`) and Mathlib's
`Complex.exp_conj` (`exp (conj z) = conj (exp z)`): the exponent
`2πi·n·(−t)` is the complex conjugate of `2πi·n·t`. -/
theorem fourier_coverπ_neg (n : ℤ) (t : ℝ) :
    fourier n (coverπ (-t)) = (starRingEnd ℂ) (fourier n (coverπ t)) := by
  rw [fourier_coverπ, fourier_coverπ]
  rw [← Complex.exp_conj]
  congr 1
  -- conj (2πi·n·t) = 2πi·n·(−t):  conj distributes; conj of reals fixed, conj I = -I.
  simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal, map_intCast]
  push_cast
  ring

/-! ## 3. The reflection forces even-index Bernoulli numbers (REAL) -/

/-- **The `t ↔ −t` reflection forces EVEN Bernoulli indices.** For `k ≥ 1`,
`bernoulli (2k+1) = 0`: every odd Bernoulli number past `B₁` vanishes. The math
content is that `t/(eᵗ−1) + t/2 = Σ B₂ₖ t^{2k}/(2k)!` is an EVEN function of `t`
(invariant under the `t ↦ −t` reflection — the same reflection that on the cover
is complex conjugation, lemma `fourier_coverπ_neg`), so all odd coefficients
beyond the linear term vanish. Restated here from Mathlib's
`bernoulli_eq_zero_of_odd`. -/
theorem bernoulli_odd_vanishes (k : ℕ) (hk : 1 ≤ k) : bernoulli (2 * k + 1) = 0 := by
  refine bernoulli_eq_zero_of_odd ⟨k, by ring⟩ ?_
  omega

/-! ## 4. The log-phase / Bernoulli-variable identification -/

/-- The cover/flow parameter, named as the log-phase parameter on `ℝ → U(1)`.
This is the same real `t` that appears as the variable of the Bernoulli
exponential generating function `t/(eᵗ−1)` — the Mellin-step hinge. -/
def logPhaseParam (t : ℝ) : ℝ := t

/-- `logPhaseParam` is the identity on the cover parameter (definitional). -/
@[simp] theorem logPhaseParam_eq (t : ℝ) : logPhaseParam t = t := rfl

/-- The log-phase parameter carries the cover reflection: `logPhaseParam (-t)`
descends to `- coverπ t` (the `t ↦ −t` reflection). REAL — a restatement of
`coverπ_neg` through the named parameter. -/
theorem logPhaseParam_reflection (t : ℝ) :
    coverπ (logPhaseParam (-t)) = - coverπ (logPhaseParam t) := by
  simp only [logPhaseParam_eq]; exact coverπ_neg t

/-- **The Mellin-step hinge, packaged.** The three lemma-fields are the REAL
content: the cover reflection (`reflection`), its identification with phase-mode
conjugation (`phaseConjugation`), and the forced-even-Bernoulli consequence
(`evenBernoulli`). The single `interpretation : Unit` field is an HONEST
structural-shape attestation — it marks that the *interpretive identification*
"the Bernoulli EGF variable `t` IS the log-phase / cover parameter, governed by
the SAME ℤ/2 (`t ↦ −t`)" is asserted at the interpretive level, NOT proven
inside Lean. The math (even-EGF antisymmetry ↔ phase-circle conjugation) is what
the three real fields witness; the *naming* of the Bernoulli variable as the
cover parameter is the WS_Arithmetic-Correspondences substrate claim, not a
theorem. -/
structure MellinStepHinge where
  /-- REAL: `coverπ (-t) = - coverπ t` (the `t ↦ −t` reflection on the cover). -/
  reflection : ∀ t : ℝ, coverπ (-t) = - coverπ t
  /-- REAL: cover-reflection = phase-mode complex conjugation `z ↦ z̄`. -/
  phaseConjugation :
    ∀ (n : ℤ) (t : ℝ),
      fourier n (coverπ (-t)) = (starRingEnd ℂ) (fourier n (coverπ t))
  /-- REAL: the reflection forces even Bernoulli indices (`bernoulli (2k+1) = 0`). -/
  evenBernoulli : ∀ k : ℕ, 1 ≤ k → bernoulli (2 * k + 1) = 0
  /-- STRUCTURAL-SHAPE ATTESTATION (honest `Unit`): the interpretive
  identification "Bernoulli EGF variable = log-phase / cover parameter, same
  ℤ/2". NOT a proof; the naming is WS_Arithmetic-Correspondences substrate. -/
  interpretation : Unit

/-- **The hinge is inhabited by the REAL lemmas.** The three proof-obligations
are discharged by the genuine theorems above; the interpretive field is the
honest `()` attestation. -/
def mellinStepHinge : MellinStepHinge where
  reflection := coverπ_neg
  phaseConjugation := fourier_coverπ_neg
  evenBernoulli := bernoulli_odd_vanishes
  interpretation := ()

/-! ## §R-alpha — R-α verification subsection

1. **REAL content (lemmas 1–3)**:
   * `coverπ_neg` — group-homomorphism reflection on the cover, from
     `coverπ_add`/`coverπ_zero` (`UniversalCoverCarrier`).
   * `fourier_coverπ_neg` — cover reflection = phase-mode complex conjugation,
     from `fourier_coverπ` + Mathlib `Complex.exp_conj` (`conj_I`, `conj_ofReal`).
   * `bernoulli_odd_vanishes` — restates Mathlib `bernoulli_eq_zero_of_odd`
     (verified exact name & hypotheses `Odd n`, `1 < n`); the `t ↦ −t`
     antisymmetry of `t/(eᵗ−1)+t/2` is the math content forcing even indices.
   All discharge 0-sorry via real Mathlib lemmas.

2. **STRUCTURAL-SHAPE attestation (honest)**: `MellinStepHinge.interpretation :
   Unit`. The *naming* of the Bernoulli EGF variable as the log-phase/cover
   parameter is the WS_Arithmetic-Correspondences interpretive claim
   (`WS_Arithmetic-Correspondences_findings.md:1388-1392`), NOT proven in Lean.
   The three lemma-fields ARE proven.


3. **No-conflation / scope**: classical `AddCircle` Fourier + Mathlib
   `bernoulli`, below the LMIL wall. Does NOT construct the Mellin transform
   itself, the von-Staudt–Clausen theorem, or the `{24}` closure.

4. **0-sorry / 0-axiom**: no `sorry`, no new axioms; `interpretation` is `Unit`,
   not an axiom.
-/

end RET.Convergence.BernoulliFlowU2LogPhase
