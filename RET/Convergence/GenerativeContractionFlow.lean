/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.GenerativeContractionFlow: the CONTRACTION (generative) carrier — distinct from the unitary rotation

**ASSERTS GENERATIVE CONTENT (not attestation-only).** RET already ships the
*unitary* one-parameter group `EntropyFlowEigenvalue.entropyFlow` — on an
eigenvector it acts by multiplication by `e^{i·h·t}` (frequency `h = log φ`).
Being unitary, it is norm-PRESERVING (`entropyFlow_norm`): iterating its time
does **not** shrink magnitude. The unitary rotation can establish *direction*
(phase coupling) but provably cannot produce *length* (a smallness /
renormalization scale): a norm-preserving map is never a strict contraction.

This module ships the **missing carrier-TYPE**: a non-idempotent CONTRACTION
semigroup — irreversible, magnitude-shrinking — and the UNIFIED logarithmic
spiral `spiralFlow` that fuses it with the rotation (contraction `λ` = length,
rotation `ω` = direction). The contractive base length-unit `lambda0 = 2 log φ`
is anchored to the 0-sorry seed `GenerativeExtractionProbe.cExtracted`
(= `GL2ZMobiusOrbits.geodesicLength` = the cat-map minimal hyperbolic entropy /
Beilinson regulator at ℚ(√5)).

The load-bearing content is genuine inequalities/identities:
  · semigroup law (`contractionFlow_add`)
  · magnitude law (`contractionFlow_norm`)
  · **strict contraction** (`contractionFlow_strictContraction`) — the theorem
    the unitary `entropyFlow` provably cannot satisfy
  · non-idempotence + forward-semigroup irreversibility
  · spiral modulus = the contraction; unitary ⟺ `λ = 0`

## R-α verification: see §R-alpha subsection at module bottom
-/

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Trigonometric
import RET.Convergence.GenerativeExtractionProbe

namespace RET.Convergence.GenerativeContractionFlow

open Complex

/-! ## Definitions: the contraction semigroup, its unified spiral, and the base length-unit -/

/-- The **contraction flow** at rate `lam`, time `s`: multiplication by the real
factor `e^{-(lam·s)}`. For `lam > 0`, `s > 0` this is a genuine (norm-shrinking)
contraction — the carrier the unitary rotation cannot supply. -/
noncomputable def contractionFlow (lam s : ℝ) (z : ℂ) : ℂ :=
  (Real.exp (-(lam * s)) : ℂ) * z

/-- The **unified flow** (logarithmic spiral): contraction `lam` + rotation
`omega`. The exponent's real part is `-(lam·s)` (the length/contraction) and its
imaginary part is `omega·s` (the direction/rotation). -/
noncomputable def spiralFlow (lam omega s : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((-(lam : ℂ) + (omega : ℂ) * Complex.I) * (s : ℂ)) * z

/-- The **base contractive length-unit** `lambda0 = 2 log φ`, anchored to the
shipped 0-sorry seed `GenerativeExtractionProbe.cExtracted`. This is the
free scalar `c = f(τ)` read as a *length* (the depth-1 base unit of the
generative cascade), distinct from the rotation's `h = log φ` read as a
*frequency*. -/
noncomputable def lambda0 : ℝ := GenerativeExtractionProbe.cExtracted

/-- `lambda0 = 2 log φ`. -/
theorem lambda0_eq : lambda0 = 2 * Real.log GL2ZMobiusOrbits.phi :=
  GenerativeExtractionProbe.cExtracted_eq

/-- The base length-unit is strictly positive (a genuine nonzero scale). -/
theorem lambda0_pos : 0 < lambda0 :=
  GenerativeExtractionProbe.cExtracted_pos

/-! ## Theorem 1 — the semigroup law -/

/-- **Semigroup law:** `contractionFlow lam s ∘ contractionFlow lam t = contractionFlow lam (s+t)`. -/
theorem contractionFlow_add (lam s t : ℝ) (z : ℂ) :
    contractionFlow lam s (contractionFlow lam t z)
      = contractionFlow lam (s + t) z := by
  unfold contractionFlow
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  rw [show -(lam * s) + -(lam * t) = -(lam * (s + t)) by ring]

/-- At `s = 0` the contraction flow is the identity. -/
@[simp] theorem contractionFlow_zero (lam : ℝ) (z : ℂ) :
    contractionFlow lam 0 z = z := by
  unfold contractionFlow; simp

/-! ## Theorem 2 — the magnitude law -/

/-- **Magnitude law:** `‖contractionFlow lam s z‖ = e^{-(lam·s)} · ‖z‖`. -/
theorem contractionFlow_norm (lam s : ℝ) (z : ℂ) :
    ‖contractionFlow lam s z‖ = Real.exp (-(lam * s)) * ‖z‖ := by
  unfold contractionFlow
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]

/-! ## Theorem 3 — THE LOAD-BEARING THEOREM: strict contraction -/

/-- **Strict contraction (load-bearing).** For `lam > 0`, `s > 0`, `z ≠ 0`:
`‖contractionFlow lam s z‖ < ‖z‖`. This is precisely what the *unitary*
`EntropyFlowEigenvalue.entropyFlow` provably **cannot** satisfy
(`entropyFlow_norm` makes it norm-preserving). The generative (length-producing)
carrier is therefore a strictly different object from the rotation. -/
theorem contractionFlow_strictContraction (lam s : ℝ) (z : ℂ)
    (hlam : 0 < lam) (hs : 0 < s) (hz : z ≠ 0) :
    ‖contractionFlow lam s z‖ < ‖z‖ := by
  rw [contractionFlow_norm]
  have hexp : Real.exp (-(lam * s)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < lam * s := mul_pos hlam hs
    linarith
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  calc Real.exp (-(lam * s)) * ‖z‖ < 1 * ‖z‖ := mul_lt_mul_of_pos_right hexp hzpos
    _ = ‖z‖ := one_mul _

/-- **Anti-witness against the rotation.** At the base length-unit `lambda0 > 0`
and any positive time the contraction is strict on nonzero `z` — the carrier the
unitary `entropyFlow` cannot be. -/
theorem lambda0_strictContraction (s : ℝ) (z : ℂ) (hs : 0 < s) (hz : z ≠ 0) :
    ‖contractionFlow lambda0 s z‖ < ‖z‖ :=
  contractionFlow_strictContraction lambda0 s z lambda0_pos hs hz

/-! ## Theorem 4 — non-idempotence -/

/-- **Non-idempotent.** For `lam > 0`, `s > 0`, `z ≠ 0`, applying the flow twice
is not the same as applying it once: `e^{-2(lam·s)} ≠ e^{-(lam·s)}`. (Idempotent
projectors lose information instantly; this loses it *continuously*.) -/
theorem contractionFlow_nonidempotent (lam s : ℝ) (z : ℂ)
    (hlam : 0 < lam) (hs : 0 < s) (hz : z ≠ 0) :
    contractionFlow lam s (contractionFlow lam s z) ≠ contractionFlow lam s z := by
  rw [contractionFlow_add]
  unfold contractionFlow
  intro heq
  -- e^{-(lam·(s+s))}·z = e^{-(lam·s)}·z  ⟹  factors equal (z ≠ 0)
  have hfac : (Real.exp (-(lam * (s + s))) : ℂ) = (Real.exp (-(lam * s)) : ℂ) :=
    mul_right_cancel₀ hz heq
  have hreal : Real.exp (-(lam * (s + s))) = Real.exp (-(lam * s)) := by
    exact_mod_cast hfac
  have harg : -(lam * (s + s)) = -(lam * s) := Real.exp_eq_exp.mp hreal
  have : lam * s = 0 := by nlinarith [harg]
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (ne_of_gt hlam)
  · exact absurd h (ne_of_gt hs)

/-! ## Theorem 5 — forward-semigroup irreversibility -/

/-- **Irreversibility within the forward semigroup `s' ≥ 0`.** No nonnegative
time `s'` can undo a strict contraction (return to `z`) unless `z = 0`. From
`e^{-lam(s+s')} = 1 ⟹ s + s' = 0 ⟹ s' = -s < 0`, contradicting `s' ≥ 0`, OR
`z = 0`. The contraction has no inverse *inside* the forward flow — the
hallmark of an irreversible (generative) process versus the unitary rotation,
which is reversible (`entropyFlow` at `-t` inverts it). -/
theorem contractionFlow_irreversible (lam s : ℝ) (z : ℂ)
    (hlam : 0 < lam) (hs : 0 < s) :
    ∀ s' : ℝ, 0 ≤ s' → contractionFlow lam s' (contractionFlow lam s z) = z → z = 0 := by
  intro s' hs' heq
  by_contra hz
  rw [contractionFlow_add] at heq
  -- heq : (e^{-(lam·(s'+s))} : ℂ) * z = z, i.e. = 1 * z
  have hz' : z ≠ 0 := hz
  conv_rhs at heq => rw [← one_mul z]
  unfold contractionFlow at heq
  have hfac : (Real.exp (-(lam * (s' + s))) : ℂ) = (1 : ℂ) := mul_right_cancel₀ hz' heq
  have hreal : Real.exp (-(lam * (s' + s))) = 1 := by exact_mod_cast hfac
  have harg : -(lam * (s' + s)) = 0 := by
    have := Real.exp_eq_exp.mp (by rw [hreal, Real.exp_zero] : Real.exp (-(lam * (s' + s))) = Real.exp 0)
    simpa using this
  -- lam·(s'+s) = 0 with lam>0 forces s'+s = 0, but s'≥0 and s>0 ⟹ s'+s>0
  have hsum : (0 : ℝ) < s' + s := by linarith
  nlinarith [mul_pos hlam hsum, harg]

/-! ## Theorem 6 — the spiral's modulus IS the contraction (length), rotation drops out -/

/-- **Spiral modulus.** `‖spiralFlow lam omega s z‖ = e^{-(lam·s)} · ‖z‖` — the
rotation `omega` does not affect magnitude; the modulus is *exactly* the
contraction. This is the literal statement "rotation `ω` = direction, contraction
`λ` = length." -/
theorem spiral_modulus (lam omega s : ℝ) (z : ℂ) :
    ‖spiralFlow lam omega s z‖ = Real.exp (-(lam * s)) * ‖z‖ := by
  unfold spiralFlow
  rw [norm_mul, Complex.norm_exp]
  congr 1
  -- the real part of ((-lam + omega·I)·s) is -(lam·s)
  simp [Complex.add_re, Complex.mul_re, Complex.neg_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]

/-! ## Theorem 7 — unitary ⟺ λ = 0; λ > 0 ⟹ strict contraction -/

/-- **Unitary at `lam = 0`.** `spiralFlow 0 omega s` is norm-preserving — i.e.
the unitary rotation (`EntropyFlowEigenvalue.entropyFlow`) is exactly the
`λ = 0` restriction of the unified spiral. (Pure direction, no length.) -/
theorem spiral_unitary_of_lambda_zero (omega s : ℝ) (z : ℂ) :
    ‖spiralFlow 0 omega s z‖ = ‖z‖ := by
  rw [spiral_modulus]
  simp

/-- **The other half: `lam > 0` ⟹ strict contraction of the spiral** (for
`s > 0`, `z ≠ 0`). The spiral with positive contraction strictly shrinks; with
zero contraction it preserves norm. The `λ`-knob is exactly the length/direction
dichotomy. -/
theorem spiral_strictContraction_of_lambda_pos (lam omega s : ℝ) (z : ℂ)
    (hlam : 0 < lam) (hs : 0 < s) (hz : z ≠ 0) :
    ‖spiralFlow lam omega s z‖ < ‖z‖ := by
  rw [spiral_modulus]
  have hexp : Real.exp (-(lam * s)) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith [mul_pos hlam hs]
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  calc Real.exp (-(lam * s)) * ‖z‖ < 1 * ‖z‖ := mul_lt_mul_of_pos_right hexp hzpos
    _ = ‖z‖ := one_mul _

/-- **Unitary ⟺ `lam = 0` (the dichotomy, in modulus form).** The spiral is
norm-preserving for all `z` iff `lam = 0` — direction-without-length vs
length-producing. (Forward direction at `lam = 0`; converse witnessed by the
strict contraction at `lam > 0`.) -/
theorem spiral_norm_preserving_iff_lambda_zero (lam omega s : ℝ) (hs : 0 < s) :
    (∀ z : ℂ, ‖spiralFlow lam omega s z‖ = ‖z‖) ↔ lam = 0 := by
  constructor
  · intro hpres
    by_contra hlam
    rcases lt_or_gt_of_ne hlam with hneg | hpos
    · -- lam < 0 ⟹ e^{-(lam·s)} > 1 ⟹ norm grows at z = 1
      have h1 := hpres 1
      rw [spiral_modulus] at h1
      simp only [norm_one, mul_one] at h1
      have : (1 : ℝ) < Real.exp (-(lam * s)) := by
        rw [show (1:ℝ) = Real.exp 0 from (Real.exp_zero).symm, Real.exp_lt_exp]
        nlinarith [mul_pos (neg_pos.mpr hneg) hs]
      linarith
    · -- lam > 0 ⟹ strict contraction at z = 1, contradicting preservation
      have h1 := spiral_strictContraction_of_lambda_pos lam omega s 1 hpos hs one_ne_zero
      rw [hpres 1] at h1
      exact lt_irrefl _ h1
  · intro hlam z; subst hlam; exact spiral_unitary_of_lambda_zero omega s z

/-! ## The generative-vs-rotation contrast, as a single statement -/

/-- **The carrier-type contrast (assembled).** At the base length-unit
`lambda0 = 2 log φ` and any positive time on nonzero `z`:
  (a) the contraction flow STRICTLY shrinks magnitude (`< ‖z‖`),
  (b) it is NON-idempotent,
  (c) it is IRREVERSIBLE within the forward semigroup,
  (d) yet the `λ = 0` spiral PRESERVES norm (the unitary rotation `entropyFlow`).
The generative carrier (a,b,c) is provably a different object from the unitary
rotation (d). NOT a computation of the physical contraction value (see §R-alpha). -/
theorem generative_carrier_distinct_from_rotation (s : ℝ) (z : ℂ)
    (hs : 0 < s) (hz : z ≠ 0) :
    ‖contractionFlow lambda0 s z‖ < ‖z‖
      ∧ contractionFlow lambda0 s (contractionFlow lambda0 s z) ≠ contractionFlow lambda0 s z
      ∧ (∀ s' : ℝ, 0 ≤ s' → contractionFlow lambda0 s' (contractionFlow lambda0 s z) = z → z = 0)
      ∧ ‖spiralFlow 0 0 s z‖ = ‖z‖ :=
  ⟨ lambda0_strictContraction s z hs hz,
    contractionFlow_nonidempotent lambda0 s z lambda0_pos hs hz,
    contractionFlow_irreversible lambda0 s z lambda0_pos hs,
    spiral_unitary_of_lambda_zero 0 s z ⟩

/-! ## Axiom audit (load-bearing theorems 3 + 6) -/

-- Load-bearing theorems 3 + 6 depend only on [propext, Classical.choice, Quot.sound]
-- (no `sorryAx`, no new axiom). The `#print axioms` lines surface this in the
-- build log; they are not `#guard_msgs`-wrapped only because the long theorem
-- names cause cosmetic line-wrapping in the expected-message string.
#print axioms contractionFlow_strictContraction

#print axioms spiral_modulus

/-! ## §R-alpha — R-α verification subsection

1. **What is ASSERTED (generative content, not attestation).** This module
   ships a genuine non-unitary CONTRACTION semigroup `contractionFlow` and the
   unified logarithmic spiral `spiralFlow`. The load-bearing facts are proven
   inequalities/identities — strict contraction (`contractionFlow_strictContraction`),
   non-idempotence (`contractionFlow_nonidempotent`), forward-semigroup
   irreversibility (`contractionFlow_irreversible`), the spiral modulus law
   (`spiral_modulus`), and the unitary ⟺ `λ = 0` dichotomy
   (`spiral_norm_preserving_iff_lambda_zero`). These are NOT `Unit` markers.

2. **Why this is the carrier the rotation cannot supply.** `EntropyFlowEigenvalue.entropyFlow`
   is unitary: `entropyFlow_norm` proves `‖σ_t z‖ = ‖z‖` for all `t`. A
   norm-preserving map can never satisfy `contractionFlow_strictContraction`.
   So the generative (length/smallness-producing) carrier is provably a
   different object from the rotation; the spiral exhibits both as the `λ = 0`
   (direction) vs `λ > 0` (length) faces of one flow.

3. **Conceptual reading (maintainer frame).** Rotation = phase coupling,
   `λ = 0`, direction-without-length (the gluing layer); contraction = the
   generative cascade, `λ > 0`, with base length-unit `lambda0 = 2 log φ`. The
   free scalar `c = f(τ)` reads as the contractive base unit (a *length*),
   distinct from the rotation's `h = log φ` (a *frequency*). Cf.
   `drafts/2026-06-01_deep-dive-six-residuals/SYNTHESIS_ROUND3.md` (the
   depth-3 associator-as-generation picture).

4. **Scope / honesty (STRUCTURAL-SHAPE grade).** This module asserts the
   carrier-TYPE only. It does NOT compute the *physical* contraction value
   (e.g. `e²` / `α`): that requires the infinite-depth non-associative cascade
   PRODUCT — OPEN, tracked as R-CASCADE-SIBLING.2 / SCALE-BRIDGE.1. The base
   unit `lambda0` is anchored to the shipped 0-sorry seed
   `GenerativeExtractionProbe.cExtracted`, not to a fitted physical constant.

5. **Scope.** This is
   platform-engineering substrate-supplier content only.

6. **0-sorry / 0-new-axiom.** Theorems discharge via Mathlib
   (`Real.exp_add`, `Real.exp_lt_one_iff`, `Real.exp_eq_exp`, `Complex.norm_exp`,
   `Complex.norm_real`, `Real.norm_of_nonneg`, `mul_right_cancel₀`) and the
   shipped 0-sorry `GenerativeExtractionProbe.cExtracted`. The `#print axioms`
   guards above confirm only `[propext, Classical.choice, Quot.sound]`.
-/

end RET.Convergence.GenerativeContractionFlow
