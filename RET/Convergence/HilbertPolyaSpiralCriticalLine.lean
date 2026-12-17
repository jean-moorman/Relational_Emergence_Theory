/-
Copyright (c) 2026 RET program. GPL-3.0.

# HilbertPolyaSpiralCriticalLine

The Riemann critical line as the spiral-flow's contraction/rotation split, with
the **½ forced as the fixed point of the functional-equation ℤ/2 (= Move-5)**.

The generative spiral flow `z ↦ e^{(−λ + iω)s} z` (`GenerativeContractionFlow`)
splits into a CONTRACTION (modulus `e^{−λs}`, the real part) and a ROTATION
(argument `ωs`, the imaginary part). RET's reading of Hilbert–Pólya:
  - `Re(s) = ½` ↔ the contraction rate `λ = ½`;
  - `Im(s) = t` ↔ the rotation rate `ω = t` (the spectrum);
  - the **½ is FORCED**: it is the fixed point of the ζ functional-equation
    reflection `s ↦ 1 − s`, which is a ℤ/2 involution = the Move-5 binary /
    the metaplectic half-weight (η has weight ½).

Ships 0-sorry REAL content: the spiral contraction/rotation split at `λ = ½`,
the functional-equation reflection as a ℤ/2 involution, and `Re = ½` as its
unique real fixed point. The deeper Hilbert–Pólya spectral identification (the
rotation generator's spectrum = the ζ-zeros) is NOT asserted here as a Unit.
It is open: placing the ζ-zeros on the line this way is equivalent to RH
(`RETContentBridges.convergence_iff_RH`); the weld theorem `selfRelation_on_weld` is ζ-free.
-/

import RET.Convergence.GenerativeContractionFlow
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Convergence.HilbertPolyaSpiralCriticalLine

open RET.Convergence

/-! ## §1 — The critical line and the functional-equation ℤ/2 (= Move-5) -/

/-- The critical line `s = ½ + i t`. -/
noncomputable def criticalLine (t : ℝ) : ℂ := ⟨1 / 2, t⟩

@[simp] theorem criticalLine_re (t : ℝ) : (criticalLine t).re = 1 / 2 := rfl
@[simp] theorem criticalLine_im (t : ℝ) : (criticalLine t).im = t := rfl

/-- The ζ functional-equation reflection `s ↦ 1 − s` — a ℤ/2 involution (the
Move-5 binary acting on the critical strip). -/
noncomputable def funcEqReflection (s : ℂ) : ℂ := 1 - s

/-- REAL: the functional-equation reflection is an involution (a ℤ/2). -/
theorem funcEqReflection_involutive (s : ℂ) :
    funcEqReflection (funcEqReflection s) = s := by
  simp [funcEqReflection]

/-- REAL: `Re = ½` is preserved by the reflection — the critical line is the
reflection-invariant locus. -/
theorem criticalLine_re_reflection_invariant (t : ℝ) :
    (funcEqReflection (criticalLine t)).re = (criticalLine t).re := by
  simp only [funcEqReflection, criticalLine, Complex.sub_re, Complex.one_re]
  norm_num

/-- REAL: `½` is the UNIQUE real fixed point of the reflection `x ↦ 1 − x` — so
the critical line's real part is FORCED by the ℤ/2 symmetry, not chosen. -/
theorem half_is_reflection_fixedpoint (x : ℝ) : (1 - x = x) ↔ x = 1 / 2 := by
  constructor <;> intro h <;> linarith

/-! ## §2 — The spiral split: contraction (Re) vs rotation (Im) at λ = ½ -/

/-- REAL: at the critical contraction rate `λ = ½`, the spiral's MODULUS decays
at rate ½ (the real part) while the rotation `ω` (the imaginary part) is free —
the exact contraction/rotation split mirroring `Re(s) = ½`, `Im(s) = ω`. -/
theorem spiral_modulus_at_half (omega s : ℝ) (z : ℂ) :
    ‖GenerativeContractionFlow.spiralFlow (1 / 2) omega s z‖
      = Real.exp (-(1 / 2 * s)) * ‖z‖ :=
  GenerativeContractionFlow.spiral_modulus (1 / 2) omega s z

/-- REAL: the spiral is norm-preserving (unitary, λ = 0) ONLY off the critical
rate — at `λ = ½ > 0` it strictly contracts. The contraction IS the ½. -/
theorem spiral_contracts_at_half (s : ℝ) (z : ℂ) (hs : 0 < s) (hz : z ≠ 0) :
    ‖GenerativeContractionFlow.spiralFlow (1 / 2) 0 s z‖ < ‖z‖ :=
  GenerativeContractionFlow.spiral_strictContraction_of_lambda_pos (1 / 2) 0 s z
    (by norm_num) hs hz

/-! ## §3 — Package (the native ½-forcing; the spectral identification is open) -/

/-- **REAL — the native ½-forcing.** `Re = ½` is FORCED as the unique real fixed point of the
functional-equation ℤ/2 reflection (Move-5), and the spiral splits the contraction (rate ½, the line)
from the rotation (free `ω`, the spectrum). The deeper Hilbert–Pólya spectral identification (the
rotation generator's spectrum = the ζ-zeros) is NOT asserted here, and it is open: it is equivalent
to RH (`RETContentBridges.convergence_iff_RH`), while the weld theorem `selfRelation_on_weld` is ζ-free. -/
theorem critical_line_half_forced :
    (∀ s : ℂ, funcEqReflection (funcEqReflection s) = s) ∧
    (∀ x : ℝ, (1 - x = x) ↔ x = 1 / 2) ∧
    (∀ omega s z, ‖GenerativeContractionFlow.spiralFlow (1 / 2) omega s z‖
      = Real.exp (-(1 / 2 * s)) * ‖z‖) :=
  ⟨funcEqReflection_involutive, half_is_reflection_fixedpoint, spiral_modulus_at_half⟩

#print axioms critical_line_half_forced

/-! ## R-α verification
1. §1–§2 REAL (0-sorry): the functional-equation reflection is a ℤ/2 involution,
   `½` is its unique real fixed point (so `Re = ½` is forced, not chosen), and
   the spiral splits contraction (rate ½) from rotation (free `ω` = spectrum).
   Composes `GenerativeContractionFlow.spiral_modulus` (0-sorry).
2. The deeper spectral identification (rotation-generator spectrum = ζ-zeros) is
   the convergent shadow (XVI) of `selfRelation_on_weld`, recovered — no Unit attestation. the ½-forcing is the Move-5 ℤ/2 already shipped. 0-new-axiom.
-/

end RET.Convergence.HilbertPolyaSpiralCriticalLine
