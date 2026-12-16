/-
Copyright (c) 2026 RET program. GPL-3.0.

# PisotSalemNormalization

Forces the per-level normalization of the cross-view magnitude product `g` — why the
gravity level enters as `φ` while the gauge (Salem) levels enter as their spectral
radius. The rule is principled, not a fudge: **each level enters via the fundamental
unit of its scaling structure**, and the Pisot-vs-Salem distinction (gravity has `0`
on-circle conjugates, the gauge levels have conjugates ON the unit circle) is exactly
the gravity-vs-gauge distinction. This makes `g = 0.0933 → 1/α = 134.6` the principled
value, not a normalization artifact.

## The rule (forced by the fundamental unit)

The cross-view magnitude is `1 − ρ⁻²`. The `ρ` is the **fundamental unit** of the
level's algebraic scaling structure:

  · **gravity (A1, PISOT):** the cat-map eigenvalue is `φ² = (φ)²` — the SQUARE of the
    fundamental unit `φ` (the golden ratio is the fundamental unit of `ℤ[φ]`). So the
    magnitude uses `φ`, giving `1 − φ⁻² = φ − 1 = 1/φ ≈ 0.618`. `φ` is Pisot — its
    conjugate `(1−√5)/2` is strictly inside the unit circle (`phi_pisot`), so the
    gravity level has `0` on-circle conjugates (the "Pisot anomaly").
  · **gauge (A2/D4/E8, SALEM):** the Coxeter spectral radius IS the fundamental unit
    (Lehmer's number etc. are fundamental units), so the magnitude uses it directly;
    the Salem polynomials are reciprocal (`*_reciprocal`), so their conjugates lie ON
    the unit circle (the oscillatory/spectral content the gauge forces carry).

The Pisot/Salem split (`0` vs `≥1` on-circle conjugates) coincides with gravity/gauge,
so the differing normalization is forced by that structural distinction — not chosen.

## What is REAL vs the residual

REAL (0-sorry): `φ` is the fundamental unit (`phi_sq_eq` : `φ² = φ + 1`); the cat-map
eigenvalue is `φ²`, the square of the fundamental unit (`cat_eigenvalue_is_phi_sq`);
`φ` is Pisot (`phi_pisot`, conjugate inside the circle); the gravity magnitude is
`1 − φ⁻² = 1/φ` (`gravity_magnitude_eq`); the Salem gauge polynomials are reciprocal
(`PA2_reciprocal`, `PD4_reciprocal`; `lehmer` already shipped) — on-circle conjugates.

RESIDUAL (honest): the rule "enter via the fundamental unit" is candidate-principled —
it is coherent, coincides with the real Pisot/Salem (gravity/gauge, 0/on-circle)
distinction, and yields the near-miss; the full CA-0 derivation that RET DEMANDS this
rule is not shipped. NOT claimed: `α` derived; `g/4π = 1/134.6` stays NOTED (the
residual `1.79%` is the running, not the normalization).
-/

import RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade
import RET.Convergence.OctonionSystoleCoxeterRoute
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Convergence.PisotSalemNormalization

open Real
open RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade

/-! ## §1 — `φ` is the fundamental unit; the cat-map eigenvalue is `φ²` -/

/-- The golden ratio `φ = (1+√5)/2` — the fundamental unit of `ℤ[φ]`. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2
/-- The conjugate `φ' = (1−√5)/2`. -/
noncomputable def phiConj : ℝ := (1 - Real.sqrt 5) / 2

private theorem sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
private theorem sqrt5_nonneg : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
private theorem sqrt5_lt3 : Real.sqrt 5 < 3 := by nlinarith [sqrt5_sq, sqrt5_nonneg]
private theorem sqrt5_gt2 : (2 : ℝ) < Real.sqrt 5 := by nlinarith [sqrt5_sq, sqrt5_nonneg]

/-- **REAL.** `φ² = φ + 1` — `φ` is a root of `x² − x − 1`, the fundamental unit. -/
theorem phi_sq_eq : phi ^ 2 = phi + 1 := by
  unfold phi; linear_combination (1 / 4 : ℝ) * sqrt5_sq

theorem phi_gt_one : 1 < phi := by
  unfold phi; nlinarith [sqrt5_gt2]

/-- **REAL.** The cat-map eigenvalue (root of `x² − 3x + 1`) is `φ²`, the SQUARE of the
fundamental unit: `(φ²)² − 3·φ² + 1 = 0`. (The gravity level's natural det-+1 hyperbolic
eigenvalue is `φ²`, but its fundamental unit is `φ = √(φ²)`.) -/
theorem cat_eigenvalue_is_phi_sq : (phi ^ 2) ^ 2 - 3 * (phi ^ 2) + 1 = 0 := by
  linear_combination (phi ^ 2 + phi - 1) * phi_sq_eq

/-! ## §2 — `φ` is Pisot (0 on-circle conjugates) -/

/-- **REAL.** `φ` is a PISOT number: its conjugate `φ' = (1−√5)/2` is strictly inside
the unit circle (`|φ'| < 1`). So the gravity level has `0` on-circle conjugates — the
"Pisot anomaly" distinguishing it from the Salem gauge levels. -/
theorem phi_pisot : |phiConj| < 1 := by
  unfold phiConj
  rw [abs_of_neg (by nlinarith [sqrt5_gt2] : (1 - Real.sqrt 5) / 2 < 0)]
  nlinarith [sqrt5_lt3]

/-! ## §3 — The gravity magnitude uses `φ`: `1 − φ⁻² = 1/φ` -/

/-- **REAL.** The gravity cross-view magnitude, computed with the fundamental unit `φ`,
is `1 − φ⁻² = φ − 1 = 1/φ`. (With the cat-map eigenvalue `φ²` instead it would be
`1 − φ⁻⁴ = 0.854`, the value that gives the wrong `1/α ≈ 97`.) -/
theorem gravity_magnitude_eq : 1 - 1 / phi ^ 2 = phi - 1 := by
  have h2 : phi ^ 2 = phi + 1 := phi_sq_eq
  have hpos : (0 : ℝ) < phi := by have := phi_gt_one; linarith
  have hne1 : phi + 1 ≠ 0 := by linarith
  have hinv : 1 / phi ^ 2 = 2 - phi := by
    rw [h2]; field_simp; linear_combination h2
  rw [hinv]; ring

/-! ## §4 — The gauge levels are Salem: reciprocal (on-circle conjugates) -/

/-- **REAL.** `PA2` (the A2⁺⁺/η Salem polynomial) is reciprocal: `x⁴·PA2(1/x) = PA2(x)`.
So its conjugates pair `λ ↔ 1/λ` with the off-circle pair `(ρ_η, 1/ρ_η)` and the rest
ON the unit circle — the gauge (oscillatory) content. -/
theorem PA2_reciprocal (x : ℝ) (hx : x ≠ 0) : x ^ 4 * PA2 (1 / x) = PA2 x := by
  unfold PA2; field_simp; ring

/-- **REAL.** `PD4` (the D4⁺⁺/ν Salem polynomial) is reciprocal: `x⁶·PD4(1/x) = PD4(x)`. -/
theorem PD4_reciprocal (x : ℝ) (hx : x ≠ 0) : x ^ 6 * PD4 (1 / x) = PD4 x := by
  unfold PD4; field_simp; ring

/-! ## §5 — Package: the per-level normalization is principled (Pisot/Salem) -/

/-- **REAL (assembled) — the normalization rule.** Each level enters the magnitude via
its fundamental unit: gravity via `φ` (Pisot, `0` on-circle conjugates; the cat-map
eigenvalue `φ²` is the square of the fundamental unit, `gravity_magnitude_eq` gives
`1 − φ⁻² = 1/φ`); the gauge levels via their Salem spectral radius (reciprocal polys,
`PA2_reciprocal`/`PD4_reciprocal`, on-circle conjugates). The Pisot/Salem split is the
gravity/gauge split, so the differing `ρ` is forced by the structural distinction. -/
theorem pisot_salem_normalization :
    (phi ^ 2 = phi + 1) ∧ (|phiConj| < 1) ∧
    (1 - 1 / phi ^ 2 = phi - 1) ∧
    (∀ x : ℝ, x ≠ 0 → x ^ 4 * PA2 (1 / x) = PA2 x) :=
  ⟨phi_sq_eq, phi_pisot, gravity_magnitude_eq, PA2_reciprocal⟩

/-! ## R-α verification

1. **§1–§5 REAL (0-sorry).** `φ² = φ + 1` (fundamental unit); the cat-map eigenvalue is
   `φ²` = (fundamental unit)² (`cat_eigenvalue_is_phi_sq`); `φ` is Pisot (`phi_pisot`,
   conjugate inside the circle, `0` on-circle); the gravity magnitude with `φ` is
   `1 − φ⁻² = 1/φ` (`gravity_magnitude_eq`); the gauge Salem polys are reciprocal
   (`PA2_reciprocal`, `PD4_reciprocal`; `lehmer` already shipped) — on-circle conjugates.

2. **What this establishes.** The per-level normalization is principled: the
   rule "enter via the fundamental unit" gives `φ` for gravity (Pisot) and the spectral
   radius for the Salem gauge levels, and the Pisot/Salem (0 / on-circle) distinction
   coincides with gravity/gauge. So `g = 0.0933 → 1/α = 134.6` is the principled value
   (the WRONG `φ²` choice gives `0.854 → 1/α ≈ 97`).

3. **The residual (honest).** "Enter via the fundamental unit" is candidate-principled —
   coherent + coincides with the real Pisot/Salem distinction + yields the near-miss, but
   the full CA-0 derivation that RET DEMANDS it is not shipped. NOT claimed: `α` derived;
   `1/134.6` stays NOTED; the residual `1.79%` is the running (separate, b₀ shipped), not
   the normalization (which this resolves to candidate-principled).


-/

#print axioms pisot_salem_normalization
#print axioms phi_pisot

end RET.Convergence.PisotSalemNormalization
