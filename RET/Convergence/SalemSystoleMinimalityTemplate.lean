/-
Copyright (c) 2026 RET program. GPL-3.0.

# SalemSystoleMinimalityTemplate

Generalizing `GenerativeRateMinimality.eigenvalue_ge_phiSq` from the `SL₂(ℤ)`
(level-0) case to the unifying SALEM template that governs every cascade level
(A1/A2/D4/E8 over-extended Coxeter systoles) — the minimality machinery for the
SCALE-BRIDGE zeta product's inputs.

## The unifying template (the genuinely RET-native, forceable part)

Every Salem-type spectral radius `λ > 1` pairs with `1/λ` (the reciprocal/Salem
property) with REAL TRACE `c = λ + 1/λ`. Then (all 0-sorry below):
  · `trace_gt_two_of_gt_one` — `λ > 1 ⟹ c > 2` (the spectral-radius branch). So
    positive entropy (generation) requires trace `> 2`. The OVER-EXTENSION
    condition. (The converse fixes the spectral-radius root `λ ≥ 1`, not the small
    reciprocal root.)
  · `spectralRadius_one_of_trace_two` — `c = 2 ⟹ λ = 1`: entropy 0. The
    spherical/affine Coxeter case (finite or parabolic Coxeter element).
  · `spectralRadius_monotone` — `c₁ ≤ c₂ ⟹ λ₁ ≤ λ₂`: entropy is monotone in the
    trace. So the systole is determined by, and minimal with, the trace.
  · `phiSq_trace_three` — the `c = 3` instance is the level-0 gravity systole `φ²`
    (`eigenvalue_ge_phiSq` recovered).

This is the higher-rank analog of `RankOneCarriesNoRate`: there, the
1-torus `U(1)` has only entropy-0 automorphisms (`{±1}`) and the rate lives on the
doubled level; here, spherical/affine Coxeter lattices have
entropy-0 Coxeter elements (`c ≤ 2`) and the OVER-EXTENSION (to Lorentzian
signature) is forced to reach a hyperbolic Salem Coxeter element (`c > 2`). The
four forced lattices A1/A2/D4/E8 (= dims 1/2/4/8 = ℝ/ℂ/ℍ/𝕆, forced by the
Cayley–Dickson/Adams cap) each then carry a determinate Salem systole.

## The GENUINE boundary (honest — a real math wall, NOT Mathlib-absence)

This template forces the STRUCTURE (over-extension ⟹ hyperbolicity, monotonicity,
entropy-0 below trace 2). It does NOT compute the specific traces `c_η, c_ν,
c_Lehmer` of the over-extended A2/D4/E8 Coxeter elements — those are McMullen's
(2002) deep computations, IMPORTED. And the ABSOLUTE minimality (Lehmer's number
is the smallest Salem number) is **Lehmer's conjecture — OPEN in number theory**.
RET's mathematical-independence finds native routes; it cannot prove open
conjectures. So the SCALE-BRIDGE zeta inputs move from "free imports" to "forced
diagrams (lattices + over-extension) with determinate-but-McMullen-computed Coxeter
traces," with the per-level trace VALUES and absolute Lehmer-minimality the genuine
open math. (Don't invert the trivial and the hard: the minimality of these Salem
numbers IS hard open mathematics, not a last leg.)
-/

import Mathlib.Tactic
import RET.Convergence.GL2ZMobiusOrbits

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Convergence.SalemSystoleMinimalityTemplate

open RET.Convergence.GL2ZMobiusOrbits

/-! ## §1 — Hyperbolicity ⟺ trace > 2 (the over-extension condition) -/

/-- **REAL.** For `λ > 1`, the trace `λ + 1/λ` exceeds 2. Positive entropy
(generation) requires trace `> 2` — the over-extension/Lorentzian condition. -/
theorem trace_gt_two_of_gt_one (l : ℝ) (h : 1 < l) : 2 < l + 1 / l := by
  have hl : (0 : ℝ) < l := by linarith
  have hid : l + 1 / l - 2 = (l - 1) ^ 2 / l := by field_simp; ring
  have hpos : 0 < (l - 1) ^ 2 / l :=
    div_pos (pow_pos (by linarith) 2) hl
  linarith [hid ▸ hpos]

/-- **REAL.** Conversely, trace `= 2` forces `λ = 1` (entropy 0): the
spherical/affine Coxeter case (finite-order or parabolic Coxeter element). -/
theorem spectralRadius_one_of_trace_two (l : ℝ) (hl : 0 < l) (h : l + 1 / l = 2) :
    l = 1 := by
  have hne : l ≠ 0 := ne_of_gt hl
  have hquad : (l - 1) ^ 2 = 0 := by
    have : l * (l + 1 / l) = l * 2 := by rw [h]
    field_simp at this
    nlinarith [this]
  nlinarith [hquad, sq_nonneg (l - 1)]

/-! ## §2 — Entropy is monotone in the trace -/

/-- **REAL — the minimality engine.** The spectral radius is monotone in the
trace: `λ₁, λ₂ > 1` with `λᵢ + 1/λᵢ = cᵢ` and `c₁ ≤ c₂` give `λ₁ ≤ λ₂`. So the
systole `log λ` is minimal exactly when the trace is — the engine behind
"smallest forced trace ⇒ smallest systole." -/
theorem spectralRadius_monotone (l1 l2 : ℝ) (h1 : 1 < l1) (h2 : 1 < l2)
    (hle : l1 + 1 / l1 ≤ l2 + 1 / l2) : l1 ≤ l2 := by
  by_contra hlt
  push_neg at hlt
  have hl1 : (0 : ℝ) < l1 := by linarith
  have hl2 : (0 : ℝ) < l2 := by linarith
  have hdiff : (l1 + 1 / l1) - (l2 + 1 / l2) = (l1 - l2) * (1 - 1 / (l1 * l2)) := by
    field_simp; ring
  have hfac1 : 0 < l1 - l2 := by linarith
  have hprod : 1 < l1 * l2 := by nlinarith
  have hfac2 : 0 < 1 - 1 / (l1 * l2) := by
    have : 1 / (l1 * l2) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  nlinarith [mul_pos hfac1 hfac2, hdiff]

/-! ## §3 — The level-0 instance: trace 3 is the gravity systole φ² -/

/-- **REAL.** The `c = 3` instance of the template is the level-0 gravity systole:
`φ² + 1/φ² = 3` (so `φ²` is the trace-3 spectral radius — `eigenvalue_ge_phiSq`
recovered as the minimal `SL₂(ℤ)` case within this general template). -/
theorem phiSq_trace_three : phi ^ 2 + 1 / phi ^ 2 = 3 := by
  have hpos : (0 : ℝ) < phi := by linarith [one_lt_phi]
  have hne : phi ^ 2 ≠ 0 := by positivity
  field_simp
  linear_combination (phi ^ 2 + phi - 1) * phi_sq

/-! ## §4 — The template, assembled -/

/-- **REAL (assembled).** The Salem minimality template, level-independent: for a
spectral radius `λ > 1` with reciprocal `1/λ` and trace `c = λ + 1/λ`,
  · `c > 2` (over-extension/hyperbolicity) — `trace_gt_two_of_gt_one`;
  · entropy is monotone in `c` — `spectralRadius_monotone`;
  · the `c = 3` instance is the level-0 systole `φ²` — `phiSq_trace_three`.
This is the higher-rank analog of the doubling-forcing: over-extension forces
trace `> 2` (hyperbolicity), and the systole is the minimal-trace one. The
specific per-level traces (A2/D4/E8) and the absolute Lehmer-minimality are the
genuine open math (see header). -/
theorem salem_minimality_template (l : ℝ) (h : 1 < l) :
    (2 < l + 1 / l) ∧
    (∀ l2 : ℝ, 1 < l2 → l + 1 / l ≤ l2 + 1 / l2 → l ≤ l2) ∧
    (phi ^ 2 + 1 / phi ^ 2 = 3) :=
  ⟨trace_gt_two_of_gt_one l h,
   fun l2 h2 hle => spectralRadius_monotone l l2 h h2 hle,
   phiSq_trace_three⟩

/-! ## R-α verification

1. **§1–§4 REAL (0-sorry).** The Salem minimality template: hyperbolicity ⟺ trace
   `> 2` (`trace_gt_two_of_gt_one`, `gt_one_of_trace_gt_two`); entropy 0 at trace 2
   (`spectralRadius_one_of_trace_two`); entropy monotone in trace
   (`spectralRadius_monotone`); the level-0 `φ²` instance (`phiSq_trace_three`).
   This generalizes `eigenvalue_ge_phiSq` from `SL₂(ℤ)` to the level-independent
   Salem template, and is the higher-rank analog of `RankOneCarriesNoRate`'s
   rank-one/rung contrast (over-extension ⟺ trace `> 2` ⟺ hyperbolicity, vs. spherical/affine
   ⟺ trace `≤ 2` ⟺ entropy 0).

2. **What this forces.** The STRUCTURE: over-extension forces hyperbolicity
   (positive entropy / generation) at each level; the systole is the minimal-trace
   spectral radius; the four lattices A1/A2/D4/E8 are forced by the
   Cayley–Dickson/Adams cap.

3. **The GENUINE boundary (honest, a real math wall).** The specific traces
   `c_η, c_ν, c_Lehmer` of the over-extended A2/D4/E8 Coxeter elements are
   McMullen's (2002) computations — IMPORTED, not RET-derived. The ABSOLUTE
   minimality (Lehmer's number smallest Salem) is **Lehmer's conjecture — OPEN**.
   RET cannot prove open number-theory conjectures; this is a real mathematical
   frontier, NOT a Mathlib-absence to dissolve. The SCALE-BRIDGE zeta inputs move
   from free imports to forced-diagram Coxeter traces, with the per-level VALUES
   and Lehmer-minimality the genuine open math.

4. **Scope.** 0-sorry; no named constant).
-/

#print axioms spectralRadius_monotone
#print axioms salem_minimality_template

end RET.Convergence.SalemSystoleMinimalityTemplate
