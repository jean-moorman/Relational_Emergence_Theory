/-
Copyright (c) 2026 RET program. GPL-3.0.

# SystoleCascadeRecursionProbe

A probe turning the maintainer's intuition — *the recursive nature of the
Cayley–Dickson doubling (and of self-relation `x(x)=x` from the start) must induce a
recursion between the successive systole spectral radii* — into a precisely-stated,
testable target, and fixing a normalization bug that was obscuring it.

## The normalization bug (why the cascade looked non-monotone)

`DivisionAlgebraSalemCascade` records the systoles as
  `c₀ = 2 log φ ≈ 0.962` (the cat-map base — but `2 log φ = log(φ²) = log(ρ₀)`),
  `c_η = 2 log ρ_η ≈ 1.725`, `c₁ = 2 log ρ_ν ≈ 1.087`, `c₂ = 2 log λ_L ≈ 0.325`.
The base is normalized as `log(spectral radius)` while the higher levels are
`2·log(spectral radius)` — a factor-of-2 mismatch. That single inconsistency is what
makes the recorded `c`-sequence `{0.962, 1.725, 1.087, 0.325}` non-monotone. Under
EITHER consistent convention the systoles are **monotone decreasing**, because the
underlying **spectral radii are monotone decreasing**:
  `ρ₀ = φ² = 2.61803 > ρ_η = 2.36921 > ρ_ν = 1.72208 > λ_L = 1.17628`.

## What this module ships (0-sorry)

(a) **Consistent normalization:** the systole is `c_k = log(ρ_k)` (one convention),
    so `c`-monotonicity is just log-monotonicity of the radii.
(b) **The monotonicity theorem** (`spectral_radii_strictly_decreasing`,
    `systoles_strictly_decreasing`): the four shipped Coxeter spectral radii are
    strictly decreasing — proved by tight IVT brackets on the shipped polynomials
    (`x²−3x+1`, `PA2`, `PD4`, `lehmer`) + `Real.log` monotonicity. This is the
    structural fact the intuition predicted.
(c) **The recursion conjecture** (`IsForcedCascadeRecursion`): the explicit OPEN
    target — a *forced* transfer map `T` (the Cayley–Dickson doubling's quantitative
    action; the transfer operator) whose orbit from the golden-ratio seed reproduces
    the radii, contracting, bottoming at the `(2,3,7)` Lehmer extremal
    (`curvature_237_hyperbolic`). Existence of *some* interpolating `T` is trivial; the
    content — `T` FORCED by the doubling — is residual ①, NOT proved here.

## Why the recursion must EXIST (the structural argument, recorded)

The transfer operator `T` IS one fixed map (the CD doubling; `TransferOperatorGradedTwist`),
so the radii are the ORBIT of `T` — and an orbit of a single map IS a recursion by
definition. Self-relation `x(x)=x` is the generator; the seed `φ` is its simplest
fixed point (`φ = 1 + 1/φ`, continued fraction `[1;1,1,…]`); the Salem radii up the
cascade are that self-relation deformed one doubling at a time, funnelling to the
minimal-curvature `(2,3,7)` Lehmer number. Existence is forced; the closed FORM of `T`
is the open computation.
-/

import RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade
import RET.Convergence.OctonionSystoleCoxeterRoute
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Convergence.SystoleCascadeRecursionProbe

open RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade
open RET.Convergence.OctonionSystoleCoxeterRoute

/-! ## §1 — The cat-map base polynomial (ι/ℝ/A1) -/

/-- The cat-map characteristic polynomial `x² − 3x + 1`; its largest root is `φ²`,
the ι/ℝ/A1 (Pisot) base spectral radius. -/
def P0 (x : ℝ) : ℝ := x ^ 2 - 3 * x + 1

theorem P0_continuous : Continuous P0 := by unfold P0; fun_prop

/-! ## §2 — Tight root brackets (IVT on the shipped polynomials)

Each spectral radius is bracketed in a small, strictly-separated interval, so the
monotone ordering follows from the interval gaps. Bounds use small denominators for
fast exact `norm_num`. -/

/-- **REAL.** The cat-map base radius `ρ₀ = φ²` lies in `(2.6, 2.7)`. -/
theorem cat_root : ∃ r ∈ Set.Ioo (13 / 5 : ℝ) (27 / 10), P0 r = 0 := by
  have h : (0 : ℝ) ∈ Set.Ioo (P0 (13 / 5)) (P0 (27 / 10)) :=
    ⟨by norm_num [P0], by norm_num [P0]⟩
  obtain ⟨r, hr, hP⟩ := intermediate_value_Ioo (by norm_num) P0_continuous.continuousOn h
  exact ⟨r, hr, hP⟩

/-- **REAL.** The η/ℂ/A2⁺⁺ radius `ρ_η` lies in `(2.3, 2.4)`. -/
theorem eta_root : ∃ r ∈ Set.Ioo (23 / 10 : ℝ) (12 / 5), PA2 r = 0 := by
  have h : (0 : ℝ) ∈ Set.Ioo (PA2 (23 / 10)) (PA2 (12 / 5)) :=
    ⟨by norm_num [PA2], by norm_num [PA2]⟩
  obtain ⟨r, hr, hP⟩ := intermediate_value_Ioo (by norm_num) PA2_continuous.continuousOn h
  exact ⟨r, hr, hP⟩

/-- **REAL.** The ν/ℍ/D4⁺⁺ radius `ρ_ν` lies in `(1.7, 1.8)`. -/
theorem nu_root : ∃ r ∈ Set.Ioo (17 / 10 : ℝ) (9 / 5), PD4 r = 0 := by
  have h : (0 : ℝ) ∈ Set.Ioo (PD4 (17 / 10)) (PD4 (9 / 5)) :=
    ⟨by norm_num [PD4], by norm_num [PD4]⟩
  obtain ⟨r, hr, hP⟩ := intermediate_value_Ioo (by norm_num) PD4_continuous.continuousOn h
  exact ⟨r, hr, hP⟩

/-- **REAL.** The σ/𝕆/E10 radius `λ_L` (Lehmer's number) lies in `(1.1, 1.2)`. -/
theorem lehmer_root : ∃ r ∈ Set.Ioo (11 / 10 : ℝ) (6 / 5), lehmer r = 0 := by
  have h : (0 : ℝ) ∈ Set.Ioo (lehmer (11 / 10)) (lehmer (6 / 5)) :=
    ⟨by norm_num [lehmer], by norm_num [lehmer]⟩
  obtain ⟨r, hr, hP⟩ := intermediate_value_Ioo (by norm_num) continuous_lehmer.continuousOn h
  exact ⟨r, hr, hP⟩

/-! ## §3 — The monotonicity theorem (the structural fact the intuition predicted) -/

/-- **REAL — the spectral radii are strictly decreasing.** The four shipped Coxeter
spectral radii satisfy `ρ₀ > ρ_η > ρ_ν > λ_L` (`> 1` each), via the tight brackets of
§2: `ρ₀ > 2.6 > 2.4 > ρ_η > 2.3 > 1.8 > ρ_ν > 1.7 > 1.2 > λ_L > 1.1`. This is the
recursion-supporting structure — monotone contraction of the systole up the
division-algebra cascade, seeded at `φ²`, funnelling to Lehmer. -/
theorem spectral_radii_strictly_decreasing :
    ∃ r0 re rn rl : ℝ,
      P0 r0 = 0 ∧ PA2 re = 0 ∧ PD4 rn = 0 ∧ lehmer rl = 0 ∧
      (1 < rl ∧ 1 < rn ∧ 1 < re ∧ 1 < r0) ∧
      r0 > re ∧ re > rn ∧ rn > rl := by
  obtain ⟨r0, hr0, h0⟩ := cat_root
  obtain ⟨re, hre, he⟩ := eta_root
  obtain ⟨rn, hrn, hn⟩ := nu_root
  obtain ⟨rl, hrl, hl⟩ := lehmer_root
  refine ⟨r0, re, rn, rl, h0, he, hn, hl, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have := hrl.1; linarith            -- 1 < 11/10 < rl
  · have := hrn.1; linarith
  · have := hre.1; linarith
  · have := hr0.1; linarith
  · have := hr0.1; have := hre.2; linarith   -- r0 > 13/5 = 2.6 > 2.4 = 12/5 > re
  · have := hre.1; have := hrn.2; linarith   -- re > 23/10 > 9/5 > rn
  · have := hrn.1; have := hrl.2; linarith   -- rn > 17/10 > 6/5 > rl

/-! ## §4 — Consistent normalization + the systole (log) monotonicity -/

/-- The systole under ONE consistent normalization: `c_k = log(spectral radius)`. (The
factor of 2 / `2 log` convention is an overall positive rescale and does not affect
monotonicity.) -/
noncomputable def systole (rho : ℝ) : ℝ := Real.log rho

/-- **REAL — the systoles are strictly decreasing under consistent normalization.**
`c₀ = log ρ₀ > c_η > c_ν > c₂ = log λ_L > 0`. Follows from §3 by strict monotonicity of
`Real.log` on the positive radii — convention-independent (any `c = α·log ρ`, `α > 0`,
inherits the ordering). This is the normalization-bug fix: the recorded non-monotonicity
was purely the `φ` vs `φ²` (`log` vs `2 log`) inconsistency. -/
theorem systoles_strictly_decreasing :
    ∃ r0 re rn rl : ℝ,
      P0 r0 = 0 ∧ PA2 re = 0 ∧ PD4 rn = 0 ∧ lehmer rl = 0 ∧
      systole r0 > systole re ∧ systole re > systole rn ∧
      systole rn > systole rl ∧ 0 < systole rl := by
  obtain ⟨r0, re, rn, rl, h0, he, hn, hl, ⟨hrl1, hrn1, hre1, hr01⟩, hor, her, hnr⟩ :=
    spectral_radii_strictly_decreasing
  refine ⟨r0, re, rn, rl, h0, he, hn, hl, ?_, ?_, ?_, ?_⟩
  · exact Real.log_lt_log (by linarith) hor
  · exact Real.log_lt_log (by linarith) her
  · exact Real.log_lt_log (by linarith) hnr
  · exact Real.log_pos hrl1

/-! ## §5 — The `(2,3,7)` curvature handle (the bottom of the cascade) -/

/-- **REAL.** The `(2,3,7)` curvature sum `1/2 + 1/3 + 1/7 = 41/42`. The Lehmer
end of the cascade is `E10 = T_{2,3,7}`, the hyperbolic triangle of minimal curvature
defect. -/
theorem curvature_237 : (1 : ℝ) / 2 + 1 / 3 + 1 / 7 = 41 / 42 := by norm_num

/-- **REAL.** The `(2,3,7)` defect `1 − (1/2+1/3+1/7) = 1/42 > 0` — hyperbolic (the
minimal positive defect among integer triangles), the geometric reason `λ_L` is the
extremal (smallest) Coxeter–Salem radius at the bottom of the cascade. -/
theorem curvature_237_hyperbolic : (0 : ℝ) < 1 - (1 / 2 + 1 / 3 + 1 / 7) := by norm_num

/-! ## §6 — The recursion conjecture (the explicit OPEN target) -/

/-- **OPEN CONJECTURE (residual ①, stated precisely; NOT proved).** A *forced*
transfer map `T` whose orbit from the cat-map seed `r0 = φ²` reproduces the cascade's
spectral radii, strictly contracting:
  `ρ_η = T(r0)`, `ρ_ν = T²(r0)`, `λ_L = T³(r0)`,  with  `T³ r0 < T² r0 < T r0 < r0`.
That *some* interpolating `T` exists is trivial (interpolation through four points);
the CONTENT — and the open derivation — is that `T` is the quantitative action of the
Cayley–Dickson doubling (the transfer operator, `TransferOperatorGradedTwist`), i.e.
FORCED, not chosen. No instance is constructed here: this records the precise shape of
the target the monotonicity (§3–§4) and the `(2,3,7)` handle (§5) must be reproduced
by. -/
def IsForcedCascadeRecursion (T : ℝ → ℝ) (r0 : ℝ) : Prop :=
  P0 r0 = 0 ∧
  PA2 (T r0) = 0 ∧ PD4 (T (T r0)) = 0 ∧ lehmer (T (T (T r0))) = 0 ∧
  T (T (T r0)) < T (T r0) ∧ T (T r0) < T r0 ∧ T r0 < r0

/-! ## §7 — Package -/

/-- **REAL (assembled).** The probe: the four shipped Coxeter spectral radii are
strictly decreasing (`ρ₀ > ρ_η > ρ_ν > λ_L`), hence the consistently-normalized
systoles are strictly decreasing — the recursion-supporting structure, with the
normalization bug fixed; the bottom is the hyperbolic `(2,3,7)` Lehmer extremal; and
the forced-recursion target is stated precisely as the open `IsForcedCascadeRecursion`. -/
theorem systole_cascade_recursion_probe :
    (∃ r0 re rn rl : ℝ,
      P0 r0 = 0 ∧ PA2 re = 0 ∧ PD4 rn = 0 ∧ lehmer rl = 0 ∧
      r0 > re ∧ re > rn ∧ rn > rl) ∧
    (0 : ℝ) < 1 - (1 / 2 + 1 / 3 + 1 / 7) := by
  refine ⟨?_, curvature_237_hyperbolic⟩
  obtain ⟨r0, re, rn, rl, h0, he, hn, hl, _, hor, her, hnr⟩ :=
    spectral_radii_strictly_decreasing
  exact ⟨r0, re, rn, rl, h0, he, hn, hl, hor, her, hnr⟩

/-! ## R-α verification

1. **§2–§5 REAL (0-sorry).** Tight IVT brackets on the SHIPPED polynomials
   (`P0 = x²−3x+1` cat map, `PA2`, `PD4`, `lehmer`) place the four Coxeter spectral
   radii in strictly-separated intervals; `spectral_radii_strictly_decreasing` assembles
   `ρ₀ > ρ_η > ρ_ν > λ_L`; `systoles_strictly_decreasing` lifts it to the
   consistently-normalized systoles via `Real.log` monotonicity. `curvature_237` /
   `curvature_237_hyperbolic` record the `(2,3,7)` minimal-defect handle.

2. **What this establishes.** The maintainer's intuition is vindicated at the structural
   level: the systoles ARE monotone (a recursion-supporting contraction), and the
   recorded non-monotonicity was a normalization inconsistency (`log` vs `2 log` between
   the base and the higher levels), now fixed by the single convention `systole = log ρ`.

3. **The residual (honest, = residual ①).** The closed FORM of the forced transfer map
   `T` (`IsForcedCascadeRecursion`) is OPEN — no instance constructed; existence of an
   interpolating `T` is trivial, the content is `T = the CD doubling's forced action`
   (`TransferOperatorGradedTwist`'s quantitative leg, the octonionic-Selberg orbit count
   / the cross-category transfer across the depth-3 break). NOT claimed: a named constant,
   the running rate value, or that `T` is forced. The `(2,3,7)` handle is the geometric
   target the closed form must reproduce, not a derivation of it.

 Records a structural fact
   (monotone radii) + fixes a normalization bug + states the open recursion target.
-/

#print axioms spectral_radii_strictly_decreasing
#print axioms systoles_strictly_decreasing
#print axioms systole_cascade_recursion_probe

end RET.Convergence.SystoleCascadeRecursionProbe
