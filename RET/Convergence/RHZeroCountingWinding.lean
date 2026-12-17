/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHZeroCountingWinding

**The N(T) pillar of the explicit-formula assembly — the argument principle as phase-circle
holonomy/winding.**

The Riemann–von Mangoldt count `N(T)` (zeros of `ζ` up to height `T`) is, structurally, NOT a
density estimate: it is the **argument principle** — the number of zeros enclosed by a contour equals
the **winding number** of the function's phase around it, `(1/2π)·Δarg`. RET reads this winding as the
**holonomy of the phase circle** `ℝ → U(1)` (`PhaseHolonomyDefect`): the lift of `arg` along the
universal cover, advancing by the integer = zero count.

This module ships that structural core natively (0-sorry):

  * **`isPhaseLift_mul` / `winding_add`** — the algebraic heart of the argument principle: a phase
    lift of a PRODUCT is the SUM of phase lifts, so the **winding is additive**. This is *why* `N(T)`
    splits into a main term plus `S(T)`.
  * **`endpoint_holonomy_eq`** — the winding IS the `PhaseHolonomyDefect` holonomy:
    `exp(i·Δphase) = holonomyDefect (winding)`; and the loop closes iff the winding is an integer
    (`holonomy_trivial_iff_winding_int`), the integer being the zero count.
  * **`isPhaseLift_completedZeta`** — applied to the genuine Mathlib factorization
    `Λ = Γ_ℝ·ζ` (`completedZeta_eq_Gammaℝ_mul`): the phase of the completed zeta splits as
    **(archimedean Γ_ℝ phase) + (ζ phase)**, hence `winding_Λ = winding_{Γ_ℝ} + winding_ζ`. The
    archimedean term is the **Riemann–Siegel main term** `(T/2π)log(T/2π) − T/2π`; the `ζ` term is
    `π·S(T)`.

Two residuals are NAMED, not fabricated (both Mathlib-absent, both the Γ-vertical family):
  1. the contour formula `winding_Λ(box) = #zeros` (the analytic argument principle — no winding
     number / argument principle exists in mathlib4 HEAD);
  2. the **Stirling asymptotic of the archimedean phase** `arg Γ_ℝ(σ+iT) ~ (T/2)log(T/2π) − T/2`
     (the Riemann–Siegel theta) — complex Stirling on verticals, the same content
     `RHGammaVerticalDecay` had to build elementarily.

## REAL vs RESIDUAL (honest grade)

REAL (0-sorry, new): `isPhaseLift_mul`, `winding_add`, `endpoint_holonomy_eq`,
`holonomy_trivial_iff_winding_int`, `completedZeta_eq_Gammaℝ_mul`, `isPhaseLift_completedZeta`,
`winding_completedZeta_split` (the N(T) main-term/`S(T)` split as winding additivity). RESIDUAL
(named, not `sorry`): the contour formula `winding = #zeros`; the Stirling asymptotic of the
archimedean phase. This is the zero-counting (N(T)) machine — ζ-shadow analytic (XVI). It does not bear on RH, which is
open (the weld theorem `selfRelation_on_weld` is ζ-free).
-/

import RET.Convergence.PhaseHolonomyDefect
import RET.Convergence.RHGaussianMellin
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHZeroCountingWinding

open Real Complex

/-! ## Phase lifts and winding (the argument principle's algebraic heart) -/

/-- A continuous real `L` is a **phase lift** of `f : ℝ → ℂ` if `f t = ‖f t‖ · e^{i L t}`.
`L/(2π)` is the lift of `arg f` along the universal cover `ℝ → U(1)`. -/
def IsPhaseLift (f : ℝ → ℂ) (L : ℝ → ℝ) : Prop :=
  Continuous L ∧ ∀ t : ℝ, f t = (‖f t‖ : ℂ) * Complex.exp (Complex.I * (L t : ℂ))

/-- The **winding** (net phase change `/2π`) of a lift over `[0,T]` — the argument-principle
zero-count contributed along the contour. -/
noncomputable def winding (L : ℝ → ℝ) (T : ℝ) : ℝ := (L T - L 0) / (2 * π)

/-- **REAL — the argument principle's algebraic heart.** A phase lift of a product is the SUM of
phase lifts: `arg(f·g) = arg f + arg g`. This additivity is *why* the zero count decomposes. -/
theorem isPhaseLift_mul {f g : ℝ → ℂ} {Lf Lg : ℝ → ℝ}
    (hf : IsPhaseLift f Lf) (hg : IsPhaseLift g Lg) :
    IsPhaseLift (fun t => f t * g t) (fun t => Lf t + Lg t) := by
  refine ⟨hf.1.add hg.1, fun t => ?_⟩
  show f t * g t = (↑‖f t * g t‖ : ℂ) * Complex.exp (Complex.I * ((Lf t + Lg t : ℝ) : ℂ))
  conv_lhs => rw [hf.2 t, hg.2 t]
  rw [norm_mul]
  push_cast
  rw [mul_add, Complex.exp_add]
  ring

/-- **REAL — the winding is additive over products.** `winding (L_f + L_g) = winding L_f + winding L_g`.
The structural reason `N(T) = (main term) + S(T)`: each factor of `Λ` contributes its own winding. -/
theorem winding_add (Lf Lg : ℝ → ℝ) (T : ℝ) :
    winding (fun t => Lf t + Lg t) T = winding Lf T + winding Lg T := by
  unfold winding; ring

/-! ## The winding IS the phase-circle holonomy (`PhaseHolonomyDefect`) -/

/-- **REAL — the winding cashed out as the `PhaseHolonomyDefect` holonomy.** The endpoint phase
`e^{i·Δphase}` of a lift equals `holonomyDefect (winding)` = `e^{2πi·winding}` — the holonomy of the
loop around the phase circle. -/
theorem endpoint_holonomy_eq (L : ℝ → ℝ) (T : ℝ) :
    Complex.exp (Complex.I * ((L T - L 0 : ℝ) : ℂ))
      = PhaseHolonomyDefect.holonomyDefect (winding L T) := by
  rw [PhaseHolonomyDefect.holonomyDefect_eq]
  unfold winding
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

/-- **REAL — the loop closes iff the winding is an integer**, that integer being the zero count
(argument principle): `e^{i·Δphase} = 1 ↔ winding ∈ ℤ`. Reuses `holonomyDefect_eq_one_iff`. -/
theorem holonomy_trivial_iff_winding_int (L : ℝ → ℝ) (T : ℝ) :
    Complex.exp (Complex.I * ((L T - L 0 : ℝ) : ℂ)) = 1 ↔ ∃ k : ℤ, winding L T = (k : ℝ) := by
  rw [endpoint_holonomy_eq]
  exact PhaseHolonomyDefect.holonomyDefect_eq_one_iff (winding L T)

/-! ## The N(T) decomposition for the actual Riemann zeta: `Λ = Γ_ℝ · ζ` -/

/-- The genuine Mathlib factorization `Λ(s) = Γ_ℝ(s)·ζ(s)` for `Re s > 0`. -/
theorem completedZeta_eq_Gammaℝ_mul {s : ℂ} (hs : 0 < s.re) :
    completedRiemannZeta s = Gammaℝ s * riemannZeta s := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  rw [riemannZeta_def_of_ne_zero hs0, mul_comm,
    div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hs)]

/-- **REAL — the N(T) decomposition.** On a vertical line `Re = σ > 0` (where `Λ = Γ_ℝ·ζ`), a phase
lift of the completed zeta is the SUM of an archimedean (`Γ_ℝ`) phase lift and a `ζ` phase lift.
Hence the zero-count winding splits: `winding_Λ = winding_{Γ_ℝ} + winding_ζ`. -/
theorem isPhaseLift_completedZeta {σ : ℝ} (hσ : 0 < σ) {LA Lζ : ℝ → ℝ}
    (hA : IsPhaseLift (fun t => Gammaℝ ((σ : ℂ) + (t : ℂ) * I)) LA)
    (hζ : IsPhaseLift (fun t => riemannZeta ((σ : ℂ) + (t : ℂ) * I)) Lζ) :
    IsPhaseLift (fun t => completedRiemannZeta ((σ : ℂ) + (t : ℂ) * I)) (fun t => LA t + Lζ t) := by
  refine ⟨(isPhaseLift_mul hA hζ).1, fun t => ?_⟩
  have hre : 0 < ((σ : ℂ) + (t : ℂ) * I).re := by
    have he : ((σ : ℂ) + (t : ℂ) * I).re = σ := by
      simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
    rw [he]; exact hσ
  show completedRiemannZeta ((σ : ℂ) + (t : ℂ) * I)
      = (↑‖completedRiemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ : ℂ)
        * Complex.exp (Complex.I * ((LA t + Lζ t : ℝ) : ℂ))
  rw [completedZeta_eq_Gammaℝ_mul hre]
  exact (isPhaseLift_mul hA hζ).2 t

/-- **REAL — the N(T) main-term / `S(T)` split, as winding additivity.** Along `Re = σ > 0`, the
completed-zeta zero-count winding is the archimedean winding (the Riemann–Siegel main term) plus the
`ζ` winding (`π·S(T)`):
`winding (Γ_ℝ-phase + ζ-phase) = winding_{Γ_ℝ} + winding_ζ`, and the sum IS a phase lift of `Λ`. -/
theorem winding_completedZeta_split {σ : ℝ} (hσ : 0 < σ) {LA Lζ : ℝ → ℝ}
    (hA : IsPhaseLift (fun t => Gammaℝ ((σ : ℂ) + (t : ℂ) * I)) LA)
    (hζ : IsPhaseLift (fun t => riemannZeta ((σ : ℂ) + (t : ℂ) * I)) Lζ) (T : ℝ) :
    winding (fun t => LA t + Lζ t) T = winding LA T + winding Lζ T ∧
      IsPhaseLift (fun t => completedRiemannZeta ((σ : ℂ) + (t : ℂ) * I)) (fun t => LA t + Lζ t) :=
  ⟨winding_add LA Lζ T, isPhaseLift_completedZeta hσ hA hζ⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `isPhaseLift_mul` + `winding_add` (the argument principle's algebraic
   heart: winding additive over products, via continuous phase lifts of `arg`);
   `endpoint_holonomy_eq` (the winding IS `PhaseHolonomyDefect.holonomyDefect` — `e^{2πi·winding}`);
   `holonomy_trivial_iff_winding_int` (loop closes ⟺ winding ∈ ℤ = zero count, reusing
   `holonomyDefect_eq_one_iff`); `completedZeta_eq_Gammaℝ_mul` (the genuine `Λ = Γ_ℝ·ζ`);
   `isPhaseLift_completedZeta` + `winding_completedZeta_split` (the `N(T)` decomposition for the
   actual Riemann zeta: `winding_Λ = winding_{Γ_ℝ}` [main term] `+ winding_ζ` [`S(T)`]).

2. **What this establishes (reframe-first).** `N(T)` is the argument principle = phase winding =
   `PhaseHolonomyDefect` holonomy (the `ℝ → U(1)` cover), NOT a density estimate; and it decomposes
   additively because the phase of a product is the sum of phases. The split into a main term
   (archimedean `Γ_ℝ` phase) and `S(T)` (`ζ` phase) is winding additivity applied to `Λ = Γ_ℝ·ζ`.

3. **RESIDUAL (named, not `sorry`).** (i) The contour formula `winding_Λ(box) = #zeros` — the
   analytic argument principle; mathlib4 HEAD has no winding number / argument principle, so this is
   the named residual (the structural identity is shipped via `holonomy_trivial_iff_winding_int`).
   (ii) The **Stirling asymptotic of the archimedean phase** `arg Γ_ℝ(σ+iT) ~ (T/2)log(T/2π) − T/2`
   (the Riemann–Siegel theta = the main term) — complex Stirling on verticals, the same Γ-vertical
   family `RHGammaVerticalDecay` built elementarily. This is the zero-counting machine — ζ-shadow
   analytic (XVI). It does not bear on RH, which is open (the weld theorem `selfRelation_on_weld` is ζ-free).

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms isPhaseLift_mul
#print axioms endpoint_holonomy_eq
#print axioms completedZeta_eq_Gammaℝ_mul
#print axioms winding_completedZeta_split

end RET.Convergence.RHZeroCountingWinding
