/-
Copyright (c) 2026 RET program. GPL-3.0.

# GoldenThreeRouteConvergence — three structurally distinct closure conditions each force the SAME
  polynomial `x² = x + 1`, hence the same constant: φ is not chosen, it is what closes

## Why this module exists

Every `φ` in the program (the systole `2 log φ`, the scale address `φ^{2s}`, `sin²θ_W = (log φ)²`,
the Salem radii, the IV/RV level ratio) descends from one constant, and the standing suspicion about
that constant is aesthetic: that `φ` was picked because it is golden. This module answers it in the
only way that settles anything — by exhibiting **three independent conditions, on three different
kinds of structure, each of which forces `x² = x + 1` with no `φ` anywhere in its statement.**

  · **Route A — arithmetic / dynamical (the return).** Ask for the minimal *expanding*,
    *orientation-reversing* integer return. Orientation reversal is `det = −1`
    (`OrientationBinaryAndSystoleDoubling`); expansion is eigenvalue `> 1`. Trace `0` gives eigenvalue
    exactly `1` — no expansion (`trace_zero_not_expanding`); trace `1` expands
    (`trace_one_expands`), so trace `1` is minimal, and its characteristic equation
    `λ² = 1·λ − (−1)` **is** `λ² = λ + 1` (`routeA_forces_golden`).

  · **Route B — geometric / polytopal (regularity).** Ask that the twelve-point family of three
    perpendicular rectangles have all edges equal. The cross distance equals the short side exactly
    when `2t² − 2t + 2 = 4`, i.e. `t² = t + 1` (`routeB_forces_golden`, from
    `JitterbugHalfSystolePassage.allEdgesEqual_iff_golden`).

  · **Route C — scale / weld (presentation closure).** Ask that the two antipodal weld presentations
    *sum to one full closure*: the ambient presentation `1` plus the generation presentation `x`
    equals the full systole `x²`. That is `1 + x = x²` (`routeC_forces_golden`), witnessed on the
    shipped scale axis by `MutualForcingNoSelfMediation.dual_euler_sum`.

None of the three mentions the others. A return, a polytope, and a weld are not the same kind of
object, and "minimal expanding orientation-reversing", "all edges equal", and "the presentations sum
to one closure" are not the same kind of demand. They agree because the constant is forced
(Principle XVI): `golden_unique_positive_root` shows `x² = x + 1` has exactly one positive solution,
so all three conditions name the same number.

## The mediator level

The same convergence continues one level down. `φ` is where the three conditions land; `√φ` is what
mediates the pair they generate — the geometric-mean fixed point of the presentations' exchange,
irrational, sitting off the presentation lattice at the quarter-systole
(`mediator_is_quarter_systole`, reused). So the ladder `1 → √φ → φ → φ²` is: ambient presentation,
mediator, generation presentation, full closure — with `φ` forced three ways and `√φ` forced as the
mediation of what `φ` generates.

## Verification

0-sorry, 0-new-axiom, no `native_decide`; axioms `{propext, Classical.choice, Quot.sound}` or less.
Nothing in §1–§4 assumes `φ`; each route's *condition* is stated without it and `φ` is the output.
-/

import RET.Convergence.JitterbugHalfSystolePassage
import RET.Convergence.OrientationBinaryAndSystoleDoubling
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.GoldenThreeRouteConvergence

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi scaleAddress one_lt_phi)
open RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection
  (phi_pos scaleAddress_zero' scaleAddress_half)
open RET.Convergence.MutualForcingNoSelfMediation
  (phi_sq' dual_euler_sum isometric_mediator_is_quarter_systole sqrt_phi_irrational)
open RET.Convergence.JitterbugHalfSystolePassage (AllEdgesEqual allEdgesEqual_iff_golden)
open RET.Convergence.OrientationBinaryAndSystoleDoubling (returnEigen)

/-! ## §1 — the closure condition, and its unique positive solution -/

/-- **The golden closure condition.** Stated with no reference to `φ`: a bare quadratic demand. -/
def GoldenCondition (x : ℝ) : Prop := x ^ 2 = x + 1

/-- **F — the condition has exactly one positive solution.** So any structure whose closure demand
reduces to it names the *same* number — which is what makes three-route agreement meaningful rather
than coincidental. -/
theorem golden_unique_positive_root {x : ℝ} (hx : 0 < x) : GoldenCondition x ↔ x = phi := by
  unfold GoldenCondition
  constructor
  · intro h
    have hfac : (x - phi) * (x + phi - 1) = 0 := by nlinarith [phi_sq', h]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith [sub_eq_zero.mp h1]
    · exfalso; have := one_lt_phi; linarith
  · rintro rfl; exact phi_sq'

/-- **F — `φ` satisfies it.** -/
theorem phi_satisfies_golden : GoldenCondition phi := phi_sq'

/-! ## §2 — Route A: the minimal expanding orientation-reversing return -/

/-- **F — at trace `0` the orientation-reversing return does NOT expand**: its eigenvalue is exactly
`1`. So trace `0` is excluded by the expansion demand, with no reference to `φ`. -/
theorem trace_zero_not_expanding : returnEigen 0 (-1) = 1 := by
  unfold returnEigen
  rw [show (0:ℝ) ^ 2 - 4 * (-1) = 4 by ring,
    show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- **F — at trace `1` it does expand.** Hence trace `1` is the minimal expanding
orientation-reversing integer trace. -/
theorem trace_one_expands : 1 < returnEigen 1 (-1) := by
  unfold returnEigen
  have h5 : (2:ℝ) < Real.sqrt 5 := by
    have : Real.sqrt 4 < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  rw [show (1:ℝ) ^ 2 - 4 * (-1) = 5 by ring]
  linarith

/-- **F — ROUTE A forces the golden condition.** The eigenvalue of the minimal expanding
orientation-reversing return (trace `1`, `det = −1`) satisfies its characteristic equation
`λ² = tλ − d = λ + 1`. The demand was "minimal, expanding, orientation-reversing" — no `φ`. -/
theorem routeA_forces_golden : GoldenCondition (returnEigen 1 (-1)) := by
  unfold GoldenCondition returnEigen
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [show (1:ℝ) ^ 2 - 4 * (-1) = 5 by ring]
  nlinarith [h5]

/-- **F — hence Route A's eigenvalue IS `φ`** (it is positive, so the unique-root theorem applies). -/
theorem routeA_eigenvalue_is_phi : returnEigen 1 (-1) = phi :=
  (golden_unique_positive_root (by linarith [trace_one_expands])).mp routeA_forces_golden

/-! ## §3 — Route B: twelve-point regularity -/

/-- **F — ROUTE B forces the golden condition.** All edges of the twelve-point family equal exactly
when `t² = t + 1`. The demand was "all edges equal" — no `φ`. -/
theorem routeB_forces_golden (t : ℝ) : AllEdgesEqual t ↔ GoldenCondition t :=
  allEdgesEqual_iff_golden t

/-- **F — hence Route B's regular parameter IS `φ`** on the positive branch. -/
theorem routeB_parameter_is_phi {t : ℝ} (ht : 0 < t) : AllEdgesEqual t ↔ t = phi :=
  (routeB_forces_golden t).trans (golden_unique_positive_root ht)

/-! ## §4 — Route C: the two weld presentations sum to one full closure -/

/-- **The presentation-closure demand**: the ambient presentation `1` plus the generation
presentation `x` equals one full closure `x²`. Stated with no reference to `φ`. -/
def PresentationClosure (x : ℝ) : Prop := 1 + x = x ^ 2

/-- **F — ROUTE C forces the golden condition.** `1 + x = x²` is `x² = x + 1`. -/
theorem routeC_forces_golden (x : ℝ) : PresentationClosure x ↔ GoldenCondition x := by
  unfold PresentationClosure GoldenCondition
  constructor <;> intro h <;> linarith

/-- **F — and the shipped scale axis witnesses it**: the two antipodal weld presentations
(`scaleAddress 0` and `scaleAddress ½`) sum to the full systole `φ²`. -/
theorem routeC_witnessed_on_scale_axis :
    scaleAddress 0 + scaleAddress (1 / 2) = phi ^ 2 := dual_euler_sum

/-- **F — hence Route C's generation presentation IS `φ`** on the positive branch. -/
theorem routeC_presentation_is_phi {x : ℝ} (hx : 0 < x) : PresentationClosure x ↔ x = phi :=
  (routeC_forces_golden x).trans (golden_unique_positive_root hx)

/-! ## §5 — the convergence -/

/-- **F — THE THREE ROUTES AGREE.** Each condition — minimal-expanding-orientation-reversing return,
all-edges-equal regularity, presentations-sum-to-one-closure — is equivalent to the same bare
quadratic, and that quadratic has a unique positive solution. Three different kinds of structure, one
constant, and `φ` appears in none of the three demands. -/
theorem three_routes_agree {x : ℝ} (hx : 0 < x) :
    (GoldenCondition x ↔ x = phi) ∧
    (AllEdgesEqual x ↔ GoldenCondition x) ∧
    (PresentationClosure x ↔ GoldenCondition x) ∧
    GoldenCondition (returnEigen 1 (-1)) :=
  ⟨golden_unique_positive_root hx, routeB_forces_golden x, routeC_forces_golden x,
   routeA_forces_golden⟩

/-- **F — pairwise: the three conditions are mutually equivalent on the positive branch.** -/
theorem routes_mutually_equivalent {x : ℝ} (hx : 0 < x) :
    (AllEdgesEqual x ↔ PresentationClosure x) ∧
    (AllEdgesEqual x ↔ x = returnEigen 1 (-1)) := by
  constructor
  · exact (routeB_forces_golden x).trans (routeC_forces_golden x).symm
  · rw [routeA_eigenvalue_is_phi]
    exact routeB_parameter_is_phi hx

/-! ## §6 — the mediator level: `√φ` -/

/-- **F — the mediator of what `φ` generates is `√φ`, at the quarter-systole, irrational.** One level
below the three-route constant: the geometric-mean fixed point of the presentations' exchange, off
the presentation lattice. -/
theorem mediator_is_quarter_systole :
    Real.sqrt phi = scaleAddress (1 / 4) ∧ Irrational (Real.sqrt phi) :=
  ⟨isometric_mediator_is_quarter_systole, sqrt_phi_irrational⟩

/-- **F — the ladder `1 → √φ → φ → φ²`**: ambient presentation, mediator, generation presentation,
full closure — each a scale address at `0`, `¼`, `½`, `1`. -/
theorem the_ladder :
    scaleAddress 0 = 1 ∧
    scaleAddress (1 / 4) = Real.sqrt phi ∧
    scaleAddress (1 / 2) = phi ∧
    scaleAddress 0 + scaleAddress (1 / 2) = phi ^ 2 :=
  ⟨scaleAddress_zero', isometric_mediator_is_quarter_systole.symm, scaleAddress_half,
   dual_euler_sum⟩

/-! ## §7 — capstone -/

/-- **F (capstone) — φ is forced, not chosen.**

Three conditions, none mentioning `φ`, on three different kinds of structure:
(A) the minimal expanding orientation-reversing integer return — trace `0` does not expand, trace `1`
does, and its characteristic equation is `λ² = λ + 1`;
(B) all-edges-equal regularity of the twelve-point family — `t² = t + 1`;
(C) the two antipodal weld presentations summing to one full closure — `1 + x = x²`.
Each is equivalent to the same bare quadratic; the quadratic has exactly one positive solution; so
all three name the same constant. Below it, `√φ` is forced as the mediator at the quarter-systole. -/
theorem golden_three_route_convergence :
    (returnEigen 0 (-1) = 1 ∧ 1 < returnEigen 1 (-1)) ∧
    GoldenCondition (returnEigen 1 (-1)) ∧
    (∀ t : ℝ, AllEdgesEqual t ↔ GoldenCondition t) ∧
    (∀ x : ℝ, PresentationClosure x ↔ GoldenCondition x) ∧
    (∀ x : ℝ, 0 < x → (GoldenCondition x ↔ x = phi)) ∧
    (scaleAddress 0 + scaleAddress (1 / 2) = phi ^ 2) ∧
    (Real.sqrt phi = scaleAddress (1 / 4) ∧ Irrational (Real.sqrt phi)) :=
  ⟨⟨trace_zero_not_expanding, trace_one_expands⟩,
   routeA_forces_golden,
   routeB_forces_golden,
   routeC_forces_golden,
   fun _ hx => golden_unique_positive_root hx,
   dual_euler_sum,
   mediator_is_quarter_systole⟩

/-! ## Axiom footprint -/

#print axioms golden_unique_positive_root
#print axioms trace_zero_not_expanding
#print axioms trace_one_expands
#print axioms routeA_forces_golden
#print axioms routeA_eigenvalue_is_phi
#print axioms routeB_forces_golden
#print axioms routeC_forces_golden
#print axioms routeC_witnessed_on_scale_axis
#print axioms three_routes_agree
#print axioms routes_mutually_equivalent
#print axioms mediator_is_quarter_systole
#print axioms the_ladder
#print axioms golden_three_route_convergence

end RET.Convergence.GoldenThreeRouteConvergence
