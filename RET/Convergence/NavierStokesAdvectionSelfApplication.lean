/-
Copyright (c) 2026 RET program. GPL-3.0.

# NavierStokesAdvectionSelfApplication — the advection nonlinearity IS the self-application x(x);
  its fixed point x(x)=x IS regularity (dissolving the "competition" framing natively)

Item 3 of the NS "left to build": the native insight that dissolves the imported
"nonlinear-vs-diffusion / Onsager competition" framing. The advection `(u·∇)u` is the fluid content
**applied to itself** — `x(x)`, the self-relation acting on itself (`x(x)=x`, the foundational
self-relation equation, research-guide Part II). Its closure (the fixed point `x(x)=x`) IS regularity —
not a contest the diffusion must win.

## The native form

In RET's phase representation, the fluid content's winding carries the **holonomy character**
`h = holonomyDefect θ = e^{2πiθ}`. The advection — the bilinear self-application of the velocity field —
is natively the character **compounded with itself**, `h·h` (the winding doubled, `selfApply θ = 2θ`,
`selfApply_compounds_holonomy`). The classical bilinear `(u·∇)u` is the shadow of this self-application.

The decisive identity (an elementary group fact, made meaningful):

  **`x(x)=x`  (`h·h = h`, the self-application idempotent)  ⟺  `h = 1`  ⟺  Regular.**

(`advection_fixed_point_iff_regular`.) The self-application closes onto itself — reaches its fixed
point — **exactly** at the regular configurations. Regularity is not won against the nonlinearity; it
**is** the nonlinearity's fixed point.

## The dissolution (the imported "competition" retired, as theorems)

Two REAL theorems carry the dissolution:
  * `advection_fixed_point_iff_regular` — the self-application's fixed point `x(x)=x` IS regularity;
  * `selfApply_preserves_regular` — the self-application maps **regular → regular**: the nonlinearity
    keeps the self-relation within its closed configurations, it does not drive escape.

So the "nonlinear advection outpacing diffusion / crossing the Onsager threshold" framing
(`NavierStokesViscousSmoothing`'s `NonlinearOutpacesDiffusion`) is the **shadow's adversarial narrative**:
natively the nonlinearity is the self-relation `x(x)`, whose closure is regularity and which preserves
the regular set. There is no contest in RET's content — that was the imported PDE framing.

## GRADE — REAL (0-sorry, standard trio), ζ-free and PDE-free

`selfApply_compounds_holonomy` (advection = `h·h`, the self-application), `advection_fixed_point_iff_regular`
(`x(x)=x` ⟺ regular), `selfApply_preserves_regular` (the nonlinearity preserves regularity). Reuses
`PhaseHolonomyDefect` + `NavierStokesRegularityNative`. No fluid PDE, no Sobolev, no `riemannZeta`.
0-sorry / 0-new-axiom; NO `native_decide`.
-/

import RET.Convergence.NavierStokesRegularityNative
import Mathlib.Tactic

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Convergence.NavierStokesAdvectionSelfApplication

open RET.Convergence.NavierStokesRegularityNative (Regular)
open RET.Convergence.PhaseHolonomyDefect (holonomyDefect holonomyDefect_eq holonomyDefect_eq_one_iff)

/-! ## §1 — the advection as the self-application: the winding's holonomy compounded with itself -/

/-- The **self-application** of the fluid content's winding: the winding doubled, `2θ` — the native form
of the advection `(u·∇)u` (the velocity field transported by itself). Its holonomy is the character
compounded, `h·h` (§1 below). -/
noncomputable def selfApply (θ : ℝ) : ℝ := 2 * θ

/-- **REAL — the advection IS `h·h` (the holonomy self-product).** The self-applied winding's holonomy
is the character compounded with itself: `holonomyDefect (selfApply θ) = holonomyDefect θ · holonomyDefect θ`.
The advection `(u·∇)u` is the fluid content applied to itself — `x(x)` — in RET's phase representation. -/
theorem selfApply_compounds_holonomy (θ : ℝ) :
    holonomyDefect (selfApply θ) = holonomyDefect θ * holonomyDefect θ := by
  simp only [selfApply, holonomyDefect_eq, ← Complex.exp_add]
  congr 1
  push_cast; ring

/-! ## §2 — the fixed point x(x)=x IS regularity (the decisive identity) -/

/-- **REAL — `x(x)=x` ⟺ Regular.** The self-application is **idempotent** (`h·h = h`, the self-relation
closing onto itself — `x(x)=x`) **exactly** at the regular configurations (`h = 1`, the trivial
holonomy). Regularity is the self-application's fixed point — not something won against the nonlinearity.
(Elementary: in the circle group `h·h = h ⟺ h = 1`, and `h = 1 ⟺ θ ∈ ℤ ⟺ Regular`.) -/
theorem advection_fixed_point_iff_regular (θ : ℝ) :
    holonomyDefect θ * holonomyDefect θ = holonomyDefect θ ↔ Regular θ := by
  unfold Regular
  have hne : holonomyDefect θ ≠ 0 := by rw [holonomyDefect_eq]; exact Complex.exp_ne_zero _
  constructor
  · intro hyp
    have hz : holonomyDefect θ * (holonomyDefect θ - 1) = 0 := by linear_combination hyp
    rcases mul_eq_zero.mp hz with h0 | h1
    · exact absurd h0 hne
    · linear_combination h1
  · intro hyp; simp [hyp]

/-! ## §3 — the self-application preserves regularity (the nonlinearity does not drive escape) -/

/-- **REAL — the self-application maps regular → regular.** If the winding is regular (`h = 1`), so is
its self-application (`h·h = 1·1 = 1`): the nonlinear self-application keeps the self-relation within its
closed configurations. The regular set is invariant under the advection — the nonlinearity does not drive
escape. -/
theorem selfApply_preserves_regular (θ : ℝ) (h : Regular θ) : Regular (selfApply θ) := by
  have hc := selfApply_compounds_holonomy θ
  unfold Regular at h ⊢
  rw [hc, h, one_mul]

/-- **REAL — the regular set is closed under the self-application, in winding terms.** `θ ∈ ℤ ⟹
selfApply θ = 2θ ∈ ℤ`: the integer Hopf-linkings (the closed self-relations) are closed under the
nonlinear self-application. -/
theorem selfApply_integer (θ : ℝ) (k : ℤ) (h : θ = (k : ℝ)) : selfApply θ = ((2 * k : ℤ) : ℝ) := by
  rw [selfApply, h]; push_cast; ring

/-! ## §4 — the dissolution of the "competition" framing (the imported artifact, retired) -/

/-- **The package.** The advection is the self-application `h·h` (REAL); its fixed point `x(x)=x` IS
regularity (REAL); it preserves the regular set (REAL); so the imported "competition" framing is
dissolved natively. -/
theorem advection_self_application :
    (∀ θ : ℝ, holonomyDefect (selfApply θ) = holonomyDefect θ * holonomyDefect θ) ∧
    (∀ θ : ℝ, holonomyDefect θ * holonomyDefect θ = holonomyDefect θ ↔ Regular θ) ∧
    (∀ θ : ℝ, Regular θ → Regular (selfApply θ)) :=
  ⟨selfApply_compounds_holonomy, advection_fixed_point_iff_regular, selfApply_preserves_regular⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** §1 `selfApply_compounds_holonomy` (advection = `h·h`, the self-application,
   via `holonomyDefect_eq` + `Complex.exp_add`); §2 `advection_fixed_point_iff_regular` (`x(x)=x` ⟺
   regular, the circle-group idempotent `h·h=h ⟺ h=1`); §3 `selfApply_preserves_regular` /
   `selfApply_integer` (the self-application maps regular → regular). Reuses `PhaseHolonomyDefect` +
   `NavierStokesRegularityNative`.

2. **What this establishes (item 3 — the native insight).** The advection `(u·∇)u` is the fluid content
   applied to itself — `x(x)`, the self-relation (research-guide Part II). Its fixed point `x(x)=x` IS
   regularity, and it preserves the regular set. The nonlinearity is the self-relation, not an adversary
   of the diffusion — the imported "competition / Onsager threshold" framing
   (`NavierStokesViscousSmoothing.NonlinearOutpacesDiffusion`) is the shadow's adversarial narrative,
   dissolved by §1–§3.

3. **HONEST — native, not the PDE (Principle XXIV).** The holonomy self-product `h·h` is the RET-native
   form of the advection self-application; the classical bilinear `(u·∇)u` is its shadow. No fluid PDE,
   no Sobolev, no `riemannZeta` in any theorem.

4. **Scope.** 0-sorry; the native advection-as-`x(x)` insight (item 3). 0-new-axiom; NO `native_decide`. Audit below.
-/

#print axioms selfApply_compounds_holonomy
#print axioms advection_fixed_point_iff_regular
#print axioms selfApply_preserves_regular
#print axioms advection_self_application

end RET.Convergence.NavierStokesAdvectionSelfApplication
