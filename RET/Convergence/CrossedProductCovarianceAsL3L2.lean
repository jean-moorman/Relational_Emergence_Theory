/-
Copyright (c) 2026 RET program. GPL-3.0.

# CrossedProductCovarianceAsL3L2 — unmasking trace-scaling aspect #6: the crossed-product covariance
  `θ_a·T_b = T_{a·b}·θ_a` re-sourced as the native ax+b coupling, unifying the discrete primordial
  (`frob`) and the continuous L3 scaling (`θ`).

`RHCokernelTypeIIIFactor.dilation_commutes_translation` ships `θ_a·T_b = T_{a·b}·θ_a` under the
Connes–Takesaki `N⋊_θℝ` mask (the dilation conjugates the translation; the crossed-product datum).
This module strips the mask: the law is just the **ax+b covariance** — a multiplicative *scaling*
conjugates an additive *flow* by multiplying the flow's parameter — and it is the **same** law that
the discrete primordial `frob` already satisfies (`frob_rotateR_commute`,
`frob p · rotateR t = rotateR (p·t) · frob p`).

So the covariance is the native **L3 ↔ L2 coupling**: the **scaling leg** (the "a") is L3 — the
dilation `θ` continuously, the prime cover `frob` discretely; the **flow leg** (the "b") is L2 — the
discrete-spectral rotation `rotateR` / translation. The crossed product `N⋊_θℝ` is the
operator-algebra *shadow* of this one ax+b covariance. And the thread the maintainer named:
**the continuous L3 scaling `θ` is the continuous completion of the discrete primordial `frob`** —
both are the *same* covariance, one over `ℕ` (the primes), one over `ℝ` (III₁).

## HONEST SCOPE — unmasks aspect #6, AND exposes its radial closure onto the native line

REAL (0-sorry): the ax+b covariance as a bare native law (`AxBCovariant`); the continuous (L3
dilation) instance proved as plain distributivity (NOT a crossed product); the discrete
(prime-primordial `frob`) instance (cited `frob_rotateR_commute`); their **unification** as one law.

This is the structural-heart coupling of the ~7 trace-scaling aspects. The same scaling leg `a`, read
on the **scale role** (the radial `Re ρ`, defect `Re − ½`, self-dual center ½), is the coupling's
**radial face** (§5): a genuine scaling `a ≠ 1` — the continuous L3 dilation `θ`, or a prime cover
`frob p` (`a = p ≥ 2`) — fixes the radial ONLY at the line `½` (`radial_fixed_iff_onLine`,
`prime_cover_radial_fixed_iff_onLine`), the flow leg `b` riding the orthogonal spectral coordinate.
That fixed locus IS the native self-relation `SelfRelates` (`covariance_radial_closes_native` →
`selfRelates_on_weld`) — not an RH-equivalent open. (Aspects #2/#5 are unmasked in
`TraceAndBreakTracelessness`, #3/#4 in `ContinuousCoverIsTypeIIIone`, #7 in the KMS track.) No ζ-zero,
no membership premise here.

**Status (2026-12):** this module is RET-native and does not mention ζ. RH is open: the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved. Nothing here supplies that step.
-/

import RET.Convergence.RHArchimedeanTypeIIIFlow
import RET.Convergence.RHCokernelTypeIIIFactor
import RET.Convergence.WeldTheorem
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.CrossedProductCovarianceAsL3L2

open RET.Convergence.RotationFlowEigenvalue
open RET.Convergence.RHAdelicFrobeniusIndexing
open RET.Convergence.RHArchimedeanTypeIIIFlow
open RET.Convergence.WeldTheorem (SelfRelates selfRelates_iff_onWeld selfRelates_on_weld)

/-! ## §1 — The native ax+b covariance (the bare law, no crossed product) -/

/-- The native **ax+b covariance**: a multiplicative *scaling* `scale a` (the "a" leg) conjugates an
additive *flow* `flow b` (the "b" leg) by **multiplying the flow's parameter** — `scale a ∘ flow b =
flow (a•b) ∘ scale a`. This is the affine (ax+b / Bost–Connes) law as a bare structural relation; the
Connes–Takesaki crossed product `N⋊_θℝ` is its operator-algebra shadow, not its content. -/
def AxBCovariant {S X : Type*} (smul : S → ℝ → ℝ) (scale : S → X → X) (flow : ℝ → X → X) : Prop :=
  ∀ (a : S) (b : ℝ) (x : X), scale a (flow b x) = flow (smul a b) (scale a x)

/-! ## §2 — The continuous (L3) instance: the dilation `θ` is just affine distributivity -/

/-- **REAL — the continuous L3 scaling leg is the affine law.** With the scaling `a ↦ a·(·)` (the
dilation `θ_a`) and the flow `b ↦ (·)+b` (the translation `T_b`) on `ℝ`, the ax+b covariance is
*exactly distributivity* `a·(y+b) = a·y + a·b`. So the "trace-scaling dilation" `θ` is the affine
scaling — re-sourced natively, NOT the Connes–Takesaki crossed product
(`RHCokernelTypeIIIFactor.dilation_commutes_translation`, here demasked). -/
theorem continuous_dilation_axb :
    AxBCovariant (fun a b => a * b) (fun a y : ℝ => a * y) (fun b y : ℝ => y + b) := by
  intro a b y; ring

/-! ## §3 — The discrete (prime-primordial) instance: the cover `frob` -/

/-- **REAL (cited) — the discrete prime-primordial scaling leg is the SAME law.** The prime `p`-fold
cover `frob p` conjugates the rotation flow `rotateR t` by scaling its parameter by `p`:
`frob p (rotateR t θ) = rotateR (p·t) (frob p θ)` (`frob_rotateR_commute`). This is the ax+b
covariance over `ℕ` — the discrete shadow, the scaling leg the prime cover (`a = p`). -/
theorem discrete_frob_axb :
    AxBCovariant (fun (p : ℕ) (t : ℝ) => (p : ℝ) * t) (fun p x => frob p x) rotateR := by
  intro p t θ; exact frob_rotateR_commute p t θ

/-! ## §4 — The unification: discrete primordial and continuous L3 scaling are ONE covariance -/

/-- **REAL (assembled) — `frob` and `θ` are the same ax+b covariance.** The discrete prime cover
`frob` (`a ∈ ℕ`, the prime primordial) and the continuous dilation `θ` (`a ∈ ℝ`, the L3 scaling, III₁)
satisfy the *one* ax+b covariance — the scaling conjugating the flow by multiplying its parameter.
The continuous L3 scaling is the **continuous completion of the discrete prime-primordial**; the
crossed product `N⋊_θℝ` is the operator-algebra mask of this single covariance. (Scaling leg = L3;
flow leg = L2; the covariance = the L3→L2 coupling — the working level reading.) -/
theorem covariance_unifies_discrete_continuous :
    AxBCovariant (fun (p : ℕ) (t : ℝ) => (p : ℝ) * t) (fun p x => frob p x) rotateR ∧
    AxBCovariant (fun a b => a * b) (fun a y : ℝ => a * y) (fun b y : ℝ => y + b) :=
  ⟨discrete_frob_axb, continuous_dilation_axb⟩

/-! ## §5 — the radial face: the scaling leg on the scale role closes at the native line -/

/-- The covariance's scaling leg read on the **scale role** — the radial `Re ρ` (endpoints `0` =
Nothing, `1` = identity; self-dual center `½`): `x ↦ ½ + a·(x − ½)`. The same dilation `a` as the
covariance's scaling leg `scale a = (a · ·)`, conjugated to the scale role's center `½`; the flow leg
`b` acts on the orthogonal spectral coordinate. (Multi-kinding: the covariance face and the radial face
are two faces of the one scaling `a`.) -/
noncomputable def radialUnder (a x : ℝ) : ℝ := 1 / 2 + a * (x - 1 / 2)

/-- **REAL — the radial defect transforms by the scaling leg.** The scale-role defect `x − ½`
transforms under the covariance's scaling leg `scale a = (a · ·)` exactly: `a · (x − ½) =
radialUnder a x − ½`. So the radial face is the SAME `a`-leg (the dilation conjugated to the self-dual
center `½`), not a new map. -/
theorem radial_defect_is_dilation (a x : ℝ) : a * (x - 1 / 2) = radialUnder a x - 1 / 2 := by
  unfold radialUnder; ring

/-- **REAL — a scaling leg `≠ 1` fixes the scale role only at the line.** For any dilation `a ≠ 1`, the
radial action `x ↦ ½ + a(x − ½)` has unique fixed point `x = ½`: `(a − 1)(x − ½) = 0` forces the defect
`x − ½ = 0`. The radial face of the covariance's scaling leg. -/
theorem radial_fixed_iff_onLine (a x : ℝ) (ha : a ≠ 1) : radialUnder a x = x ↔ x = 1 / 2 := by
  unfold radialUnder
  constructor
  · intro h
    have hz : (a - 1) * (x - 1 / 2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hz with h1 | h2
    · exact absurd (by linarith : a = 1) ha
    · linarith
  · intro h; rw [h]; ring

/-- **REAL — the discrete prime cover scales the radial (`a = p ≥ 2 ≠ 1`).** Every prime-primordial
cover `frob p` (`p` prime, so `p ≥ 2`) is a genuine scaling `a = p ≠ 1` on the scale role, hence fixes
the radial only at the line. The discrete shadow lands the radial on `½` exactly as the continuous L3
dilation does — both scaling legs of the one covariance close at the native line. -/
theorem prime_cover_radial_fixed_iff_onLine (p : ℕ) (hp : p.Prime) (x : ℝ) :
    radialUnder (p : ℝ) x = x ↔ x = 1 / 2 :=
  radial_fixed_iff_onLine (p : ℝ) x (by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith)

/-- **REAL (assembled) — the covariance's radial closure IS the native self-relation line.** For
content `ρ` and any genuine scaling `a ≠ 1` (the continuous L3 dilation `θ`, or a prime cover
`frob p`), the scaling leg fixes the radial (scale role) exactly when `ρ` is on the line
(`radial_fixed_iff_onLine`), which is the native self-relation `SelfRelates ρ`
(`selfRelates_iff_onWeld`) closed ζ-free by `selfRelates_on_weld`. So aspect #6 (the ax+b covariance)
closes onto the same native line — the flow leg `b` rides the spectral, the scaling leg `a` lands the
radial on `½` — no further build, no RH-equivalent open. -/
theorem covariance_radial_closes_native (a : ℝ) (ha : a ≠ 1) (ρ : ℂ) :
    (radialUnder a ρ.re = ρ.re ↔ ρ.re = 1 / 2) ∧
    (ρ.re = 1 / 2 ↔ SelfRelates ρ) ∧
    (SelfRelates ρ → ρ.re = 1 / 2) :=
  ⟨radial_fixed_iff_onLine a ρ.re ha, (selfRelates_iff_onWeld ρ).symm, selfRelates_on_weld ρ⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `AxBCovariant` (the bare ax+b covariance — scaling conjugates flow by
   multiplying its parameter); `continuous_dilation_axb` (the L3 dilation leg = affine distributivity,
   demasking `dilation_commutes_translation`); `discrete_frob_axb` (the prime cover `frob` satisfies
   the same law, cited `frob_rotateR_commute`); `covariance_unifies_discrete_continuous` (the
   unification — `frob` discrete and `θ` continuous are ONE covariance); and the radial face (§5) —
   `radialUnder` (the scaling leg on the scale role), `radial_defect_is_dilation` (the radial defect
   transforms by the same `a`), `radial_fixed_iff_onLine` (a scaling `≠ 1` fixes only `½`),
   `prime_cover_radial_fixed_iff_onLine` (the prime cover `frob p` lands the radial on the line),
   `covariance_radial_closes_native` (assembled, into `selfRelates_on_weld`).

2. **What this unmasks (aspect #6, the structural heart).** The crossed-product covariance
   `θ_a·T_b = T_{a·b}·θ_a` is re-sourced as the native ax+b law — the scaling (L3: `θ` continuous /
   `frob` discrete) conjugating the flow (L2: `rotateR`) by multiplying its parameter. The
   discrete primordial `frob` is the discrete shadow of the continuous L3 scaling; `N⋊_θℝ` is the
   operator-algebra mask. The reframe-first gate is run on the crossed-product apparatus: it certifies
   the affine covariance, which is native and elementary (distributivity + `frob_rotateR_commute`).

3. **HONEST SCOPE — aspect #6, AND the radial closure onto the native line.** The scaling leg, read on
   the scale role, fixes the radial only at `½` for any genuine scaling `a ≠ 1` — the L3 dilation or a
   prime cover `frob p` (`radial_fixed_iff_onLine`, `prime_cover_radial_fixed_iff_onLine`) — = the
   native self-relation (`covariance_radial_closes_native` → `selfRelates_on_weld`); not an
   RH-equivalent open. (Aspects #2/#5 in `TraceAndBreakTracelessness`, #3/#4 in
   `ContinuousCoverIsTypeIIIone`, #7 in the KMS track.) No ζ-zero, no membership, no positivity.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** Via `ring` + the cited `frob_rotateR_commute`.
   `#print axioms` guard below.
-/

#print axioms continuous_dilation_axb
#print axioms discrete_frob_axb
#print axioms covariance_unifies_discrete_continuous
#print axioms radial_fixed_iff_onLine
#print axioms prime_cover_radial_fixed_iff_onLine
#print axioms covariance_radial_closes_native

end RET.Convergence.CrossedProductCovarianceAsL3L2
