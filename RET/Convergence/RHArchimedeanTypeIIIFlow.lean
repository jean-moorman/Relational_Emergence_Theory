/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHArchimedeanTypeIIIFlow

**Lifting the finite-places fragment to the archimedean type-III₁ flow — the affine (ax+b /
Bost–Connes) bridge and the type-I → type-III₁ transition.**

`RHAdelicFrobeniusIndexing` shipped the finite-places side: prime `p` ↦ the cover/Frobenius
`frob p : θ ↦ p•θ` (multiply the angle), with quantized fixed points `𝔽ₚˣ` (a trace — type-I).
The archimedean place replaces the discrete cover-exponent by the **continuous modular flow**
`rotateR t : θ ↦ θ + t` (RET-shipped, the Δ^{it} rotation on the phase circle). This module grounds
the two structural facts that constitute the lift:

  * **`frob_rotateR_commute`** — the **affine (ax+b / Bost–Connes) commutation**: the finite Frobenius
    intertwines the archimedean flow, scaling its rate by `p`:
    `frob p ∘ rotateR t = rotateR (p·t) ∘ frob p`  (`Fr_p · T_t = T_{p·t} · Fr_p`).
    This is the semidirect-product structure linking the finite cover (the multiplicative "a") to the
    archimedean translation (the additive "b") — the Bost–Connes `ℤ ⋉ ℝ` shape.

  * **`rotateR_fixed_iff` / `typeIII_dichotomy`** — the **type-I → type-III₁ transition**. Where
    `frob p` always has fixed points (`frob p 0 = 0`, and `𝔽ₚˣ` — a trace, type-I), the archimedean
    flow `rotateR t` has fixed points **iff `↑t = 0` (i.e. `t ∈ ℤ`)**; for `t ∉ ℤ` (irrational) it has
    **NONE** — no periodic orbit, no finite invariant, **no trace = type-III₁**. The discrete count
    that quantized the finite loops *dissolves* at the archimedean place: the loops flow without
    closing. (This is the noncommutative-torus / `VU = e^{2πiθ}UV` regime of `PhaseHolonomyDefect`,
    nontrivial exactly when `↑t ≠ 0` — `commutes_iff_intCast`.)

So the lift carries `frob p` (cover, ℤ-quantized, type-I, trace) to `rotateR t` (flow, ℝ-continuous,
type-III₁, traceless), with the two intertwined by the ax+b commutation.

## Honest grade — this is the bridge, NOT the keystone

What ships (0-sorry, native): the affine commutation + the type-I→type-III₁ fixed-point transition,
at structural/character grade, built on the shipped `frob`, `rotateR`, and the `PhaseHolonomyDefect`
holonomy. What this is NOT: the full **operator-grade** type-III₁ von Neumann functor 𝒟 — the
traceless spectral algebra over the archimedean place with Hilbert–Pólya faithfulness (spectrum = the
ζ-zeros) and `τ`-equivariance. That remains **the A_DS operator-grade keystone** (the deep half of #1),
the single object RH / the N=24k tower / the generative rate all share. This module ships the bridge
object and makes the type-transition explicit; the keystone is the traceless-faithful functor itself.

## REAL vs RESIDUAL

REAL (0-sorry, new): `frob_rotateR_commute` (the ax+b/Bost–Connes commutation), `rotateR_fixed_iff`
(archimedean flow fixed ⟺ `↑t = 0`), `rotateR_no_fixed` + `typeIII_dichotomy` (type-I trace `𝔽ₚ` →
type-III₁ no-trace). RESIDUAL: the operator-grade traceless spectral functor 𝒟 over the archimedean
place (the keystone). Does NOT prove RH.

**Status (2026-12):** this module is RET-native and does not mention ζ. RH is open: the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved. Nothing here supplies that step.
-/

import RET.Convergence.RHAdelicFrobeniusIndexing
import RET.Convergence.RotationFlowEigenvalue
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHArchimedeanTypeIIIFlow

open RET.Convergence.RotationFlowEigenvalue RET.Convergence.RHAdelicFrobeniusIndexing

/-- **REAL — the affine (ax+b / Bost–Connes) commutation.** The finite Frobenius `frob p` intertwines
the archimedean modular flow `rotateR t`, scaling its rate by `p`:
`frob p (rotateR t θ) = rotateR (p·t) (frob p θ)`, i.e. `Fr_p · T_t = T_{p·t} · Fr_p`. The
semidirect-product link between the finite cover (multiplicative) and the archimedean translation. -/
theorem frob_rotateR_commute (p : ℕ) (t : ℝ) (θ : PhaseCircle) :
    frob p (rotateR t θ) = rotateR ((p : ℝ) * t) (frob p θ) := by
  simp only [frob_apply, rotateR]
  rw [smul_add, ← nsmul_eq_mul, AddCircle.coe_nsmul]

/-- **REAL — the archimedean flow's fixed points.** `rotateR t θ = θ ⟺ ↑t = 0` (i.e. `t ∈ ℤ`). For
`t ∉ ℤ` the flow has no fixed points — the start of type-III₁. -/
theorem rotateR_fixed_iff (t : ℝ) (θ : PhaseCircle) :
    rotateR t θ = θ ↔ (↑t : PhaseCircle) = 0 := by
  unfold rotateR
  constructor
  · intro h
    exact add_left_cancel (h.trans (add_zero θ).symm)
  · intro h; rw [h, add_zero]

/-- **REAL — no fixed points off the integers** (the traceless / type-III₁ regime): if `↑t ≠ 0` then
`rotateR t` fixes nothing. -/
theorem rotateR_no_fixed {t : ℝ} (h : (↑t : PhaseCircle) ≠ 0) (θ : PhaseCircle) :
    rotateR t θ ≠ θ := fun hf => h ((rotateR_fixed_iff t θ).mp hf)

/-- **REAL — the type-I → type-III₁ dichotomy.** The finite Frobenius `frob p` always has a fixed
point (`frob p 0 = 0`; with `𝔽ₚˣ` the rest — a trace, type-I); the archimedean flow `rotateR t` with
`↑t ≠ 0` has NONE (no trace, type-III₁). The discrete count dissolves into continuous flow at the
archimedean place. -/
theorem typeIII_dichotomy {p : ℕ} {t : ℝ} (ht : (↑t : PhaseCircle) ≠ 0) :
    frob p 0 = 0 ∧ (∀ θ : PhaseCircle, rotateR t θ ≠ θ) :=
  ⟨by simp [frob_apply], rotateR_no_fixed ht⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `frob_rotateR_commute` (the ax+b / Bost–Connes commutation
   `Fr_p·T_t = T_{p·t}·Fr_p` linking the finite cover to the archimedean modular flow, via
   `AddCircle.coe_nsmul`); `rotateR_fixed_iff` (archimedean flow fixed ⟺ `↑t = 0`); `rotateR_no_fixed`
   + `typeIII_dichotomy` (finite Frobenius has fixed points `𝔽ₚ` = a trace = type-I; archimedean
   irrational flow has none = no trace = type-III₁).

2. **What this establishes (reframe-first).** The structural lift of the finite-places fragment to the
   archimedean place: the cover (`frob p`, multiply, ℤ-quantized) and the modular flow (`rotateR t`,
   translate, ℝ-continuous) are intertwined by the affine commutation (the Bost–Connes `ℤ ⋉ ℝ`
   shape), and the loops' discrete count (`𝔽ₚ`, a trace) dissolves into the traceless type-III₁ flow
   at the archimedean place. Built on shipped `frob`/`rotateR`/`PhaseHolonomyDefect`.

3. **RESIDUAL.** The operator-grade traceless spectral functor 𝒟 over the archimedean place — the
   type-III₁ von Neumann algebra with Hilbert–Pólya faithfulness (spectrum = ζ-zeros) and
   `τ`-equivariance. THE A_DS keystone (deep half of #1), shared by RH / the N=24k tower / the
   generative rate. This module ships the bridge + the type-transition, not the keystone. Does NOT
   prove RH.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms frob_rotateR_commute
#print axioms rotateR_fixed_iff
#print axioms typeIII_dichotomy

end RET.Convergence.RHArchimedeanTypeIIIFlow
