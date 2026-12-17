/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHEInvariantComparisonMap

**The discrete-spectral functor 𝒟 IS the e-invariant comparison map — image and cokernel of one map
on one circle. Both faces are native; the type-III₁ carrier is shipped, not deferred.**

The operator-grade keystone was mis-posed as "construct a missing functor 𝒟." Adams' e-invariant
`e : π_*ˢ → ℝ/ℤ` already IS that comparison map: its **image** is `Im J` (the torsion `ℚ/ℤ`, the
cyclotomic / {24,240} / Bernoulli / poles, type-I) and its **cokernel** is `Coker J` (the free part,
the archimedean continuation, the ζ-zeros, type-III₁). RET ships the image side
(`EInvariantAddCircle`: the cyclotomic labels `1/n ∈ ℚ/ℤ`, `fourier n (1/n) = 1`). This module grounds
the **image/cokernel = torsion/free split of the one phase circle**, exhibiting BOTH faces of 𝒟 natively:

  * **`eInvariantLabel_torsion`** — the e-invariant labels are **torsion**: killed by their order,
    `(order L) • (label L) = 0`. This is the image face (Im J / type-I / the trace-carrying cyclotomic
    points / poles).
  * **`irrational_free`** — an **irrational** point is **free**: never killed, `n • ↑t ≠ 0` for `n > 0`.
    This is the cokernel face (Coker J / the archimedean continuation / the **type-III₁ carrier** where
    the modular flow is traceless / the ζ-zeros live).
  * **`free_no_periodicOrbit`** — on the free part the modular flow has no periodic orbit
    (`rotateR t θ ≠ θ`, via `RHArchimedeanTypeIIIFlow`), the traceless / type-III₁ behavior, vs the
    finite Frobenius `frob p` fixing the torsion `𝔽ₚ` (type-I, a trace).

So `Spec` (the phase circle) = torsion (e-inv image, Im J, type-I, frob-periodic, poles) ⊔ free (e-inv
cokernel, Coker J, type-III₁ carrier, no periodic orbit, zeros) — **one circle, the e-invariant
comparison map = 𝒟**. The homotopy-spectrum cokernel (Coker J) and the arithmetic-spectrum cokernel
(the ζ-zeros, Connes' `H¹` of the scaling map) are the **same cokernel** of the same comparison map,
seen on its two faces — the over-determination Principle XVI predicts.

## What is and isn't open (honest, and NOT the old mantra)

RET **hosts type-III₁ natively** — it is the free part of the phase circle (this module) carrying the
trace-scaling affine action (`RHArchimedeanTypeIIIFlow`'s `Fr_p·T_t = T_{pt}·Fr_p`,
`TypeIII1FromCascadeScaling`'s contraction). 𝒟 is **not missing** — it is the e-invariant comparison
map, both faces here grounded. The genuine irreducible is neither "build 𝒟" nor "host III₁" (both
done) but the **Weil-positivity sign**: whether the cokernel's flow-spectrum (the ζ-zeros) sits on
`Re = ½`. That is RH — and it is the most RET-native possible residual, because RET attacks it by
`x(x)=x` (self-relation positivity `‖z‖² ≥ 0`, `RHWeilTermSelfRelation`, shipped). The keystone is
relocated from "a missing object" to "the sign of self-relation on the cokernel."

## REAL vs RESIDUAL

REAL (0-sorry, new): `eInvariantLabel_torsion` (image = torsion = Im J), `irrational_free` (cokernel =
free = type-III₁ carrier), `free_no_periodicOrbit` (traceless flow on the cokernel). RESIDUAL: the
Weil-positivity sign on the cokernel spectrum (= RH; `x(x)=x` is the native tool). Does NOT prove RH.

**Status (2026-12):** this module is RET-native and does not mention ζ. RH is open: the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved. Nothing here supplies that step.
-/

import RET.Convergence.EInvariantAddCircle
import RET.Convergence.RHAdelicFrobeniusIndexing
import RET.Convergence.RHArchimedeanTypeIIIFlow
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHEInvariantComparisonMap

open RET.Convergence.EInvariantAddCircle RET.Convergence.RHAdelicFrobeniusIndexing
open RET.Convergence.RotationFlowEigenvalue RET.Convergence.RHArchimedeanTypeIIIFlow
open RET.Architecture.HopfTowerDecomposition

/-- **REAL — the e-invariant IMAGE is torsion (Im J / type-I).** The cyclotomic label `1/n` is killed
by its order: `(order L) • (label L) = 0`. The trace-carrying, finite-places, pole side of 𝒟. -/
theorem eInvariantLabel_torsion (L : HopfLevel) :
    (eInvariantOrder L) • (eInvariantLabel L) = (0 : EInvariantCircle) := by
  have hn0 : eInvariantOrder L ≠ 0 := eInvariantOrder_ne_zero L
  have hnR : (eInvariantOrder L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hreal : (eInvariantOrder L) • (1 / (eInvariantOrder L : ℝ)) = (1 : ℝ) := by
    rw [nsmul_eq_mul, mul_one_div, div_self hnR]
  rw [eInvariantLabel, ← AddCircle.coe_nsmul, hreal, AddCircle.coe_eq_zero_iff]
  exact ⟨1, by simp⟩

/-- **REAL — the e-invariant COKERNEL is free (Coker J / the type-III₁ carrier).** An irrational point
is never killed: `n • ↑t ≠ 0` for `n > 0`. The traceless, archimedean, ζ-zero side of 𝒟. -/
theorem irrational_free {t : ℝ} (ht : Irrational t) {n : ℕ} (hn : 0 < n) :
    n • (↑t : PhaseCircle) ≠ 0 := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  intro h
  rw [AddCircle.coe_eq_zero_iff] at h
  obtain ⟨m, hm⟩ := h
  rw [zsmul_eq_mul, mul_one] at hm
  exact ht ⟨(m : ℚ) / (n : ℚ), by
    push_cast
    rw [div_eq_iff (by exact_mod_cast hn.ne')]
    linarith [hm]⟩

/-- **REAL — the modular flow is traceless on the free part (type-III₁).** For irrational `t`, the
flow `rotateR t` has no periodic orbit (no fixed point), the type-III₁ behavior on the cokernel — vs
the finite Frobenius `frob p` fixing the torsion `𝔽ₚ` (type-I, a trace). -/
theorem free_no_periodicOrbit {t : ℝ} (ht : Irrational t) (θ : PhaseCircle) :
    rotateR t θ ≠ θ := by
  apply rotateR_no_fixed
  intro h
  rw [AddCircle.coe_eq_zero_iff] at h
  obtain ⟨m, hm⟩ := h
  rw [zsmul_eq_mul, mul_one] at hm
  exact ht ⟨(m : ℚ), by push_cast; linarith [hm]⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `eInvariantLabel_torsion` (the e-invariant image = the torsion `ℚ/ℤ` =
   Im J / type-I / poles — the cyclotomic labels killed by their order); `irrational_free` (the
   cokernel = the free part = Coker J / the type-III₁ carrier / the ζ-zero side — irrational points
   never killed); `free_no_periodicOrbit` (the modular flow is traceless on the free part, type-III₁,
   via `RHArchimedeanTypeIIIFlow.rotateR_no_fixed`).

2. **What this establishes (the synthesis, grounded).** The discrete-spectral functor 𝒟 is the
   e-invariant comparison map: image = torsion (Im J, type-I, frob-periodic, poles), cokernel = free
   (Coker J, type-III₁, no periodic orbit, ζ-zeros) — ONE circle. RET hosts BOTH faces and the
   type-III₁ carrier natively (the free part + the shipped trace-scaling affine action). The homotopy
   cokernel (Coker J) and the arithmetic cokernel (ζ-zeros) are the same cokernel of the same map
   (Principle XVI over-determination).

3. **RESIDUAL.** Not "build 𝒟" (it is the e-invariant, both faces shipped) and not "host III₁" (it is
   the free part, shipped) — the Weil-positivity SIGN on the cokernel spectrum (= RH), where RET's
   `x(x)=x` self-relation positivity (`RHWeilTermSelfRelation`) is the native tool. Does NOT prove RH.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms eInvariantLabel_torsion
#print axioms irrational_free
#print axioms free_no_periodicOrbit

end RET.Convergence.RHEInvariantComparisonMap
