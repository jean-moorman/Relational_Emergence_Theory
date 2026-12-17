/-
Copyright (c) 2026 RET program. GPL-3.0.

# CompressedTraceReduction — step 3, the first genuine reduction: the compression's contraction bound
  delivers `Re ρ ≤ ½`, and the functional equation gives RH — GIVEN the resonance=zero parametrization.

The arc built the right object: the **contraction** compression `T_s` on a one-sided (absorbing) cokernel,
with eigenvalues in the closed unit disk `‖λ‖ ≤ 1` (`compression_eigenvalue_norm_le_one`, free from
positivity). Step 3 is the spectral identification — that the ζ-zeros are the resonances of `T_s`. This
module states that target precisely and proves the first genuine reduction off it.

## The parametrization (the ζ-side target, stated precisely; open)

RH is open. The weld theorem (`WeldFixedLocus.selfRelation_on_weld`) concerns fixed points of `gccCollapse`
and does not mention ζ, and the step from ζ's zeros to the weld is equivalent to RH
(`RETContentBridges.convergence_iff_RH`) and unproved. `ResonanceZeroParam` below implies RH (with the
functional equation); `ResonanceZeroParam` is not proved.

`ResonanceZeroParam s`: every completed-ζ zero `ρ` is a genuine eigenmode of the compression `T_s` (on
some adelic cokernel `K`) with eigenvalue **`λ_ρ = exp(s·(ρ − ½))`** — the resonance↔zero map (Connes'
realization on RET's positive crossed product). This does NOT presuppose where `ρ` sits; it is the open
spectral identification.

## The first reduction (0-sorry) — and why it is non-circular

`resonance_modulus`: `‖exp(s·(ρ−½))‖ = exp(s·(Re ρ − ½))`. So the eigenvalue's modulus reads off `Re ρ`.

`resonance_param_forces_left` (the genuine reduction): `ResonanceZeroParam s` (for `s > 0`) ⟹ every zero
has **`Re ρ ≤ ½`**. The mechanism is the SHIPPED contraction bound: `T_s` is a contraction, so `λ_ρ`'s
modulus is `≤ 1` *for free*, hence `exp(s(Re ρ − ½)) ≤ 1`, hence `Re ρ ≤ ½`. **It uses only `‖λ‖ ≤ 1`
(the disk), never `‖λ‖ = 1` (the circle)** — so it is not the RH-equivalent unitary assumption. A zero
with `Re ρ > ½` would need a compression eigenvalue of modulus `> 1`, which a contraction cannot have —
this is exactly why the contraction is the right object.

`resonance_param_implies_RH`: with the **functional equation** `completedRiemannZeta (1−ρ) =
completedRiemannZeta ρ`, the dual zero `1−ρ` also satisfies `Re(1−ρ) ≤ ½`, i.e. `Re ρ ≥ ½`. Together:
`Re ρ = ½` — **RH**.

## What this says about the program

RH is open; this module does not prove it. This reduction works on the ζ side:
it isolates `ResonanceZeroParam` (the resonance=zero / Connes operator-realization on the cokernel — an
unproved statement that implies RH), and shows the rest is FREE: the contraction bound (already
shipped) gives one half, the
functional equation gives the other. Notably it needs only the one-sided bound `‖λ‖ ≤ 1` — **Weil
positivity (`‖λ‖ = 1`, resonances on the circle) is not separately required**; the contraction inequality
plus FE-symmetry suffice. The open ζ-side content is the parametrization itself — realizing the zeros as
compression eigenmodes — which is RH-grade (a `Re ρ > ½` zero is exactly what the contraction forbids, so
the realization is the whole problem, correctly localized). NOT a wall: it is Connes' realization on the
right object, and the reduction shows precisely how little extra is needed once it is in hand.

## REAL vs RESIDUAL

REAL (0-sorry): `resonance_modulus` (the eigenvalue modulus reads off `Re ρ`); `resonance_param_forces_left`
(the contraction bound ⟹ `Re ρ ≤ ½`); `resonance_param_implies_RH` (+ functional equation ⟹ RH). RESIDUAL:
`ResonanceZeroParam` — the resonance=zero parametrization (Connes' realization on the adelic cokernel),
the single remaining open object.
-/

import RET.Convergence.AdelicCompressionContraction
import RET.Convergence.ApproxSpectrumFacts
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.CompressedTraceReduction

open RET.Convergence.CoupledCrossedProductGNS
open RET.Convergence.AdelicCompressionContraction
open RET.Convergence.ApproxSpectrumFacts

/-! ## §1 — The eigenvalue modulus reads off `Re ρ`: rehomed, ζ-free

`resonance_modulus` is a statement about `Complex.exp` and carried no arithmetic, but living here it
dragged this module's `RiemannZeta` import into the closure of everything that used it. It now lives in
`ApproxSpectrumFacts` (ζ-free) and is re-exported, so `CompressedTraceReduction.resonance_modulus` still
resolves — to the one constant. -/

export RET.Convergence.ApproxSpectrumFacts (resonance_modulus)

/-! ## §2 — The resonance=zero parametrization (the ζ-side target; open) -/

/-- **THE ζ-SIDE TARGET (open; it implies RH and is not proved).** `ResonanceZeroParam s`: every completed-ζ zero `ρ` is realized as a
genuine eigenmode of the compression `T_s` on some adelic cokernel `K`, with eigenvalue
`λ_ρ = exp(s·(ρ − ½))` — the resonance↔zero map. Connes' spectral realization on RET's positive
crossed-product GNS. Does NOT presuppose `Re ρ`. -/
def ResonanceZeroParam (s : ℝ) : Prop :=
  ∀ ρ : ℂ, completedRiemannZeta ρ = 0 →
    ∃ (K : Submodule ℂ CoupledGNS) (hK : K.HasOrthogonalProjection) (ξ : K),
      ξ ≠ 0 ∧ @compression K hK s ξ = Complex.exp ((s : ℂ) * (ρ - 1 / 2)) • ξ

/-! ## §3 — The first reduction: contraction bound ⟹ `Re ρ ≤ ½` -/

/-- **REAL — the genuine reduction.** Given the resonance=zero parametrization (`s > 0`), the compression's
contraction bound forces every ζ-zero into the closed left half-strip `Re ρ ≤ ½`. Uses only `‖λ‖ ≤ 1`
(the disk), never `‖λ‖ = 1` — the contraction, not unitarity, does the work. -/
theorem resonance_param_forces_left (s : ℝ) (hs : 0 < s) (h : ResonanceZeroParam s) :
    ∀ ρ : ℂ, completedRiemannZeta ρ = 0 → ρ.re ≤ 1 / 2 := by
  intro ρ hρ
  obtain ⟨K, hK, ξ, hξ, heig⟩ := h ρ hρ
  have hle := @compression_eigenvalue_norm_le_one K hK s ξ
    (Complex.exp ((s : ℂ) * (ρ - 1 / 2))) hξ heig
  rw [resonance_modulus] at hle
  -- `exp (s (Re ρ − ½)) ≤ 1 = exp 0 ⟹ s (Re ρ − ½) ≤ 0`
  have hmul : s * (ρ.re - 1 / 2) ≤ 0 := by
    have h0 : Real.exp (s * (ρ.re - 1 / 2)) ≤ Real.exp 0 := by rwa [Real.exp_zero]
    exact Real.exp_le_exp.mp h0
  -- `s > 0 ⟹ Re ρ − ½ ≤ 0`
  by_contra hcon
  rw [not_le] at hcon
  have hpos : 0 < s * (ρ.re - 1 / 2) := mul_pos hs (by linarith)
  linarith

/-! ## §4 — The full reduction: + functional equation ⟹ RH -/

/-- **REAL — the reduction to RH.** Given the resonance=zero parametrization (`s > 0`), the functional
equation `completedRiemannZeta (1−ρ) = completedRiemannZeta ρ` makes the dual zero `1−ρ` also land in
`Re ≤ ½`, i.e. `Re ρ ≥ ½`. With §3's `Re ρ ≤ ½`, every completed-ζ zero lies on `Re ρ = ½` — **RH** —
contingent only on the parametrization. -/
theorem resonance_param_implies_RH (s : ℝ) (hs : 0 < s) (h : ResonanceZeroParam s) :
    ∀ ρ : ℂ, completedRiemannZeta ρ = 0 → ρ.re = 1 / 2 := by
  intro ρ hρ
  have h1 : ρ.re ≤ 1 / 2 := resonance_param_forces_left s hs h ρ hρ
  have hρ2 : completedRiemannZeta (1 - ρ) = 0 := by
    rw [completedRiemannZeta_one_sub]; exact hρ
  have h2 : (1 - ρ).re ≤ 1 / 2 := resonance_param_forces_left s hs h (1 - ρ) hρ2
  rw [Complex.sub_re, Complex.one_re] at h2
  linarith

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `resonance_modulus` (the parametrized eigenvalue's modulus is
   `exp(s(Re ρ−½))`); `ResonanceZeroParam` (the open ζ-side target — zeros as compression eigenmodes via
   `λ_ρ = exp(s(ρ−½))`); `resonance_param_forces_left` (the contraction bound `‖λ‖ ≤ 1` ⟹ `Re ρ ≤ ½`);
   `resonance_param_implies_RH` (+ functional equation ⟹ `Re ρ = ½`).

2. **What this reduction is.** Step 3 wired to the analytic side: the SHIPPED contraction bound (free,
   from positivity) delivers `Re ρ ≤ ½` once the zeros are parametrized as compression eigenmodes, and the
   functional equation gives the symmetric half. Non-circular: it uses only `‖λ‖ ≤ 1` (the disk), never
   `‖λ‖ = 1` (the circle / unitarity). Weil positivity (`‖λ‖ = 1`) is NOT separately needed — contraction
   + FE suffice.

3. **The ζ-side operator-realization (open).** `ResonanceZeroParam` — the resonance=zero realization
   (Connes on the adelic cokernel) — implies RH and is not proved; RH is open (the weld theorem
   `selfRelation_on_weld` does not mention ζ). Correctly localized: a `Re ρ > ½` zero is precisely what the contraction
   forbids, so realizing the zeros as compression eigenmodes is the operator-grade recovery — the right
   object is in hand and the reduction shows how little extra is needed.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** `#print axioms` guard below.
-/

#print axioms resonance_modulus

#print axioms resonance_param_forces_left

#print axioms resonance_param_implies_RH

end RET.Convergence.CompressedTraceReduction
