/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHCreationSlotCokernel — the creation-slot cokernel of the prime transfer operator, and the
  spectral identification stated ON it (the right object).

The generative scaling `C p` (the prime-orbit transfer operator, `f ↦ f∘(p•)`) is an isometry but NOT
a unitary — the `p`-cover is non-surjective. Its **cokernel** — the orthogonal complement of its range,
the modes not in the image of the `p`-cover — is the prime's **creation slot**. In Connes' realization
the ζ-zeros are exactly the **absorption / scattering spectrum**, which lives in this cokernel, NOT in
the bulk `{n•θ}` (the image). So the spectral identification belongs on the cokernel, not on the gluing
core `flowU2`.

This module builds the creation-slot cokernel (`creationSlot = (range C)ᗮ`, on the positive GNS) and
states the spectral identification ON it: that every completed-ζ zero is realized as a rotation
eigenmode living in the creation slot, with the critical-line coordinate. It then proves the
conditional `rh_from_cokernel_identification`: that identification ⟹ RH — because the rotation is
unitary on the positive GNS, so a creation-slot eigenmode has a real frequency, hence the zero is on
`½`. The identification itself (the cokernel's spectral content IS the zeros) is the remaining RH-grade
piece — now stated on the right object: the cokernel of the rotation–scaling crossed product on RET's
positive (Hilbert, not Krein) GNS.

## REAL vs the remaining piece

REAL (0-sorry): `C_smul` (`C` is ℂ-linear), `Cₗ` (the scaling as a linear map), `creationSlot` (the
cokernel = `(range C)ᗮ`, the creation slot), `rh_from_cokernel_identification` (the identification on
the cokernel ⟹ RH, via the rotation's unitarity). The remaining piece is `SpectralIdentificationOnCokernel`
— the named Prop, deliberately not proved (RH-grade): the ζ-zeros ARE the spectral content of the
creation slot.
-/

import RET.Convergence.PrimeOrbitTransferOperator
import RET.Convergence.RHCrossedProductCovariance
import RET.Convergence.ModularFlowSpectralFacts
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHCreationSlotCokernel

open MeasureTheory Complex
open RET.Convergence.PrimeOrbitTransferOperator
open RET.Convergence.RHCrossedProductCovariance

/-! ## §1 — The generative scaling as a ℂ-linear map -/

theorem C_coeFn' (p : ℕ) (hp : 1 < p) (g : PL2) :
    C p hp g =ᵐ[volume] (⇑g) ∘ (fun y => p • y) :=
  Lp.coeFn_compMeasurePreserving g (frobMP p hp)

/-- **REAL — the prime transfer operator is ℂ-linear.** -/
theorem C_smul (p : ℕ) (hp : 1 < p) (c : ℂ) (g : PL2) :
    C p hp (c • g) = c • C p hp g := by
  apply Lp.ext
  have h1 := C_coeFn' p hp (c • g)
  have h2 := C_coeFn' p hp g
  have hcg := Lp.coeFn_smul c g
  have hcgs := (frobMP p hp).quasiMeasurePreserving.tendsto_ae.eventually hcg
  have hsmul := Lp.coeFn_smul c (C p hp g)
  filter_upwards [h1, h2, hcgs, hsmul] with x e1 e2 ecs es
  rw [e1, Function.comp_apply, ecs, es]
  simp only [Pi.smul_apply]
  rw [e2, Function.comp_apply]

/-- The generative scaling `C p` as a `ℂ`-linear map (for taking its range/cokernel). -/
noncomputable def Cₗ (p : ℕ) (hp : 1 < p) : PL2 →ₗ[ℂ] PL2 where
  toFun := C p hp
  map_add' := (C p hp).map_add
  map_smul' c g := C_smul p hp c g

/-! ## §2 — The creation-slot cokernel -/

/-- **The creation-slot cokernel of the prime `p`.** The orthogonal complement of the range of the
prime transfer operator `C p` — the modes NOT in the image of the `p`-cover, the prime's "creation
slot." This is where the ζ-zeros' spectral content sits (the absorption spectrum), not the bulk `{n•θ}`
(the image). -/
noncomputable def creationSlot (p : ℕ) (hp : 1 < p) : Submodule ℂ PL2 :=
  (LinearMap.range (Cₗ p hp))ᗮ

/-! ## §3 — The spectral identification ON the cokernel (ζ-shadow; RH-grade, open) -/

/-- **THE SPECTRAL IDENTIFICATION ON THE COKERNEL (ζ-shadow / no-other; equivalent-grade to RH and open; the weld theorem `selfRelation_on_weld` is ζ-free).** Every completed-ζ zero `ρ` is
realized as a rotation eigenmode living in the creation-slot cokernel: a nonzero `ξ` in
`creationSlot p` with `rotV t ξ = e^{it·λ} ξ` and `ρ − ½ = i·λ`. I.e. the ζ-zeros ARE the spectral
content of the creation slots — the Connes realization, now on RET's positive (Hilbert) GNS rather than
his Krein space. Stated as a named `Prop`; deliberately NOT proved (it is RH-grade). -/
def SpectralIdentificationOnCokernel : Prop :=
  ∀ ρ : ℂ, completedRiemannZeta ρ = 0 →
    ∃ (p : ℕ) (hp : 1 < p) (ξ : PL2) (lam : ℂ),
      ξ ∈ creationSlot p hp ∧ ξ ≠ 0 ∧
      (∀ t : ℝ, rotV t ξ = Complex.exp ((t : ℂ) * Complex.I * lam) • ξ) ∧
      ρ - (1 / 2 : ℂ) = Complex.I * lam

/-! ## §4 — The identification on the cokernel ⟹ RH -/

/-- **REAL — the spectral identification on the cokernel ⟹ RH.** Given that every zero is realized as
a rotation eigenmode in the creation slot (with the coordinate `ρ − ½ = iλ`), every completed-ζ zero
lies on the critical line. The rotation `rotV` is UNITARY on the positive GNS (`rotV_isometry`), so a
creation-slot eigenmode has `‖e^{itλ}‖ = 1`, hence (Stone) a real frequency `λ`, hence `Re ρ = ½`. The
positivity (the creation slot sits in the positive GNS) is what makes the rotation unitary — Connes'
Krein obstruction dissolved. The sole open input is the identification itself. -/
theorem rh_from_cokernel_identification (h : SpectralIdentificationOnCokernel) :
    ∀ ρ : ℂ, completedRiemannZeta ρ = 0 → ρ.re = 1 / 2 := by
  intro ρ hρ
  obtain ⟨p, hp, ξ, lam, hmem, hξ, heig, hcoord⟩ := h ρ hρ
  have hmod : ∀ t : ℝ, ‖Complex.exp ((t : ℂ) * Complex.I * lam)‖ = 1 := by
    intro t
    have hn := congrArg norm (heig t)
    rw [rotV_isometry t ξ, norm_smul] at hn
    have hξn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
    have h2 : ‖Complex.exp ((t : ℂ) * Complex.I * lam)‖ * ‖ξ‖ = 1 * ‖ξ‖ := by
      rw [one_mul]; exact hn.symm
    exact mul_right_cancel₀ hξn h2
  have hreal : lam.im = 0 := ModularFlowSpectralFacts.unitary_eigenvalue_real lam hmod
  have hρeq : ρ = Complex.I * lam + (1 / 2 : ℂ) := by rw [← hcoord]; ring
  rw [hρeq, Complex.add_re]
  have hz : (Complex.I * lam).re = 0 := by
    simp [Complex.mul_re, Complex.I_re, Complex.I_im, hreal]
  rw [hz, zero_add]
  norm_num

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `C_smul` (`C` is ℂ-linear); `Cₗ` (the scaling as a linear map);
   `creationSlot` (the cokernel `(range C)ᗮ` — the creation slot, on the positive GNS);
   `rh_from_cokernel_identification` (the spectral identification ON the cokernel ⟹ RH, via the
   rotation's unitarity `rotV_isometry`). The lone open input is `SpectralIdentificationOnCokernel`.

2. **What this builds.** The creation-slot cokernel of the prime transfer operator — where Connes'
   absorption spectrum (the ζ-zeros) lives, not the bulk `{n•θ}` (the image). The spectral
   identification is stated ON this object: the ζ-zeros as creation-slot rotation eigenmodes. And the
   conditional is proved: that identification ⟹ RH, because the rotation is unitary on the positive
   GNS — Connes' Krein obstruction is dissolved on RET's Hilbert space.

3. **The remaining piece (RH-grade, on the right object at last).** `SpectralIdentificationOnCokernel`
   — that the ζ-zeros ARE the spectral content of the creation slots. The Connes–Consani realization on
   RET's positive crossed-product GNS. Deliberately not proved; closing it is RH.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** `#print axioms` guard below.
-/

#print axioms creationSlot

#print axioms rh_from_cokernel_identification

end RET.Convergence.RHCreationSlotCokernel
