/-
Copyright (c) 2026 RET program. GPL-3.0.

# ModularFlowSpectralFacts — the elementary native facts about the modular (rotation) flow,
  rehomed out of the retired classical RH-apparatus.

Three elementary, ζ-free facts that were stranded inside the Hilbert–Pólya / unitarity apparatus
(`RHViaUnitaryModularSpectrum`, `UnitarityForcesCriticalLine`). They are pure Mathlib + `GNSModularData`
content — the *isometry* of the flow, the *modulus-1* of an isometric flow's eigenvalue, and the
*real-frequency* of a unitary one-parameter group's generator — with no classical RH-forcing role. They
are rehomed here so the KEEP modules that use them (`ClosedScaleGroundIsometry`,
`ClosedCascadeAbsorptionSpectrum`, `CharacterGenuineOnGround`, `RHConverterSpectralization`,
`RHCreationSlotCokernel`) no longer depend on the classical apparatus.

These are elementary facts and carry no part of an RH argument. RH is open: the weld theorem
(`WeldFixedLocus.selfRelation_on_weld`) concerns fixed points of `gccCollapse` and does not mention ζ, and
the step from ζ's zeros to the weld is equivalent to RH (`RETContentBridges.convergence_iff_RH`) and unproved.

0-sorry / 0-new-axiom; NO `native_decide`; ζ-free.
-/

import RET.Convergence.GNSModularData

set_option linter.unusedVariables false

namespace RET.Convergence.ModularFlowSpectralFacts

open MeasureTheory

/-- **REAL — the modular flow `flowU2` is an isometry.** `‖flowU2 θ g‖ = ‖g‖` (the rotation preserves
the Haar norm). Native: `Lp.norm_compMeasurePreserving` with the measure-preserving rotation
`GNSModularData.rotMP`. -/
theorem flowU2_isometry (θ : ℝ) (g : GNSModularData.PhaseL2) :
    ‖GNSModularData.flowU2 θ g‖ = ‖g‖ :=
  Lp.norm_compMeasurePreserving g (GNSModularData.rotMP θ)

/-- **REAL — an isometric flow's eigenvalue has modulus 1.** If `T` acts by isometries and `ψ ≠ 0` is an
eigenvector `T ψ = c • ψ`, then `‖c‖ = 1`. Elementary (the flow cannot grow or shrink a norm). -/
theorem eigenvalue_modulus_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →ₗ[ℂ] H) (hT : ∀ x : H, ‖T x‖ = ‖x‖)
    (c : ℂ) (ψ : H) (hψ : ψ ≠ 0) (heig : T ψ = c • ψ) : ‖c‖ = 1 := by
  have h := hT ψ
  rw [heig, norm_smul] at h
  have hpos : ‖ψ‖ ≠ 0 := norm_ne_zero_iff.mpr hψ
  have : ‖c‖ * ‖ψ‖ = 1 * ‖ψ‖ := by rw [one_mul]; exact h
  exact mul_right_cancel₀ hpos this

/-- **REAL — a unitary one-parameter group's generator-eigenvalue is real.** If
`‖exp(t·i·λ)‖ = 1` for all `t : ℝ`, then `Im λ = 0`. Elementary (Stone-type: the generator of a
one-parameter group of isometries has real spectrum). -/
theorem unitary_eigenvalue_real (lam : ℂ)
    (h : ∀ t : ℝ, ‖Complex.exp ((t : ℂ) * Complex.I * lam)‖ = 1) :
    lam.im = 0 := by
  have h1 := h 1
  rw [Complex.norm_exp] at h1
  have hre : (((1 : ℝ) : ℂ) * Complex.I * lam).re = -lam.im := by simp [Complex.mul_re]
  rw [hre] at h1
  have h2 : -lam.im = 0 := Real.exp_eq_exp.mp (h1.trans Real.exp_zero.symm)
  linarith

#print axioms flowU2_isometry
#print axioms eigenvalue_modulus_one
#print axioms unitary_eigenvalue_real

end RET.Convergence.ModularFlowSpectralFacts
