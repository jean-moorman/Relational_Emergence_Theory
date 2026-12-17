/-
Copyright (c) 2026 RET program. GPL-3.0.

# ApproxSpectrumFacts — the elementary facts about approximate spectra (Weyl sequences), rehomed out of
  the ζ-carrying reduction modules.

Three facts with no arithmetic content: what an approximate eigenvalue is, that a contraction's lie in
the closed unit disk, that an isometry's lie on the unit circle, and that the resonance parameter's
modulus reads off a real part. All four are pure normed-space / complex-analysis statements; none
mentions ζ, a zero, or a compression.

They were stranded in modules that do carry ζ — `ApproxSpectrumReduction` and `HomogeneousApproxSpectrum`
(both `import Mathlib.NumberTheory.LSeries.RiemannZeta`, directly or transitively) and
`CompressedTraceReduction` — so any module wanting the *definition* of the approximate spectrum inherited
the arithmetic object through the import closure whether or not it mentioned it. That is the same
situation `ModularFlowSpectralFacts` was created to fix for the modular flow, and this is the same fix
for the spectrum: the facts live here, ζ-free, and the reduction modules import them.

**Continuity.** The vacated homes `export` these names, so `ApproxSpectrumReduction.IsApproxEigenvalue`,
`HomogeneousApproxSpectrum.approxEigenvalue_isometry_norm_one` and
`CompressedTraceReduction.resonance_modulus` still resolve, to *these* constants. There is one constant
per name — an `export` is name resolution, not a second definition — so no consumer changed and nothing
was duplicated.

These are elementary facts and carry no part of an RH argument. RH is open: the weld theorem
(`WeldFixedLocus.selfRelation_on_weld`) concerns fixed points of `gccCollapse` and does not mention ζ, and
the step from ζ's zeros to the weld is equivalent to RH (`RETContentBridges.convergence_iff_RH`) and unproved.

0-sorry / 0-new-axiom; NO `native_decide`; ζ-free (no statement mentions ζ, and the import closure does
not reach `Mathlib.NumberTheory.LSeries.RiemannZeta`).
-/

import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.ApproxSpectrumFacts

open Filter Topology

/-! ## §1 — the approximate spectrum -/

/-- **An approximate eigenvalue (Weyl sequence).** `λ` is an approximate eigenvalue of `T` if there are
unit vectors `ξₙ` with `‖T ξₙ − λ ξₙ‖ → 0`. This captures the FULL spectrum — point and continuous — so
boundary (continuous-spectrum) points are included with no genuine eigenvector. -/
def IsApproxEigenvalue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E → E) (lam : ℂ) : Prop :=
  ∃ ξ : ℕ → E, (∀ n, ‖ξ n‖ = 1) ∧
    Tendsto (fun n => ‖T (ξ n) - lam • ξ n‖) atTop (𝓝 0)

/-! ## §2 — the contraction bound: the spectrum lies in the closed disk -/

/-- **REAL — the contraction bound on the full spectrum.** Every approximate eigenvalue of a contraction
`‖T x‖ ≤ ‖x‖` satisfies `‖λ‖ ≤ 1`. So `σ(T)` lies in the closed unit disk — including the boundary circle
(continuous spectrum). No point eigenvector is needed. -/
theorem approxEigenvalue_norm_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E → E} (hT : ∀ x, ‖T x‖ ≤ ‖x‖) {lam : ℂ} (h : IsApproxEigenvalue T lam) :
    ‖lam‖ ≤ 1 := by
  obtain ⟨ξ, hunit, htend⟩ := h
  have hbound : ∀ n, ‖lam‖ ≤ ‖T (ξ n) - lam • ξ n‖ + 1 := by
    intro n
    have h1 : ‖lam‖ = ‖lam • ξ n‖ := by rw [norm_smul, hunit n, mul_one]
    have h2 : ‖lam • ξ n‖ ≤ ‖lam • ξ n - T (ξ n)‖ + ‖T (ξ n)‖ := by
      simpa using norm_add_le (lam • ξ n - T (ξ n)) (T (ξ n))
    have h3 : ‖T (ξ n)‖ ≤ 1 := by rw [← hunit n]; exact hT (ξ n)
    rw [h1]
    calc ‖lam • ξ n‖ ≤ ‖lam • ξ n - T (ξ n)‖ + ‖T (ξ n)‖ := h2
      _ ≤ ‖lam • ξ n - T (ξ n)‖ + 1 := by linarith
      _ = ‖T (ξ n) - lam • ξ n‖ + 1 := by rw [norm_sub_rev]
  have hlim : Tendsto (fun n => ‖T (ξ n) - lam • ξ n‖ + 1) atTop (𝓝 1) := by
    simpa using htend.add_const 1
  exact ge_of_tendsto hlim (Eventually.of_forall hbound)

/-! ## §3 — the isometry bound: the spectrum lies ON the circle -/

/-- **REAL — the isometry face on the full spectrum.** If `T` is an isometry (`‖T x‖ = ‖x‖` — the
homogeneous / no-privileged-shift flow), every approximate eigenvalue has `‖λ‖ = 1`: the spectrum of an
isometry lies on the unit circle, point AND continuous. No genuine eigenvector is used — only a Weyl
sequence of unit vectors. This is the homogeneity forcing in eigenvector-free form. -/
theorem approxEigenvalue_isometry_norm_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E → E} (hT : ∀ x, ‖T x‖ = ‖x‖) {lam : ℂ} (h : IsApproxEigenvalue T lam) :
    ‖lam‖ = 1 := by
  have hle : ‖lam‖ ≤ 1 := approxEigenvalue_norm_le_one (fun x => le_of_eq (hT x)) h
  obtain ⟨ξ, hunit, htend⟩ := h
  -- reverse bound: 1 = ‖T ξₙ‖ ≤ ‖T ξₙ − λξₙ‖ + ‖λ‖, so ‖λ‖ ≥ 1 − εₙ → 1
  have hge : ∀ n, (1 : ℝ) - ‖T (ξ n) - lam • ξ n‖ ≤ ‖lam‖ := by
    intro n
    have hTunit : ‖T (ξ n)‖ = 1 := by rw [hT (ξ n), hunit n]
    have hlamn : ‖lam • ξ n‖ = ‖lam‖ := by rw [norm_smul, hunit n, mul_one]
    have htri : ‖T (ξ n)‖ ≤ ‖T (ξ n) - lam • ξ n‖ + ‖lam • ξ n‖ := by
      have he : T (ξ n) = (T (ξ n) - lam • ξ n) + lam • ξ n := by abel
      conv_lhs => rw [he]
      exact norm_add_le _ _
    rw [hTunit, hlamn] at htri
    linarith
  have hlim : Tendsto (fun n => (1 : ℝ) - ‖T (ξ n) - lam • ξ n‖) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub htend
  have hge1 : (1 : ℝ) ≤ ‖lam‖ := le_of_tendsto hlim (Eventually.of_forall hge)
  exact le_antisymm hle hge1

/-! ## §4 — the resonance parameter's modulus reads off the real part -/

/-- **REAL — the resonance modulus.** `‖exp(s·(ρ−½))‖ = exp(s·(Re ρ − ½))`: the modulus of the
parametrized eigenvalue is determined by `Re ρ` alone. A statement about `Complex.exp`, with no
arithmetic content whatever. -/
theorem resonance_modulus (s : ℝ) (ρ : ℂ) :
    ‖Complex.exp ((s : ℂ) * (ρ - 1 / 2))‖ = Real.exp (s * (ρ.re - 1 / 2)) := by
  rw [Complex.norm_exp]
  congr 1
  have : ((s : ℂ) * (ρ - 1 / 2)).re = s * (ρ.re - 1 / 2) := by
    simp [Complex.mul_re, Complex.sub_re, Complex.sub_im]
  rw [this]

/-! ## Axiom footprint -/

#print axioms approxEigenvalue_norm_le_one
#print axioms approxEigenvalue_isometry_norm_one
#print axioms resonance_modulus

end RET.Convergence.ApproxSpectrumFacts
