/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheRotationSpectrumSeparatesNothing — the closed-scale rotation's approximate spectrum is the WHOLE
  unit circle, so membership in it distinguishes no content from any other: the realization premise
  `ResonanceZeroParamSpecHom` is, at this witness, equivalent to the conclusion it was supposed to
  deliver

## What this settles

`HomogeneousApproxSpectrum.resonanceSpecHom_implies_RH` is a genuine piece of analysis: an approximate
eigenvalue of an isometry is unimodular, so if the content one cares about is realized in the spectrum
of a homogeneous flow, that content is on the line. `ClosedScaleGroundIsometry.closedScale_zeros_imply_RH`
instantiated it at the closed-scale rotation `flowU2lin θ` on `L²(U(1))`.

The instantiation is empty, and this module proves why, **without importing the target**.

**The forward direction is shipped**: an isometry's approximate spectrum lies in the unit circle
(`approxEigenvalue_isometry_norm_one`). **The converse holds at this witness**: for irrational `θ` every
Fourier mode is an exact eigenvector with eigenvalue `e^{2πinθ}`, those phases are dense
(`ModularSpectrumDensity.modularSpectrum_dense`, Weyl), and a convergent sequence of exact eigenvalues is
a Weyl sequence for its limit. So

  > **`spectrum_is_exactly_the_unit_circle`** — `IsApproxEigenvalue (rot θ) lam ↔ ‖lam‖ = 1`.

The approximate spectrum is not *related to* the unit circle; it **is** the unit circle. Hence:

* **`resonance_in_spectrum_iff_onLine`** — for `s > 0`, `IsApproxEigenvalue (rot θ) (exp (s(ρ−½)))`
  holds **iff** `ρ.re = ½`. The realization premise, evaluated at any `ρ`, is that `ρ` is on the line.
* **`membership_transmits_nothing`** — for **any** predicate `P` whatever, "every `P`-content is realized
  in the spectrum" is equivalent to "every `P`-content is on the line". Nothing is transmitted: the
  antecedent is the consequent, with `P` inert. This is the shape of the retired conditional, with the
  target abstracted into `P` so that no arithmetic object need be named at all.
* **`the_spectrum_separates_nothing`** — the spectrum cannot tell any unimodular number from any other,
  and **`no_irrational_parameter_helps`** — nor does changing the flow parameter. The witness is not
  under-tuned; it is structurally incapable of selecting anything.

That is the whole content of the retirement: not that the conditional is false (it is true), and not
that its premise is unsatisfiable (it is satisfiable — exactly when its conclusion holds), but that the
premise and the conclusion are the same statement at this witness, so the implication moves nothing.
Principle 7 names this failure mode first: *membership relocation* — parking the hard claim as an
assumed premise that is target-equivalent.

## Why it is stated here rather than left as a deletion

A route that cannot work should be refutable, not merely absent; otherwise the next reader re-derives
it. The refutation costs one theorem and imports nothing arithmetic.

## Honest scope

F (0-sorry, no `native_decide`): that an exact eigenvector gives an approximate eigenvalue and that a
convergent sequence of them gives one for the limit; that every unimodular number is in the closed-scale
rotation's approximate spectrum at irrational `θ`; the equivalence with `‖lam‖ = 1`; the resonance-
parameter form; the predicate-abstracted idleness; and the two indistinguishability statements.

**ζ-free, in both senses.** No statement below mentions ζ, a zero, or any arithmetic object — the
idleness is stated over an arbitrary predicate precisely so that it need not — and the import closure
does not reach `Mathlib.NumberTheory.LSeries.RiemannZeta` either. It did until 2026-09-12: the shipped
`IsApproxEigenvalue` and the two spectral bounds lived in modules that import ζ, so wanting the
*definition* of the approximate spectrum pulled the arithmetic object in. They are now rehomed to
`ApproxSpectrumFacts`, ζ-free, and re-exported from their old namespaces — one constant per name, so
this module is about the same antecedent the retired conditional took.

**NOT claimed: that every homogeneous flow's realization premise is idle.** For a general isometry the
approximate spectrum may be a proper subset of the circle, and then the premise is strictly stronger
than the conclusion. What is proved is that *this* witness — the closed-scale rotation — has the whole
circle, which is what makes the instantiation empty.

**NOT claimed: the rational-`θ` case.** There the spectrum is a finite set of roots of unity and the
premise is strictly stronger than the line condition; nothing below addresses it.
-/

import RET.Convergence.CharacterGenuineOnGround
import RET.Convergence.ApproxSpectrumFacts
import RET.Convergence.ModularSpectrumDensity
import RET.Convergence.ModularFlowSpectralFacts
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

set_option linter.unusedVariables false

namespace RET.Convergence.TheRotationSpectrumSeparatesNothing

open Filter Topology AddCircle
open RET.Convergence.RotationFlowEigenvalue (PhaseCircle fourier_coe_one)
open RET.Convergence.GNSModularData (PhaseL2 flowU2 flowU2_diagonal)
open RET.Convergence.CharacterGenuineOnGround (flowU2lin flowU2lin_apply norm_fourierBasis)
open RET.Convergence.ModularFlowSpectralFacts (flowU2_isometry)
open RET.Convergence.ApproxSpectrumFacts
  (IsApproxEigenvalue approxEigenvalue_isometry_norm_one resonance_modulus)
open RET.Convergence.ModularSpectrumDensity (modularSpectrum_dense)

/-! ## §1 — the closed-scale rotation, as the shipped conditional instantiates it -/

/-- The closed-scale flow as a bare self-map — the operator
`ClosedScaleGroundIsometry.closedScale_zeros_imply_RH` fed to the realization premise. -/
noncomputable def rot (θ : ℝ) : PhaseL2 → PhaseL2 := fun g => flowU2lin θ g

/-- **F — it is literally the shipped form.** -/
theorem rot_is_the_shipped_flow (θ : ℝ) : rot θ = (fun g : PhaseL2 => flowU2lin θ g) := rfl

/-- **F — and it is an isometry**, which is the hypothesis the forward direction runs on. -/
theorem rot_isometry (θ : ℝ) (g : PhaseL2) : ‖rot θ g‖ = ‖g‖ := by
  show ‖flowU2lin θ g‖ = ‖g‖
  rw [flowU2lin_apply]
  exact flowU2_isometry θ g

/-! ## §2 — exact eigenvectors, and limits of their eigenvalues, are approximate eigenvalues -/

/-- **F — an exact unit eigenvector gives an approximate eigenvalue.** The constant Weyl sequence. -/
theorem eigenvector_gives_approx {θ : ℝ} {lam : ℂ} {v : PhaseL2} (hv : ‖v‖ = 1)
    (h : rot θ v = lam • v) : IsApproxEigenvalue (rot θ) lam := by
  refine ⟨fun _ => v, fun _ => hv, ?_⟩
  simp [h]

/-- **F — and a convergent sequence of exact eigenvalues gives one for its limit.** The eigenvectors
themselves are the Weyl sequence: `‖T vₖ − λ vₖ‖ = ‖μₖ − λ‖ → 0`. This is the step that turns density
of the eigenvalues into fullness of the approximate spectrum, with no closedness lemma required. -/
theorem approx_of_tendsto {θ : ℝ} {lam : ℂ} {v : ℕ → PhaseL2} {mu : ℕ → ℂ}
    (hv : ∀ k, ‖v k‖ = 1) (heig : ∀ k, rot θ (v k) = mu k • v k)
    (hmu : Tendsto mu atTop (𝓝 lam)) : IsApproxEigenvalue (rot θ) lam := by
  refine ⟨v, hv, ?_⟩
  have hnorm : ∀ k, ‖rot θ (v k) - lam • v k‖ = ‖mu k - lam‖ := by
    intro k
    rw [heig k, ← sub_smul, norm_smul, hv k, mul_one]
  simp only [hnorm]
  have h0 : Tendsto (fun k => mu k - lam) atTop (𝓝 0) := by
    simpa using hmu.sub_const lam
  simpa using h0.norm

/-- **F — every Fourier mode is an exact eigenvector of the flow**, with the eigenvalue the phase. -/
theorem mode_is_eigenvector (θ : ℝ) (n : ℤ) :
    rot θ (fourierBasis (T := (1 : ℝ)) n)
      = (fourier n (↑θ : PhaseCircle)) • (fourierBasis (T := (1 : ℝ)) n) := by
  show flowU2lin θ (fourierBasis (T := (1 : ℝ)) n) = _
  rw [flowU2lin_apply]
  exact flowU2_diagonal θ n

/-! ## §3 — the approximate spectrum IS the whole unit circle -/

/-- **F — every unimodular number is in the spectrum, at irrational `θ`.** Write the target as a phase;
the eigenvalue phases `{n·θ}` are dense (Weyl), so a sequence of exact eigenvalues converges to it, and
their eigenvectors are its Weyl sequence. Nothing arithmetic enters. -/
theorem every_unimodular_is_in_the_spectrum (θ : ℝ) (hθ : Irrational θ)
    (lam : ℂ) (hlam : ‖lam‖ = 1) : IsApproxEigenvalue (rot θ) lam := by
  -- the target, as a point of the phase circle
  obtain ⟨α, hα⟩ := (Complex.norm_eq_one_iff lam).mp hlam
  set x : PhaseCircle := ((α / (2 * Real.pi) : ℝ) : PhaseCircle) with hxdef
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hxval : ((toCircle x : Circle) : ℂ) = lam := by
    have h1 : ((toCircle x : Circle) : ℂ) = fourier 1 x := by
      rw [fourier_apply, one_smul]
    rw [h1, hxdef, fourier_coe_one, ← hα]
    congr 1
    push_cast
    field_simp
  -- the eigenvalue phases are dense, so a sequence of them converges to the target
  have hdense : Dense (Set.range (fun n : ℤ => n • (↑θ : PhaseCircle))) :=
    modularSpectrum_dense θ hθ
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp (hdense x)
  choose N hN using hu_mem
  -- the modes at those indices are the Weyl sequence
  refine approx_of_tendsto (v := fun k => fourierBasis (T := (1 : ℝ)) (N k))
    (mu := fun k => fourier (N k) (↑θ : PhaseCircle))
    (fun k => norm_fourierBasis (N k)) (fun k => mode_is_eigenvector θ (N k)) ?_
  have hcont : Continuous (fun y : PhaseCircle => ((toCircle y : Circle) : ℂ)) := by fun_prop
  have hmu : ∀ k, fourier (N k) (↑θ : PhaseCircle) = ((toCircle (u k) : Circle) : ℂ) := by
    intro k
    have h : (N k) • (↑θ : PhaseCircle) = u k := hN k
    rw [fourier_apply, h]
  simp only [hmu]
  rw [← hxval]
  exact (hcont.tendsto x).comp hu_tend

/-- **F — THE SPECTRUM IS EXACTLY THE UNIT CIRCLE.** Forward: an approximate eigenvalue of an isometry
is unimodular (shipped). Backward: §3. So at irrational `θ` the closed-scale rotation's approximate
spectrum is the entire circle — every unimodular number, and nothing else. -/
theorem spectrum_is_exactly_the_unit_circle (θ : ℝ) (hθ : Irrational θ) (lam : ℂ) :
    IsApproxEigenvalue (rot θ) lam ↔ ‖lam‖ = 1 := by
  constructor
  · intro h
    exact approxEigenvalue_isometry_norm_one (rot_isometry θ) h
  · intro h
    exact every_unimodular_is_in_the_spectrum θ hθ lam h

/-! ## §4 — so the realization premise IS its own conclusion -/

/-- **F — THE PREMISE, EVALUATED.** For `s > 0`, the resonance parameter of `ρ` is in the spectrum
**iff** `ρ` is on the line. The realization premise says nothing about `ρ` beyond what it was supposed
to establish. -/
theorem resonance_in_spectrum_iff_onLine (θ : ℝ) (hθ : Irrational θ) (s : ℝ) (hs : 0 < s) (ρ : ℂ) :
    IsApproxEigenvalue (rot θ) (Complex.exp ((s : ℂ) * (ρ - 1 / 2))) ↔ ρ.re = 1 / 2 := by
  rw [spectrum_is_exactly_the_unit_circle θ hθ, resonance_modulus]
  constructor
  · intro h
    have hz : s * (ρ.re - 1 / 2) = 0 := Real.exp_eq_exp.mp (h.trans Real.exp_zero.symm)
    rcases mul_eq_zero.mp hz with h0 | hre
    · exact absurd h0 hs.ne'
    · linarith
  · intro h
    rw [h]
    simp

/-- **F — MEMBERSHIP TRANSMITS NOTHING.** For **any** predicate `P` on contents, "every `P`-content is
realized in the closed-scale spectrum" is *equivalent to* "every `P`-content is on the line". The
predicate is inert: whatever `P` names, the realization premise and the conclusion are one statement.

This is the retired conditional's shape, with the target abstracted away — so the emptiness is visible
without naming any arithmetic object. -/
theorem membership_transmits_nothing (θ : ℝ) (hθ : Irrational θ) (s : ℝ) (hs : 0 < s)
    (P : ℂ → Prop) :
    (∀ ρ : ℂ, P ρ → IsApproxEigenvalue (rot θ) (Complex.exp ((s : ℂ) * (ρ - 1 / 2))))
      ↔ (∀ ρ : ℂ, P ρ → ρ.re = 1 / 2) :=
  ⟨fun h ρ hρ => (resonance_in_spectrum_iff_onLine θ hθ s hs ρ).mp (h ρ hρ),
   fun h ρ hρ => (resonance_in_spectrum_iff_onLine θ hθ s hs ρ).mpr (h ρ hρ)⟩

/-! ## §5 — the witness is not under-tuned: it separates nothing, at any parameter -/

/-- **F — the spectrum cannot tell one unimodular number from another.** Membership is constant on the
circle, so it selects no content whatever. -/
theorem the_spectrum_separates_nothing (θ : ℝ) (hθ : Irrational θ) (lam₁ lam₂ : ℂ)
    (h₁ : ‖lam₁‖ = 1) (h₂ : ‖lam₂‖ = 1) :
    IsApproxEigenvalue (rot θ) lam₁ ↔ IsApproxEigenvalue (rot θ) lam₂ := by
  rw [spectrum_is_exactly_the_unit_circle θ hθ, spectrum_is_exactly_the_unit_circle θ hθ, h₁, h₂]

/-- **F — and no choice of the flow parameter helps.** Any two irrational rotations have the same
approximate spectrum, so the emptiness is not an artifact of a badly chosen `θ`. -/
theorem no_irrational_parameter_helps (θ₁ θ₂ : ℝ) (h₁ : Irrational θ₁) (h₂ : Irrational θ₂) (lam : ℂ) :
    IsApproxEigenvalue (rot θ₁) lam ↔ IsApproxEigenvalue (rot θ₂) lam := by
  rw [spectrum_is_exactly_the_unit_circle θ₁ h₁, spectrum_is_exactly_the_unit_circle θ₂ h₂]

/-! ## §6 — capstone -/

/-- **F (capstone) — the closed-scale rotation's spectrum separates nothing.**

(i) The flow is an isometry, so its approximate spectrum lies in the unit circle — the direction the
shipped conditional runs on.
(ii) At irrational `θ` every unimodular number is in that spectrum: the Fourier modes are exact
eigenvectors, their eigenvalues are dense by Weyl, and their eigenvectors are the Weyl sequence for any
limit. So the spectrum **is** the circle, exactly.
(iii) Hence the realization premise at `ρ` holds iff `ρ` is on the line, and for any predicate `P`
whatever, "every `P`-content is realized" is equivalent to "every `P`-content is on the line". The
implication moves nothing.
(iv) And the witness is not under-tuned: membership is constant across the circle, and every irrational
parameter gives the same spectrum. -/
theorem the_rotation_spectrum_separates_nothing (θ : ℝ) (hθ : Irrational θ) (s : ℝ) (hs : 0 < s) :
    (∀ g : PhaseL2, ‖rot θ g‖ = ‖g‖) ∧
    (∀ lam : ℂ, IsApproxEigenvalue (rot θ) lam ↔ ‖lam‖ = 1) ∧
    (∀ ρ : ℂ, IsApproxEigenvalue (rot θ) (Complex.exp ((s : ℂ) * (ρ - 1 / 2))) ↔ ρ.re = 1 / 2) ∧
    (∀ P : ℂ → Prop,
      (∀ ρ : ℂ, P ρ → IsApproxEigenvalue (rot θ) (Complex.exp ((s : ℂ) * (ρ - 1 / 2))))
        ↔ (∀ ρ : ℂ, P ρ → ρ.re = 1 / 2)) ∧
    (∀ lam₁ lam₂ : ℂ, ‖lam₁‖ = 1 → ‖lam₂‖ = 1 →
      (IsApproxEigenvalue (rot θ) lam₁ ↔ IsApproxEigenvalue (rot θ) lam₂)) :=
  ⟨rot_isometry θ,
   spectrum_is_exactly_the_unit_circle θ hθ,
   resonance_in_spectrum_iff_onLine θ hθ s hs,
   membership_transmits_nothing θ hθ s hs,
   fun lam₁ lam₂ h₁ h₂ => the_spectrum_separates_nothing θ hθ lam₁ lam₂ h₁ h₂⟩

/-! ## Axiom footprint -/

#print axioms rot_isometry
#print axioms eigenvector_gives_approx
#print axioms approx_of_tendsto
#print axioms mode_is_eigenvector
#print axioms every_unimodular_is_in_the_spectrum
#print axioms spectrum_is_exactly_the_unit_circle
#print axioms resonance_in_spectrum_iff_onLine
#print axioms membership_transmits_nothing
#print axioms the_spectrum_separates_nothing
#print axioms no_irrational_parameter_helps
#print axioms the_rotation_spectrum_separates_nothing

end RET.Convergence.TheRotationSpectrumSeparatesNothing
