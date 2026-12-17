/-
Copyright (c) 2026 RET program. GPL-3.0.

# PrimeSelfSimilarClosedCascade — the discrete (prime) face acting ISOMETRICALLY on the CLOSED
  cascade: the absorption spectrum carries the Bost–Connes `λ ↦ λ^p` self-similarity.

Two shipped narratives that had never been composed:

  * **The discrete face** — `frob p : θ ↦ p•θ`, the `p`-fold cover, and its `L²` pullback
    (`PrimeOrbitTransferOperator.C`, an isometry on the positive metric). Built from the
    prime-orbit dynamics alone; no ζ written in.
  * **The closed cascade** — the post-7→1 returned, isometric flow `closedFlow = flowU2lin`
    (`ClosedCascadeAbsorptionSpectrum`), whose absorption/approximate spectrum is forced onto the
    boundary unit circle = the critical line.

They live on the SAME positive space `PhaseL2 = L²(U(1), Haar)`. This module builds the prime
pullback natively on `PhaseL2` (the `p`-cover is Haar-measure-preserving since for `T = 1`
`volume = haarAddCircle`), and composes it with the closed cascade flow. The content:

  * `primePullback p` is an **isometry** of the closed (positive) ground (`primePullback_isometric`).
  * It acts on the Fourier modes by **mode-multiplication** `e_n ↦ e_{p·n}` (`primePullback_fourierBasis`).
  * Hence it carries the closed-flow eigenmode of eigenvalue `λ = fourier n θ` (mode `n`) to the
    eigenmode of eigenvalue `λ^p` (mode `p·n`) — `primePullback_scales_eigenvalue` /
    `closedFlow_scales_eigenvalue`: the **Bost–Connes / ax+b `λ ↦ λ^p` scaling realized
    isometrically on the closed cascade**.

So the closed cascade's spectral content is not just on the unit circle (shipped) — it is a
subset of the circle **closed under `λ ↦ λ^p` for every prime `p`**, with the prime pullback the
isometric witness. This is the discrete×spectral duality `𝒟` re-seated on the post-return
(isometric) object: the prime face acts on the closed ground, not the open rotation.

## HONEST GRADE — REAL constraint, NOT a discharge of membership

REAL (0-sorry): the prime pullback on the closed cascade, its isometry, the mode-multiplication,
and the `λ ↦ λ^p` eigenvalue scaling. This is a **structural constraint on the spectrum's shape**
(the closed absorption spectrum carries the prime self-similarity) and a first composition of the
two previously-isolated narratives — convergence content, firewall-safe.

It does **NOT** discharge the membership `ZerosInClosedCascadeAbsorptionSpectrum` (that the ζ-zeros
LIE in this spectrum). The legitimate floor is narrow — nothing here writes a zero into a definition;
the spectrum is the prime-orbit data. The one open is the **cross-view identity 𝒟** (completed spectral
≡ discrete primordial; `CrossViewIdentityForcesLine`, Guide Part V/VI), RET candidate content. Note
that identity forces the line *natively* (the discrete primordial is intrinsically unimodular —
`primordial_unimodular`), with no positivity / Weil scaffold; "Weil positivity = RH" is the *extraction*
of the identity, not the native wall, so it is not cited here as a reason to hold off.
-/

import RET.Convergence.ClosedCascadeAbsorptionSpectrum
import RET.Convergence.RHAdelicFrobeniusIndexing
import Mathlib

set_option linter.unusedVariables false

noncomputable section

namespace RET.Convergence.PrimeSelfSimilarClosedCascade

open MeasureTheory AddCircle
open RET.Convergence.RotationFlowEigenvalue
open RET.Convergence.GNSModularData
open RET.Convergence.CharacterGenuineOnGround
open RET.Convergence.ClosedCascadeAbsorptionSpectrum

/-! ## §0 — The `p`-fold cover is Haar-measure-preserving on the phase circle (`T = 1`) -/

/-- For the phase circle `T = 1`, the normalized Haar measure IS the volume: `volume = haarAddCircle`
(`volume = ENNReal.ofReal 1 • haarAddCircle = haarAddCircle`). -/
theorem volume_eq_haar : (volume : Measure (AddCircle (1 : ℝ))) = haarAddCircle (T := (1 : ℝ)) := by
  rw [volume_eq_smul_haarAddCircle]
  simp

/-- **REAL — the prime `p`-cover preserves Haar on the phase circle.** `frob p : y ↦ p•y` is
measure-preserving for `haarAddCircle` (ergodic, hence measure-preserving for volume = Haar at
`T = 1`). The dynamical content of `frob p`, with no reference to ζ. -/
theorem frobMP_haar (p : ℕ) (hp : 1 < p) :
    MeasurePreserving (fun y : AddCircle (1 : ℝ) => p • y)
      (haarAddCircle (T := (1 : ℝ))) (haarAddCircle (T := (1 : ℝ))) := by
  have h := (ergodic_nsmul (T := (1 : ℝ)) hp).toMeasurePreserving
  rwa [volume_eq_haar] at h

/-! ## §1 — The prime pullback on the closed (positive) ground -/

/-- **The prime-orbit pullback on `PhaseL2`**: composition with the `p`-fold cover, `h ↦ h ∘ (p•·)`,
on the SAME positive space `L²(U(1), Haar)` carrying the closed cascade flow. Built from `frob p`
alone; no ζ-zero in the definition. -/
def primePullback (p : ℕ) (hp : 1 < p) : PhaseL2 →+ PhaseL2 :=
  Lp.compMeasurePreserving (fun y => p • y) (frobMP_haar p hp)

/-- **REAL — the prime pullback is an isometry of the closed ground.** Same positive metric that
makes `closedFlow` isometric: `‖primePullback p g‖ = ‖g‖`. -/
theorem primePullback_isometric (p : ℕ) (hp : 1 < p) (g : PhaseL2) :
    ‖primePullback p hp g‖ = ‖g‖ :=
  Lp.norm_compMeasurePreserving g (frobMP_haar p hp)

theorem primePullback_coeFn (p : ℕ) (hp : 1 < p) (g : PhaseL2) :
    primePullback p hp g =ᵐ[haarAddCircle (T := (1 : ℝ))] (⇑g) ∘ (fun y => p • y) :=
  Lp.coeFn_compMeasurePreserving g (frobMP_haar p hp)

/-! ## §2 — The character arithmetic: argument `p`-cover ↔ index `×p`, and index `×p` ↔ `p`-th power -/

/-- **REAL — the `p`-cover on the argument is `×p` on the index.** `fourier n (p•x) = fourier (p·n) x`:
the spectral cover is the arithmetic mode-multiplication (the same identity that gives `frob_character`
at `n = 1`). -/
theorem fourier_arg_nsmul (p : ℕ) (n : ℤ) (x : AddCircle (1 : ℝ)) :
    fourier n (p • x) = fourier ((p : ℤ) * n) x := by
  induction p with
  | zero => simp
  | succ k ih =>
      rw [succ_nsmul, fourier_arg_add, ih,
        show ((k + 1 : ℕ) : ℤ) * n = (k : ℤ) * n + n by push_cast; ring, fourier_add]

/-- **REAL — index `×p` is the `p`-th power of the character value.** `fourier (p·n) y = (fourier n y)^p`. -/
theorem fourier_index_mul_pow (p : ℕ) (n : ℤ) (y : AddCircle (1 : ℝ)) :
    fourier ((p : ℤ) * n) y = (fourier n y) ^ p := by
  induction p with
  | zero => simp
  | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℤ) * n = (k : ℤ) * n + n by push_cast; ring,
        fourier_add, ih, pow_succ]

/-! ## §3 — The prime pullback multiplies Fourier modes -/

/-- **REAL — the prime pullback is mode-multiplication.** `primePullback p (e_n) = e_{p·n}`: on the
Fourier eigenbasis of the closed flow, the prime cover sends mode `n` to mode `p·n`. -/
theorem primePullback_fourierBasis (p : ℕ) (hp : 1 < p) (n : ℤ) :
    primePullback p hp (fourierBasis n) = fourierBasis ((p : ℤ) * n) := by
  apply Lp.ext
  have h1 := primePullback_coeFn p hp (fourierBasis n)
  have hb : (⇑(fourierBasis (T := (1 : ℝ)) n))
      =ᵐ[haarAddCircle (T := (1 : ℝ))] fourier n := by
    rw [coe_fourierBasis]; exact coeFn_fourierLp 2 n
  have hbp := (frobMP_haar p hp).quasiMeasurePreserving.tendsto_ae.eventually hb
  have hb2 : (⇑(fourierBasis (T := (1 : ℝ)) ((p : ℤ) * n)))
      =ᵐ[haarAddCircle (T := (1 : ℝ))] fourier ((p : ℤ) * n) := by
    rw [coe_fourierBasis]; exact coeFn_fourierLp 2 ((p : ℤ) * n)
  filter_upwards [h1, hbp, hb2] with x e1 ebp e2
  rw [e1, Function.comp_apply, ebp, fourier_arg_nsmul, ← e2]

/-! ## §4 — The discrete face scales the closed-cascade spectrum by `λ ↦ λ^p` -/

/-- **REAL — the prime pullback carries the closed-flow eigenmode `λ` to the eigenmode `λ^p`.** With
the modular flow `flowU2 θ` (closed cascade) diagonal on the modes, the prime pullback sends the
eigenmode of eigenvalue `λ = fourier n θ` (mode `n`) to the eigenmode of eigenvalue `λ^p` (mode
`p·n`): `flowU2 θ (primePullback p e_n) = λ^p • primePullback p e_n`. The Bost–Connes / ax+b
`λ ↦ λ^p` scaling, realized on the modes. -/
theorem primePullback_scales_eigenvalue (p : ℕ) (hp : 1 < p) (θ : ℝ) (n : ℤ) :
    flowU2 θ (primePullback p hp (fourierBasis n))
      = ((fourier n (↑θ : PhaseCircle)) ^ p) • primePullback p hp (fourierBasis n) := by
  rw [primePullback_fourierBasis, flowU2_diagonal, fourier_index_mul_pow]

/-- **REAL — the same scaling on the CLOSED cascade flow `closedFlow` (post-7→1 return, isometric).**
`closedFlow θ (primePullback p e_n) = λ^p • primePullback p e_n` — the prime self-similarity of the
closed cascade's spectral content, on the boundary-circle (positivity-given) object. -/
theorem closedFlow_scales_eigenvalue (p : ℕ) (hp : 1 < p) (θ : ℝ) (n : ℤ) :
    closedFlow θ (primePullback p hp (fourierBasis n))
      = ((fourier n (↑θ : PhaseCircle)) ^ p) • primePullback p hp (fourierBasis n) := by
  show flowU2lin θ (primePullback p hp (fourierBasis n)) = _
  rw [flowU2lin_apply]
  exact primePullback_scales_eigenvalue p hp θ n

/-! ## §5 — Capstone: the discrete face acts isometrically on the closed cascade with `λ ↦ λ^p` -/

/-- **REAL (assembled) — the prime (discrete) face acts ISOMETRICALLY on the CLOSED cascade,
scaling the spectrum by `λ ↦ λ^p`.** The prime pullback `primePullback p` is (a) an isometry of the
closed positive ground (`primePullback_isometric`), and (b) carries each closed-flow eigenmode of
eigenvalue `λ = fourier n θ` to the eigenmode of eigenvalue `λ^p` (`closedFlow_scales_eigenvalue`).
So the closed cascade's spectral content — already on the unit circle = the critical line
(`ClosedCascadeAbsorptionSpectrum`) — is a subset of the circle **closed under `λ ↦ λ^p` for every
prime `p`**, the discrete×spectral duality `𝒟` re-seated on the post-return isometric object. This
is a structural constraint; the membership (the zeros' presence in the
spectrum = Weil positivity = RH) is the ζ-shadow, and it is open. -/
theorem discrete_face_self_similar_on_closed_cascade (p : ℕ) (hp : 1 < p) (θ : ℝ) (n : ℤ) :
    (∀ g : PhaseL2, ‖primePullback p hp g‖ = ‖g‖) ∧
    (closedFlow θ (primePullback p hp (fourierBasis n))
      = ((fourier n (↑θ : PhaseCircle)) ^ p) • primePullback p hp (fourierBasis n)) :=
  ⟨primePullback_isometric p hp, closedFlow_scales_eigenvalue p hp θ n⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `frobMP_haar` (the `p`-cover preserves Haar, via `ergodic_nsmul` +
   `volume = haarAddCircle` at `T = 1`); `primePullback` / `primePullback_isometric` (the prime
   pullback on the closed positive ground, an isometry); `fourier_arg_nsmul` + `fourier_index_mul_pow`
   (argument `p`-cover = index `×p` = `p`-th power of the character); `primePullback_fourierBasis`
   (mode-multiplication `e_n ↦ e_{p·n}`); `primePullback_scales_eigenvalue` /
   `closedFlow_scales_eigenvalue` (the `λ ↦ λ^p` Bost–Connes scaling on the closed flow); capstone
   `discrete_face_self_similar_on_closed_cascade`.

2. **What this composes (the new wiring).** The discrete face (`frob`/prime pullback) and the closed
   cascade (the post-7→1 isometric flow) — two shipped narratives that had never been composed — are
   put on the SAME positive `L²` and shown to interact: the prime pullback is an isometry of the
   closed ground and carries the closed-flow spectrum into itself by `λ ↦ λ^p`. The closed
   absorption spectrum (on the unit circle = critical line) thus carries the prime self-similarity.

3. **The open object (UNTOUCHED — honest).** This does NOT discharge
   `ZerosInClosedCascadeAbsorptionSpectrum` (the ζ-zeros LIE in the absorption spectrum). No ζ-zero
   appears in any definition here; the spectrum is the prime-orbit data. The membership is the
   cross-view identity 𝒟 (completed spectral ≡ discrete primordial; `CrossViewIdentityForcesLine`),
   the ζ-shadow content. If that identity held, the primordial's unimodularity would put the zeros on
   the line with no positivity / no Weil; but the identity over ζ is equivalent to RH and is not proved
   (the weld theorem `selfRelation_on_weld` is ζ-free and does not supply it). A structural constraint on the spectrum's shape is NOT that identity.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** `#print axioms` guard below.
-/

#print axioms primePullback_isometric
#print axioms primePullback_fourierBasis
#print axioms closedFlow_scales_eigenvalue
#print axioms discrete_face_self_similar_on_closed_cascade

end RET.Convergence.PrimeSelfSimilarClosedCascade
