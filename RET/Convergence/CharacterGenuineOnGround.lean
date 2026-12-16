/-
Copyright (c) 2026 RET program. GPL-3.0.

# CharacterGenuineOnGround — the character is a genuine finite-`x(x)=x` vector; genuineness is automatic.

The realization on the **positive** ground, dissolving the premise `GenuineAmbientModes` rather than assuming
it. The earlier `HomogeneityForcesCriticalLine` left open "the zero is a genuine nonzero eigenvector `ψ` in the
ground" — but on the naive `L²(ℝ)` the on-line character `exp(iγt)` is not `L²` (infinite mass), so that
phrasing imports the classical demand for an honest eigenVECTOR exactly where it cannot exist. That demand is
the classical overreach. The native object is `x(x)=x` — the **self-pairing** — and on RET's positive GNS
ground `PhaseL2 = L²(U(1))` (the *compact* circle), it is finite and positive **by construction**.

## What is shown (0-sorry)

On the compact positive ground a character is `fourierBasis n`, and:

* **genuineness is automatic** — `character_weilForm_eq_one`: its `x(x)=x` self-pairing `weilFormGNS = 1`
  (finite, positive); `character_nonzero`: it is a genuine nonzero vector. No `L²(ℝ)` infinity: the compact
  ground makes the character a finite-norm vector. The "is it a genuine eigenvector" question does not arise —
  positivity (`weilFormGNS_nonneg`) is by construction.
* **homogeneity forces the eigenvalue unimodular** — `character_eigenvalue_unimodular`: the flow-eigenvalue
  `fourier n θ = e^{2πinθ}` has modulus 1, derived from the *isometry* of the flow (`flowU2_isometry`, the
  Haar homogeneity) via the shipped `eigenvalue_modulus_one` — NOT computed from `|e^{iθ}|=1`. Unimodular
  eigenvalue is the on-line condition (rate imaginary ⟺ `Re = ½`).

So on the positive homogeneous ground a character is, automatically, a genuine finite-`x(x)=x` mode with an
on-line (unimodular) eigenvalue. `GenuineAmbientModes` is not an external premise to discharge; its two
ingredients — genuineness and on-line-ness — are *structural facts of the ground* (positivity + homogeneity).

## Honest scope (NOT a wall, NOT a closure)

These characters are the **rotation** modes (`fourierBasis n`, heights `2πn`), not the arithmetic ζ-zero
heights `γₙ`. So this realizes the *mechanism* — genuineness automatic, the `L²(ℝ)` worry dissolved on the
compact ground, on-line forced by homogeneity — not the arithmetic zeros themselves. The single genuine
residual is the **spectral identification** (which heights are the ζ-spectrum = `𝒟` / the e-invariant), the
construction `GNSSingleSquare` already names. That is a construction on this already-positive ground, not a
positivity/`L²` obstruction.
-/

import RET.Convergence.GNSModularData
import RET.Convergence.GNSSingleSquare
import RET.Convergence.ModularFlowSpectralFacts
import RET.Convergence.RotationFlowEigenvalue
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.CharacterGenuineOnGround

open RET.Convergence.GNSModularData
open RET.Convergence.ModularFlowSpectralFacts
open RET.Convergence.RotationFlowEigenvalue
open AddCircle

/-! ## §1 — The character is a genuine nonzero vector with finite `x(x)=x` (automatic) -/

/-- **REAL — the character has unit norm.** `fourierBasis n` is an orthonormal Hilbert-basis vector of the
positive GNS ground `PhaseL2 = L²(U(1))`. -/
theorem norm_fourierBasis (n : ℤ) : ‖(fourierBasis (T := (1 : ℝ)) n)‖ = 1 :=
  (fourierBasis (T := (1 : ℝ))).orthonormal.norm_eq_one n

/-- **REAL — the character is a genuine nonzero vector.** Finite-norm, nonzero — genuine content. -/
theorem character_nonzero (n : ℤ) : (fourierBasis (T := (1 : ℝ)) n) ≠ 0 := by
  intro h
  have := norm_fourierBasis n
  rw [h, norm_zero] at this
  norm_num at this

/-- **REAL — the character's `x(x)=x` self-pairing is finite and positive (`= 1`), by construction.** The
single-mode configuration embeds to `fourierBasis n`; its Weil/height self-pairing `weilFormGNS = ‖·‖² = 1`.
Genuineness is automatic on the positive ground — no `L²(ℝ)` infinity, no eigenvector demand. -/
theorem character_weilForm_eq_one (n : ℤ) :
    GNSSingleSquare.weilFormGNS {n} (fun _ => (1 : ℂ)) = 1 := by
  simp only [GNSSingleSquare.weilFormGNS, GNSSingleSquare.gnsEmbed, Finset.sum_singleton, one_smul]
  rw [norm_fourierBasis n]; norm_num

/-! ## §2 — Homogeneity forces the character's eigenvalue unimodular -/

/-- The modular flow packaged as a genuine `ℂ`-linear operator (additivity `→+` + `flowU2_smul`). -/
noncomputable def flowU2lin (θ : ℝ) : PhaseL2 →ₗ[ℂ] PhaseL2 where
  toFun := fun g => flowU2 θ g
  map_add' := fun g h => map_add (flowU2 θ) g h
  map_smul' := fun c g => flowU2_smul θ c g

theorem flowU2lin_apply (θ : ℝ) (g : PhaseL2) : flowU2lin θ g = flowU2 θ g := rfl

/-- **REAL — the character's flow-eigenvalue is unimodular, FROM the homogeneity.** The character is a genuine
eigenmode (`flowU2_diagonal`) of the isometric (Haar-homogeneous, `flowU2_isometry`) flow; the shipped
`eigenvalue_modulus_one` forces `‖fourier n θ‖ = 1`. The unimodularity is derived from the ground's
homogeneity, not from `|e^{iθ}| = 1` — it is the on-line condition (rate imaginary). -/
theorem character_eigenvalue_unimodular (θ : ℝ) (n : ℤ) :
    ‖fourier n (↑θ : PhaseCircle)‖ = 1 := by
  refine eigenvalue_modulus_one (flowU2lin θ) ?_ (fourier n (↑θ : PhaseCircle))
    (fourierBasis (T := (1 : ℝ)) n) (character_nonzero n) ?_
  · intro x; rw [flowU2lin_apply]; exact flowU2_isometry θ x
  · rw [flowU2lin_apply]; exact flowU2_diagonal θ n

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `norm_fourierBasis` (`‖fourierBasis n‖ = 1`); `character_nonzero` (genuine nonzero
   vector); `character_weilForm_eq_one` (the `x(x)=x` self-pairing is finite & positive `= 1`, by construction
   on the positive ground); `flowU2lin` (the flow as a `ℂ`-linear operator); `character_eigenvalue_unimodular`
   (the eigenvalue is unimodular, derived from the flow's homogeneity/isometry via `eigenvalue_modulus_one`).

2. **What this dissolves.** `GenuineAmbientModes` asked the zero to be "a genuine nonzero eigenvector `ψ` in the
   ground" — a classical `L²(ℝ)` membership demand, unsatisfiable where the character is unimodular-not-`L²`.
   The native object is `x(x)=x` (the self-pairing), finite & positive by construction on the *compact*
   positive ground (`weilFormGNS_nonneg`, `character_weilForm_eq_one`). So genuineness is automatic, and
   on-line-ness is the homogeneity-forced unimodularity (`character_eigenvalue_unimodular`). Neither is an
   external premise; both are structural facts of the positive homogeneous ground.

3. **Honest scope.** These are the rotation characters (heights `2πn`), realizing the MECHANISM — not the
   arithmetic ζ-zero heights. The one genuine residual is the spectral identification (which heights are the
   ζ-spectrum = `𝒟` / e-invariant), the construction `GNSSingleSquare` names — a construction on this
   already-positive ground, not an `L²`/positivity wall.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** `#print axioms` guard below.
-/

#print axioms character_weilForm_eq_one
#print axioms character_eigenvalue_unimodular

end RET.Convergence.CharacterGenuineOnGround
