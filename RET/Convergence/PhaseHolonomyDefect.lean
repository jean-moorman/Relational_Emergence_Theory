/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.PhaseHolonomyDefect: non-commutativity as the phase-circle holonomy

**Leg 1 (the crux) of the RET-native Tomita–Takesaki/Connes alternative**
(drafts/2026-05-27_ret-native-modular-369). The fundamental machinery of
TT/Connes hinges on the **non-commutative interdependence of state and flow**.
This module DERIVES that non-commutativity from RET's own phase geometry — a
circle and its universal cover — with no von Neumann algebra: it is the
**holonomy defect** of the phase circle U(1) = ℝ/ℤ.

Model two operators on functions of the phase circle:
* the **observable / phase** `obsU f = (fourier 1) · f` — multiplication by the
  fundamental character `e^{2πix}` (the coordinate on U(1));
* the **flow** `flowV θ f = f ∘ (rotate by θ)` — the modular flow
  (`RotationFlowEigenvalue.rotateR`), translation along the universal cover.

Then the two fail to commute by exactly the **holonomy phase**:
`flowV θ (obsU f) = e^{2πiθ} · obsU (flowV θ f)`, i.e.
**`V U = e^{2πiθ} · U V`** (`flowV_obsU_holonomy`). This is the
noncommutative-torus / rotation-algebra relation `VU = e^{2πiθ}UV` (the
defining relation of A_θ = C(S¹)⋊_θℤ) — DERIVED here as the holonomy of going
once around the circle (the Hopf-bundle cocycle), parametrized by the rotation
number θ = RET's derived continuum (the universal cover, `RotationNumberInvariant`).

The non-commutativity is governed entirely by the holonomy:
**`VU = UV ⟺ e^{2πiθ} = 1 ⟺ θ ∈ ℤ`** (`commutes_iff_intCast`) — genuine
non-commutativity exactly when the rotation is non-trivial. This is Heisenberg
/ the canonical commutation relation, RET-native, with TT/Connes (A_θ,
type-III₁) as the convergent operator-algebra case study (Principle XXIII),
cited not imported.

**Scope (honest):** the algebraic rotation-algebra relation on the function
representation, 0-sorry/0-axiom, below the LMIL wall. It is the non-commutative
*seed*; the full type-III₁ structure (the broadband modular flow) is the
convergent case study, not built here.

## R-α verification: see §R-alpha subsection at module bottom
-/

import RET.Convergence.RotationFlowEigenvalue
import RET.Convergence.RotationNumberInvariant

namespace RET.Convergence.PhaseHolonomyDefect

open RET.Convergence.RotationFlowEigenvalue

/-! ## The observable, the flow, and the holonomy defect -/

/-- The **observable / phase operator** `U`: multiplication by the fundamental
Fourier character `fourier 1` (= `e^{2πix}`, the coordinate function on U(1)).
The "state-space / algebra" side. -/
noncomputable def obsU (f : PhaseCircle → ℂ) : PhaseCircle → ℂ :=
  fun x => fourier 1 x * f x

/-- The **flow operator** `V`: the modular flow `rotateR θ` acting on functions
by precomposition (translation along the universal cover). -/
noncomputable def flowV (θ : ℝ) (f : PhaseCircle → ℂ) : PhaseCircle → ℂ :=
  fun x => f (x + (↑θ : PhaseCircle))

/-- The **holonomy defect**: the fundamental character evaluated at the rotation
parameter, `e^{2πiθ}` — the holonomy of going once around the phase circle (the
Hopf-bundle cocycle). The defect by which `U` and `V` fail to commute. -/
noncomputable def holonomyDefect (θ : ℝ) : ℂ := fourier 1 (↑θ : PhaseCircle)

/-- The holonomy defect is the explicit phase `e^{2πiθ}`. -/
theorem holonomyDefect_eq (θ : ℝ) :
    holonomyDefect θ = Complex.exp (2 * ↑Real.pi * Complex.I * ↑θ) := by
  unfold holonomyDefect
  rw [fourier_coe_one]
  congr 1
  push_cast
  ring

/-! ## The holonomy relation: V U = e^{2πiθ} U V (the crux) -/

/-- **The non-commutative interdependence of state and flow, DERIVED as the
phase-circle holonomy:** `flowV θ (obsU f) = holonomyDefect θ • obsU (flowV θ f)`,
i.e. **`V U = e^{2πiθ} · U V`**. This is the defining relation of the
noncommutative torus A_θ, obtained here with no operator algebra — purely from
the character property of the phase circle and its universal cover. The defect
`e^{2πiθ}` is the holonomy of one loop around U(1). -/
theorem flowV_obsU_holonomy (θ : ℝ) (f : PhaseCircle → ℂ) :
    flowV θ (obsU f) = holonomyDefect θ • obsU (flowV θ f) := by
  funext x
  simp only [flowV, obsU, holonomyDefect, Pi.smul_apply, smul_eq_mul]
  rw [fourier_arg_add]
  ring

/-! ## Non-commutativity ⟺ non-trivial holonomy ⟺ θ ∉ ℤ -/

/-- **The defect is trivial exactly at integer rotations:** `e^{2πiθ} = 1 ⟺ θ ∈ ℤ`.
So the holonomy — hence the non-commutativity — vanishes precisely when the
rotation of the phase circle is trivial. -/
theorem holonomyDefect_eq_one_iff (θ : ℝ) :
    holonomyDefect θ = 1 ↔ ∃ k : ℤ, θ = (k : ℝ) := by
  rw [holonomyDefect_eq, Complex.exp_eq_one_iff]
  have h2pi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) Complex.I_ne_zero
    · norm_num
    · exact_mod_cast Real.pi_ne_zero
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have key : ((↑θ : ℂ) - ↑n) * (2 * ↑Real.pi * Complex.I) = 0 := by linear_combination hn
    rcases mul_eq_zero.mp key with hz | hz
    · have hθn : (↑θ : ℂ) = ↑n := by linear_combination hz
      exact_mod_cast hθn
    · exact absurd hz h2pi
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

/-- **Non-commutativity is governed by the holonomy:** the flow and observable
commute (on all `f`) iff `θ ∈ ℤ` (trivial holonomy). The reverse — genuine
non-commutativity for `θ ∉ ℤ` — is the rotation-algebra A_θ phenomenon. -/
theorem commutes_iff_intCast (θ : ℝ) :
    (∀ f : PhaseCircle → ℂ, flowV θ (obsU f) = obsU (flowV θ f)) ↔ ∃ k : ℤ, θ = (k : ℝ) := by
  constructor
  · intro h
    -- test on the constant function 1: V U 1 = defect • U V 1; evaluate at 0
    have h1 := h (fun _ => 1)
    rw [flowV_obsU_holonomy] at h1
    have hx := congrArg (fun g => g (0 : PhaseCircle)) h1
    simp only [obsU, flowV, Pi.smul_apply, smul_eq_mul, mul_one, fourier_eval_zero] at hx
    exact (holonomyDefect_eq_one_iff θ).mp hx
  · rintro ⟨k, rfl⟩ f
    rw [flowV_obsU_holonomy, (holonomyDefect_eq_one_iff (k : ℝ)).mpr ⟨k, rfl⟩, one_smul]

/-! ## Tie-in to the band-limited discriminator -/

/-- The holonomy/CCR seed sits on the FiniteHeightDualizable stratum: it is the
non-commutative *germ* (A_θ's defining relation), tractable and below the LMIL
wall; the full broadband type-III₁ flow is the convergent case study, not built
here. -/
def holonomyStratum : RET.Convergence.BandLimitedDiscriminator.SpectralStratum :=
  .FiniteHeightDualizable

theorem holonomy_seed_band_limited : holonomyStratum.bandLimited = true := rfl

/-! ## §R-alpha — R-α verification subsection

1. **The crux derivation (the leg RET had not derived)**: `flowV_obsU_holonomy`
   derives the non-commutative interdependence of state (observable U) and flow
   (rotation V) as the phase-circle **holonomy defect** `e^{2πiθ}` — the
   defining relation `VU = e^{2πiθ}UV` of the noncommutative torus A_θ, obtained
   from the character property of U(1) and its universal cover, with NO operator
   algebra. Previously the program *relocated* non-commutativity into imported
   type-III (1-cat layer is E_∞-commutative); here it is DERIVED on the
   tractable stratum.

2. **Non-commutativity ⟺ non-trivial holonomy**: `holonomyDefect_eq_one_iff` +
   `commutes_iff_intCast` — commuting ⟺ `θ ∈ ℤ` ⟺ trivial loop holonomy.
   Genuine non-commutativity is exactly the non-trivial-rotation (A_θ,
   irrational θ) case. Heisenberg / CCR, RET-native.

3. **Convergence-not-dependence (Principle XVI/XXIII)**: A_θ = C(S¹)⋊_θℤ
   (type-III₁ completion) is the convergent operator-algebra case study; this is
   the grounded phase-geometry route to its defining relation. The holonomy
   defect = the Hopf-bundle cocycle ties to the Hopf-fibration signature
   (research-guide Part V).

4. **No-conflation / scope**: the algebraic rotation-algebra relation on the
   function representation (`PhaseCircle → ℂ`), below the LMIL wall
   (`holonomy_seed_band_limited`). It is the non-commutative seed; it does NOT
   build the full type-III₁ von Neumann structure (the broadband modular flow,
   the convergent case study), the J-bridge (Leg 2), or the carrier-forcing
   (Leg 3).

5. **0-sorry / 0-axiom**: theorems discharge via `RotationFlowEigenvalue`
   lemmas + `Complex.exp_eq_one_iff` + ring/cast; no `sorry`, no new axioms.
-/

end RET.Convergence.PhaseHolonomyDefect
