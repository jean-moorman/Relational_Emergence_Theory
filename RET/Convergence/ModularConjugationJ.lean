/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.ModularConjugationJ: the modular conjugation J as RET's derived ℤ/2 involution

**Leg 2 (the J-bridge) of the RET-native Tomita–Takesaki/Connes alternative**
(drafts/2026-05-27_ret-native-modular-369). In Tomita–Takesaki the polar
decomposition `S = J Δ^{1/2}` splits the state-twisted adjoint into the
positive modular operator Δ (whose phase Δ^{it} is the flow,
`RotationFlowEigenvalue`) and the **antilinear modular conjugation J**, which
is an involution (`J² = 1`) mapping the algebra `M` to its commutant `M'`
(`J M J = M'`).

RET already derives, from the self-relation, a single forced **ℤ/2
involution** — the reinforcing/non-reinforcing binary (realized as
`π₁ˢ(𝕊) = ℤ/2`, parity, and as complex conjugation `i ↦ -i` on `η = ℂ`, the
degree-1 Hopf class). This module IDENTIFIES that derived involution with the
modular conjugation J, on the phase-circle model:

* `J = complex conjugation` on functions (`Jfun f = conj ∘ f`); it is the
  `i ↦ -i` map (`J_conj_I`), antilinear (`Jfun_antilinear`), and an
  **involution** `J² = 1` (`Jfun_involutive`, `Jfun_comp_Jfun`) — RET's
  reinforcing/non-reinforcing ℤ/2;
* **J maps the observable to its commutant/opposite:** `J U J = U*`
  (`Jfun_obsU_Jfun`), where `U* = obsConj` is multiplication by the conjugate
  character `fourier (-1)` — the defining behavior of the modular conjugation
  (algebra ↦ commutant);
* **J fixes the (real) flow** (`Jfun_flowV_Jfun`) and **reverses the holonomy
  defect** `J(e^{2πiθ}) = e^{2πi(-θ)}` (`conj_holonomyDefect`) — i.e. J sends
  the rotation-algebra relation `VU = e^{2πiθ}UV` to `VU = e^{-2πiθ}UV`, the
  **opposite algebra**: exactly `J M J = M'`.

**Scope (honest):** the conjugation J on the function representation,
0-sorry/0-axiom, below the LMIL wall. It realizes the modular conjugation's
defining structural behavior (antilinear involution, algebra↦commutant) in the
RET-native phase model, identified with RET's derived ℤ/2. TT/Connes is the
convergent case study (Principle XXIII), cited not imported.

## R-α verification: see §R-alpha subsection at module bottom
-/

import RET.Convergence.PhaseHolonomyDefect

namespace RET.Convergence.ModularConjugationJ

open RET.Convergence.RotationFlowEigenvalue
open RET.Convergence.PhaseHolonomyDefect

/-! ## The modular conjugation J = complex conjugation -/

/-- The **modular conjugation J**: pointwise complex conjugation on functions of
the phase circle. RET's forced ℤ/2 involution (reinforcing/non-reinforcing;
`i ↦ -i` on `η = ℂ`), here in its modular-conjugation role. -/
noncomputable def Jfun (f : PhaseCircle → ℂ) : PhaseCircle → ℂ :=
  fun x => starRingEnd ℂ (f x)

@[simp] theorem Jfun_apply (f : PhaseCircle → ℂ) (x : PhaseCircle) :
    Jfun f x = starRingEnd ℂ (f x) := rfl

/-- J is the `i ↦ -i` map on the scalars — RET's complex-conjugation ℤ/2 on
`η = ℂ`. -/
theorem J_conj_I : starRingEnd ℂ Complex.I = -Complex.I := Complex.conj_I

/-- **J is an involution `J² = 1`** — the ℤ/2 (reinforcing/non-reinforcing). -/
theorem Jfun_involutive (f : PhaseCircle → ℂ) : Jfun (Jfun f) = f := by
  funext x; simp [Jfun]

/-- The ℤ/2 in composition form: `J ∘ J = id`. -/
theorem Jfun_comp_Jfun : Jfun ∘ Jfun = (id : (PhaseCircle → ℂ) → (PhaseCircle → ℂ)) := by
  funext f; exact Jfun_involutive f

/-- **J is antilinear (conjugate-linear):** `J (c • f) = (conj c) • J f`. -/
theorem Jfun_antilinear (c : ℂ) (f : PhaseCircle → ℂ) :
    Jfun (c • f) = (starRingEnd ℂ c) • Jfun f := by
  funext x; simp [Jfun, Pi.smul_apply, smul_eq_mul, map_mul]

/-! ## J maps the observable to its commutant/opposite: J U J = U* -/

/-- The adjoint/opposite observable `U*`: multiplication by the conjugate
fundamental character `fourier (-1) = conj (fourier 1)`. -/
noncomputable def obsConj (f : PhaseCircle → ℂ) : PhaseCircle → ℂ :=
  fun x => fourier (-1) x * f x

/-- **The modular conjugation maps the observable to its commutant/opposite:**
`J U J = U*` (`Jfun (obsU (Jfun f)) = obsConj f`). Conjugating the
multiplication-by-`fourier 1` operator yields multiplication by the conjugate
character `fourier (-1)` — the defining `J M J = M'` behavior. -/
theorem Jfun_obsU_Jfun (f : PhaseCircle → ℂ) :
    Jfun (obsU (Jfun f)) = obsConj f := by
  funext x
  simp only [Jfun, obsU, obsConj, map_mul, Complex.conj_conj]
  rw [← fourier_neg]

/-- **J fixes the (real) flow:** `J V J = V` — the rotation flow is real, so the
conjugation commutes with it. -/
theorem Jfun_flowV_Jfun (θ : ℝ) (f : PhaseCircle → ℂ) :
    Jfun (flowV θ (Jfun f)) = flowV θ f := by
  funext x; simp [Jfun, flowV]

/-! ## J reverses the holonomy defect: the opposite algebra -/

/-- **J reverses the holonomy:** `J(e^{2πiθ}) = e^{2πi(-θ)}`. So J sends the
rotation-algebra relation `VU = e^{2πiθ}UV` to `VU = e^{-2πiθ}UV` — the
**opposite algebra**, the operator-algebra signature of `J M J = M'`. -/
theorem conj_holonomyDefect (θ : ℝ) :
    starRingEnd ℂ (holonomyDefect θ) = holonomyDefect (-θ) := by
  unfold holonomyDefect
  rw [← fourier_neg, fourier_coe_apply, fourier_coe_apply]
  congr 1
  push_cast
  ring

/-! ## §R-alpha — R-α verification subsection

1. **The J-bridge (Leg 2)**: identifies RET's forced ℤ/2 involution
   (reinforcing/non-reinforcing; `i ↦ -i` on `η = ℂ`, `J_conj_I`) with the
   Tomita modular conjugation J. The involution `J² = 1` (`Jfun_involutive`),
   antilinearity (`Jfun_antilinear`), and the algebra↦commutant behavior
   `J U J = U*` (`Jfun_obsU_Jfun`) + holonomy reversal (`conj_holonomyDefect`)
   realize J's defining structural role with no operator algebra. Previously
   RET derived the ℤ/2 but never bridged it to the modular conjugation; this is
   that bridge on the phase model.

2. **J M J = M' (opposite algebra)**: `conj_holonomyDefect` sends `e^{2πiθ}` to
   `e^{-2πiθ}`, i.e. the rotation-algebra relation to its opposite — the
   phase-model signature of conjugating the algebra to its commutant.

3. **Convergence-not-dependence (Principle XVI/XXIII)**: TT's `S = JΔ^{1/2}` is
   the convergent operator-algebra case study; here J is the grounded
   conjugation route, identified with the framework-derived ℤ/2. The full
   polar-decomposition statement (S = JΔ^{1/2} as an operator identity) remains
   the case study, not built here.

4. **No-conflation / scope**: conjugation on the function representation
   (`PhaseCircle → ℂ`), below the LMIL wall. Realizes J's structural behavior;
   does NOT construct the GNS Hilbert space, the unbounded Δ, or the closed
   operator S (the convergent case study), nor the carrier-forcing (Leg 3).

5. **0-sorry / 0-axiom**: theorems discharge via `Complex.conj_conj` /
   `Complex.conj_I` / `fourier_neg` / `fourier_coe_apply` + ring/cast; no
   `sorry`, no new axioms.
-/

end RET.Convergence.ModularConjugationJ
