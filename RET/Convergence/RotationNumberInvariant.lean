/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.RotationNumberInvariant: the rotation number as the canonical outer invariant

The second foundation module of the **RET-native Tomita–Takesaki/Connes
alternative** (drafts/2026-05-27_ret-native-modular-369). The modular flow's
**outer / canonical / state-independent** content — Connes' Out(M) =
σ_t mod Inn(M), the part that does not depend on the choice of state — is
modelled here, on the band-limited/dualizable side, by the **rotation number
θ** of the rotation flow `rotateR θ` (from `RotationFlowEigenvalue`).

The rotation number is canonical in exactly the Connes sense: it is a property
of the *flow* (the lift), independent of any chosen point/state. Using
Mathlib's circle-dynamics `CircleDeg1Lift.translationNumber`:

* `rotationNumber θ = θ` (`rotationNumber_eq`) — the canonical invariant is the
  parameter itself (state-independent: no point appears);
* the **one-parameter group law** `rotationLift (s+t) = rotationLift s · rotationLift t`
  (`rotationLift_add`) and additivity `rotationNumber (s+t) = rotationNumber s + rotationNumber t`
  — the ℝ-action structure (`translate` is a `MonoidHom`);
* the **rational ⇒ closed-orbit** dichotomy: for `θ = p/q`, the flow is
  `q`-periodic (`rotateR_rational_periodic`) — every point lies on a closed
  orbit. (Irrational θ ⇒ no finite period: the ergodic / A_θ case — the
  type-I-closed-orbit vs type-II/III-ergodic split, WSF §48.)

This is the RET-native realization of the canonical-flow invariant: the
inner/state-dependent data is the basepoint (RET's existing simpler
machinery); the outer/canonical datum is the rotation number θ — and, in the
hyperbolic case, the entropy `log φ` already shipped in `GL2ZMobiusOrbits`.

**Scope (honest):** genuine Mathlib circle-dynamics, 0-sorry/0-axiom, below the
LMIL wall. TT/Connes (A_θ trace-range ℤ+θℤ; type-III₁) is the convergent case
study (Principle XXIII), cited not imported.

## R-α verification: see §R-alpha subsection at module bottom
-/

import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
import RET.Convergence.RotationFlowEigenvalue

namespace RET.Convergence.RotationNumberInvariant

open RET.Convergence.RotationFlowEigenvalue

/-! ## The canonical lift and the rotation number -/

/-- The canonical degree-one lift of rotation by `θ`: the translation
`y ↦ θ + y` on ℝ (the universal cover), descending to rotation by `θ` on the
phase circle. `CircleDeg1Lift.translate` packages it as a unit. -/
noncomputable def rotationLift (θ : ℝ) : CircleDeg1Lift :=
  CircleDeg1Lift.translate (Multiplicative.ofAdd θ)

/-- The **rotation number** of the flow — the modular flow's canonical,
state-independent (outer) invariant. It is a property of the lift, with no
point/state appearing. -/
noncomputable def rotationNumber (θ : ℝ) : ℝ :=
  CircleDeg1Lift.translationNumber (rotationLift θ)

/-- **The canonical invariant is the parameter itself:** `rotationNumber θ = θ`.
This is the state-independence — the value depends only on the flow, not on any
basepoint (Connes' Out(M) is state-independent; here the analog is exact). -/
theorem rotationNumber_eq (θ : ℝ) : rotationNumber θ = θ :=
  CircleDeg1Lift.translationNumber_translate θ

/-! ## The one-parameter group law (ℝ-action, the Δ^{it} structure) -/

/-- The lifts compose by parameter-addition: `rotationLift (s+t) =
rotationLift s · rotationLift t` (`translate` is a monoid homomorphism from
the additive reals). The Δ^{i(s+t)} = Δ^{is}·Δ^{it} structure. -/
theorem rotationLift_add (s t : ℝ) :
    rotationLift (s + t) = rotationLift s * rotationLift t := by
  unfold rotationLift
  rw [ofAdd_add, map_mul, Units.val_mul]

@[simp] theorem rotationNumber_zero : rotationNumber 0 = 0 := rotationNumber_eq 0

/-- The rotation number is additive in the parameter (the canonical invariant
respects the one-parameter group law). -/
theorem rotationNumber_add (s t : ℝ) :
    rotationNumber (s + t) = rotationNumber s + rotationNumber t := by
  simp [rotationNumber_eq]

/-! ## Closed-orbit (rational) vs ergodic (irrational) dichotomy -/

/-- Iterating the rotation flow `q` times advances the phase by `q • ↑t`. -/
theorem rotateR_iterate (t : ℝ) (q : ℕ) (x : PhaseCircle) :
    (rotateR t)^[q] x = x + q • (↑t : PhaseCircle) := by
  induction q with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold rotateR
      rw [succ_nsmul]
      abel

/-- **Rational rotation number ⇒ closed orbit:** for `θ = p/q` (`q > 0`), the
flow is `q`-periodic — every point lies on a closed orbit of length dividing
`q`. This is the type-I / closed-orbit pole of the dichotomy (the rotation
number is rational); the irrational case has no finite period (ergodic, the
A_θ / type-II–III pole). -/
theorem rotateR_rational_periodic (p : ℤ) (q : ℕ) (hq : 0 < q) (x : PhaseCircle) :
    (rotateR ((p : ℝ) / q))^[q] x = x := by
  rw [rotateR_iterate]
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hcoe : (q : ℕ) • (↑((p : ℝ) / q) : PhaseCircle) = (↑(p : ℝ) : PhaseCircle) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    congr 1
    field_simp
  rw [hcoe]
  have hp : (↑(p : ℝ) : PhaseCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨p, by simp⟩
  rw [hp, add_zero]

/-- The rotation number is rational iff the parameter is — the discriminant
between closed-orbit (rational, type-I) and ergodic (irrational, A_θ /
type-II–III) flow. -/
theorem rotationNumber_rational_iff (θ : ℝ) :
    (∃ r : ℚ, rotationNumber θ = r) ↔ (∃ r : ℚ, θ = r) := by
  rw [rotationNumber_eq]

/-! ## §R-alpha — R-α verification subsection

1. **The canonical/outer invariant (Connes' state-independence)**:
   `rotationNumber θ = θ` via Mathlib `CircleDeg1Lift.translationNumber_translate`.
   The rotation number is a property of the flow/lift, NOT of any point/state
   — the exact analog of Connes' Out(M) = σ_t mod Inn(M) being
   state-independent, realized on the band-limited stratum with no operator
   algebra.

2. **One-parameter group law**: `rotationLift_add` from `translate` being a
   `MonoidHom` (`map_mul` + `ofAdd_add`); `rotationNumber_add` the additive
   shadow — the ℝ-action (Δ^{it}) structure.

3. **Closed-vs-ergodic dichotomy**: `rotateR_rational_periodic` (rational
   θ=p/q ⇒ q-periodic = closed orbit, type-I pole) + `rotationNumber_rational_iff`
   (the rational/irrational discriminant). The irrational/ergodic pole is the
   A_θ case study (trace range ℤ+θℤ dense); its full ergodicity is the
   operator-algebra leg, cited not imported.

4. **Convergence-not-dependence (Principle XVI/XXIII)**: A_θ rotation number /
   trace range is the convergent operator-algebra case study; this module is
   the grounded circle-dynamics route. Outer invariants: θ (elliptic, h=0)
   and log φ (hyperbolic, `GL2ZMobiusOrbits`) — the §413 two-view synthesis.

5. **0-sorry / 0-axiom**: theorems discharge via Mathlib circle-dynamics +
   `AddCircle` arithmetic; no `sorry`, no new axioms.
-/

end RET.Convergence.RotationNumberInvariant
