/-
Copyright (c) 2026 RET program. GPL-3.0.

# PhaseCouplingForcesOperator — a non-trivial phase cocycle has no commuting-scalar realization, so
  the phase coupling forces non-commuting operators

The phase coupling's cocycle `e^{2πiθ}` reconciles the discrete shift `V` and the spectral rotation `U`
on `L²(U(1))`: `VU = e^{2πiθ}·UV` (`PhaseHolonomyDefect.flowV_obsU_holonomy`, on the state space of
`GNSModularData`).

* **No scalar realization** (`cocycle_in_commutative_forces_trivial`,
  `nontrivial_phase_forbids_scalar_realization`): in any commutative domain, `v·u = c·(u·v)` with
  `u·v ≠ 0` forces `c = 1`. So a non-trivial cocycle cannot be realized by commuting scalars.
* **The shipped operators do not commute off the integers**
  (`phase_coupling_forces_noncommutative_operators`): at `θ ∉ ℤ`, `U = obsU` and `V = flowV θ` do not
  commute; at `θ ∈ ℤ` they do (`phase_coupling_kinematic_at_integers`). Assembled as
  `phase_toggle_kinematics_dynamics`.

No ∞-topos, operator-algebra or KMS apparatus is imported; the descent cocycle an ∞-topos localization
would supply is the phase cocycle itself. The rate `λ₀ = 2 log φ` is forced by
`GenerativeRateMinimality` on the arena derived in `TheLegsForceTheDoubling`,
`GenerativeLinearityForcing` and `ArenaIsTheTwoRegisterLattice`.
-/

import Mathlib.Tactic
import RET.Convergence.PhaseHolonomyDefect

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Convergence.PhaseCouplingForcesOperator

open RET.Convergence.PhaseHolonomyDefect
open RET.Convergence.RotationFlowEigenvalue

/-! ## §1 — First principles: a non-trivial phase cocycle has NO scalar realization -/

/-- **F.** In any commutative domain, the phase-cocycle
relation `v·u = c·(u·v)` forces `c = 1` whenever `u·v ≠ 0`. (Commutativity gives
`v·u = u·v = c·(u·v)`, so `(c−1)·(u·v) = 0`, and a domain has no zero divisors.)
So a non-trivial cocycle is impossible for commuting scalars. -/
theorem cocycle_in_commutative_forces_trivial
    {R : Type*} [CommRing R] [IsDomain R] (u v c : R)
    (h : v * u = c * (u * v)) (huv : u * v ≠ 0) : c = 1 := by
  rw [mul_comm v u] at h
  have hz : (c - 1) * (u * v) = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
  rcases mul_eq_zero.mp hz with h1 | h1
  · exact sub_eq_zero.mp h1
  · exact absurd h1 huv

/-- **F.** Contrapositive: a NON-trivial phase cocycle (`c ≠ 1`)
**cannot be realized by commuting scalars** — the relation `v·u = c·(u·v)` is
impossible in a commutative domain. So a non-trivial phase coupling FORCES a
non-commutative (operator) realization: there is no scalar/kinematic model. -/
theorem nontrivial_phase_forbids_scalar_realization
    {R : Type*} [CommRing R] [IsDomain R] (u v c : R)
    (hc : c ≠ 1) (huv : u * v ≠ 0) : v * u ≠ c * (u * v) :=
  fun h => hc (cocycle_in_commutative_forces_trivial u v c h huv)

/-! ## §2 — Concrete: the shipped phase coupling forces non-commuting operators -/

/-- **F.** At `θ ∉ ℤ` the shipped phase coupling `VU = e^{2πiθ}UV`
(`PhaseHolonomyDefect.flowV_obsU_holonomy`) forces the operators `U = obsU`,
`V = flowV θ` on `L²(U(1))` to genuinely NOT commute. -/
theorem phase_coupling_forces_noncommutative_operators
    (θ : ℝ) (hθ : ¬ ∃ k : ℤ, θ = (k : ℝ)) :
    ¬ (∀ f : PhaseCircle → ℂ, flowV θ (obsU f) = obsU (flowV θ f)) :=
  fun h => hθ ((commutes_iff_intCast θ).mp h)

/-- **F.** At `θ ∈ ℤ` (trivial holonomy) the phase
coupling collapses: `U` and `V` commute — the realization degenerates to the
scalar/kinematic case. -/
theorem phase_coupling_kinematic_at_integers
    (θ : ℝ) (hθ : ∃ k : ℤ, θ = (k : ℝ)) :
    ∀ f : PhaseCircle → ℂ, flowV θ (obsU f) = obsU (flowV θ f) :=
  (commutes_iff_intCast θ).mpr hθ

/-! ## §3 — The toggle IS the kinematics↔dynamics switch -/

/-- **F (assembled).** The phase coupling is the kinematics↔dynamics toggle in
`θ`: it forces genuine non-commuting operators (dynamics-supporting) exactly off
the integers, and collapses to commuting scalars (kinematics) on the integers.
This is the RET-native operator-realization forcing — the load-bearing content of
the ∞-topos localization (coherent discrete↔spectral descent), supplied by the
phase cocycle, with no imported machinery. -/
theorem phase_toggle_kinematics_dynamics (θ : ℝ) :
    ( (∃ k : ℤ, θ = (k : ℝ)) →
        ∀ f : PhaseCircle → ℂ, flowV θ (obsU f) = obsU (flowV θ f) ) ∧
    ( ¬ (∃ k : ℤ, θ = (k : ℝ)) →
        ¬ ∀ f : PhaseCircle → ℂ, flowV θ (obsU f) = obsU (flowV θ f) ) :=
  ⟨phase_coupling_kinematic_at_integers θ,
   phase_coupling_forces_noncommutative_operators θ⟩

#print axioms nontrivial_phase_forbids_scalar_realization
#print axioms phase_coupling_forces_noncommutative_operators

end RET.Convergence.PhaseCouplingForcesOperator
