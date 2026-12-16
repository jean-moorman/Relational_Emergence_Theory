/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.KernelPartX.JointCascade — `rotateR`, `flowU2`, the depth-2
  `pairing` and `normSq`, the lifted turns, `holLift`, `mirror`, the shift-zero units and the
  `ℝ`-algebra maps of `ℂ`, assembled in one statement

The capstone `the_flow_the_pairing_and_the_lifts` conjoins theorems of
`RET.Convergence.TheFlowKeepsOnlyTheVacuumAndTheTurnsLiftToTheSign` (depth count: code-depth `ι = 0`,
`η = 1`, `ν = 2`, `σ = 3`; "depth 2" is `CD (CD ℝ)`, resp. `HH`):

1. `rotateR t = id` exactly at integer `t`;
2. a Fourier mode is kept by every `rotateR t` exactly when it is the constant mode;
3. every vector of `PhaseL2` fixed by every `flowU2 θ` is a scalar multiple of `vacuum`;
4. `normSq x = −pairing (conj x) x` at depth 2, while `pairing` is `−1` on the real unit and `1` on
   each of the three positions;
5. on the double cover one base turn negates the fundamental character, and each position squares
   to `−1`;
6. `cpow q 2 = i` and `comp (cpow q 2) (cpow q 2) = −1`; for every valence `d ≡ 0 (mod 4)`,
   `holLift d` is `+1` exactly when `d ≡ 4 (mod 8)` and is `comp (cpow q 2) (cpow q 2)` exactly when
   `d ≡ 0 (mod 8)`; at a vertex whose edges all have valence `≡ 4 (mod 8)` but one edge `e` with
   `e.valence ≡ 0 (mod 4)`, `ClosesOnce` holds exactly when `e.valence ≡ 4 (mod 8)`;
7. on `HH`, the mirror `x ↦ iH · x · iH` negates `oneH` and `iH` and fixes `jH`, `kH`; every `u`
   with `mirror u = mirror p` for a position `p` has `u · u = −1`; and every `v` with `v · v = oneH`
   has `mirror v x = x` for every `x`;
8. the units of shift zero number eight;
9. every `ℝ`-algebra map `ℂ → ℂ` is the identity or conjugation.

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheFlowKeepsOnlyTheVacuumAndTheTurnsLiftToTheSign

namespace RET.Foundations.GroundedRoutes.KernelPartX.JointCascade

open RET.Convergence.TheFlowKeepsOnlyTheVacuumAndTheTurnsLiftToTheSign
open RET.Convergence.RotationFlowEigenvalue (PhaseCircle rotateR)
open RET.Convergence.GNSModularData (PhaseL2 flowU2 vacuum)
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
open RET.Convergence.TheSymmetricPartIsThePairingAndTheAntisymmetricPartIsTheBridge
  (pairing normSq)
open RET.Convergence.TheTraceReversalIsTheInvolutionOfTheTraceSplit (dir the_pairing_is_indefinite)
open RET.Convergence.PhaseCircleDoubleCoverSqrt (deckτ deckτ_character_sign)
open RET.Convergence.ThePositionsAreTheAnticommutingUnits
  (kH oneH negOneH each_position_squares_to_minus_one)
open RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce (q holLift Star Edge ClosesOnce)
open RET.Convergence.TheWholeLevelsDoubleCoverTheTurns (comp cpow)
open RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels (mk)
open RET.Neuro.BinaryTetrahedralUnits (units)
open RET.Convergence.TheAspectRotatesTheThreePositions (shift)

/-- **F (capstone) — the flow, the pairing and the lifts.** The nine facts listed in the module
docstring, each a theorem of `TheFlowKeepsOnlyTheVacuumAndTheTurnsLiftToTheSign`. -/
theorem the_flow_the_pairing_and_the_lifts :
    (∀ t : ℝ, rotateR t = id ↔ ∃ n : ℤ, (n : ℝ) = t) ∧
    (∀ n : ℤ, (∀ (t : ℝ) (x : PhaseCircle), fourier n (rotateR t x) = fourier n x) ↔ n = 0) ∧
    (∀ g : PhaseL2, (∀ θ : ℝ, flowU2 θ g = g) → ∃ c : ℂ, g = c • vacuum) ∧
    (∀ x : CD (CD ℝ), normSq x = -pairing (StarConj.conj x) x) ∧
    (pairing (dir (false, false)) (dir (false, false)) = -1 ∧
      pairing (dir (false, true)) (dir (false, true)) = 1 ∧
      pairing (dir (true, false)) (dir (true, false)) = 1 ∧
      pairing (dir (true, true)) (dir (true, true)) = 1) ∧
    (∀ x : PhaseCircle, fourier 1 (deckτ x) = - fourier 1 x) ∧
    (iH * iH = negOneH ∧ jH * jH = negOneH ∧ kH * kH = negOneH) ∧
    (cpow q 2 = mk 0 1 0 0 ∧ comp (cpow q 2) (cpow q 2) = mk (-1) 0 0 0) ∧
    (∀ d : ℕ, d % 4 = 0 →
      (holLift d = mk 1 0 0 0 ↔ d % 8 = 4) ∧
      (holLift d = comp (cpow q 2) (cpow q 2) ↔ d % 8 = 0)) ∧
    (∀ (pre post : Star) (e : Edge), (∀ f ∈ pre, f.valence % 8 = 4) →
      (∀ f ∈ post, f.valence % 8 = 4) → e.valence % 4 = 0 →
      (ClosesOnce (pre ++ e :: post) ↔ e.valence % 8 = 4)) ∧
    (mirror iH oneH = negOneH ∧ mirror iH iH = -iH ∧ mirror iH jH = jH ∧ mirror iH kH = kH) ∧
    (∀ u p : HH, p ∈ [iH, jH, kH] → (∀ x, mirror u x = mirror p x) → u * u = negOneH) ∧
    (∀ v : HH, v * v = oneH → ∀ x, mirror v x = x) ∧
    (units.filter (fun q => decide (shift q = 0))).length = 8 ∧
    (∀ f : ℂ →ₐ[ℝ] ℂ, f = AlgHom.id ℝ ℂ ∨ f = Complex.conjAe.toAlgHom) :=
  ⟨rotateR_eq_id_iff, a_mode_is_kept_by_every_rotation_iff_constant,
   the_vacuum_is_the_only_flow_fixed_vector,
   fun x => (the_reversal_reads_the_pairing_as_the_norm x).2.2,
   the_pairing_is_indefinite,
   deckτ_character_sign,
   each_position_squares_to_minus_one,
   ⟨the_closed_turns_lift_to_one_or_the_half_turns_square.1,
    the_closed_turns_lift_to_one_or_the_half_turns_square.2.2.1⟩,
   the_closed_turns_lift_to_one_or_the_half_turns_square.2.2.2.2.2,
   fun pre post e hpre hpost he =>
     (the_vertex_fails_to_close_by_the_half_turns_square pre post e hpre hpost he).2.1,
   every_element_implementing_a_positions_mirror_squares_to_minus_one.1,
   every_element_implementing_a_positions_mirror_squares_to_minus_one.2.1,
   every_element_implementing_a_positions_mirror_squares_to_minus_one.2.2,
   the_lipschitz_units_are_the_shift_zero_units.2.1,
   the_arenas_exchange_is_the_one_symmetry_past_the_identity.1⟩

#print axioms the_flow_the_pairing_and_the_lifts

end RET.Foundations.GroundedRoutes.KernelPartX.JointCascade
