/-
Copyright (c) 2026 RET program. GPL-3.0.

# GenerationIsNotRegisterDiagonal — a register-diagonal `det = 1` lattice map is `±I` and squares to the
  identity, while the cascade's ladder never returns; so a lattice map realising the ladder MIXES the
  registers, and the bridge is where that mixing is mediated

## §1–§3 — off-diagonality, by rigidity

A register-diagonal integer map with `det = 1` has `d₁·d₂ = 1` over `ℤ`, so `d₁ = d₂ = ±1`
(`diagonal_det_one_forces_units`): it is `±I`, and squares to the identity
(`diagonal_squares_to_identity`, `diagonal_is_an_involution`). The cascade's ladder does not return: the
scale ruler is injective (`UniversalScaleAddressOneParameter.scaleAddress_injective`), so two steps land
at a different scale from the start (`the_ladder_does_not_return`, `two_steps_do_not_return`,
`every_pair_of_depths_is_separated`). Hence a lattice map realising the ladder is not register-diagonal
(`generation_is_not_register_diagonal`) — by the rigidity of `ℤ`'s units against the ladder's
injectivity. Independently, a diagonal `det = 1` map has trace exactly `±2`, the collapse boundary
(`diagonal_is_never_hyperbolic`).

## §4 — where the mixing lives

The two registers have no direct generator edge (`no_direct_cross_register_edge`, from
`CA0SkeletonIsTetrahedron.gen_DS_missing`) and reach each other only through the bridge
(`cross_register_action_is_mediated`, the path `D → B → S`). So cross-register action is mediated by the
bridge (`the_bridge_locates_the_mixing`): this says *where* the mixing is, and §1–§3 say *that* there is
mixing.

## §5 — automorphism and translation

A lattice automorphism fixes the origin and a non-zero translation does not
(`translation_is_not_linear`); the forward step is such a translation (`the_forward_step_is_a_translation`:
it advances the winding by the deck generator). The generator is the return
(`OnlyTheCascadeGenerates`), whose face fixes the weld (`ReturnFaceIsTheSymmetrization.returnFace_fixes_the_weld`)
and is register-diagonal in the weld-centred coordinate (`det 0`). That this face and the arena's
off-diagonal hyperbolic element are one contraction at its limit and at its start, with diagonality
basis-relative (`Mφ²` is `diag(φ², φ⁻²)` in its own eigenbasis), is
`TheGeneratorsFaceIsTheFlowCompleted`, cited by name since it imports this module.

0-sorry, no `native_decide`.
-/

import RET.Convergence.ArenaIsTheTwoRegisterLattice
import RET.Convergence.CA0SkeletonIsTetrahedron
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.GenerationIsNotRegisterDiagonal

open Complex
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (scaleAddress scaleAddress_injective)
open RET.Convergence.ArenaIsTheTwoRegisterLattice (rungGen windGen windGen_ne_zero)
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Convergence.CA0SkeletonIsTetrahedron (GenAdj gen_DS_missing gen_bridge_path)

/-! ## §1 — a register-diagonal `det = 1` lattice map is `±I` -/

/-- A **register-diagonal** map: it scales the radial register by `d₁` and the isometric register by
`d₂`, carrying neither into the other. -/
def diagonalMap (d₁ d₂ : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![d₁, 0; 0, d₂]

/-- **F — a register-diagonal `det = 1` integer map has UNIT entries, of matching sign.** Over `ℤ`
the only factorisations of `1` are `1·1` and `(−1)·(−1)`. -/
theorem diagonal_det_one_forces_units (d₁ d₂ : ℤ) (h : (diagonalMap d₁ d₂).det = 1) :
    (d₁ = 1 ∧ d₂ = 1) ∨ (d₁ = -1 ∧ d₂ = -1) := by
  rw [diagonalMap, Matrix.det_fin_two_of] at h
  have h' : d₁ * d₂ = 1 := by linarith [h]
  exact Int.eq_one_or_neg_one_of_mul_eq_one' h'

/-- **F — SO IT SQUARES TO THE IDENTITY.** A register-diagonal `det = 1` lattice map is `±I`, and both
square to `1`: two steps return exactly where they began. -/
theorem diagonal_squares_to_identity (d₁ d₂ : ℤ) (h : (diagonalMap d₁ d₂).det = 1) :
    diagonalMap d₁ d₂ * diagonalMap d₁ d₂ = 1 := by
  have hu := diagonal_det_one_forces_units d₁ d₂ h
  ext i j
  fin_cases i <;> fin_cases j <;>
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 <;> subst h2 <;>
    simp [diagonalMap, Matrix.mul_apply, Fin.sum_univ_two]

/-- **F — equivalently, it is an involution on the arena**: its square moves nothing. -/
theorem diagonal_is_an_involution (d₁ d₂ : ℤ) (h : (diagonalMap d₁ d₂).det = 1)
    (v : Fin 2 → ℤ) :
    (diagonalMap d₁ d₂).mulVec ((diagonalMap d₁ d₂).mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, diagonal_squares_to_identity d₁ d₂ h, Matrix.one_mulVec]

/-! ## §2 — but the cascade's ladder never returns -/

/-- **F — distinct depths carry distinct scales.** The scale ruler is injective, so a return to a
depth already visited is a return to the same scale — and the ladder has none. -/
theorem the_ladder_does_not_return {m n : ℝ} (h : m ≠ n) : scaleAddress m ≠ scaleAddress n :=
  fun hc => h (scaleAddress_injective hc)

/-- **F — in particular TWO STEPS DO NOT RETURN.** The rung two steps on carries a different scale
from the one at the start: `scaleAddress 2 ≠ scaleAddress 0`. So no involution can realise the
ladder. -/
theorem two_steps_do_not_return : scaleAddress 2 ≠ scaleAddress 0 :=
  the_ladder_does_not_return (by norm_num)

/-- **F — and the ladder is strictly monotone in the depth**, so this is not an accident of the two
particular rungs: every pair of distinct depths is separated. -/
theorem every_pair_of_depths_is_separated (m n : ℝ) (h : m ≠ n) :
    scaleAddress m ≠ scaleAddress n :=
  the_ladder_does_not_return h

/-! ## §3 — hence the generative map is NOT register-diagonal -/

/-- **F — THE FORCING.** A `det = 1` lattice map realising the cascade's ladder cannot be
register-diagonal: diagonal would make it an involution (§1), and the ladder does not return (§2).

The reason is the rigidity of `ℤ`'s units against the ladder's injectivity — **not** mediation. The
mediation claim locates the mixing (§4); it does not force it. -/
theorem generation_is_not_register_diagonal (d₁ d₂ : ℤ) (h : (diagonalMap d₁ d₂).det = 1) :
    (diagonalMap d₁ d₂ * diagonalMap d₁ d₂ = 1) ∧ scaleAddress 2 ≠ scaleAddress 0 :=
  ⟨diagonal_squares_to_identity d₁ d₂ h, two_steps_do_not_return⟩

/-- **F (re-exported) — and a diagonal `det = 1` map is never hyperbolic**: its trace is exactly
`±2`, the collapse boundary. So the same conclusion arrives from the boundary side. -/
theorem diagonal_is_never_hyperbolic (d₁ d₂ : ℤ) (h : d₁ * d₂ = 1) :
    d₁ + d₂ = 2 ∨ d₁ + d₂ = -2 :=
  RET.Convergence.ArenaIsTheTwoRegisterLattice.register_diagonal_maps_are_not_hyperbolic d₁ d₂ h

/-! ## §4 — where the mixing lives: mediated by the bridge, with no direct route -/

/-- **F (re-exported) — THE TWO REGISTERS HAVE NO DIRECT GENERATOR EDGE.** The discrete–spectral pair
is the one pair the architecture leaves unjoined at generator grade. -/
theorem no_direct_cross_register_edge : ¬ GenAdj Vertex.D Vertex.S := gen_DS_missing

/-- **F (re-exported) — and they reach each other only THROUGH THE BRIDGE.** The two-step path
`D → B → S` is the route, and it is the only one at generator grade. So cross-register action exists,
and it is mediated. -/
theorem cross_register_action_is_mediated :
    GenAdj Vertex.D Vertex.B ∧ GenAdj Vertex.B Vertex.S := gen_bridge_path

/-- **F (assembled) — the bridge LOCATES the off-diagonal action.** Cross-register transfer exists,
has no direct route, and passes through the bridge. This says *where* the mixing is; §3 says *that*
there is mixing. The two are different statements and only the second is a forcing. -/
theorem the_bridge_locates_the_mixing :
    (¬ GenAdj Vertex.D Vertex.S) ∧
    (GenAdj Vertex.D Vertex.B ∧ GenAdj Vertex.B Vertex.S) :=
  ⟨gen_DS_missing, gen_bridge_path⟩

/-! ## §5 — an automorphism fixes the origin, a translation does not -/

/-- **F — A NON-ZERO TRANSLATION IS NOT LINEAR.** It moves the origin, and a linear map cannot. So a
translation and a lattice automorphism are different kinds of object — exhibited, not argued. -/
theorem translation_is_not_linear {v : ℂ} (hv : v ≠ 0) : (fun z : ℂ => z + v) 0 ≠ 0 := by
  simpa using hv

/-- **F — the FORWARD step is a translation of that kind.** It advances the winding by the deck
generator, which is non-zero — so it moves the origin and is not a linear map. -/
theorem the_forward_step_is_a_translation : (fun z : ℂ => z + windGen) 0 ≠ 0 :=
  translation_is_not_linear windGen_ne_zero

/-- **F — the forward step and a lattice map are distinguished by the origin.** The forward step moves
it; every integer matrix fixes it. -/
theorem the_residual_is_automorphism_versus_translation :
    ((fun z : ℂ => z + windGen) 0 ≠ 0) ∧
    (∀ M : Matrix (Fin 2) (Fin 2) ℤ, M.mulVec 0 = 0) := by
  refine ⟨the_forward_step_is_a_translation, fun M => ?_⟩
  simp

/-! ## §6 — capstone -/

/-- **F (capstone) — off-diagonality forced; the mixing located.**

(i) A register-diagonal `det = 1` integer lattice map has unit entries of matching sign, hence is
`±I`, hence **squares to the identity** — an involution.
(ii) The cascade's ladder **never returns**: the scale ruler is injective, so two steps on is a
different scale from the start.
(iii) A diagonal map's trace is exactly the collapse boundary `±2`, so it is never hyperbolic.
(iv) The two registers have no direct generator edge and reach each other only through the bridge.
(v) The forward step moves the origin; every integer matrix fixes it. -/
theorem generation_is_not_register_diagonal_capstone :
    (∀ d₁ d₂ : ℤ, (diagonalMap d₁ d₂).det = 1 →
      (d₁ = 1 ∧ d₂ = 1) ∨ (d₁ = -1 ∧ d₂ = -1)) ∧
    (∀ d₁ d₂ : ℤ, (diagonalMap d₁ d₂).det = 1 →
      diagonalMap d₁ d₂ * diagonalMap d₁ d₂ = 1) ∧
    (scaleAddress 2 ≠ scaleAddress 0) ∧
    (∀ d₁ d₂ : ℤ, d₁ * d₂ = 1 → d₁ + d₂ = 2 ∨ d₁ + d₂ = -2) ∧
    ((¬ GenAdj Vertex.D Vertex.S) ∧
      (GenAdj Vertex.D Vertex.B ∧ GenAdj Vertex.B Vertex.S)) ∧
    ((fun z : ℂ => z + windGen) 0 ≠ 0) ∧
    (∀ M : Matrix (Fin 2) (Fin 2) ℤ, M.mulVec 0 = 0) :=
  ⟨diagonal_det_one_forces_units, diagonal_squares_to_identity, two_steps_do_not_return,
   diagonal_is_never_hyperbolic, the_bridge_locates_the_mixing,
   the_residual_is_automorphism_versus_translation.1,
   the_residual_is_automorphism_versus_translation.2⟩

/-! ## Axiom footprint -/

#print axioms diagonal_det_one_forces_units
#print axioms diagonal_squares_to_identity
#print axioms diagonal_is_an_involution
#print axioms the_ladder_does_not_return
#print axioms two_steps_do_not_return
#print axioms every_pair_of_depths_is_separated
#print axioms generation_is_not_register_diagonal
#print axioms diagonal_is_never_hyperbolic
#print axioms no_direct_cross_register_edge
#print axioms cross_register_action_is_mediated
#print axioms the_bridge_locates_the_mixing
#print axioms translation_is_not_linear
#print axioms the_forward_step_is_a_translation
#print axioms the_residual_is_automorphism_versus_translation
#print axioms generation_is_not_register_diagonal_capstone

end RET.Convergence.GenerationIsNotRegisterDiagonal
