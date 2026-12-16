/-
Copyright (c) 2026 RET program. GPL-3.0.

# TrialityAsTrinaryS3

Triality as the S₃ permutation-symmetry of RET's THREE TRINARIES.

Spin(8) has three inequivalent 8-dimensional representations (the vector V and
the two half-spinors S⁺, S⁻), permuted by an outer automorphism group S₃ — the
famous triality. RET's claim: this S₃ IS the no-privileged-selection symmetry
of the three trinaries (discrete / bridge / spectral), and the three 8-dim reps
ARE the three trinaries (each "8" = dim 𝕆 = the σ-stratum cardinality face).

**Honest pressure-test (binding).** What is REAL here is thin and forced: the
S₃ action on three elements, and its transitivity = no privileged trinary
(Principle XI). What is STRUCTURAL-SHAPE (asserted, the deep claim to verify)
is the IDENTIFICATION of these three abstract elements with Spin(8)'s three
8-dim reps and of this abstract S₃ with the geometric triality. The skeleton
(an S₃-torsor of three things) is native and real; the Spin(8) realization is
NOT yet derived. This module ships the skeleton and flags the realization.
-/

import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.TrialityAsTrinaryS3

/-! ## §1 — The three trinaries (a 3-element type) -/

/-- RET's three trinaries. -/
inductive Trinary
  | discrete | bridge | spectral
deriving DecidableEq, Fintype, Repr

theorem card_trinary : Fintype.card Trinary = 3 := by decide

/-! ## §2 — S₃ = the permutation symmetry of the three trinaries (REAL) -/

theorem card_S3 : Fintype.card (Equiv.Perm Trinary) = 6 := by decide

/-- **No privileged trinary (Principle XI), REAL.** The S₃ action is
transitive: any trinary maps to any other under some permutation. No trinary
is distinguished — they present rotation-symmetrically. -/
theorem trinary_S3_transitive :
    ∀ i j : Trinary, ∃ σ : Equiv.Perm Trinary, σ i = j := by decide

/-- The S₃ action is also free-of-global-fixed-structure: there is a
permutation moving every element off itself (the 3-cycle) — REAL. -/
theorem exists_three_cycle :
    ∃ σ : Equiv.Perm Trinary, ∀ i, σ i ≠ i := by decide

/-! ## §3 — The three Spin(8) 8-dim reps (rep-labels) and the bijection -/

/-- Labels for Spin(8)'s three inequivalent 8-dimensional representations. -/
inductive Spin8Rep
  | vector | spinorPlus | spinorMinus
deriving DecidableEq, Fintype, Repr

theorem card_spin8rep : Fintype.card Spin8Rep = 3 := by decide

/-- The trinary ↔ rep bijection (REAL as a bijection of 3-element types;
the CLAIM that it is the geometric triality identification is §4). -/
def trinaryToRep : Trinary ≃ Spin8Rep where
  toFun
    | .discrete => .vector
    | .bridge   => .spinorPlus
    | .spectral => .spinorMinus
  invFun
    | .vector      => .discrete
    | .spinorPlus  => .bridge
    | .spinorMinus => .spectral
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; cases x <;> rfl

/-- The S₃ on reps and the S₃ on trinaries are the SAME group (REAL):
conjugation by the bijection is a group isomorphism `Perm Trinary ≃ Perm
Spin8Rep`. So whatever permutes the three trinaries permutes the three reps
identically. -/
def s3Iso : Equiv.Perm Trinary ≃ Equiv.Perm Spin8Rep :=
  Equiv.permCongr trinaryToRep

theorem card_perm_reps : Fintype.card (Equiv.Perm Spin8Rep) = 6 := by decide

/-! ## §4 — The 8-dim / dim-𝕆 cross-link + the structural-shape realization -/

/-- Each Spin(8) rep is 8-dimensional = dim 𝕆 = 2³ (the σ-stratum face). -/
def repDim : Spin8Rep → ℕ := fun _ => 8

theorem all_reps_dim_eight : ∀ r, repDim r = 8 := fun r => rfl
theorem eight_is_octonion_dim : (8 : ℕ) = 2 ^ 3 := by decide

/-! ## §5 — Package: what is forced vs what is asserted -/

/-- **Forced (REAL):** the three trinaries carry a transitive S₃ symmetry with
no privileged element (Principle XI), in bijection with three 8-dim labels
under the same S₃. **Asserted (structural-shape):** that this S₃ is Spin(8)'s
triality. -/
theorem triality_skeleton_real_realization_asserted :
    (Fintype.card (Equiv.Perm Trinary) = 6) ∧
    (∀ i j : Trinary, ∃ σ : Equiv.Perm Trinary, σ i = j) ∧
    (Fintype.card Spin8Rep = 3) :=
  ⟨card_S3, trinary_S3_transitive, card_spin8rep⟩

/-! ## R-α verification
1. §1–§3 are REAL: `decide`-proved facts about `Perm Trinary` (S₃),
   transitivity (no privileged trinary, Principle XI), and the 3-element
   bijection to the rep-labels. 0-sorry, 0-new-axiom.
2. The `TrialityRealization` Unit structure is cut. The symmetries of the
   trinary's relatings are the identity and the D ↔ S exchange, a group of
   order two, none acting transitively on the three positions
   (`Convergence.TheTrinarysOnlyExchangeIsTheReversal`).
-/

end RET.Foundations.GroundedRoutes.Correspondences.TrialityAsTrinaryS3
