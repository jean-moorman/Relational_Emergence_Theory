/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheTransversePlaneCarriesTwoTraceFreePairings — the pure elements anticommuting with the position
  `iH` form a plane of dimension `2`; conjugation by `1 + iH`, halved, fixes the line of `iH` and turns
  that plane by a quarter-turn `R`; the symmetric bilinear forms on the plane split into the pairing's
  line, which `R` fixes, and the trace-free forms, a space of dimension `2 = Fintype.card Leg`, which `R`
  negates

## §1 — the transverse plane

A pure element `pureQ a b c` anticommutes with `pureQ 1 0 0` exactly when `a = 0`
(`TheBodyIsTheOrbitOfARelatingsPoint.the_relatings_plane`). In coordinates `Fin 3 → ℝ` that set is the
kernel of the first coordinate (`mem_transverse_iff`), and it has `finrank` `2`
(`finrank_transverse`).

## §2 — the quarter-turn about the position

`quarterTurn x := ½ · (1 + iH) · x · conj (1 + iH)`, the conjugation `rotBy` of
`TheSymmetricPartIsThePairingAndTheAntisymmetricPartIsTheBridge` by `1 + iH`, whose norm is `2`
(`normSq_lift`), halved. On pure elements

  > `quarterTurn_pure` — `quarterTurn (pureQ a b c) = pureQ a (−c) b`:

it fixes the line of `iH` (`fixes_the_ambient_line`); on the plane it is left multiplication by `iH`
(`on_the_plane_it_is_the_relating`, with
`TheBodyIsTheOrbitOfARelatingsPoint.the_relating_acts_as_the_quarter_turn`), whose matrix in the basis
`jH, kH` is `R = !![0, −1; 1, 0]` (`on_the_plane_it_is_R`); twice it is the half-turn about `iH` and
four times the identity (`twice_is_the_half_turn`, `four_times_is_the_identity`); and it preserves the
pairing (`quarterTurn_preserves_pairing`). `R · Rᵀ = 1` and `R · R = −1` (`R_orthogonal`).

## §3 — the forms on the plane

A form with matrix `M` read through `Rᵀ` on both sides is the form with matrix `R · M · Rᵀ`
(`transport_is_conjugation`). On the plane the pairing has matrix `1` (`the_pairing_on_the_plane`),
which `R` fixes. For a symmetric `M`,

  > `rotate_symmetric` — `R · M · Rᵀ = (trace M) • 1 − M`,

so a symmetric form is negated by `R` exactly when it is trace-free (`negated_iff_trace_free`), and every
symmetric form is its trace part along the pairing plus a trace-free part (`symmetric_splits`). The
trace-free symmetric matrices form a subspace of `finrank` `2`, which is `Fintype.card Leg`
(`finrank_traceFree`, `finrank_traceFree_is_the_leg_count`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheSymmetricPartIsThePairingAndTheAntisymmetricPartIsTheBridge
import RET.Convergence.TheBodyIsTheOrbitOfARelatingsPoint
import RET.Philosophy.TheTwoLegsAreTheMinimalBinary
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheTransversePlaneCarriesTwoTraceFreePairings

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
open RET.Convergence.ThePositionsAreTheAnticommutingUnits
  (pureQ pureQ_congr conj_CD conj_CDCD conjR scaleQ)
open RET.Convergence.TheSymmetricPartIsThePairingAndTheAntisymmetricPartIsTheBridge
  (pairing pairing_pure rotBy normSq)
open RET.Convergence.TheBodyIsTheOrbitOfARelatingsPoint
  (the_relatings_plane the_relating_acts_as_the_quarter_turn)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg leg_card)
open Matrix

/-! ## §1 — the transverse plane -/

/-- The **transverse plane** of `iH`, in coordinates along `iH, jH, kH`: the kernel of the first
coordinate. -/
def transverse : Submodule ℝ (Fin 3 → ℝ) :=
  LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0)

/-- **F — a coordinate vector is in the transverse plane exactly when its pure element anticommutes
with `iH`.** -/
theorem mem_transverse_iff (v : Fin 3 → ℝ) :
    v ∈ transverse ↔
      pureQ (1 : ℝ) 0 0 * pureQ (v 0) (v 1) (v 2) = -(pureQ (v 0) (v 1) (v 2) * pureQ 1 0 0) := by
  rw [the_relatings_plane]
  simp [transverse]

/-- **F — THE TRANSVERSE PLANE HAS DIMENSION `2`.** -/
theorem finrank_transverse : Module.finrank ℝ transverse = 2 := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0)
  have hr : LinearMap.range (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) = ⊤ :=
    LinearMap.range_eq_top.mpr (fun r => ⟨fun _ => r, rfl⟩)
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
  unfold transverse
  omega

/-! ## §2 — the quarter-turn about the position -/

/-- The element `1 + iH`. -/
def lift : CD (CD ℝ) := ⟨⟨1, 1⟩, 0⟩

/-- **F — its norm is `2`.** -/
theorem normSq_lift : normSq lift = 2 := by
  unfold normSq lift; norm_num

/-- The **quarter-turn about `iH`**: conjugation by `1 + iH`, halved. -/
noncomputable def quarterTurn (x : CD (CD ℝ)) : CD (CD ℝ) := scaleQ (1 / 2) (rotBy lift x)

/-- **F — ON PURE ELEMENTS, `pureQ a b c ↦ pureQ a (−c) b`.** -/
theorem quarterTurn_pure (a b c : ℝ) : quarterTurn (pureQ a b c) = pureQ a (-c) b := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [quarterTurn, scaleQ, rotBy, lift, pureQ, re_mul, im_mul, conj_CDCD, conj_CD, conjR,
      sub_eq_add_neg, re_neg, im_neg, re_add, im_add, re_zero, im_zero] <;> ring

/-- **F — IT FIXES THE LINE OF `iH`.** -/
theorem fixes_the_ambient_line (a : ℝ) : quarterTurn (pureQ a 0 0) = pureQ a 0 0 := by
  rw [quarterTurn_pure]; exact pureQ_congr rfl (by ring) rfl

/-- **F — ON THE PLANE IT IS LEFT MULTIPLICATION BY `iH`.** -/
theorem on_the_plane_it_is_the_relating (b c : ℝ) :
    quarterTurn (pureQ 0 b c) = pureQ (1 : ℝ) 0 0 * pureQ 0 b c := by
  rw [quarterTurn_pure, the_relating_acts_as_the_quarter_turn]

/-- The **quarter-turn matrix** in the basis `jH, kH`. -/
def R : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- **F — on the plane the quarter-turn has matrix `R`.** -/
theorem on_the_plane_it_is_R (b c : ℝ) :
    quarterTurn (pureQ 0 b c) = pureQ 0 ((R *ᵥ ![b, c]) 0) ((R *ᵥ ![b, c]) 1) := by
  rw [quarterTurn_pure]
  refine pureQ_congr rfl ?_ ?_ <;> simp [R, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **F — `R` is orthogonal and squares to `−1`.** -/
theorem R_orthogonal : R * Rᵀ = 1 ∧ R * R = -1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [R, Matrix.mul_apply, Fin.sum_univ_two]

/-- **F — twice the quarter-turn is the half-turn about `iH`.** -/
theorem twice_is_the_half_turn (a b c : ℝ) :
    quarterTurn (quarterTurn (pureQ a b c)) = pureQ a (-b) (-c) := by
  rw [quarterTurn_pure, quarterTurn_pure]

/-- **F — four times it is the identity.** -/
theorem four_times_is_the_identity (a b c : ℝ) :
    quarterTurn (quarterTurn (quarterTurn (quarterTurn (pureQ a b c)))) = pureQ a b c := by
  rw [twice_is_the_half_turn, twice_is_the_half_turn]; exact pureQ_congr rfl (by ring) (by ring)

/-- **F — the quarter-turn preserves the pairing.** -/
theorem quarterTurn_preserves_pairing (a b c a' b' c' : ℝ) :
    pairing (quarterTurn (pureQ a b c)) (quarterTurn (pureQ a' b' c')) =
      pairing (pureQ a b c) (pureQ a' b' c') := by
  rw [quarterTurn_pure, quarterTurn_pure, pairing_pure, pairing_pure]; ring

/-! ## §3 — the forms on the plane -/

/-- **F — a form read through `Rᵀ` on both sides is the form with matrix `R · M · Rᵀ`.** -/
theorem transport_is_conjugation (M : Matrix (Fin 2) (Fin 2) ℝ) (v w : Fin 2 → ℝ) :
    (Rᵀ *ᵥ v) ⬝ᵥ (M *ᵥ (Rᵀ *ᵥ w)) = v ⬝ᵥ ((R * M * Rᵀ) *ᵥ w) := by
  simp [R, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
  ring

/-- **F — on the plane the pairing has matrix `1`.** -/
theorem the_pairing_on_the_plane (b c b' c' : ℝ) :
    pairing (pureQ 0 b c) (pureQ 0 b' c') = ![b, c] ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![b', c']) := by
  rw [pairing_pure]
  simp [dotProduct, Fin.sum_univ_two]

/-- **F — `R` fixes the pairing's matrix.** -/
theorem R_fixes_the_pairing : R * 1 * Rᵀ = 1 := by
  rw [Matrix.mul_one]; exact R_orthogonal.1

theorem symm_entry {M : Matrix (Fin 2) (Fin 2) ℝ} (hs : Mᵀ = M) : M 1 0 = M 0 1 := by
  have := congrFun (congrFun hs 0) 1
  simpa [Matrix.transpose_apply] using this

/-- **F — ON A SYMMETRIC FORM, `R · M · Rᵀ = (trace M) • 1 − M`.** -/
theorem rotate_symmetric (M : Matrix (Fin 2) (Fin 2) ℝ) (hs : Mᵀ = M) :
    R * M * Rᵀ = M.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) - M := by
  have h10 := symm_entry hs
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [R, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.trace, h10]

/-- **F — A SYMMETRIC FORM IS NEGATED BY `R` EXACTLY WHEN IT IS TRACE-FREE.** -/
theorem negated_iff_trace_free (M : Matrix (Fin 2) (Fin 2) ℝ) (hs : Mᵀ = M) :
    R * M * Rᵀ = -M ↔ M.trace = 0 := by
  rw [rotate_symmetric M hs]
  constructor
  · intro h
    have h' := congrFun (congrFun h 0) 0
    simp at h'
    exact h'
  · intro h; rw [h, zero_smul, zero_sub]

/-- The **trace-free symmetric forms** on the plane. -/
def traceFree : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) where
  carrier := {M | Mᵀ = M ∧ M.trace = 0}
  add_mem' := by
    rintro M N ⟨hM, hM'⟩ ⟨hN, hN'⟩
    exact ⟨by rw [Matrix.transpose_add, hM, hN], by rw [Matrix.trace_add, hM', hN', add_zero]⟩
  zero_mem' := ⟨Matrix.transpose_zero, by simp⟩
  smul_mem' := by
    rintro c M ⟨hM, hM'⟩
    exact ⟨by rw [Matrix.transpose_smul, hM], by rw [Matrix.trace_smul, hM', smul_zero]⟩

/-- **F — `R` NEGATES EVERY TRACE-FREE SYMMETRIC FORM.** -/
theorem rotate_negates (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M ∈ traceFree) : R * M * Rᵀ = -M :=
  (negated_iff_trace_free M hM.1).mpr hM.2

/-- **F — every symmetric form is its trace part along the pairing plus a trace-free part.** -/
theorem symmetric_splits (M : Matrix (Fin 2) (Fin 2) ℝ) (hs : Mᵀ = M) :
    M = (M.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (M - (M.trace / 2) • 1) ∧
    (M - (M.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∈ traceFree := by
  refine ⟨by abel, ?_, ?_⟩
  · rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hs]
  · rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    ring

/-- The coordinates of a trace-free symmetric form: its first diagonal and off-diagonal entries. -/
noncomputable def traceFreeEquiv : traceFree ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun M := ![M.1 0 0, M.1 0 1]
  map_add' M N := by ext i; fin_cases i <;> simp
  map_smul' c M := by ext i; fin_cases i <;> simp
  invFun v := ⟨!![v 0, v 1; v 1, -v 0], by
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · simp [Matrix.trace, Fin.sum_univ_two]⟩
  left_inv M := by
    obtain ⟨M, hs, ht⟩ := M
    have h10 := symm_entry hs
    have h11 : M 1 1 = -M 0 0 := by
      simp [Matrix.trace, Fin.sum_univ_two] at ht; linarith
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h11]
  right_inv v := by ext i; fin_cases i <;> simp

/-- **F — THE TRACE-FREE SYMMETRIC FORMS HAVE DIMENSION `2`.** -/
theorem finrank_traceFree : Module.finrank ℝ traceFree = 2 := by
  rw [traceFreeEquiv.finrank_eq, Module.finrank_fin_fun]

/-- **F — and `2` is the number of legs.** -/
theorem finrank_traceFree_is_the_leg_count : Module.finrank ℝ traceFree = Fintype.card Leg := by
  rw [finrank_traceFree, leg_card]

/-! ## §4 — capstone -/

/-- **F (capstone) — the transverse plane carries two trace-free pairings.**

(i) The pure elements anticommuting with `iH` form a plane of dimension `2`.
(ii) The quarter-turn about `iH` sends `pureQ a b c` to `pureQ a (−c) b`: it fixes the line of `iH`, is
left multiplication by `iH` on the plane with matrix `R`, squares to the half-turn, and preserves the
pairing; `R` is orthogonal with `R · R = −1`.
(iii) A form read through `Rᵀ` is the form `R · M · Rᵀ`; `R` fixes the pairing's matrix `1`; on a
symmetric form `R · M · Rᵀ = (trace M) • 1 − M`, so `R` negates exactly the trace-free ones.
(iv) The trace-free symmetric forms have dimension `2 = Fintype.card Leg`. -/
theorem the_transverse_plane_carries_two_trace_free_pairings :
    Module.finrank ℝ transverse = 2 ∧
    (∀ v : Fin 3 → ℝ, v ∈ transverse ↔
      pureQ (1 : ℝ) 0 0 * pureQ (v 0) (v 1) (v 2) = -(pureQ (v 0) (v 1) (v 2) * pureQ 1 0 0)) ∧
    (∀ a b c : ℝ, quarterTurn (pureQ a b c) = pureQ a (-c) b) ∧
    (∀ a : ℝ, quarterTurn (pureQ a 0 0) = pureQ a 0 0) ∧
    (∀ b c : ℝ, quarterTurn (pureQ 0 b c) = pureQ 0 ((R *ᵥ ![b, c]) 0) ((R *ᵥ ![b, c]) 1)) ∧
    (R * Rᵀ = 1 ∧ R * R = -1) ∧
    (∀ a b c a' b' c' : ℝ, pairing (quarterTurn (pureQ a b c)) (quarterTurn (pureQ a' b' c')) =
      pairing (pureQ a b c) (pureQ a' b' c')) ∧
    (∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (v w : Fin 2 → ℝ),
      (Rᵀ *ᵥ v) ⬝ᵥ (M *ᵥ (Rᵀ *ᵥ w)) = v ⬝ᵥ ((R * M * Rᵀ) *ᵥ w)) ∧
    R * 1 * Rᵀ = 1 ∧
    (∀ M : Matrix (Fin 2) (Fin 2) ℝ, Mᵀ = M → (R * M * Rᵀ = -M ↔ M.trace = 0)) ∧
    Module.finrank ℝ traceFree = 2 ∧
    Module.finrank ℝ traceFree = Fintype.card Leg :=
  ⟨finrank_transverse, mem_transverse_iff, quarterTurn_pure, fixes_the_ambient_line,
   on_the_plane_it_is_R, R_orthogonal, quarterTurn_preserves_pairing, transport_is_conjugation,
   R_fixes_the_pairing, negated_iff_trace_free, finrank_traceFree,
   finrank_traceFree_is_the_leg_count⟩

/-! ## Axiom footprint -/

#print axioms mem_transverse_iff
#print axioms finrank_transverse
#print axioms normSq_lift
#print axioms quarterTurn_pure
#print axioms fixes_the_ambient_line
#print axioms on_the_plane_it_is_the_relating
#print axioms on_the_plane_it_is_R
#print axioms R_orthogonal
#print axioms twice_is_the_half_turn
#print axioms four_times_is_the_identity
#print axioms quarterTurn_preserves_pairing
#print axioms transport_is_conjugation
#print axioms the_pairing_on_the_plane
#print axioms R_fixes_the_pairing
#print axioms rotate_symmetric
#print axioms negated_iff_trace_free
#print axioms rotate_negates
#print axioms symmetric_splits
#print axioms traceFreeEquiv
#print axioms finrank_traceFree
#print axioms finrank_traceFree_is_the_leg_count
#print axioms the_transverse_plane_carries_two_trace_free_pairings

end RET.Convergence.TheTransversePlaneCarriesTwoTraceFreePairings
