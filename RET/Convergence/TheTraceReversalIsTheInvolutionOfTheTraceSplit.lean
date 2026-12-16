/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheTraceReversalIsTheInvolutionOfTheTraceSplit — the four depth-2 directions are the real unit and
  the three positions; the pairing on them has matrix `diag(−1, 1, 1, 1)`; on the forms over them
  every form splits uniquely into a part along the pairing and a trace-free part; the map
  `M ↦ M − (2/D)(tr M) g` is the involution fixing the trace-free part and negating the pairing's line,
  it is the only linear map doing so, and among the maps `α M + β (tr M) g` it is the only involution
  other than the identity that fixes the trace-free part; at `D = 4` its coefficient is `½`; and an
  equation `τ M + Λ g = κ T` is equivalent to its solved form `M = κ τ T + Λ g` and to a trace-free part
  and a trace part, `Λ` entering only the trace part

## §1 — the four directions

`dir p` is the real depth-2 element at the address `p : Bool × Bool`
(`TrinaryIsTheDepthTwoBitAddress.addrOf`, read over `ℝ` by `toR`, which carries products to products,
`toR_mul`). The null address gives the real unit and the three others the positions `iH, jH, kH`
(`dir_values`); the four are distinct (`dir_injective`), so `D = Fintype.card (Bool × Bool) = 4`, one
null address and three non-null ones (`the_directions_count`).

## §2 — the pairing on the four directions

`TheSymmetricPartIsThePairingAndTheAntisymmetricPartIsTheBridge.pairing` is defined on every depth-2
element. In the coordinates `coords x` along the four directions

  > `pairing_eq_gram` — `pairing x y = coords x ⬝ᵥ (gram *ᵥ coords y)`,

with `gram = diagonal eta`, `eta = −1` at the null address and `1` at the three others
(`gram_is_the_pairing_on_the_directions`). So `pairing x x = −(x · x).re.re`
(`pairing_self_is_minus_the_central_square`): the pairing is indefinite, `−1` on the real unit and `+1`
on each position. `gram · gram = 1` and `gramᵀ = gram` (`gram_mul_self`, `gram_transpose`).

Conjugation by a unit-norm element preserves the pairing on all four directions and also the central
coordinate (`rotBy_preserves_the_pairing`, `rotBy_preserves_the_central_coordinate`); so the
conjugations keep two independent forms, the pairing and the central coordinate squared, and the form
of the real unit alone is not a multiple of `gram` (`the_real_unit_form_is_not_on_the_pairing_line`).

## §3 — the trace split and the trace reversal, for a form `g` with `g · g = 1`

`trG g M := trace (g · M)`, and `trG g g = D` (`trG_self`). Every `M` is `(trG g M / D) • g` plus the
trace-free `tfp g M` (`splits`), and the coefficient is unique (`split_unique`).
`trev g M := M − ((2/D) · trG g M) • g`. Then

  > `trev_on_the_split` — `trev g M = tfp g M − (trG g M / D) • g`,
  > `trev_trev` — `trev g (trev g M) = M`,
  > `trev_fixes_trace_free`, `trev_self` — `trev g N = N` when `trG g N = 0`, and `trev g g = −g`,

and `trG g (trev g M) = −trG g M` (`trG_trev`). A linear map fixing every symmetric trace-free form
and negating `g` agrees with `trev g` on every symmetric form (`trev_unique`). Among the maps
`natMap α β M = α • M + (β · trG g M) • g`, which compose as `α² M + (2αβ + β²D)(trG g M) g`
(`natMap_natMap`), the involutions on symmetric forms are exactly `(α, β) = (±1, 0)`, `(1, −2/D)` and
`(−1, 2/D)` (`natMap_involution_iff`), so the one fixing every trace-free form other than the identity
is `trev g` (`the_involution_fixing_the_trace_free_part`). `trev` does not depend on the sign of `g`
(`trev_neg`), and read through `g` it is the trace reversal at the unit form
(`trev_through_g`). Its coefficient `2/D` is `½` exactly at `D = 4` (`coefficient_half_iff`).

## §4 — at the native directions, and on the transverse plane

On `Bool × Bool` with `gram`, `D = 4` and `trev gram M = M − (½ · trG gram M) • gram`
(`trev_gram`), and the natural involutions are the four above with `2/D = ½`
(`natMap_gram_involution_iff`). On the transverse plane of
`TheTransversePlaneCarriesTwoTraceFreePairings` (`D = 2`, `g = 1`), `trev 1 M = −(R · M · Rᵀ)` for
symmetric `M` (`trev_on_the_plane_is_minus_the_quarter_turn`).

## §5 — an equation `τ M + Λ g = κ T`

For any `M`, `T`, `Λ`, `κ`:

  > `equation_iff_solved` — `trev g M + Λ • g = κ • T ↔ M = κ • trev g T + Λ • g`;
  > `equation_iff_parts` — `↔ tfp g M = κ • tfp g T ∧ −trG g M + D · Λ = κ · trG g T`;

`Λ • g` has zero trace-free part and trace `D · Λ` (`the_constant_is_in_the_trace_part`); the equation
forces `trG g M = D · Λ − κ · trG g T` (`trace_of_the_equation`), and at `T = 0` it is `M = Λ • g`
(`equation_at_zero`). At `gram`, `trG gram M = 4Λ − κ · trG gram T` (`trace_of_the_equation_gram`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheTransversePlaneCarriesTwoTraceFreePairings
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.TheTraceReversalIsTheInvolutionOfTheTraceSplit

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
open RET.Convergence.ThePositionsAreTheAnticommutingUnits
  (pureQ conj_CD conj_CDCD conjR conjZ)
open RET.Convergence.TrinaryIsTheDepthTwoBitAddress (addrOf addrOf_injective)
open RET.Convergence.TheSymmetricPartIsThePairingAndTheAntisymmetricPartIsTheBridge
  (pairing sc rotBy normSq)
open RET.Convergence.TheTransversePlaneCarriesTwoTraceFreePairings (R rotate_symmetric)
open Matrix

/-! ## §1 — the four directions -/

/-- An integral depth-2 element read over `ℝ`. -/
def toR (x : HH) : CD (CD ℝ) :=
  ⟨⟨(x.re.re : ℝ), (x.re.im : ℝ)⟩, ⟨(x.im.re : ℝ), (x.im.im : ℝ)⟩⟩

/-- **F — the reading over `ℝ` carries products to products.** -/
theorem toR_mul (x y : HH) : toR (x * y) = toR x * toR y := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  obtain ⟨⟨e, f⟩, ⟨g, h⟩⟩ := y
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [toR, re_mul, im_mul, conj_CD, conjR, conjZ, sub_eq_add_neg, re_neg, im_neg,
      re_add, im_add] <;> push_cast <;> ring

/-- **F — and it is injective.** -/
theorem toR_injective : Function.Injective toR := by
  intro x y h
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  obtain ⟨⟨e, f⟩, ⟨g, k⟩⟩ := y
  have h1 := congrArg (fun z : CD (CD ℝ) => z.re.re) h
  have h2 := congrArg (fun z : CD (CD ℝ) => z.re.im) h
  have h3 := congrArg (fun z : CD (CD ℝ) => z.im.re) h
  have h4 := congrArg (fun z : CD (CD ℝ) => z.im.im) h
  simp only [toR, Int.cast_inj] at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

/-- The **direction** at an address: the depth-2 unit at that address, over `ℝ`. -/
def dir (p : Bool × Bool) : CD (CD ℝ) := toR (addrOf p)

/-- **F — THE FOUR DIRECTIONS ARE THE REAL UNIT AND THE THREE POSITIONS.** -/
theorem dir_values :
    dir (false, false) = sc 1 ∧ dir (false, true) = pureQ 1 0 0 ∧
    dir (true, false) = pureQ 0 1 0 ∧ dir (true, true) = pureQ 0 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;> simp [dir, toR, addrOf, sc, pureQ]

/-- **F — the bridge's direction is the product of the two single-bit ones.** -/
theorem dir_bridge_is_the_product : dir (true, true) = dir (false, true) * dir (true, false) := by
  unfold dir
  rw [← toR_mul, RET.Convergence.TrinaryIsTheDepthTwoBitAddress.composite_address_is_the_product]

/-- **F — the four directions are distinct.** -/
theorem dir_injective : Function.Injective dir :=
  toR_injective.comp addrOf_injective

/-- **F — THERE ARE FOUR DIRECTIONS: ONE NULL ADDRESS AND THREE NON-NULL ONES.** -/
theorem the_directions_count :
    Fintype.card (Bool × Bool) = 4 ∧
    (Finset.univ.filter (fun p : Bool × Bool => p = (false, false))).card = 1 ∧
    (Finset.univ.filter (fun p : Bool × Bool => p ≠ (false, false))).card = 3 := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide

/-! ## §2 — the pairing on the four directions -/

/-- The **coordinates** of a depth-2 element along the four directions. -/
def coords (x : CD (CD ℝ)) : Bool × Bool → ℝ
  | (false, false) => x.re.re
  | (false, true) => x.re.im
  | (true, false) => x.im.re
  | (true, true) => x.im.im

/-- The sign of a direction: `−1` at the null address, `1` at the others. -/
def eta (p : Bool × Bool) : ℝ := if p = (false, false) then -1 else 1

/-- The **pairing's matrix** on the four directions. -/
def gram : Matrix (Bool × Bool) (Bool × Bool) ℝ := diagonal eta

/-- **F — THE PAIRING IN COORDINATES IS `coords x ⬝ᵥ (gram *ᵥ coords y)`.** -/
theorem pairing_eq_gram (x y : CD (CD ℝ)) :
    pairing x y = coords x ⬝ᵥ (gram *ᵥ coords y) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  obtain ⟨⟨e, f⟩, ⟨g, h⟩⟩ := y
  simp only [pairing, gram, mulVec_diagonal, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
    coords, eta, re_add, re_mul, im_mul, conj_CD, conjR, sub_eq_add_neg, re_neg, im_neg]
  norm_num
  ring

/-- **F — `gram` IS THE PAIRING ON THE DIRECTIONS.** -/
theorem gram_is_the_pairing_on_the_directions (p q : Bool × Bool) :
    gram p q = pairing (dir p) (dir q) := by
  rcases p with ⟨_ | _, _ | _⟩ <;> rcases q with ⟨_ | _, _ | _⟩ <;>
    simp [gram, eta, diagonal_apply, dir, toR, addrOf, pairing, re_mul, im_mul, conj_CD, conjR,
      sub_eq_add_neg, re_add, im_add, re_neg, im_neg] <;>
    norm_num

/-- **F — the pairing of an element with itself is minus the central part of its square.** -/
theorem pairing_self_is_minus_the_central_square (x : CD (CD ℝ)) :
    pairing x x = -(x * x).re.re := by
  unfold pairing; rw [re_add, re_add]; ring

/-- **F — so the pairing is `−1` on the real unit and `1` on each position.** -/
theorem the_pairing_is_indefinite :
    pairing (dir (false, false)) (dir (false, false)) = -1 ∧
    pairing (dir (false, true)) (dir (false, true)) = 1 ∧
    pairing (dir (true, false)) (dir (true, false)) = 1 ∧
    pairing (dir (true, true)) (dir (true, true)) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← gram_is_the_pairing_on_the_directions] <;> simp [gram, eta]

/-- **F — `gram · gram = 1`.** -/
theorem gram_mul_self : gram * gram = 1 := by
  rw [gram, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext p; unfold eta; split_ifs <;> norm_num

/-- **F — `gram` is symmetric.** -/
theorem gram_transpose : gramᵀ = gram := diagonal_transpose eta

/-- **F — conjugation scales the central coordinate by the norm.** -/
theorem rotBy_central (q x : CD (CD ℝ)) : (rotBy q x).re.re = normSq q * x.re.re := by
  obtain ⟨⟨w, a⟩, ⟨b, c⟩⟩ := q
  obtain ⟨⟨e, f⟩, ⟨g, h⟩⟩ := x
  simp only [rotBy, normSq, re_mul, im_mul, conj_CDCD, conj_CD, conjR, sub_eq_add_neg, re_neg,
    im_neg, re_add, im_add]
  ring

/-- **F — CONJUGATION BY A UNIT-NORM ELEMENT PRESERVES THE CENTRAL COORDINATE.** -/
theorem rotBy_preserves_the_central_coordinate (q : CD (CD ℝ)) (hq : normSq q = 1)
    (x : CD (CD ℝ)) : (rotBy q x).re.re = x.re.re := by
  rw [rotBy_central, hq, one_mul]

/-- **F — conjugation scales the pairing of any two elements by the squared norm.** -/
theorem rotBy_scales_pairing (q x y : CD (CD ℝ)) :
    pairing (rotBy q x) (rotBy q y) = normSq q ^ 2 * pairing x y := by
  obtain ⟨⟨w, a⟩, ⟨b, c⟩⟩ := q
  obtain ⟨⟨e, f⟩, ⟨g, h⟩⟩ := x
  obtain ⟨⟨e', f'⟩, ⟨g', h'⟩⟩ := y
  simp only [pairing, rotBy, normSq, re_mul, im_mul, conj_CDCD, conj_CD, conjR, sub_eq_add_neg,
    re_neg, im_neg, re_add, im_add]
  ring

/-- **F — CONJUGATION BY A UNIT-NORM ELEMENT PRESERVES THE PAIRING ON ALL FOUR DIRECTIONS.** -/
theorem rotBy_preserves_the_pairing (q : CD (CD ℝ)) (hq : normSq q = 1) (x y : CD (CD ℝ)) :
    pairing (rotBy q x) (rotBy q y) = pairing x y := by
  rw [rotBy_scales_pairing, hq, one_pow, one_mul]

/-- The **form of the real unit alone**: `x, y ↦` the product of the central coordinates. -/
def realUnitForm : Matrix (Bool × Bool) (Bool × Bool) ℝ :=
  diagonal (fun p => if p = (false, false) then 1 else 0)

/-- **F — THE REAL UNIT'S FORM IS NOT ON THE PAIRING'S LINE.** -/
theorem the_real_unit_form_is_not_on_the_pairing_line : ¬ ∃ c : ℝ, realUnitForm = c • gram := by
  rintro ⟨c, hc⟩
  have h1 := congrFun (congrFun hc (false, true)) (false, true)
  have h0 := congrFun (congrFun hc (false, false)) (false, false)
  simp [realUnitForm, gram, eta] at h1 h0
  rw [← h1] at h0
  norm_num at h0

/-! ## §3 — the trace split and the trace reversal -/

section General

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The **trace of `M` against `g`**: `trace (g · M)`. -/
def trG (g M : Matrix n n ℝ) : ℝ := (g * M).trace

/-- The **trace-free part** of `M` against `g`. -/
noncomputable def tfp (g M : Matrix n n ℝ) : Matrix n n ℝ :=
  M - (trG g M / Fintype.card n) • g

/-- The **trace reversal** at `g`: `M ↦ M − ((2/D) · trG g M) • g`. -/
noncomputable def trev (g M : Matrix n n ℝ) : Matrix n n ℝ :=
  M - ((2 / Fintype.card n) * trG g M) • g

/-- The maps built from the identity and the trace along `g`: `α • M + (β · trG g M) • g`. -/
noncomputable def natMap (g : Matrix n n ℝ) (α β : ℝ) (M : Matrix n n ℝ) : Matrix n n ℝ :=
  α • M + (β * trG g M) • g

theorem trG_add (g M N : Matrix n n ℝ) : trG g (M + N) = trG g M + trG g N := by
  unfold trG; rw [Matrix.mul_add, trace_add]

theorem trG_sub (g M N : Matrix n n ℝ) : trG g (M - N) = trG g M - trG g N := by
  unfold trG; rw [Matrix.mul_sub, trace_sub]

theorem trG_smul (g M : Matrix n n ℝ) (c : ℝ) : trG g (c • M) = c * trG g M := by
  unfold trG; rw [Matrix.mul_smul, trace_smul, smul_eq_mul]

variable {g : Matrix n n ℝ} (hg : g * g = 1) (hD : (Fintype.card n : ℝ) ≠ 0)
include hg

/-- **F — THE TRACE OF `g` AGAINST ITSELF IS `D`.** -/
theorem trG_self : trG g g = Fintype.card n := by
  unfold trG; rw [hg, trace_one]

include hD

/-- **F — THE TRACE-FREE PART IS TRACE-FREE.** -/
theorem trG_tfp (M : Matrix n n ℝ) : trG g (tfp g M) = 0 := by
  unfold tfp; rw [trG_sub, trG_smul, trG_self hg]; field_simp; ring

/-- **F — EVERY FORM IS ITS PART ALONG `g` PLUS ITS TRACE-FREE PART.** -/
theorem splits (M : Matrix n n ℝ) :
    M = (trG g M / Fintype.card n) • g + tfp g M ∧ trG g (tfp g M) = 0 :=
  ⟨by unfold tfp; abel, trG_tfp hg hD M⟩

/-- **F — AND THE COEFFICIENT ALONG `g` IS UNIQUE.** -/
theorem split_unique (M N : Matrix n n ℝ) (c : ℝ) (h : M = c • g + N) (hN : trG g N = 0) :
    c = trG g M / Fintype.card n := by
  rw [h, trG_add, trG_smul, trG_self hg, hN, add_zero]; field_simp

/-- **F — the trace-free part kills `g`.** -/
theorem tfp_self : tfp g g = 0 := by
  unfold tfp; rw [trG_self hg, div_self hD, one_smul, sub_self]

/-- **F — THE TRACE REVERSAL FIXES THE TRACE-FREE PART AND NEGATES THE PART ALONG `g`.** -/
theorem trev_on_the_split (M : Matrix n n ℝ) :
    trev g M = tfp g M - (trG g M / Fintype.card n) • g := by
  unfold trev tfp
  ext i j; simp only [sub_apply, smul_apply, smul_eq_mul]; ring

/-- **F — THE TRACE REVERSAL NEGATES THE TRACE.** -/
theorem trG_trev (M : Matrix n n ℝ) : trG g (trev g M) = -trG g M := by
  unfold trev; rw [trG_sub, trG_smul, trG_self hg]; field_simp; ring

/-- **F — THE TRACE REVERSAL IS AN INVOLUTION.** -/
theorem trev_trev (M : Matrix n n ℝ) : trev g (trev g M) = M := by
  rw [show trev g (trev g M) =
      trev g M - ((2 / (Fintype.card n : ℝ)) * trG g (trev g M)) • g from rfl, trG_trev hg hD]
  unfold trev
  ext i j; simp only [sub_apply, smul_apply, smul_eq_mul]; ring

omit hD in
/-- **F — IT FIXES EVERY TRACE-FREE FORM.** -/
theorem trev_fixes_trace_free (N : Matrix n n ℝ) (hN : trG g N = 0) : trev g N = N := by
  unfold trev; rw [hN, mul_zero, zero_smul, sub_zero]

/-- **F — AND NEGATES `g`.** -/
theorem trev_self : trev g g = -g := by
  unfold trev; rw [trG_self hg, div_mul_cancel₀ _ hD]
  ext i j; simp only [sub_apply, smul_apply, smul_eq_mul, neg_apply]; ring

omit hg hD in
theorem trev_add (M N : Matrix n n ℝ) : trev g (M + N) = trev g M + trev g N := by
  unfold trev; rw [trG_add]
  ext i j; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]; ring

omit hg hD in
theorem trev_smul (c : ℝ) (M : Matrix n n ℝ) : trev g (c • M) = c • trev g M := by
  unfold trev; rw [trG_smul]
  ext i j; simp only [sub_apply, smul_apply, smul_eq_mul]; ring

omit hg hD in
/-- **F — the trace reversal keeps symmetric forms symmetric.** -/
theorem trev_symm (hgs : gᵀ = g) (M : Matrix n n ℝ) (hM : Mᵀ = M) : (trev g M)ᵀ = trev g M := by
  unfold trev; rw [transpose_sub, transpose_smul, hM, hgs]

/-- **F — A LINEAR MAP FIXING EVERY SYMMETRIC TRACE-FREE FORM AND NEGATING `g` IS THE TRACE REVERSAL
ON SYMMETRIC FORMS.** -/
theorem trev_unique (hgs : gᵀ = g) (φ : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ)
    (hfix : ∀ N : Matrix n n ℝ, Nᵀ = N → trG g N = 0 → φ N = N) (hneg : φ g = -g)
    (M : Matrix n n ℝ) (hM : Mᵀ = M) : φ M = trev g M := by
  obtain ⟨hsplit, htf⟩ := splits hg hD M
  have hsym : (tfp g M)ᵀ = tfp g M := by
    unfold tfp; rw [transpose_sub, transpose_smul, hM, hgs]
  conv_lhs => rw [hsplit]
  rw [map_add, map_smul, hneg, hfix _ hsym htf, trev_on_the_split hg hD]
  ext i j; simp only [add_apply, sub_apply, smul_apply, neg_apply, smul_eq_mul]; ring

omit hD in
/-- **F — THE NATURAL MAPS COMPOSE AS `α² M + (2αβ + β²D)(trG g M) g`.** -/
theorem natMap_natMap (α β : ℝ) (M : Matrix n n ℝ) :
    natMap g α β (natMap g α β M) =
      (α ^ 2) • M + ((2 * α * β + β ^ 2 * Fintype.card n) * trG g M) • g := by
  unfold natMap
  rw [trG_add, trG_smul, trG_smul, trG_self hg]
  ext i j; simp only [add_apply, smul_apply, smul_eq_mul]; ring

/-- **F — THE NATURAL INVOLUTIONS.** Given one nonzero symmetric trace-free form, `natMap g α β` is an
involution on symmetric forms exactly at `(α, β) = (1, 0)`, `(−1, 0)`, `(1, −2/D)`, `(−1, 2/D)`. -/
theorem natMap_involution_iff (hgs : gᵀ = g)
    (hN : ∃ N : Matrix n n ℝ, Nᵀ = N ∧ trG g N = 0 ∧ N ≠ 0) (α β : ℝ) :
    (∀ M : Matrix n n ℝ, Mᵀ = M → natMap g α β (natMap g α β M) = M) ↔
      (α = 1 ∧ β = 0) ∨ (α = -1 ∧ β = 0) ∨
      (α = 1 ∧ β = -(2 / Fintype.card n)) ∨ (α = -1 ∧ β = 2 / Fintype.card n) := by
  set D : ℝ := (Fintype.card n : ℝ) with hDdef
  constructor
  · intro h
    obtain ⟨N, hNs, hNt, hN0⟩ := hN
    -- on the trace-free form: `α² = 1`
    have h1 := h N hNs
    rw [natMap_natMap hg, hNt, mul_zero, zero_smul, add_zero] at h1
    obtain ⟨i, j, hij⟩ : ∃ i j, N i j ≠ 0 := by
      by_contra hc; push_neg at hc; exact hN0 (Matrix.ext hc)
    have hα : α ^ 2 = 1 := by
      have := congrFun (congrFun h1 i) j
      simp only [smul_apply, smul_eq_mul] at this
      have h' : (α ^ 2 - 1) * N i j = 0 := by linarith
      rcases mul_eq_zero.mp h' with h'' | h''
      · linarith
      · exact absurd h'' hij
    -- on `g`: `(α + βD)² = 1`
    have h2 := congrArg (trG g) (h g hgs)
    rw [natMap_natMap hg, trG_add, trG_smul, trG_smul, trG_self hg] at h2
    have hαβ : (α + β * D) ^ 2 = 1 := by
      have h3 : (α ^ 2 + (2 * α * β + β ^ 2 * D) * D - 1) * D = 0 := by
        rw [← hDdef] at h2; linarith
      rcases mul_eq_zero.mp h3 with h4 | h4
      · nlinarith
      · exact absurd h4 hD
    have hα' : α = 1 ∨ α = -1 := by
      have : (α - 1) * (α + 1) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    have hs : (α + β * D - 1) * (α + β * D + 1) = 0 := by ring_nf; nlinarith
    rcases hα' with rfl | rfl <;> rcases mul_eq_zero.mp hs with h5 | h5
    · left; refine ⟨rfl, ?_⟩
      have : β * D = 0 := by linarith
      rcases mul_eq_zero.mp this with h6 | h6
      · exact h6
      · exact absurd h6 hD
    · right; right; left; refine ⟨rfl, ?_⟩
      field_simp; linarith
    · right; right; right; refine ⟨rfl, ?_⟩
      field_simp; linarith
    · right; left; refine ⟨rfl, ?_⟩
      have : β * D = 0 := by linarith
      rcases mul_eq_zero.mp this with h6 | h6
      · exact h6
      · exact absurd h6 hD
  · intro hc M hM
    rw [natMap_natMap hg]
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · ext i j; simp [smul_apply]
    · ext i j; simp [smul_apply]
    · have : (2 * 1 * -(2 / D) + (-(2 / D)) ^ 2 * D) = 0 := by field_simp; ring
      rw [this]; ext i j; simp [smul_apply]
    · have : (2 * -1 * (2 / D) + (2 / D) ^ 2 * D) = 0 := by field_simp; ring
      rw [this]; ext i j; simp [smul_apply]

omit hg hD in
/-- **F — the trace reversal is the natural map at `(1, −2/D)`.** -/
theorem trev_is_natMap (M : Matrix n n ℝ) :
    trev g M = natMap g 1 (-(2 / Fintype.card n)) M := by
  unfold trev natMap
  ext i j; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]; ring

/-- **F — THE ONLY NATURAL INVOLUTION FIXING EVERY TRACE-FREE FORM, OTHER THAN THE IDENTITY, IS THE
TRACE REVERSAL.** -/
theorem the_involution_fixing_the_trace_free_part (hgs : gᵀ = g)
    (hN : ∃ N : Matrix n n ℝ, Nᵀ = N ∧ trG g N = 0 ∧ N ≠ 0) (α β : ℝ)
    (hinv : ∀ M : Matrix n n ℝ, Mᵀ = M → natMap g α β (natMap g α β M) = M)
    (hfix : ∀ N : Matrix n n ℝ, Nᵀ = N → trG g N = 0 → natMap g α β N = N)
    (hne : β ≠ 0) :
    ∀ M : Matrix n n ℝ, natMap g α β M = trev g M := by
  obtain ⟨N, hNs, hNt, hN0⟩ := hN
  have hα : α = 1 := by
    have h1 := hfix N hNs hNt
    unfold natMap at h1
    rw [hNt, mul_zero, zero_smul, add_zero] at h1
    obtain ⟨i, j, hij⟩ : ∃ i j, N i j ≠ 0 := by
      by_contra hc; push_neg at hc; exact hN0 (Matrix.ext hc)
    have := congrFun (congrFun h1 i) j
    simp only [smul_apply, smul_eq_mul] at this
    have h' : (α - 1) * N i j = 0 := by linarith
    rcases mul_eq_zero.mp h' with h'' | h''
    · linarith
    · exact absurd h'' hij
  rcases (natMap_involution_iff hg hD hgs ⟨N, hNs, hNt, hN0⟩ α β).mp hinv with
    ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
  · exact absurd h hne
  · rw [hα] at h; norm_num at h
  · intro M; rw [hα, h, trev_is_natMap]
  · rw [hα] at h; norm_num at h

omit hD in
/-- **F — THE TRACE REVERSAL DOES NOT DEPEND ON THE SIGN OF `g`.** -/
theorem trev_neg (M : Matrix n n ℝ) : trev (-g) M = trev g M := by
  unfold trev trG
  rw [Matrix.neg_mul, trace_neg]
  ext i j; simp only [sub_apply, smul_apply, smul_eq_mul, neg_apply]; ring

omit hD in
/-- **F — READ THROUGH `g`, THE TRACE REVERSAL AT `g` IS THE TRACE REVERSAL AT THE UNIT FORM.** -/
theorem trev_through_g (M : Matrix n n ℝ) : g * trev g M = trev 1 (g * M) := by
  unfold trev trG
  rw [Matrix.mul_sub, Matrix.mul_smul, hg, Matrix.one_mul]

end General

/-- **F — THE COEFFICIENT `2/D` IS `½` EXACTLY AT `D = 4`.** -/
theorem coefficient_half_iff (D : ℕ) (hD : D ≠ 0) : (2 / (D : ℝ) = 1 / 2 ↔ D = 4) := by
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  constructor
  · intro h
    field_simp at h
    exact_mod_cast (by linarith : (D : ℝ) = 4)
  · rintro rfl; norm_num

/-! ### the equation -/

section Equation

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {g : Matrix n n ℝ} (hg : g * g = 1) (hD : (Fintype.card n : ℝ) ≠ 0)
include hg hD

/-- **F — `Λ • g` HAS ZERO TRACE-FREE PART AND TRACE `D · Λ`.** -/
theorem the_constant_is_in_the_trace_part (Λ : ℝ) :
    tfp g (Λ • g) = 0 ∧ trG g (Λ • g) = Fintype.card n * Λ := by
  refine ⟨?_, ?_⟩
  · unfold tfp; rw [trG_smul, trG_self hg]
    ext i j; simp only [sub_apply, smul_apply, smul_eq_mul, zero_apply]; field_simp; ring
  · rw [trG_smul, trG_self hg]; ring

/-- **F — THE EQUATION IS EQUIVALENT TO ITS SOLVED FORM.** -/
theorem equation_iff_solved (M T : Matrix n n ℝ) (Λ κ : ℝ) :
    trev g M + Λ • g = κ • T ↔ M = κ • trev g T + Λ • g := by
  constructor
  · intro h
    have h1 := congrArg (trev g) h
    rw [trev_add, trev_smul, trev_trev hg hD, trev_smul, trev_self hg hD] at h1
    rw [← h1]
    ext i j; simp only [add_apply, smul_apply, smul_eq_mul, neg_apply]; ring
  · intro h
    rw [h, trev_add, trev_smul, trev_trev hg hD, trev_smul, trev_self hg hD]
    ext i j; simp only [add_apply, smul_apply, smul_eq_mul, neg_apply]; ring

theorem tfp_add (M N : Matrix n n ℝ) : tfp g (M + N) = tfp g M + tfp g N := by
  unfold tfp; rw [trG_add]
  ext i j; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]; ring

theorem tfp_smul (c : ℝ) (M : Matrix n n ℝ) : tfp g (c • M) = c • tfp g M := by
  unfold tfp; rw [trG_smul]
  ext i j; simp only [sub_apply, smul_apply, smul_eq_mul]; ring

theorem tfp_trev (M : Matrix n n ℝ) : tfp g (trev g M) = tfp g M := by
  rw [trev_on_the_split hg hD]
  have h := (splits hg hD M).2
  unfold tfp at h ⊢
  rw [trG_sub, h, trG_smul, trG_self hg]
  ext i j; simp only [sub_apply, smul_apply, smul_eq_mul]; field_simp; ring

/-- **F — THE EQUATION IS ITS TRACE-FREE PART AND ITS TRACE PART.** -/
theorem equation_iff_parts (M T : Matrix n n ℝ) (Λ κ : ℝ) :
    trev g M + Λ • g = κ • T ↔
      (tfp g M = κ • tfp g T ∧ -trG g M + Fintype.card n * Λ = κ * trG g T) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h1 := congrArg (tfp g) h
      rw [tfp_add hg hD, tfp_trev hg hD, (the_constant_is_in_the_trace_part hg hD Λ).1, add_zero,
        tfp_smul hg hD] at h1
      exact h1
    · have h1 := congrArg (trG g) h
      rw [trG_add, trG_trev hg hD, (the_constant_is_in_the_trace_part hg hD Λ).2, trG_smul] at h1
      exact h1
  · rintro ⟨h1, h2⟩
    have hT : T = tfp g T + (trG g T / Fintype.card n) • g := by unfold tfp; abel
    have h3 : -(trG g M / Fintype.card n) + Λ = κ * trG g T / Fintype.card n := by
      field_simp; linarith
    rw [trev_on_the_split hg hD, h1]
    conv_rhs => rw [hT]
    ext i j; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    have h4 : (-(trG g M / Fintype.card n) + Λ) * g i j = κ * trG g T / Fintype.card n * g i j := by
      rw [h3]
    linear_combination h4

/-- **F — THE EQUATION FIXES THE TRACE: `trG g M = D · Λ − κ · trG g T`.** -/
theorem trace_of_the_equation (M T : Matrix n n ℝ) (Λ κ : ℝ)
    (h : trev g M + Λ • g = κ • T) : trG g M = Fintype.card n * Λ - κ * trG g T := by
  have := ((equation_iff_parts hg hD M T Λ κ).mp h).2
  linarith

/-- **F — AT `T = 0` THE EQUATION IS `M = Λ • g`.** -/
theorem equation_at_zero (M : Matrix n n ℝ) (Λ κ : ℝ) :
    trev g M + Λ • g = κ • (0 : Matrix n n ℝ) ↔ M = Λ • g := by
  rw [equation_iff_solved hg hD]
  have : trev g (0 : Matrix n n ℝ) = 0 := by
    unfold trev trG; simp
  rw [this, smul_zero, zero_add]

end Equation

/-! ## §4 — at the native directions, and on the transverse plane -/

theorem card_directions_ne_zero : (Fintype.card (Bool × Bool) : ℝ) ≠ 0 := by
  rw [(the_directions_count).1]; norm_num

/-- **F — AT THE FOUR DIRECTIONS THE TRACE REVERSAL IS `M ↦ M − (½ · trG gram M) • gram`.** -/
theorem trev_gram (M : Matrix (Bool × Bool) (Bool × Bool) ℝ) :
    trev gram M = M - ((1 / 2) * trG gram M) • gram := by
  unfold trev; rw [(the_directions_count).1]; norm_num

/-- A nonzero symmetric trace-free form on the four directions. -/
def tfWitness : Matrix (Bool × Bool) (Bool × Bool) ℝ :=
  diagonal (fun p => if p = (false, true) then 1 else if p = (true, false) then -1 else 0)

theorem tfWitness_spec :
    tfWitnessᵀ = tfWitness ∧ trG gram tfWitness = 0 ∧ tfWitness ≠ 0 := by
  refine ⟨diagonal_transpose _, ?_, ?_⟩
  · simp [trG, gram, tfWitness, diagonal_mul_diagonal, trace_diagonal, Fintype.sum_prod_type, eta]
  · intro h
    have := congrFun (congrFun h (false, true)) (false, true)
    simp [tfWitness] at this

/-- **F — THE NATURAL INVOLUTIONS AT THE FOUR DIRECTIONS.** `natMap gram α β` is an involution on
symmetric forms exactly at `(1, 0)`, `(−1, 0)`, `(1, −½)`, `(−1, ½)`. -/
theorem natMap_gram_involution_iff (α β : ℝ) :
    (∀ M : Matrix (Bool × Bool) (Bool × Bool) ℝ, Mᵀ = M →
      natMap gram α β (natMap gram α β M) = M) ↔
      (α = 1 ∧ β = 0) ∨ (α = -1 ∧ β = 0) ∨ (α = 1 ∧ β = -(1 / 2)) ∨ (α = -1 ∧ β = 1 / 2) := by
  rw [natMap_involution_iff gram_mul_self card_directions_ne_zero gram_transpose
    ⟨tfWitness, tfWitness_spec⟩, (the_directions_count).1]
  norm_num

/-- **F — at the four directions the equation fixes `trG gram M = 4Λ − κ · trG gram T`.** -/
theorem trace_of_the_equation_gram (M T : Matrix (Bool × Bool) (Bool × Bool) ℝ) (Λ κ : ℝ)
    (h : trev gram M + Λ • gram = κ • T) : trG gram M = 4 * Λ - κ * trG gram T := by
  have := trace_of_the_equation gram_mul_self card_directions_ne_zero M T Λ κ h
  rw [(the_directions_count).1] at this
  push_cast at this
  exact this

/-- **F — ON THE TRANSVERSE PLANE THE TRACE REVERSAL IS MINUS THE QUARTER-TURN.** For symmetric `M`
on the plane of `TheTransversePlaneCarriesTwoTraceFreePairings` (`D = 2`, `g = 1`),
`trev 1 M = −(R · M · Rᵀ)`. -/
theorem trev_on_the_plane_is_minus_the_quarter_turn (M : Matrix (Fin 2) (Fin 2) ℝ) (hs : Mᵀ = M) :
    trev 1 M = -(R * M * Rᵀ) := by
  rw [rotate_symmetric M hs]
  unfold trev trG
  rw [Matrix.one_mul, Fintype.card_fin]
  ext i j; simp only [sub_apply, smul_apply, smul_eq_mul, neg_apply]; norm_num

/-! ## §5 — capstone -/

/-- **F (capstone) — the trace reversal is the involution of the trace split.**

(i) The four directions are the real unit and the three positions, distinct, the bridge's the product
of the single-bit ones; there are `4 = 1 + 3`.
(ii) The pairing in the directions' coordinates is `gram = diag(−1, 1, 1, 1)`, `gram · gram = 1`,
`gramᵀ = gram`, and `pairing x x = −(x · x).re.re`.
(iii) Unit-norm conjugation preserves the pairing and the central coordinate; the real unit's form is
not on the pairing's line.
(iv) At `gram`: the trace reversal is `M ↦ M − (½ · trG gram M) • gram`, an involution fixing every
trace-free form, negating `gram`, negating the trace; a linear map fixing the symmetric trace-free
forms and negating `gram` is it on symmetric forms; the natural involutions are `(±1, 0)`, `(1, −½)`,
`(−1, ½)`.
(v) `τ M + Λ gram = κ T` is equivalent to `M = κ τ T + Λ gram` and to its trace-free and trace parts,
and it fixes `trG gram M = 4Λ − κ trG gram T`.
(vi) On the transverse plane the trace reversal is minus the quarter-turn. -/
theorem the_trace_reversal_is_the_involution_of_the_trace_split :
    (dir (false, false) = sc 1 ∧ dir (false, true) = pureQ 1 0 0 ∧
      dir (true, false) = pureQ 0 1 0 ∧ dir (true, true) = pureQ 0 0 1) ∧
    dir (true, true) = dir (false, true) * dir (true, false) ∧
    Function.Injective dir ∧ Fintype.card (Bool × Bool) = 4 ∧
    (∀ x y : CD (CD ℝ), pairing x y = coords x ⬝ᵥ (gram *ᵥ coords y)) ∧
    (∀ p q, gram p q = pairing (dir p) (dir q)) ∧
    gram * gram = 1 ∧ gramᵀ = gram ∧
    (∀ x : CD (CD ℝ), pairing x x = -(x * x).re.re) ∧
    (∀ q : CD (CD ℝ), normSq q = 1 → ∀ x y : CD (CD ℝ),
      pairing (rotBy q x) (rotBy q y) = pairing x y ∧ (rotBy q x).re.re = x.re.re) ∧
    (¬ ∃ c : ℝ, realUnitForm = c • gram) ∧
    (∀ M, trev gram M = M - ((1 / 2) * trG gram M) • gram) ∧
    (∀ M, trev gram (trev gram M) = M) ∧
    (∀ N, trG gram N = 0 → trev gram N = N) ∧ trev gram gram = -gram ∧
    (∀ M, trG gram (trev gram M) = -trG gram M) ∧
    (∀ φ : Matrix (Bool × Bool) (Bool × Bool) ℝ →ₗ[ℝ] Matrix (Bool × Bool) (Bool × Bool) ℝ,
      (∀ N, Nᵀ = N → trG gram N = 0 → φ N = N) → φ gram = -gram →
      ∀ M, Mᵀ = M → φ M = trev gram M) ∧
    (∀ α β : ℝ, (∀ M : Matrix (Bool × Bool) (Bool × Bool) ℝ, Mᵀ = M →
      natMap gram α β (natMap gram α β M) = M) ↔
      (α = 1 ∧ β = 0) ∨ (α = -1 ∧ β = 0) ∨ (α = 1 ∧ β = -(1 / 2)) ∨ (α = -1 ∧ β = 1 / 2)) ∧
    (∀ (M T : Matrix (Bool × Bool) (Bool × Bool) ℝ) (Λ κ : ℝ),
      (trev gram M + Λ • gram = κ • T ↔ M = κ • trev gram T + Λ • gram) ∧
      (trev gram M + Λ • gram = κ • T ↔
        (tfp gram M = κ • tfp gram T ∧
          -trG gram M + Fintype.card (Bool × Bool) * Λ = κ * trG gram T))) ∧
    (∀ (M T : Matrix (Bool × Bool) (Bool × Bool) ℝ) (Λ κ : ℝ),
      trev gram M + Λ • gram = κ • T → trG gram M = 4 * Λ - κ * trG gram T) ∧
    (∀ M : Matrix (Fin 2) (Fin 2) ℝ, Mᵀ = M → trev 1 M = -(R * M * Rᵀ)) :=
  ⟨dir_values, dir_bridge_is_the_product, dir_injective, rfl, pairing_eq_gram,
   gram_is_the_pairing_on_the_directions, gram_mul_self, gram_transpose,
   pairing_self_is_minus_the_central_square,
   fun q hq x y => ⟨rotBy_preserves_the_pairing q hq x y, rotBy_preserves_the_central_coordinate q hq x⟩,
   the_real_unit_form_is_not_on_the_pairing_line, trev_gram,
   trev_trev gram_mul_self card_directions_ne_zero,
   trev_fixes_trace_free gram_mul_self,
   trev_self gram_mul_self card_directions_ne_zero,
   trG_trev gram_mul_self card_directions_ne_zero,
   fun φ hfix hneg M hM =>
     trev_unique gram_mul_self card_directions_ne_zero gram_transpose φ hfix hneg M hM,
   natMap_gram_involution_iff,
   fun M T Λ κ => ⟨equation_iff_solved gram_mul_self card_directions_ne_zero M T Λ κ,
     equation_iff_parts gram_mul_self card_directions_ne_zero M T Λ κ⟩,
   trace_of_the_equation_gram,
   trev_on_the_plane_is_minus_the_quarter_turn⟩

/-! ## Axiom footprint -/

#print axioms toR_mul
#print axioms toR_injective
#print axioms dir_values
#print axioms dir_bridge_is_the_product
#print axioms dir_injective
#print axioms the_directions_count
#print axioms pairing_eq_gram
#print axioms gram_is_the_pairing_on_the_directions
#print axioms pairing_self_is_minus_the_central_square
#print axioms the_pairing_is_indefinite
#print axioms gram_mul_self
#print axioms gram_transpose
#print axioms rotBy_central
#print axioms rotBy_preserves_the_central_coordinate
#print axioms rotBy_scales_pairing
#print axioms rotBy_preserves_the_pairing
#print axioms the_real_unit_form_is_not_on_the_pairing_line
#print axioms trG_self
#print axioms trG_tfp
#print axioms splits
#print axioms split_unique
#print axioms tfp_self
#print axioms trev_on_the_split
#print axioms trG_trev
#print axioms trev_trev
#print axioms trev_fixes_trace_free
#print axioms trev_self
#print axioms trev_symm
#print axioms trev_unique
#print axioms natMap_natMap
#print axioms natMap_involution_iff
#print axioms trev_is_natMap
#print axioms the_involution_fixing_the_trace_free_part
#print axioms trev_neg
#print axioms trev_through_g
#print axioms coefficient_half_iff
#print axioms the_constant_is_in_the_trace_part
#print axioms equation_iff_solved
#print axioms tfp_trev
#print axioms equation_iff_parts
#print axioms trace_of_the_equation
#print axioms equation_at_zero
#print axioms trev_gram
#print axioms tfWitness_spec
#print axioms natMap_gram_involution_iff
#print axioms trace_of_the_equation_gram
#print axioms trev_on_the_plane_is_minus_the_quarter_turn
#print axioms the_trace_reversal_is_the_involution_of_the_trace_split

end RET.Convergence.TheTraceReversalIsTheInvolutionOfTheTraceSplit
