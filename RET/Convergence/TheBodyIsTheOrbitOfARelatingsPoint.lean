/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheBodyIsTheOrbitOfARelatingsPoint — a relating `u → v` has its own plane, the elements
  anticommuting with `u`, spanned by `v` and `u·v`, on which `u` is the quarter-turn; a point of that
  plane is, up to scale, `v + t·(u·v)`; and the twelve-point body at `t` is the orbit of that one point
  under the position symmetries — the rotation of the positions and the half-turns about them, all
  product-preserving. The jitterbug's coordinates are the positions' own

## §1 — the relating's plane, and the quarter-turn

A pure depth-2 element anticommutes with `i` exactly when its `i`-coordinate vanishes
(`ThePositionsAreTheAnticommutingUnits.anticommute_iff_perp`), so the elements anticommuting with `i`
are the plane spanned by `j` and `i·j = k` (`the_relatings_plane`). On that plane left multiplication
by `i` is the quarter-turn: `i·(b j + c k) = −c j + b k` (`the_relating_acts_as_the_quarter_turn`), and
`i · i = −1` (`ThePositionsAreTheAnticommutingUnits.each_position_squares_to_minus_one`). So in the
relating's plane `j` is the radial direction and `i` the mediator.

## §2 — a point of the plane, up to scale

Every point `b j + c k` with `b ≠ 0` is `b · (j + t·(i·j))` with `t = c / b`
(`a_plane_point_is_a_scaled_reading`), and `j + t·(i·j)` is the pure element `(0, 1, t)`
(`the_relatings_point`). So `t` is the plane's own coordinate — the mediator direction's weight
against the radial one — not a parameter placed on a figure.

## §3 — the position symmetries

  * the **rotation** `i → j → k` preserves products
    (`TheReversalLiftsToTheBridgeProduct.rot_preserves_products`);
  * the **half-turns** `flipI`, `flipJ`, `flipK` each fix their own position and negate the other two
    (`the_half_turns_on_the_positions`), and each preserves products
    (`flipI_preserves_products`, `flipJ_preserves_products`, `flipK_preserves_products`).

## §4 — the body is the orbit

  > **`the_body_is_the_orbit`** — `body t` is the set of `rotPow k (flip f (j + t·k))` for
  > `k : Fin 3`, `f : Fin 4`: the one relating point moved by the three rotations and the four
  > half-turn patterns.

No position and no sign is privileged; the twelve points are what that leaves.

## §5 — the jitterbug's coordinates are the positions'

The coordinate map `pureQ a b c ↦ (a, b, c)` carries the depth-2 body onto
`TheJitterbugsMirrorFixesTheEquilibrium.body` (`the_jitterbug_body_is_the_depth_two_body`), and the
squared difference of pure elements is `−d2` of their coordinates
(`ThePositionsAreTheAnticommutingUnits.square_of_difference_is_minus_d2`). So the twelve points in
`ℝ³` are the positions' span with the doubling's own norm.

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheProductReadsTheBody
import RET.Convergence.TheJitterbugsMirrorFixesTheEquilibrium
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheBodyIsTheOrbitOfARelatingsPoint

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
open RET.Convergence.ThePositionsAreTheAnticommutingUnits
  (kH pureQ pureQ_congr pureQ_inj body scaleQ scaleQ_pureQ conjR conj_CD anticommute_iff_perp)
open RET.Convergence.TheReversalLiftsToTheBridgeProduct (rot rot_pureQ rot_preserves_products)
open RET.Convergence.TheProductReadsTheBody (castQ castQ_iH castQ_jH castQ_kH castQ_mul)

abbrev Q := CD (CD ℝ)

/-! ## §1 — the relating's plane, and the quarter-turn -/

/-- **F — the relating's plane.** A pure element anticommutes with `i` exactly when its
`i`-coordinate vanishes. -/
theorem the_relatings_plane (a b c : ℝ) :
    pureQ (1 : ℝ) 0 0 * pureQ a b c = -(pureQ a b c * pureQ 1 0 0) ↔ a = 0 := by
  rw [anticommute_iff_perp conjR]; constructor <;> intro h <;> linarith

/-- **F — on the relating's plane, `i` is the quarter-turn.** -/
theorem the_relating_acts_as_the_quarter_turn (b c : ℝ) :
    pureQ (1 : ℝ) 0 0 * pureQ 0 b c = pureQ 0 (-c) b := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [pureQ, re_mul, im_mul, conj_CD, conjR, sub_eq_add_neg, re_neg, im_neg,
      re_add, im_add, re_zero, im_zero] <;> ring

/-- **F — and the quarter-turn squares to the half-turn.** -/
theorem the_quarter_turn_squares_to_the_half_turn (b c : ℝ) :
    pureQ (1 : ℝ) 0 0 * (pureQ 1 0 0 * pureQ 0 b c) = pureQ 0 (-b) (-c) := by
  rw [the_relating_acts_as_the_quarter_turn, the_relating_acts_as_the_quarter_turn]

/-! ## §2 — a point of the plane, up to scale -/

/-- **F — the relating's point**: `j + t·(i·j)` is `(0, 1, t)`. -/
theorem the_relatings_point (t : ℝ) :
    scaleQ 1 (castQ jH) + scaleQ t (castQ (iH * jH)) = pureQ 0 1 t :=
  ((RET.Convergence.TheProductReadsTheBody.the_points_of_each_pair 1 t).1)

/-- **F — every plane point off the mediator axis is a scaled relating point.** -/
theorem a_plane_point_is_a_scaled_reading (b c : ℝ) (hb : b ≠ 0) :
    pureQ 0 b c = scaleQ b (pureQ 0 1 (c / b)) := by
  rw [scaleQ_pureQ]; exact pureQ_congr (by ring) (by ring) (by field_simp)

/-! ## §3 — the position symmetries -/

/-- The **half-turn about `i`**: negates the `j` and `k` coordinates. -/
def flipI (x : Q) : Q := ⟨x.re, -x.im⟩

/-- The **half-turn about `j`**: negates the `i` and `k` coordinates. -/
def flipJ (x : Q) : Q := ⟨⟨x.re.re, -x.re.im⟩, ⟨x.im.re, -x.im.im⟩⟩

/-- The **half-turn about `k`**: negates the `i` and `j` coordinates. -/
def flipK (x : Q) : Q := flipI (flipJ x)

theorem flipI_pureQ (a b c : ℝ) : flipI (pureQ a b c) = pureQ a (-b) (-c) := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;> simp [flipI, pureQ]

theorem flipJ_pureQ (a b c : ℝ) : flipJ (pureQ a b c) = pureQ (-a) b (-c) := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;> simp [flipJ, pureQ]

theorem flipK_pureQ (a b c : ℝ) : flipK (pureQ a b c) = pureQ (-a) (-b) c := by
  unfold flipK; rw [flipJ_pureQ, flipI_pureQ, neg_neg]

/-- **F — each half-turn fixes its own position and negates the other two.** -/
theorem the_half_turns_on_the_positions :
    (flipI (pureQ 1 0 0) = pureQ 1 0 0 ∧ flipI (pureQ 0 1 0) = pureQ 0 (-1) 0 ∧
      flipI (pureQ 0 0 1) = pureQ 0 0 (-1)) ∧
    (flipJ (pureQ 0 1 0) = pureQ 0 1 0 ∧ flipJ (pureQ 1 0 0) = pureQ (-1) 0 0 ∧
      flipJ (pureQ 0 0 1) = pureQ 0 0 (-1)) ∧
    (flipK (pureQ 0 0 1) = pureQ 0 0 1 ∧ flipK (pureQ 1 0 0) = pureQ (-1) 0 0 ∧
      flipK (pureQ 0 1 0) = pureQ 0 (-1) 0) := by
  simp only [flipI_pureQ, flipJ_pureQ, flipK_pureQ]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> exact pureQ_congr (by ring) (by ring) (by ring)

/-- **F — the half-turn about `i` preserves products.** -/
theorem flipI_preserves_products (x y : Q) : flipI (x * y) = flipI x * flipI y := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [flipI, re_mul, im_mul, conj_CD, conjR, sub_eq_add_neg, re_neg, im_neg,
      re_add, im_add] <;> ring

/-- **F — the half-turn about `j` preserves products.** -/
theorem flipJ_preserves_products (x y : Q) : flipJ (x * y) = flipJ x * flipJ y := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [flipJ, re_mul, im_mul, conj_CD, conjR, sub_eq_add_neg, re_neg, im_neg,
      re_add, im_add] <;> ring

/-- **F — the half-turn about `k` preserves products.** -/
theorem flipK_preserves_products (x y : Q) : flipK (x * y) = flipK x * flipK y := by
  unfold flipK; rw [flipJ_preserves_products, flipI_preserves_products]

/-- **F — the rotation of the positions preserves products.** -/
theorem rotation_preserves_products (x y : Q) : rot (x * y) = rot x * rot y :=
  rot_preserves_products conjR x y

/-! ## §4 — the body is the orbit -/

/-- The four half-turn patterns. -/
def flip : Fin 4 → Q → Q
  | 0 => id
  | 1 => flipI
  | 2 => flipJ
  | 3 => flipK

/-- The three rotations. -/
def rotPow : Fin 3 → Q → Q
  | 0 => id
  | 1 => rot
  | 2 => fun x => rot (rot x)

/-- **F — every position symmetry preserves products.** -/
theorem the_symmetries_preserve_products (k : Fin 3) (f : Fin 4) (x y : Q) :
    rotPow k (flip f (x * y)) = rotPow k (flip f x) * rotPow k (flip f y) := by
  have hf : flip f (x * y) = flip f x * flip f y := by
    fin_cases f
    · rfl
    · exact flipI_preserves_products x y
    · exact flipJ_preserves_products x y
    · exact flipK_preserves_products x y
  rw [hf]
  fin_cases k
  · rfl
  · exact rotation_preserves_products _ _
  · show rot (rot _) = rot (rot _) * rot (rot _)
    rw [rotation_preserves_products, rotation_preserves_products]

theorem sign_cases {s : ℝ} (h : s = 1 ∨ s = -1) : s = 1 ∨ s = -1 := h

/-- **F — THE BODY IS THE ORBIT OF THE RELATING'S POINT** under the position symmetries. -/
theorem the_body_is_the_orbit (t : ℝ) :
    body t = {x | ∃ (k : Fin 3) (f : Fin 4), x = rotPow k (flip f (pureQ 0 1 t))} := by
  ext x
  constructor
  · rintro ⟨s₁, s₂, h1, h2, hx | hx | hx⟩ <;> subst hx
    · -- (0, s₁, s₂ t)
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact ⟨0, 0, pureQ_congr rfl rfl (by ring)⟩
      · exact ⟨0, 2, by simp only [rotPow, flip, id, flipJ_pureQ]; exact pureQ_congr (by ring) rfl (by ring)⟩
      · exact ⟨0, 3, by simp only [rotPow, flip, id, flipK_pureQ]; exact pureQ_congr (by ring) rfl (by ring)⟩
      · exact ⟨0, 1, by simp only [rotPow, flip, id, flipI_pureQ]; exact pureQ_congr rfl rfl (by ring)⟩
    · -- (s₂ t, 0, s₁)
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact ⟨1, 0, by simp only [rotPow, flip, id, rot_pureQ]; exact pureQ_congr (by ring) rfl rfl⟩
      · exact ⟨1, 2, by simp only [rotPow, flip, flipJ_pureQ, rot_pureQ]; exact pureQ_congr (by ring) (by ring) rfl⟩
      · exact ⟨1, 3, by simp only [rotPow, flip, flipK_pureQ, rot_pureQ]; exact pureQ_congr (by ring) (by ring) rfl⟩
      · exact ⟨1, 1, by simp only [rotPow, flip, flipI_pureQ, rot_pureQ]; exact pureQ_congr (by ring) rfl rfl⟩
    · -- (s₁, s₂ t, 0)
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact ⟨2, 0, by simp only [rotPow, flip, id, rot_pureQ]; exact pureQ_congr rfl (by ring) rfl⟩
      · exact ⟨2, 2, by simp only [rotPow, flip, flipJ_pureQ, rot_pureQ]; exact pureQ_congr rfl (by ring) (by ring)⟩
      · exact ⟨2, 3, by simp only [rotPow, flip, flipK_pureQ, rot_pureQ]; exact pureQ_congr rfl (by ring) (by ring)⟩
      · exact ⟨2, 1, by simp only [rotPow, flip, flipI_pureQ, rot_pureQ]; exact pureQ_congr rfl (by ring) rfl⟩
  · rintro ⟨k, f, rfl⟩
    fin_cases k <;> fin_cases f <;>
      simp only [rotPow, flip, id, flipI_pureQ, flipJ_pureQ, flipK_pureQ, rot_pureQ, neg_zero]
    · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, Or.inl (pureQ_congr rfl rfl (by ring))⟩
    · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, Or.inl (pureQ_congr rfl rfl (by ring))⟩
    · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, Or.inl (pureQ_congr (by ring) rfl (by ring))⟩
    · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, Or.inl (pureQ_congr (by ring) rfl (by ring))⟩
    · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, Or.inr (Or.inl (pureQ_congr (by ring) rfl rfl))⟩
    · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, Or.inr (Or.inl (pureQ_congr (by ring) rfl rfl))⟩
    · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, Or.inr (Or.inl (pureQ_congr (by ring) (by ring) rfl))⟩
    · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, Or.inr (Or.inl (pureQ_congr (by ring) (by ring) rfl))⟩
    · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, Or.inr (Or.inr (pureQ_congr rfl (by ring) rfl))⟩
    · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, Or.inr (Or.inr (pureQ_congr rfl (by ring) rfl))⟩
    · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, Or.inr (Or.inr (pureQ_congr rfl (by ring) (by ring)))⟩
    · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, Or.inr (Or.inr (pureQ_congr rfl (by ring) (by ring)))⟩

/-! ## §5 — the jitterbug's coordinates are the positions' -/

/-- The **coordinates** of a pure element along `i, j, k`. -/
def coords (x : Q) : RET.Convergence.TheJitterbugsMirrorFixesTheEquilibrium.Pt :=
  (x.re.im, x.im.re, x.im.im)

theorem coords_pureQ (a b c : ℝ) : coords (pureQ a b c) = (a, b, c) := rfl

/-- **F — THE JITTERBUG'S BODY IS THE DEPTH-TWO BODY, READ IN THE POSITIONS' COORDINATES.** -/
theorem the_jitterbug_body_is_the_depth_two_body (t : ℝ) :
    coords '' body t = RET.Convergence.TheJitterbugsMirrorFixesTheEquilibrium.body t := by
  ext p
  constructor
  · rintro ⟨x, ⟨a, b, ha, hb, hx | hx | hx⟩, rfl⟩ <;> subst hx <;> rw [coords_pureQ]
    · exact ⟨a, b, ha, hb, Or.inl rfl⟩
    · exact ⟨a, b, ha, hb, Or.inr (Or.inl rfl)⟩
    · exact ⟨a, b, ha, hb, Or.inr (Or.inr rfl)⟩
  · rintro ⟨a, b, ha, hb, hp | hp | hp⟩ <;> subst hp
    · exact ⟨pureQ 0 a (b * t), ⟨a, b, ha, hb, Or.inl rfl⟩, rfl⟩
    · exact ⟨pureQ (b * t) 0 a, ⟨a, b, ha, hb, Or.inr (Or.inl rfl)⟩, rfl⟩
    · exact ⟨pureQ a (b * t) 0, ⟨a, b, ha, hb, Or.inr (Or.inr rfl)⟩, rfl⟩

/-- **F (re-exported) — and the doubling's norm is the jitterbug's distance.** -/
theorem the_norm_is_the_distance (a b c a' b' c' : ℝ) :
    (pureQ a b c - pureQ a' b' c') * (pureQ a b c - pureQ a' b' c')
      = (⟨⟨-(RET.Convergence.JitterbugHalfSystolePassage.d2 a b c a' b' c'), 0⟩, 0⟩ : Q) :=
  RET.Convergence.ThePositionsAreTheAnticommutingUnits.square_of_difference_is_minus_d2 a b c a' b' c'

/-! ## §6 — capstone -/

/-- **F (capstone) — the body is the orbit of a relating's point.**

(i) The relating `i → j` has its own plane — the elements anticommuting with `i`, spanned by `j` and
`i·j` — on which `i` is the quarter-turn, squaring to the half-turn.
(ii) A point of that plane off the mediator axis is, up to scale, `j + t·(i·j) = (0, 1, t)`: `t` is the
plane's coordinate.
(iii) The rotation of the positions and the half-turns about them preserve products; each half-turn
fixes its own position and negates the other two.
(iv) The twelve-point body at `t` is the orbit of `(0, 1, t)` under those symmetries.
(v) Read in the positions' coordinates it is the jitterbug's body, and the doubling's norm is its
distance. -/
theorem the_body_is_the_orbit_of_a_relatings_point :
    (∀ a b c : ℝ, pureQ (1 : ℝ) 0 0 * pureQ a b c = -(pureQ a b c * pureQ 1 0 0) ↔ a = 0) ∧
    (∀ b c : ℝ, pureQ (1 : ℝ) 0 0 * pureQ 0 b c = pureQ 0 (-c) b) ∧
    (∀ t : ℝ, scaleQ 1 (castQ jH) + scaleQ t (castQ (iH * jH)) = pureQ 0 1 t) ∧
    (∀ b c : ℝ, b ≠ 0 → pureQ 0 b c = scaleQ b (pureQ 0 1 (c / b))) ∧
    (∀ (k : Fin 3) (f : Fin 4) (x y : Q),
      rotPow k (flip f (x * y)) = rotPow k (flip f x) * rotPow k (flip f y)) ∧
    (∀ t : ℝ, body t = {x | ∃ (k : Fin 3) (f : Fin 4), x = rotPow k (flip f (pureQ 0 1 t))}) ∧
    (∀ t : ℝ, coords '' body t = RET.Convergence.TheJitterbugsMirrorFixesTheEquilibrium.body t) :=
  ⟨the_relatings_plane, the_relating_acts_as_the_quarter_turn, the_relatings_point,
   a_plane_point_is_a_scaled_reading, the_symmetries_preserve_products, the_body_is_the_orbit,
   the_jitterbug_body_is_the_depth_two_body⟩

/-! ## Axiom footprint -/

#print axioms the_relatings_plane
#print axioms the_relating_acts_as_the_quarter_turn
#print axioms the_quarter_turn_squares_to_the_half_turn
#print axioms the_relatings_point
#print axioms a_plane_point_is_a_scaled_reading
#print axioms the_half_turns_on_the_positions
#print axioms flipI_preserves_products
#print axioms flipJ_preserves_products
#print axioms flipK_preserves_products
#print axioms the_symmetries_preserve_products
#print axioms the_body_is_the_orbit
#print axioms the_jitterbug_body_is_the_depth_two_body
#print axioms the_body_is_the_orbit_of_a_relatings_point

end RET.Convergence.TheBodyIsTheOrbitOfARelatingsPoint
