/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheCornerClosesOntoTheRealUnit — a corner's three edges compose, in the depth-2 product, to an element
  whose norm is the product of the edges' norms; its real part is therefore bounded by those norms, with
  equality exactly when the composite closes onto the real unit; for nonzero edges that is each pair
  composing with no real part; the axes close, at `i·j·k = −1`; scaling an edge changes only norms;
  exchanging two edges reverses the sign; the turns keep the sign and the mirror reverses it

## §1 — norms multiply

The norm of a product is the product of the norms (`norm_mul`), so the norm of a corner's three-way
composite is the product of its edges' norms (`triple_norm`). The norm is the real part squared plus the
rest (`norm_split`).

## §2 — the bound, and closure

`Re(e₁e₂e₃)² ≤ N₁N₂N₃` (`closure_bound`), with equality exactly when the composite has no imaginary part
(`closure_bound_eq_iff`): the corner **closes** onto the real unit.

## §3 — closure is the pairs composing with no real part

For edges with no real part, the composite's imaginary part is fixed by the pairs' real parts
(`imaginary_part_of_the_corner`). So if each pair composes with no real part the corner closes, and
conversely for nonzero edges (`closes_iff_pairs_have_no_real_part`).

## §4 — the axes close; lengths are free; the sign is the orientation

The axes compose to `−1` (`the_axes_close`). Scaling one edge by `t` scales the real part by `t` and that
edge's norm by `t²` (`scaling_an_edge`). Exchanging two edges reverses the real part
(`exchange_reverses`), and repeating an edge gives real part `0` (`repeated_edge_is_flat`). Every
whole-level turn carries the axes to a corner composing to `−1` again (`the_turns_keep_the_sign`); the
mirror, negating every axis, gives `+1` (`the_mirror_reverses_the_sign`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheCornerClosesOntoTheRealUnit

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (HH)
open RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels
  (mk mk_ext mul_mk normOf normOf_mk eq_mk levelElements rotOn axis vD vS vB)

/-! ## §1 — norms multiply -/

/-- **F — the norm of a product is the product of the norms.** -/
theorem norm_mul (x y : HH) : normOf (x * y) = normOf x * normOf y := by
  rw [eq_mk x, eq_mk y, mul_mk, normOf_mk, normOf_mk, normOf_mk]
  ring

/-- **F — the norm of a corner's three-way composite is the product of its edges' norms.** -/
theorem triple_norm (u v w : HH) : normOf ((u * v) * w) = normOf u * normOf v * normOf w := by
  rw [norm_mul, norm_mul]

/-- The part of the norm beyond the real part. -/
def imNorm (x : HH) : ℤ := x.re.im ^ 2 + x.im.re ^ 2 + x.im.im ^ 2

/-- **F — the norm is the real part squared plus the rest.** -/
theorem norm_split (x : HH) : normOf x = x.re.re ^ 2 + imNorm x := by
  unfold normOf imNorm; ring

/-! ## §2 — the bound, and closure -/

/-- **F — THE BOUND.** -/
theorem closure_bound (u v w : HH) :
    ((u * v) * w).re.re ^ 2 ≤ normOf u * normOf v * normOf w := by
  rw [← triple_norm, norm_split]
  have : 0 ≤ imNorm ((u * v) * w) := by unfold imNorm; positivity
  linarith

/-- The corner **closes** onto the real unit: its composite has no imaginary part. -/
def Closes (u v w : HH) : Prop :=
  ((u * v) * w).re.im = 0 ∧ ((u * v) * w).im.re = 0 ∧ ((u * v) * w).im.im = 0

/-- **F — EQUALITY IN THE BOUND IS CLOSURE.** -/
theorem closure_bound_eq_iff (u v w : HH) :
    ((u * v) * w).re.re ^ 2 = normOf u * normOf v * normOf w ↔ Closes u v w := by
  rw [← triple_norm, norm_split]
  unfold Closes imNorm
  constructor
  · intro h
    have h0 : ((u * v) * w).re.im ^ 2 + ((u * v) * w).im.re ^ 2 + ((u * v) * w).im.im ^ 2 = 0 := by
      linarith
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg ((u * v) * w).re.im, sq_nonneg ((u * v) * w).im.re,
      sq_nonneg ((u * v) * w).im.im]
  · rintro ⟨h1, h2, h3⟩; rw [h1, h2, h3]; ring

/-! ## §3 — closure is the pairs composing with no real part -/

/-- An edge: an element with no real part. -/
def edge (a b c : ℤ) : HH := mk 0 a b c

/-- The real part of a pair's composite. -/
def pairRe (u v : HH) : ℤ := (u * v).re.re

/-- **F — the corner's imaginary part is fixed by the pairs' real parts.** For edges `u, v, w`, the
imaginary part of `(uv)w` is `pairRe(u,v)·w − pairRe(u,w)·v + pairRe(v,w)·u`. -/
theorem imaginary_part_of_the_corner (a b c d e f g h k : ℤ) :
    let u := edge a b c; let v := edge d e f; let w := edge g h k
    ((u * v) * w).re.im = pairRe u v * g - pairRe u w * d + pairRe v w * a ∧
    ((u * v) * w).im.re = pairRe u v * h - pairRe u w * e + pairRe v w * b ∧
    ((u * v) * w).im.im = pairRe u v * k - pairRe u w * f + pairRe v w * c := by
  simp only [edge, pairRe, mul_mk]
  simp only [mk]
  refine ⟨by ring, by ring, by ring⟩

/-- **F — for edges, the norm is minus the real part of the edge with itself.** -/
theorem edge_norm (a b c : ℤ) : pairRe (edge a b c) (edge a b c) = -normOf (edge a b c) := by
  simp only [edge, pairRe, mul_mk, normOf]; simp only [mk]; ring

/-- **F — CLOSURE IS THE PAIRS COMPOSING WITH NO REAL PART**, for nonzero edges. -/
theorem closes_iff_pairs_have_no_real_part (a b c d e f g h k : ℤ)
    (hu : edge a b c ≠ 0) (hv : edge d e f ≠ 0) (hw : edge g h k ≠ 0) :
    Closes (edge a b c) (edge d e f) (edge g h k) ↔
      pairRe (edge a b c) (edge d e f) = 0 ∧ pairRe (edge a b c) (edge g h k) = 0 ∧
      pairRe (edge d e f) (edge g h k) = 0 := by
  obtain ⟨i1, i2, i3⟩ := imaginary_part_of_the_corner a b c d e f g h k
  have nz : ∀ x y z : ℤ, edge x y z ≠ 0 → 0 < x ^ 2 + y ^ 2 + z ^ 2 := by
    intro x y z hne
    have h0 : (0 : HH) = edge 0 0 0 := rfl
    by_contra hle
    apply hne
    rw [h0, edge, edge, mk_ext]
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  have nu := nz a b c hu
  have nv := nz d e f hv
  have nw := nz g h k hw
  set P := pairRe (edge a b c) (edge d e f)
  set Q := pairRe (edge a b c) (edge g h k)
  set R := pairRe (edge d e f) (edge g h k)
  have hP : P = -(a * d + b * e + c * f) := by simp only [P, edge, pairRe, mul_mk]; simp only [mk]; ring
  have hQ : Q = -(a * g + b * h + c * k) := by simp only [Q, edge, pairRe, mul_mk]; simp only [mk]; ring
  have hR : R = -(d * g + e * h + f * k) := by simp only [R, edge, pairRe, mul_mk]; simp only [mk]; ring
  unfold Closes
  rw [i1, i2, i3]
  constructor
  · rintro ⟨c1, c2, c3⟩
    have eP : P * (g ^ 2 + h ^ 2 + k ^ 2) = 0 := by
      linear_combination g * c1 + h * c2 + k * c3 + Q * hR - R * hQ
    have eR : R * (a ^ 2 + b ^ 2 + c ^ 2) = 0 := by
      linear_combination a * c1 + b * c2 + c * c3 - P * hQ + Q * hP
    have hP0 : P = 0 := by
      rcases mul_eq_zero.mp eP with h0 | h0
      · exact h0
      · linarith
    have hR0 : R = 0 := by
      rcases mul_eq_zero.mp eR with h0 | h0
      · exact h0
      · linarith
    have eQ : Q * (d ^ 2 + e ^ 2 + f ^ 2) = 0 := by
      linear_combination -(d * c1 + e * c2 + f * c3) + (g * d + h * e + k * f) * hP0 +
        (a * d + b * e + c * f) * hR0
    have hQ0 : Q = 0 := by
      rcases mul_eq_zero.mp eQ with h0 | h0
      · exact h0
      · linarith
    exact ⟨hP0, hQ0, hR0⟩
  · rintro ⟨h1, h2, h3⟩
    rw [h1, h2, h3]; refine ⟨by ring, by ring, by ring⟩

/-! ## §4 — the axes close; lengths are free; the sign is the orientation -/

/-- **F — THE AXES CLOSE**: the three axes compose to `−1`. -/
theorem the_axes_close : (axis vD * axis vS) * axis vB = mk (-1) 0 0 0 := by decide

/-- **F — scaling an edge scales the real part by the factor and its norm by the square.** -/
theorem scaling_an_edge (t a b c d e f g h k : ℤ) :
    ((edge (t * a) (t * b) (t * c) * edge d e f) * edge g h k).re.re =
      t * ((edge a b c * edge d e f) * edge g h k).re.re ∧
    normOf (edge (t * a) (t * b) (t * c)) = t ^ 2 * normOf (edge a b c) := by
  simp only [edge, mul_mk, normOf]
  simp only [mk]
  refine ⟨by ring, by ring⟩

/-- **F — exchanging two edges reverses the real part.** -/
theorem exchange_reverses (a b c d e f g h k : ℤ) :
    ((edge d e f * edge a b c) * edge g h k).re.re =
      -((edge a b c * edge d e f) * edge g h k).re.re ∧
    ((edge a b c * edge g h k) * edge d e f).re.re =
      -((edge a b c * edge d e f) * edge g h k).re.re := by
  simp only [edge, mul_mk]
  simp only [mk]
  refine ⟨by ring, by ring⟩

/-- **F — repeating an edge gives real part zero.** -/
theorem repeated_edge_is_flat (a b c g h k : ℤ) :
    ((edge a b c * edge a b c) * edge g h k).re.re = 0 := by
  simp only [edge, mul_mk]; simp only [mk]; ring

/-- **F — every whole-level turn carries the axes to a corner composing to `−1`.** -/
theorem the_turns_keep_the_sign : ∀ s ∈ levelElements,
    (rotOn s (axis vD) * rotOn s (axis vS)) * rotOn s (axis vB) = mk (-1) 0 0 0 := by
  decide

/-- **F — the mirror, negating every axis, gives `+1`.** -/
theorem the_mirror_reverses_the_sign : (-axis vD * -axis vS) * -axis vB = mk 1 0 0 0 := by decide

/-! ## §5 — capstone -/

/-- **F (capstone) — the corner closes onto the real unit.**

(i) Norms multiply, so a corner's three-way composite has norm the product of its edges' norms, and its
real part squared is at most that product, with equality exactly when the composite has no imaginary part.
(ii) For nonzero edges that closure is each pair composing with no real part.
(iii) The axes compose to `−1`; scaling an edge changes only its norm and the real part by the same
factor; exchanging two edges reverses the real part; a repeated edge gives zero.
(iv) Every whole-level turn keeps the axes' composite at `−1`; the mirror gives `+1`. -/
theorem the_corner_closes_onto_the_real_unit :
    (∀ x y : HH, normOf (x * y) = normOf x * normOf y) ∧
    (∀ u v w : HH, ((u * v) * w).re.re ^ 2 ≤ normOf u * normOf v * normOf w) ∧
    (∀ u v w : HH,
      ((u * v) * w).re.re ^ 2 = normOf u * normOf v * normOf w ↔ Closes u v w) ∧
    (∀ a b c d e f g h k : ℤ, edge a b c ≠ 0 → edge d e f ≠ 0 → edge g h k ≠ 0 →
      (Closes (edge a b c) (edge d e f) (edge g h k) ↔
        pairRe (edge a b c) (edge d e f) = 0 ∧ pairRe (edge a b c) (edge g h k) = 0 ∧
        pairRe (edge d e f) (edge g h k) = 0)) ∧
    ((axis vD * axis vS) * axis vB = mk (-1) 0 0 0) ∧
    (∀ a b c d e f g h k : ℤ,
      ((edge d e f * edge a b c) * edge g h k).re.re =
        -((edge a b c * edge d e f) * edge g h k).re.re) ∧
    (∀ s ∈ levelElements,
      (rotOn s (axis vD) * rotOn s (axis vS)) * rotOn s (axis vB) = mk (-1) 0 0 0) ∧
    ((-axis vD * -axis vS) * -axis vB = mk 1 0 0 0) :=
  ⟨norm_mul, closure_bound, closure_bound_eq_iff, closes_iff_pairs_have_no_real_part,
   the_axes_close, fun a b c d e f g h k => (exchange_reverses a b c d e f g h k).1,
   the_turns_keep_the_sign, the_mirror_reverses_the_sign⟩

/-! ## Axiom footprint -/

#print axioms norm_mul
#print axioms triple_norm
#print axioms closure_bound
#print axioms closure_bound_eq_iff
#print axioms imaginary_part_of_the_corner
#print axioms closes_iff_pairs_have_no_real_part
#print axioms the_axes_close
#print axioms scaling_an_edge
#print axioms exchange_reverses
#print axioms repeated_edge_is_flat
#print axioms the_turns_keep_the_sign
#print axioms the_mirror_reverses_the_sign
#print axioms the_corner_closes_onto_the_real_unit

end RET.Convergence.TheCornerClosesOntoTheRealUnit
