/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheConjugationsThatTurnTheTrinaryAreWholeLevels — reading the trinary forward through a depth-2
  element and back through its conjugate carries every axis onto an axis exactly when the element's
  coefficients are equal in magnitude on its support and that support is a coset of the depth-2
  addresses: one magnitude, the radial part, times a signed sum over a whole level

## §1 — coordinates, the axes and the norm

A depth-2 element has one coefficient at each depth-2 address (`coef`); the address units are the
coordinate basis (`coef_addrOf`). The **axes** are the units at the trinary's profiles (`axis`). An
element composed with its own conjugate is its norm, a multiple of the real unit (`mul_conj`).

## §2 — the turn: forward through `q`, back through its conjugate

`turn q x := (q * x) * conj q`. Its components on the three axes are computed
(`turn_axis_D`, `turn_axis_S`, `turn_axis_B`); in particular the component of an axis's turn along that
same axis is a difference of squares of `q`'s coefficients.

`CarriesTheAxes q`: `q` is not zero and the turn of every axis is the norm times plus or minus an axis.

## §3 — the classification

`IsWholeLevel q`: there is a positive `t` such that every coefficient of `q` is `0`, `t` or `−t`, and the
support is nonempty with a count other than three. The support counts that are not three are exactly
the cosets of subgroups of the depth-2 addresses under the bitwise exchange (`card_ne_three_iff_coset`).

**`carries_the_axes_iff_whole_level`**: `CarriesTheAxes q ↔ IsWholeLevel q`, over every depth-2
element. Forward, the three same-axis components lie in `{0, N, −N}`, and since they and `N` are linear
in the squares of the coefficients, the nonzero squares are equal and there are not three of them
(`squares_pattern`). Backward, `q` is `t` times an element with coefficients in `{−1, 0, 1}`, scaling
multiplies both sides by `t²` (`turn_scale`, `norm_scale`), and the coefficients in `{−1, 0, 1}` are
decided (`unit_level_carries_iff`).

## §4 — the turns

Over the whole-level elements with coefficients in `{−1, 0, 1}` (`levelElements`, forty-eight), the
distinct turns number `24` (`the_turns_number_twenty_four`): `4` from a single address, `12` from a pair,
`8` from the whole level (`the_turns_by_support`). The pair-supported turns are exactly the ones that
negate an odd number of axes (`odd_negations_iff_pair_support`); turns of order four exist and are all
pair-supported (`order_four_turns`).

Acting on the subsets of the trinary — a subset being the axes at their negative end — every turn keeps
distances (`act_keeps_distance`), exchanges the two closing figures of
`TheClosingFigureAndItsMirrorAreTheDoublingsHalves` exactly when it is pair-supported
(`exchanges_the_halves_iff_pair`), and is never the mirror (`the_mirror_is_not_a_turn`). Brought back by
the mirror when it carries the even figure to the odd one, the turns act on the even figure in
twenty-four distinct ways, every arrangement of its four points
(`the_turns_are_the_closing_figures_symmetries`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves
import Mathlib

set_option linter.unusedVariables false
set_option maxRecDepth 20000

namespace RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
  (HH CC CD StarConj conj)
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Convergence.ElementaryOperationsAreTheTrinarySubsets (TrinaryVertex)
open RET.Neuro.DualScopeIsTheRegisterExchange (profile)
open RET.Convergence.TrinaryIsTheDepthTwoBitAddress (addrOf)
open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves (axor null)

/-! ## §1 — coordinates, the axes and the norm -/

/-- The depth-2 element with coefficients `a, b, c, d` at the addresses
`(false,false), (false,true), (true,false), (true,true)`. -/
def mk (a b c d : ℤ) : HH := ⟨⟨a, b⟩, ⟨c, d⟩⟩

/-- The **coefficient** of a depth-2 element at an address. -/
def coef (q : HH) : Bool × Bool → ℤ
  | (false, false) => q.re.re
  | (false, true) => q.re.im
  | (true, false) => q.im.re
  | (true, true) => q.im.im

/-- **F — the address units are the coordinate basis.** -/
theorem coef_addrOf (p r : Bool × Bool) : coef (addrOf p) r = if p = r then 1 else 0 := by
  revert p r; decide

theorem eq_mk (q : HH) : q = mk q.re.re q.re.im q.im.re q.im.im := rfl

/-- Scaling by an integer, coefficient by coefficient. -/
def nsc (n : ℤ) (x : HH) : HH := mk (n * x.re.re) (n * x.re.im) (n * x.im.re) (n * x.im.im)

/-- The **axis** of a trinary vertex: the depth-2 unit at its profile. -/
def axis (v : TrinaryVertex) : HH := addrOf (profile v.val)

/-- A signed axis. -/
def sAxis (w : TrinaryVertex) (s : Bool) : HH := if s then -axis w else axis w

/-- The **norm** of a depth-2 element. -/
def normOf (q : HH) : ℤ := q.re.re ^ 2 + q.re.im ^ 2 + q.im.re ^ 2 + q.im.im ^ 2

theorem mk_ext (a b c d a' b' c' d' : ℤ) :
    mk a b c d = mk a' b' c' d' ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  constructor
  · intro h
    simp only [mk, CD.mk.injEq] at h
    exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

/-- The conjugate, in coordinates. -/
theorem conj_mk (a b c d : ℤ) : (conj (mk a b c d) : HH) = mk a (-b) (-c) (-d) := by
  apply CD.ext <;> apply CD.ext <;> simp [mk, StarConj.conj]

/-- The product, in coordinates. -/
theorem mul_mk (a b c d a' b' c' d' : ℤ) :
    mk a b c d * mk a' b' c' d' =
      mk (a * a' - b * b' - c * c' - d * d') (a * b' + b * a' + c * d' - d * c')
        (a * c' - b * d' + c * a' + d * b') (a * d' + b * c' - c * b' + d * a') := by
  apply CD.ext <;> apply CD.ext <;> simp [mk, StarConj.conj, sub_eq_add_neg] <;> ring

/-- **F — an element composed with its conjugate is its norm, at the real unit.** -/
theorem mul_conj (q : HH) : q * conj q = mk (normOf q) 0 0 0 := by
  rw [eq_mk q, conj_mk, mul_mk, mk_ext]
  simp only [normOf, mk]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem axis_D : axis ⟨Vertex.D, by decide⟩ = mk 0 1 0 0 := by decide
theorem axis_S : axis ⟨Vertex.S, by decide⟩ = mk 0 0 1 0 := by decide
theorem axis_B : axis ⟨Vertex.B, by decide⟩ = mk 0 0 0 1 := by decide

/-! ## §2 — the turn -/

/-- The **turn** of `x` by `q`: forward through `q`, back through its conjugate. -/
def turn (q x : HH) : HH := (q * x) * conj q

theorem turn_mk (a b c d e f g h : ℤ) :
    turn (mk a b c d) (mk e f g h) =
      ((mk a b c d * mk e f g h) * mk a (-b) (-c) (-d)) := by
  rw [turn, conj_mk]

/-- **F — the turn of the axis at `(false,true)`.** -/
theorem turn_axis_D (a b c d : ℤ) :
    turn (mk a b c d) (mk 0 1 0 0) =
      mk 0 (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) (2 * a * d + 2 * b * c) (-2 * a * c + 2 * b * d) := by
  rw [turn_mk, mul_mk, mul_mk, mk_ext]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **F — the turn of the axis at `(true,false)`.** -/
theorem turn_axis_S (a b c d : ℤ) :
    turn (mk a b c d) (mk 0 0 1 0) =
      mk 0 (-2 * a * d + 2 * b * c) (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) (2 * a * b + 2 * c * d) := by
  rw [turn_mk, mul_mk, mul_mk, mk_ext]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **F — the turn of the axis at `(true,true)`.** -/
theorem turn_axis_B (a b c d : ℤ) :
    turn (mk a b c d) (mk 0 0 0 1) =
      mk 0 (2 * a * c + 2 * b * d) (-2 * a * b + 2 * c * d) (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) := by
  rw [turn_mk, mul_mk, mul_mk, mk_ext]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **The turn carries the axes**: `q` is not zero, and the turn of every axis is the norm times plus or
minus an axis. -/
def CarriesTheAxes (q : HH) : Prop :=
  q ≠ 0 ∧ ∀ v : TrinaryVertex, ∃ w : TrinaryVertex, ∃ s : Bool,
    turn q (axis v) = nsc (normOf q) (sAxis w s)

instance (q : HH) : Decidable (CarriesTheAxes q) := by unfold CarriesTheAxes; infer_instance

/-! ## §3 — the classification -/

/-- The **support** of a depth-2 element: the addresses where its coefficient is not zero. -/
def support (q : HH) : Finset (Bool × Bool) := Finset.univ.filter (fun p => coef q p ≠ 0)

/-- **A whole level**: every coefficient is `0`, `t` or `−t` for one positive `t`, and the support is
nonempty with a count other than three. -/
def IsWholeLevel (q : HH) : Prop :=
  ∃ t : ℤ, 0 < t ∧ (∀ p, coef q p = 0 ∨ coef q p = t ∨ coef q p = -t) ∧
    (support q).Nonempty ∧ (support q).card ≠ 3

/-- A subgroup of the depth-2 addresses under the bitwise exchange. -/
def IsSubgroup (H : Finset (Bool × Bool)) : Prop :=
  null ∈ H ∧ ∀ x ∈ H, ∀ y ∈ H, axor x y ∈ H

/-- A coset of such a subgroup. -/
def IsCoset (S : Finset (Bool × Bool)) : Prop :=
  ∃ H : Finset (Bool × Bool), IsSubgroup H ∧ ∃ g : Bool × Bool, S = H.image (axor g)

instance (H : Finset (Bool × Bool)) : Decidable (IsSubgroup H) := by
  unfold IsSubgroup; infer_instance

instance (S : Finset (Bool × Bool)) : Decidable (IsCoset S) := by
  unfold IsCoset; infer_instance

/-- **F — THE NONEMPTY SUPPORTS WHOSE COUNT IS NOT THREE ARE EXACTLY THE COSETS.** -/
theorem card_ne_three_iff_coset :
    ∀ S : Finset (Bool × Bool), S.Nonempty → (S.card ≠ 3 ↔ IsCoset S) := by
  decide

/-- The number of nonzero coefficients. -/
def nz (a b c d : ℤ) : ℕ :=
  (if a = 0 then 0 else 1) + (if b = 0 then 0 else 1) + (if c = 0 then 0 else 1) +
    (if d = 0 then 0 else 1)

theorem support_card_mk (a b c d : ℤ) : (support (mk a b c d)).card = nz a b c d := by
  unfold support nz
  rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> by_cases hd : d = 0 <;>
    simp [coef, mk, ha, hb, hc, hd]

/-- **F — THE SQUARES PATTERN.** If the three same-axis components lie in `{0, N, −N}`, with `N` the
positive sum of the four squares, then the nonzero squares are equal and there are not three of them. -/
theorem squares_pattern (A B C D : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hN : 0 < A + B + C + D)
    (h1 : A + B - C - D = 0 ∨ A + B - C - D = A + B + C + D ∨ A + B - C - D = -(A + B + C + D))
    (h2 : A - B + C - D = 0 ∨ A - B + C - D = A + B + C + D ∨ A - B + C - D = -(A + B + C + D))
    (h3 : A - B - C + D = 0 ∨ A - B - C + D = A + B + C + D ∨ A - B - C + D = -(A + B + C + D)) :
    (A ≠ 0 → B ≠ 0 → A = B) ∧ (A ≠ 0 → C ≠ 0 → A = C) ∧ (A ≠ 0 → D ≠ 0 → A = D) ∧
    (B ≠ 0 → C ≠ 0 → B = C) ∧ (B ≠ 0 → D ≠ 0 → B = D) ∧ (C ≠ 0 → D ≠ 0 → C = D) ∧
    ¬ (A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ D = 0) ∧ ¬ (A ≠ 0 ∧ B ≠ 0 ∧ C = 0 ∧ D ≠ 0) ∧
    ¬ (A ≠ 0 ∧ B = 0 ∧ C ≠ 0 ∧ D ≠ 0) ∧ ¬ (A = 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ D ≠ 0) := by
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3 <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The coefficients of a signed axis lie in `{−1, 0, 1}`. -/
theorem sAxis_coef (w : TrinaryVertex) (s : Bool) (p : Bool × Bool) :
    coef (sAxis w s) p = 0 ∨ coef (sAxis w s) p = 1 ∨ coef (sAxis w s) p = -1 := by
  revert w s p; decide

theorem coef_nsc (n : ℤ) (x : HH) (p : Bool × Bool) : coef (nsc n x) p = n * coef x p := by
  rcases p with ⟨_ | _, _ | _⟩ <;> rfl

theorem coef_mk (a b c d : ℤ) :
    coef (mk a b c d) (false, false) = a ∧ coef (mk a b c d) (false, true) = b ∧
    coef (mk a b c d) (true, false) = c ∧ coef (mk a b c d) (true, true) = d :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **F — a component of the norm times a signed axis is `0`, the norm, or minus the norm.** -/
theorem component_mem (N : ℤ) (w : TrinaryVertex) (s : Bool) (p : Bool × Bool) :
    coef (nsc N (sAxis w s)) p = 0 ∨ coef (nsc N (sAxis w s)) p = N ∨
      coef (nsc N (sAxis w s)) p = -N := by
  rw [coef_nsc]
  rcases sAxis_coef w s p with h | h | h <;> rw [h] <;> simp

theorem mk_ne_zero_iff (a b c d : ℤ) : mk a b c d ≠ 0 ↔ ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by
  have h0 : (0 : HH) = mk 0 0 0 0 := rfl
  rw [h0, Ne, mk_ext]

theorem normOf_mk (a b c d : ℤ) : normOf (mk a b c d) = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := rfl

/-- A coefficient whose square is another's is that other's magnitude, signed. -/
theorem pm_of_sq (x y : ℤ) (hy : y ≠ 0) (h : x ≠ 0 → x ^ 2 = y ^ 2) :
    x = 0 ∨ x = |y| ∨ x = -|y| := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · right
    have habs : |x| = |y| := (sq_eq_sq_iff_abs_eq_abs x y).mp (h hx)
    rcases abs_eq (abs_nonneg y) |>.mp habs with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1

/-- **F — equal nonzero squares, not three of them, give a whole level.** -/
theorem whole_level_of_pattern (a b c d : ℤ) (hne : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0))
    (ab : a ≠ 0 → b ≠ 0 → a ^ 2 = b ^ 2) (ac : a ≠ 0 → c ≠ 0 → a ^ 2 = c ^ 2)
    (ad : a ≠ 0 → d ≠ 0 → a ^ 2 = d ^ 2) (bc : b ≠ 0 → c ≠ 0 → b ^ 2 = c ^ 2)
    (bd : b ≠ 0 → d ≠ 0 → b ^ 2 = d ^ 2) (cd : c ≠ 0 → d ≠ 0 → c ^ 2 = d ^ 2)
    (n1 : ¬ (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d = 0)) (n2 : ¬ (a ≠ 0 ∧ b ≠ 0 ∧ c = 0 ∧ d ≠ 0))
    (n3 : ¬ (a ≠ 0 ∧ b = 0 ∧ c ≠ 0 ∧ d ≠ 0)) (n4 : ¬ (a = 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0)) :
    IsWholeLevel (mk a b c d) := by
  have key : ∃ t : ℤ, 0 < t ∧ (a = 0 ∨ a = t ∨ a = -t) ∧ (b = 0 ∨ b = t ∨ b = -t) ∧
      (c = 0 ∨ c = t ∨ c = -t) ∧ (d = 0 ∨ d = t ∨ d = -t) := by
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · by_cases hc : c = 0
        · have hd : d ≠ 0 := fun hd => hne ⟨ha, hb, hc, hd⟩
          exact ⟨|d|, abs_pos.mpr hd, Or.inl ha, Or.inl hb, Or.inl hc,
            pm_of_sq d d hd (fun _ => rfl)⟩
        · exact ⟨|c|, abs_pos.mpr hc, Or.inl ha, Or.inl hb, pm_of_sq c c hc (fun _ => rfl),
            pm_of_sq d c hc (fun hd => (cd hc hd).symm)⟩
      · exact ⟨|b|, abs_pos.mpr hb, Or.inl ha, pm_of_sq b b hb (fun _ => rfl),
          pm_of_sq c b hb (fun hc => (bc hb hc).symm), pm_of_sq d b hb (fun hd => (bd hb hd).symm)⟩
    · exact ⟨|a|, abs_pos.mpr ha, pm_of_sq a a ha (fun _ => rfl),
        pm_of_sq b a ha (fun hb => (ab ha hb).symm), pm_of_sq c a ha (fun hc => (ac ha hc).symm),
        pm_of_sq d a ha (fun hd => (ad ha hd).symm)⟩
  obtain ⟨t, ht, ka, kb, kc, kd⟩ := key
  have hcard : nz a b c d ≠ 3 := by
    unfold nz
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> by_cases hd : d = 0 <;>
      simp_all
  have hpos : 0 < nz a b c d := by
    unfold nz
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> by_cases hd : d = 0 <;>
      simp_all
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · rintro ⟨_ | _, _ | _⟩
    · exact ka
    · exact kb
    · exact kc
    · exact kd
  · rw [← Finset.card_pos, support_card_mk]; exact hpos
  · rw [support_card_mk]; exact hcard

/-- **F — FORWARD: carrying the axes forces a whole level.** -/
theorem whole_level_of_carries (q : HH) (h : CarriesTheAxes q) : IsWholeLevel q := by
  obtain ⟨hq, hv⟩ := h
  rw [eq_mk q] at hq hv ⊢
  set a := q.re.re
  set b := q.re.im
  set c := q.im.re
  set d := q.im.im
  have hN : 0 < a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
    rw [mk_ne_zero_iff] at hq
    by_contra hle
    apply hq
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  obtain ⟨w1, s1, e1⟩ := hv ⟨Vertex.D, by decide⟩
  obtain ⟨w2, s2, e2⟩ := hv ⟨Vertex.S, by decide⟩
  obtain ⟨w3, s3, e3⟩ := hv ⟨Vertex.B, by decide⟩
  rw [axis_D, turn_axis_D, normOf_mk] at e1
  rw [axis_S, turn_axis_S, normOf_mk] at e2
  rw [axis_B, turn_axis_B, normOf_mk] at e3
  have c1 := component_mem (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) w1 s1 (false, true)
  have c2 := component_mem (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) w2 s2 (true, false)
  have c3 := component_mem (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) w3 s3 (true, true)
  rw [← e1, (coef_mk _ _ _ _).2.1] at c1
  rw [← e2, (coef_mk _ _ _ _).2.2.1] at c2
  rw [← e3, (coef_mk _ _ _ _).2.2.2] at c3
  obtain ⟨ab, ac, ad, bc, bd, cd, n1, n2, n3, n4⟩ :=
    squares_pattern (a ^ 2) (b ^ 2) (c ^ 2) (d ^ 2) (sq_nonneg _) (sq_nonneg _)
      (sq_nonneg _) (sq_nonneg _) hN c1 c2 c3
  have sq0 : ∀ x : ℤ, x ^ 2 ≠ 0 ↔ x ≠ 0 := fun x => by
    rw [Ne, Ne, pow_eq_zero_iff two_ne_zero]
  rw [mk_ne_zero_iff] at hq
  exact whole_level_of_pattern a b c d hq
    (fun h1 h2 => ab ((sq0 a).mpr h1) ((sq0 b).mpr h2))
    (fun h1 h2 => ac ((sq0 a).mpr h1) ((sq0 c).mpr h2))
    (fun h1 h2 => ad ((sq0 a).mpr h1) ((sq0 d).mpr h2))
    (fun h1 h2 => bc ((sq0 b).mpr h1) ((sq0 c).mpr h2))
    (fun h1 h2 => bd ((sq0 b).mpr h1) ((sq0 d).mpr h2))
    (fun h1 h2 => cd ((sq0 c).mpr h1) ((sq0 d).mpr h2))
    (fun ⟨h1, h2, h3, h4⟩ => n1 ⟨(sq0 a).mpr h1, (sq0 b).mpr h2, (sq0 c).mpr h3, by rw [h4]; ring⟩)
    (fun ⟨h1, h2, h3, h4⟩ => n2 ⟨(sq0 a).mpr h1, (sq0 b).mpr h2, by rw [h3]; ring, (sq0 d).mpr h4⟩)
    (fun ⟨h1, h2, h3, h4⟩ => n3 ⟨(sq0 a).mpr h1, by rw [h2]; ring, (sq0 c).mpr h3, (sq0 d).mpr h4⟩)
    (fun ⟨h1, h2, h3, h4⟩ => n4 ⟨by rw [h1]; ring, (sq0 b).mpr h2, (sq0 c).mpr h3, (sq0 d).mpr h4⟩)

/-! ### backward: scaling, and the unit level decided -/

theorem nsc_mk (n a b c d : ℤ) : nsc n (mk a b c d) = mk (n * a) (n * b) (n * c) (n * d) := rfl

/-- **F — scaling the turning element scales the turn by its square.** -/
theorem turn_scale (t : ℤ) (x u : HH) : turn (nsc t x) u = nsc (t * t) (turn x u) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  obtain ⟨⟨e, f⟩, ⟨g, h⟩⟩ := u
  show turn (mk (t * a) (t * b) (t * c) (t * d)) (mk e f g h) =
    nsc (t * t) (turn (mk a b c d) (mk e f g h))
  rw [turn_mk, turn_mk, mul_mk, mul_mk, mul_mk, mul_mk, nsc_mk, mk_ext]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **F — and the norm by the square.** -/
theorem norm_scale (t : ℤ) (x : HH) : normOf (nsc t x) = t * t * normOf x := by
  simp only [normOf, nsc, mk]; ring

theorem nsc_nsc (m n : ℤ) (x : HH) : nsc m (nsc n x) = nsc (m * n) x := by
  simp only [nsc, mk]; congr 2 <;> ring

theorem nsc_injective {k : ℤ} (hk : k ≠ 0) {x y : HH} (h : nsc k x = nsc k y) : x = y := by
  rw [eq_mk x, eq_mk y, mk_ext]
  simp only [nsc, mk_ext] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨mul_left_cancel₀ hk h1, mul_left_cancel₀ hk h2, mul_left_cancel₀ hk h3,
    mul_left_cancel₀ hk h4⟩

theorem nsc_ne_zero {t : ℤ} (ht : t ≠ 0) (x : HH) : nsc t x ≠ 0 ↔ x ≠ 0 := by
  have h0 : nsc t 0 = 0 := by simp [nsc, mk]; rfl
  constructor
  · intro h hx; rw [hx, h0] at h; exact h rfl
  · intro hx h; rw [← h0] at h; exact hx (nsc_injective ht h)

/-- **F — scaling by a nonzero integer neither makes nor breaks carrying the axes.** -/
theorem carries_scale {t : ℤ} (ht : t ≠ 0) (x : HH) :
    CarriesTheAxes (nsc t x) ↔ CarriesTheAxes x := by
  have htt : t * t ≠ 0 := mul_ne_zero ht ht
  unfold CarriesTheAxes
  rw [nsc_ne_zero ht]
  refine and_congr_right fun _ => forall_congr' fun v => exists_congr fun w => exists_congr fun s => ?_
  rw [turn_scale, norm_scale, (nsc_nsc (t * t) (normOf x) _).symm]
  exact ⟨nsc_injective htt, fun h => by rw [h]⟩

/-- The unit coefficients. -/
def unitCoeffs : List ℤ := [-1, 0, 1]

/-- **F — AT THE UNIT LEVEL, DECIDED.** An element with coefficients in `{−1, 0, 1}`, not zero, carries
the axes exactly when its support count is not three. -/
theorem unit_level_carries_iff :
    ∀ a ∈ unitCoeffs, ∀ b ∈ unitCoeffs, ∀ c ∈ unitCoeffs, ∀ d ∈ unitCoeffs,
      ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) → (CarriesTheAxes (mk a b c d) ↔ nz a b c d ≠ 3) := by
  decide

theorem unit_of {x t : ℤ} (h : x = 0 ∨ x = t ∨ x = -t) : ∃ x' ∈ unitCoeffs, x = t * x' := by
  rcases h with rfl | rfl | rfl
  · exact ⟨0, by decide, by ring⟩
  · exact ⟨1, by decide, by ring⟩
  · exact ⟨-1, by decide, by ring⟩

theorem nz_scale {t : ℤ} (ht : t ≠ 0) (a b c d : ℤ) :
    nz (t * a) (t * b) (t * c) (t * d) = nz a b c d := by
  unfold nz; simp [mul_eq_zero, ht]

/-- **F — BACKWARD: a whole level carries the axes.** -/
theorem carries_of_whole_level (q : HH) (h : IsWholeLevel q) : CarriesTheAxes q := by
  obtain ⟨t, ht, hc, hne, hcard⟩ := h
  have ht0 : t ≠ 0 := ht.ne'
  obtain ⟨a', ha', ea⟩ := unit_of (hc (false, false))
  obtain ⟨b', hb', eb⟩ := unit_of (hc (false, true))
  obtain ⟨c', hc', ec⟩ := unit_of (hc (true, false))
  obtain ⟨d', hd', ed⟩ := unit_of (hc (true, true))
  have hq : q = nsc t (mk a' b' c' d') := by
    rw [eq_mk q, nsc_mk, mk_ext]; exact ⟨ea, eb, ec, ed⟩
  rw [hq, carries_scale ht0]
  have hcard' : nz a' b' c' d' ≠ 3 := by
    rw [hq, nsc_mk, support_card_mk, nz_scale ht0] at hcard; exact hcard
  have hne' : ¬ (a' = 0 ∧ b' = 0 ∧ c' = 0 ∧ d' = 0) := by
    rintro ⟨h1, h2, h3, h4⟩
    rw [hq, nsc_mk, h1, h2, h3, h4] at hne
    obtain ⟨p, hp⟩ := hne
    simp only [support, Finset.mem_filter] at hp
    rcases p with ⟨_ | _, _ | _⟩ <;> simp [coef, mk] at hp
  exact (unit_level_carries_iff a' ha' b' hb' c' hc' d' hd' hne').mpr hcard'

/-- **F — THE CLASSIFICATION.** Over every depth-2 element: its turn carries the trinary's axes onto
signed axes exactly when it is one positive magnitude times coefficients in `{−1, 0, 1}` on a support
whose count is not three. -/
theorem carries_the_axes_iff_whole_level (q : HH) : CarriesTheAxes q ↔ IsWholeLevel q :=
  ⟨whole_level_of_carries q, carries_of_whole_level q⟩

/-- **F — and the support of such an element is a coset of a subgroup of the depth-2 addresses.** -/
theorem the_support_is_a_coset (q : HH) (h : CarriesTheAxes q) : IsCoset (support q) := by
  obtain ⟨t, -, -, hne, hcard⟩ := whole_level_of_carries q h
  exact (card_ne_three_iff_coset _ hne).mp hcard

/-! ## §4 — the turns -/

open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves
  (Sub parity dist mirror even)

/-- The whole-level elements with coefficients in `{−1, 0, 1}`. -/
def levelElements : List HH :=
  (unitCoeffs.flatMap fun a => unitCoeffs.flatMap fun b => unitCoeffs.flatMap fun c =>
    unitCoeffs.map fun d => (a, b, c, d)).filterMap fun x =>
      if ¬ (x.1 = 0 ∧ x.2.1 = 0 ∧ x.2.2.1 = 0 ∧ x.2.2.2 = 0) ∧ nz x.1 x.2.1 x.2.2.1 x.2.2.2 ≠ 3
      then some (mk x.1 x.2.1 x.2.2.1 x.2.2.2) else none

/-- **F — they are exactly the unit-level elements that carry the axes.** -/
theorem levelElements_carry : ∀ x ∈ levelElements, CarriesTheAxes x := by decide

theorem levelElements_length : levelElements.length = 48 := by decide

/-- Division of each coefficient. -/
def ndiv (y : HH) (n : ℤ) : HH := mk (y.re.re / n) (y.re.im / n) (y.im.re / n) (y.im.im / n)

/-- The turn by `x`, with its norm divided out. -/
def rotOn (x y : HH) : HH := ndiv (turn x y) (normOf x)

def vD : TrinaryVertex := ⟨Vertex.D, by decide⟩
def vS : TrinaryVertex := ⟨Vertex.S, by decide⟩
def vB : TrinaryVertex := ⟨Vertex.B, by decide⟩

/-- What a turn does to the three axes. -/
def turnTriple (x : HH) : HH × HH × HH :=
  (rotOn x (axis vD), rotOn x (axis vS), rotOn x (axis vB))

/-- **F — THE TURNS NUMBER TWENTY-FOUR.** -/
theorem the_turns_number_twenty_four : (levelElements.map turnTriple).dedup.length = 24 := by decide

def supportSize (x : HH) : ℕ := nz x.re.re x.re.im x.im.re x.im.im

/-- **F — four from a single address, twelve from a pair, eight from the whole level.** -/
theorem the_turns_by_support :
    ((levelElements.filter (fun x => supportSize x = 1)).map turnTriple).dedup.length = 4 ∧
    ((levelElements.filter (fun x => supportSize x = 2)).map turnTriple).dedup.length = 12 ∧
    ((levelElements.filter (fun x => supportSize x = 4)).map turnTriple).dedup.length = 8 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The sum of a vector's coefficients: for a signed axis, its sign. -/
def coefSum (y : HH) : ℤ := y.re.re + y.re.im + y.im.re + y.im.im

/-- How many axes a turn negates. -/
def negations (x : HH) : ℕ :=
  [vD, vS, vB].countP (fun v => decide (coefSum (rotOn x (axis v)) < 0))

/-- **F — the pair-supported turns are exactly those negating an odd number of axes.** -/
theorem odd_negations_iff_pair_support :
    ∀ x ∈ levelElements, (negations x % 2 = 1 ↔ supportSize x = 2) := by decide

/-- **F — turns of order four exist, and every one is pair-supported.** -/
theorem order_four_turns :
    (∃ x ∈ levelElements, (∀ v : TrinaryVertex,
        rotOn x (rotOn x (rotOn x (rotOn x (axis v)))) = axis v) ∧
      ∃ v : TrinaryVertex, rotOn x (rotOn x (axis v)) ≠ axis v) ∧
    (∀ x ∈ levelElements, (∀ v : TrinaryVertex,
        rotOn x (rotOn x (rotOn x (rotOn x (axis v)))) = axis v) →
      (∃ v : TrinaryVertex, rotOn x (rotOn x (axis v)) ≠ axis v) → supportSize x = 2) := by
  refine ⟨?_, ?_⟩ <;> decide

/-! ### the turns act on the subsets: the cube carrier of the closing figures -/

/-- The action of a turn on the subsets: a subset is the set of axes at their negative end, and the
turn carries axis `v` to plus or minus axis `w`. -/
def act (x : HH) (S : Sub) : Sub :=
  Finset.univ.filter fun w => ∃ v : TrinaryVertex,
    (rotOn x (axis v) = axis w ∧ v ∈ S) ∨ (rotOn x (axis v) = -axis w ∧ v ∉ S)

/-- **F — every turn keeps distances**: it is a symmetry of the subsets' carrier. -/
theorem act_keeps_distance : ∀ x ∈ levelElements, ∀ S T : Sub, dist (act x S) (act x T) = dist S T := by
  decide

/-- **F — A TURN EXCHANGES THE TWO CLOSING FIGURES EXACTLY WHEN IT IS PAIR-SUPPORTED.** -/
theorem exchanges_the_halves_iff_pair :
    ∀ x ∈ levelElements, ∀ S : Sub, parity (act x S) = xor (parity S) (decide (supportSize x = 2)) := by
  decide

/-- **F — the mirror is not a turn.** -/
theorem the_mirror_is_not_a_turn : ∀ x ∈ levelElements, ∃ S : Sub, act x S ≠ mirror S := by
  decide

/-- The even class, listed. -/
def evenList : List Sub :=
  [∅, {vD, vS}, {vD, vB}, {vS, vB}]

theorem evenList_is_even : evenList.toFinset = even := by decide

/-- A turn's action on the even closing figure, brought back by the mirror when it carries the even figure
to the odd one. -/
def onTheFigure (x : HH) : List Sub :=
  evenList.map fun S => if parity (act x ∅) = true then mirror (act x S) else act x S

/-- **F — THE TURNS, MIRROR-CORRECTED, ARE EVERY SYMMETRY OF THE CLOSING FIGURE.** Each lands in the even
figure without repetition, and they give twenty-four distinct arrangements of its four points — all of
them. -/
theorem the_turns_are_the_closing_figures_symmetries :
    (∀ x ∈ levelElements, (onTheFigure x).Nodup ∧ ∀ S ∈ onTheFigure x, S ∈ even) ∧
    (levelElements.map onTheFigure).dedup.length = 24 ∧
    Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ## §5 — capstone -/

/-- **F (capstone) — the conjugations that turn the trinary are whole levels.**

(i) Over every depth-2 element `q`: reading each axis forward through `q` and back through its conjugate
lands on the norm times a signed axis, for every axis, exactly when `q` is one positive magnitude times
coefficients in `{−1, 0, 1}` on a nonempty support whose count is not three.
(ii) Those supports are exactly the cosets of subgroups of the depth-2 addresses.
(iii) At unit magnitude there are forty-eight such elements and twenty-four distinct turns: four from a
single address, twelve from a pair, eight from the whole level.
(iv) The pair-supported turns are exactly those negating an odd number of axes; turns of order four
exist and every one is pair-supported.
(v) Every turn keeps the distances among the subsets; it exchanges the two closing figures exactly when
it is pair-supported; the mirror is not a turn.
(vi) Brought back by the mirror when they exchange the figures, the turns act on the even closing figure
in twenty-four distinct ways — every arrangement of its four points. -/
theorem the_conjugations_that_turn_the_trinary_are_whole_levels :
    (∀ q : HH, CarriesTheAxes q ↔ IsWholeLevel q) ∧
    (∀ S : Finset (Bool × Bool), S.Nonempty → (S.card ≠ 3 ↔ IsCoset S)) ∧
    (levelElements.length = 48 ∧ (levelElements.map turnTriple).dedup.length = 24) ∧
    (((levelElements.filter (fun x => supportSize x = 1)).map turnTriple).dedup.length = 4 ∧
      ((levelElements.filter (fun x => supportSize x = 2)).map turnTriple).dedup.length = 12 ∧
      ((levelElements.filter (fun x => supportSize x = 4)).map turnTriple).dedup.length = 8) ∧
    (∀ x ∈ levelElements, (negations x % 2 = 1 ↔ supportSize x = 2)) ∧
    (∀ x ∈ levelElements, ∀ S T : Sub, dist (act x S) (act x T) = dist S T) ∧
    (∀ x ∈ levelElements, ∀ S : Sub, parity (act x S) = xor (parity S) (decide (supportSize x = 2))) ∧
    (∀ x ∈ levelElements, ∃ S : Sub, act x S ≠ mirror S) ∧
    (levelElements.map onTheFigure).dedup.length = 24 :=
  ⟨carries_the_axes_iff_whole_level, card_ne_three_iff_coset,
   ⟨levelElements_length, the_turns_number_twenty_four⟩, the_turns_by_support,
   odd_negations_iff_pair_support, act_keeps_distance, exchanges_the_halves_iff_pair,
   the_mirror_is_not_a_turn, the_turns_are_the_closing_figures_symmetries.2.1⟩

/-! ## Axiom footprint -/

#print axioms mul_conj
#print axioms turn_axis_D
#print axioms card_ne_three_iff_coset
#print axioms squares_pattern
#print axioms whole_level_of_carries
#print axioms turn_scale
#print axioms carries_scale
#print axioms unit_level_carries_iff
#print axioms carries_of_whole_level
#print axioms carries_the_axes_iff_whole_level
#print axioms the_support_is_a_coset
#print axioms the_turns_number_twenty_four
#print axioms the_turns_by_support
#print axioms odd_negations_iff_pair_support
#print axioms order_four_turns
#print axioms act_keeps_distance
#print axioms exchanges_the_halves_iff_pair
#print axioms the_mirror_is_not_a_turn
#print axioms the_turns_are_the_closing_figures_symmetries
#print axioms the_conjugations_that_turn_the_trinary_are_whole_levels

end RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels
