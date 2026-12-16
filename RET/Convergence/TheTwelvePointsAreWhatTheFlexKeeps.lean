/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheTwelvePointsAreWhatTheFlexKeeps — built from the twelve points, the body has every point as a
  vertex; cut by the twelve points' planes, the polar body has every plane as a facet, at the reciprocal
  of the vertices' radius; the position symmetries carry any point to any other; and the count the flex
  keeps on either leg is the number of the family's points

## §1 — the twelve points, and the doubling's inner product

The family's points are indexed by a position and two signs (`Idx`, `pt`), and they are exactly the body
of `TheJitterbugsMirrorFixesTheEquilibrium` (`range_pt`), which is the depth-two orbit of one relating's
point (`TheBodyIsTheOrbitOfARelatingsPoint.the_jitterbug_body_is_the_depth_two_body`). The squared
distance is the doubling's norm of the difference (`the_distance_is_the_doubling's_norm`, re-exported),
and the inner product is read from it by halving the norms less the distance (`dot`), which is the sum of
coordinate products (`dot_eq`). For `t ≠ 0` the twelve are distinct (`pt_injective`), so there are twelve
(`card_points`); all have squared norm `1 + t²` (`nrm_pt`).

## §2 — built from the twelve: every point is a vertex

A point of a set is a **vertex** when some direction reads it strictly above every other point of the set
(`IsVertex`). Each of the twelve is read above the rest by its own direction, since two distinct points
of one squared norm have inner product below it (`dot_lt_of_ne`):

  > **`every_point_is_a_vertex`** — for `t ≠ 0`, each of the twelve is a vertex of the body.

## §3 — cut by the twelve: every plane is a facet, at the reciprocal radius

The **polar body** is cut by the twelve planes `⟨pᵢ, y⟩ ≤ 1` (`PolarBody`). The `i`-th plane is a
**facet** when some point of the polar body lies on it and strictly inside every other plane
(`IsFacet`); the point `pᵢ / (1 + t²)` does (`facet_witness`):

  > **`every_plane_is_a_facet`** — for `t ≠ 0`, each of the twelve planes is a facet of the polar body.

The plane's points all have squared norm at least `1 / (1 + t²)`, attained at the witness
(`facet_distance`), so **vertex radius² × facet distance² = 1** (`reciprocal_radius`).

## §4 — the position symmetries act transitively

The rotation of the positions and the two half-turns permute the twelve, carry each point to the image
point, and preserve the inner product (`rot_pt`, `flipX_pt`, `flipY_pt`, `IsSymmetry`). Every point is
reached from the first by one of them (`transitive`), so the number of points at any inner product from
a point is the same at every point (`neighbour_count_uniform`).

## §5 — what the flex keeps

At every parameter `t ≠ 0` there are twelve vertices and twelve facets
(`the_twelve_at_every_parameter`), and the count each corner's leg reads first, which the flex keeps, is
the number of the family's points (`what_the_flex_keeps_is_the_twelve_points`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheBodyIsTheOrbitOfARelatingsPoint
import RET.Convergence.TheLegIsTheReadingDirection
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheTwelvePointsAreWhatTheFlexKeeps

open RET.Convergence.TheJitterbugsMirrorFixesTheEquilibrium (Pt body IsSign)
open RET.Convergence.JitterbugHalfSystolePassage (d2 n2 Corner)

noncomputable section

/-! ## §1 — the twelve points, and the doubling's inner product -/

/-- A sign read from a bit. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]

theorem isSign_sgn (b : Bool) : IsSign (sgn b) := by cases b <;> simp [sgn, IsSign]

/-- A point's **index**: which position carries the zero, and two signs. -/
abbrev Idx : Type := Fin 3 × Bool × Bool

/-- The **point** at an index. -/
def pt (t : ℝ) (i : Idx) : Pt :=
  if i.1 = 0 then (0, sgn i.2.1, sgn i.2.2 * t)
  else if i.1 = 1 then (sgn i.2.2 * t, 0, sgn i.2.1)
  else (sgn i.2.1, sgn i.2.2 * t, 0)

/-- **F — the twelve points are the body.** -/
theorem range_pt (t : ℝ) : Set.range (pt t) = body t := by
  ext p
  constructor
  · rintro ⟨⟨k, a, b⟩, rfl⟩
    refine ⟨sgn a, sgn b, isSign_sgn a, isSign_sgn b, ?_⟩
    fin_cases k <;> simp [pt]
  · rintro ⟨a, b, ha, hb, hp⟩
    have pick : ∀ s : ℝ, IsSign s → ∃ e : Bool, sgn e = s := by
      rintro s (rfl | rfl)
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    obtain ⟨ea, rfl⟩ := pick a ha
    obtain ⟨eb, rfl⟩ := pick b hb
    rcases hp with rfl | rfl | rfl
    · exact ⟨(0, ea, eb), by simp [pt]⟩
    · exact ⟨(1, ea, eb), by simp [pt]⟩
    · exact ⟨(2, ea, eb), by simp [pt]⟩

/-- The squared norm. -/
def nrm (p : Pt) : ℝ := n2 p.1 p.2.1 p.2.2

/-- The squared distance. -/
def dst (p q : Pt) : ℝ := d2 p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2

/-- **F (re-exported) — the squared distance is the doubling's norm of the difference.** -/
theorem the_distance_is_the_doubling's_norm (a b c a' b' c' : ℝ) :
    (RET.Convergence.ThePositionsAreTheAnticommutingUnits.pureQ a b c -
        RET.Convergence.ThePositionsAreTheAnticommutingUnits.pureQ a' b' c') *
      (RET.Convergence.ThePositionsAreTheAnticommutingUnits.pureQ a b c -
        RET.Convergence.ThePositionsAreTheAnticommutingUnits.pureQ a' b' c') =
      (⟨⟨-(d2 a b c a' b' c'), 0⟩, 0⟩ :
        RET.Convergence.TheBodyIsTheOrbitOfARelatingsPoint.Q) :=
  RET.Convergence.TheBodyIsTheOrbitOfARelatingsPoint.the_norm_is_the_distance a b c a' b' c'

/-- The **inner product**, read from the norms and the distance. -/
def dot (p q : Pt) : ℝ := (nrm p + nrm q - dst p q) / 2

theorem dot_eq (p q : Pt) : dot p q = p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2 := by
  simp only [dot, nrm, dst, n2, d2]; ring

theorem dot_comm (p q : Pt) : dot p q = dot q p := by rw [dot_eq, dot_eq]; ring

theorem dot_self (p : Pt) : dot p p = nrm p := by rw [dot_eq]; simp only [nrm, n2]; ring

/-- **F — every point has squared norm `1 + t²`.** -/
theorem nrm_pt (t : ℝ) (i : Idx) : nrm (pt t i) = 1 + t ^ 2 := by
  obtain ⟨k, a, b⟩ := i
  have ha := sgn_sq a
  have hb := sgn_sq b
  fin_cases k <;> simp only [pt, nrm, n2] <;> simp <;> nlinarith [ha, hb]

theorem dst_eq_zero {p q : Pt} (h : dst p q = 0) : p = q := by
  simp only [dst, d2] at h
  have s1 := sq_nonneg (p.1 - q.1)
  have s2 := sq_nonneg (p.2.1 - q.2.1)
  have s3 := sq_nonneg (p.2.2 - q.2.2)
  have h1 : (p.1 - q.1) ^ 2 = 0 := by linarith
  have h2 : (p.2.1 - q.2.1) ^ 2 = 0 := by linarith
  have h3 : (p.2.2 - q.2.2) ^ 2 = 0 := by linarith
  have e1 := (pow_eq_zero_iff two_ne_zero).mp h1
  have e2 := (pow_eq_zero_iff two_ne_zero).mp h2
  have e3 := (pow_eq_zero_iff two_ne_zero).mp h3
  exact Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))

theorem dst_nonneg (p q : Pt) : 0 ≤ dst p q := by
  simp only [dst, d2]; positivity

/-- Reading the index back off a point: the zero coordinate gives the position, the signs give the
bits. -/
def decode (t : ℝ) (p : Pt) : Idx :=
  open Classical in
  if p.1 = 0 then (0, decide (p.2.1 < 0), decide (p.2.2 * t < 0))
  else if p.2.1 = 0 then (1, decide (p.2.2 < 0), decide (p.1 * t < 0))
  else (2, decide (p.1 < 0), decide (p.2.1 * t < 0))

theorem decode_pt {t : ℝ} (ht : t ≠ 0) (i : Idx) : decode t (pt t i) = i := by
  have h1 : 0 < t * t := mul_self_pos.mpr ht
  have h2 : -t * t < 0 := by linarith
  have h3 : ¬ (t * t < 0) := not_lt.mpr h1.le
  obtain ⟨k, a, b⟩ := i
  fin_cases k <;> cases a <;> cases b <;> simp [decode, pt, sgn, ht, h3]

/-- **F — for `t ≠ 0` the twelve points are distinct.** -/
theorem pt_injective {t : ℝ} (ht : t ≠ 0) : Function.Injective (pt t) :=
  Function.LeftInverse.injective (decode_pt ht)

/-- **F — so there are twelve.** -/
theorem card_points {t : ℝ} (ht : t ≠ 0) : (Finset.univ.image (pt t)).card = 12 := by
  rw [Finset.card_image_of_injective _ (pt_injective ht)]
  rfl

/-- **F — two distinct points of one squared norm have inner product below it.** -/
theorem dot_lt_of_ne {p q : Pt} {R : ℝ} (hp : nrm p = R) (hq : nrm q = R) (hne : q ≠ p) :
    dot p q < R := by
  have hpos : 0 < dst p q := lt_of_le_of_ne (dst_nonneg p q)
    (fun h => hne (dst_eq_zero h.symm).symm)
  unfold dot
  rw [hp, hq]
  linarith

/-! ## §2 — built from the twelve: every point is a vertex -/

/-- A **vertex** of a set: a point of it that some direction reads strictly above every other point of
the set. -/
def IsVertex (S : Set Pt) (p : Pt) : Prop :=
  p ∈ S ∧ ∃ n : Pt, ∀ q ∈ S, q ≠ p → dot n q < dot n p

/-- **F — EVERY POINT IS A VERTEX**, read above the rest by its own direction. -/
theorem every_point_is_a_vertex {t : ℝ} (ht : t ≠ 0) (i : Idx) : IsVertex (body t) (pt t i) := by
  refine ⟨range_pt t ▸ ⟨i, rfl⟩, pt t i, ?_⟩
  intro q hq hne
  rw [← range_pt] at hq
  obtain ⟨j, rfl⟩ := hq
  rw [dot_self, nrm_pt]
  exact dot_lt_of_ne (nrm_pt t i) (nrm_pt t j) hne

/-! ## §3 — cut by the twelve: every plane is a facet, at the reciprocal radius -/

/-- The **polar body**: cut by the twelve planes. -/
def PolarBody (t : ℝ) : Set Pt := {y | ∀ i, dot (pt t i) y ≤ 1}

/-- The `i`-th plane is a **facet** of the polar body: some point of the body lies on it and strictly
inside every other plane. -/
def IsFacet (t : ℝ) (i : Idx) : Prop :=
  ∃ y ∈ PolarBody t, dot (pt t i) y = 1 ∧ ∀ j, j ≠ i → dot (pt t j) y < 1

/-- Scaling a point. -/
def smul' (c : ℝ) (p : Pt) : Pt := (c * p.1, c * p.2.1, c * p.2.2)

theorem dot_smul' (c : ℝ) (p q : Pt) : dot p (smul' c q) = c * dot p q := by
  rw [dot_eq, dot_eq]; simp only [smul']; ring

/-- The **facet's witness**: the point scaled by the reciprocal squared norm. -/
def witness (t : ℝ) (i : Idx) : Pt := smul' (1 / (1 + t ^ 2)) (pt t i)

theorem one_add_sq_pos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

/-- **F — the witness is on the `i`-th plane and strictly inside every other.** -/
theorem facet_witness {t : ℝ} (ht : t ≠ 0) (i : Idx) :
    dot (pt t i) (witness t i) = 1 ∧ ∀ j, j ≠ i → dot (pt t j) (witness t i) < 1 := by
  have hR := one_add_sq_pos t
  constructor
  · rw [witness, dot_smul', dot_self, nrm_pt]; field_simp
  · intro j hj
    rw [witness, dot_smul', dot_comm]
    have hlt := dot_lt_of_ne (nrm_pt t i) (nrm_pt t j)
      (fun e => hj (pt_injective ht e))
    rw [div_mul_eq_mul_div, one_mul, div_lt_one hR]
    exact hlt

/-- **F — EVERY PLANE IS A FACET** of the polar body. -/
theorem every_plane_is_a_facet {t : ℝ} (ht : t ≠ 0) (i : Idx) : IsFacet t i := by
  obtain ⟨h1, h2⟩ := facet_witness ht i
  refine ⟨witness t i, ?_, h1, h2⟩
  intro j
  by_cases hj : j = i
  · rw [hj, h1]
  · exact le_of_lt (h2 j hj)

/-- **F — the twelve facets are twelve.** Distinct planes have distinct witnesses' tight sets. -/
theorem facets_are_distinct {t : ℝ} (ht : t ≠ 0) (i j : Idx) (hij : i ≠ j) :
    dot (pt t j) (witness t i) ≠ 1 :=
  ne_of_lt ((facet_witness ht i).2 j (Ne.symm hij))

theorem cauchy_schwarz (n y : Pt) : dot n y ^ 2 ≤ dot n n * dot y y := by
  rw [dot_eq, dot_eq, dot_eq]
  nlinarith [sq_nonneg (n.1 * y.2.1 - n.2.1 * y.1), sq_nonneg (n.1 * y.2.2 - n.2.2 * y.1),
    sq_nonneg (n.2.1 * y.2.2 - n.2.2 * y.2.1)]

/-- **F — the facet's distance.** Every point of the `i`-th plane has squared norm at least
`1 / (1 + t²)`, and the witness attains it. -/
theorem facet_distance (t : ℝ) (i : Idx) :
    (∀ y : Pt, dot (pt t i) y = 1 → 1 / (1 + t ^ 2) ≤ dot y y) ∧
    dot (witness t i) (witness t i) = 1 / (1 + t ^ 2) := by
  have hR := one_add_sq_pos t
  constructor
  · intro y hy
    have cs := cauchy_schwarz (pt t i) y
    rw [hy, dot_self, nrm_pt] at cs
    rw [div_le_iff₀ hR]
    linarith
  · rw [witness, dot_smul', dot_comm, dot_smul', dot_self, nrm_pt]
    field_simp

/-- **F — RECIPROCAL RADIUS.** The vertices' squared radius times the facets' squared distance is one. -/
theorem reciprocal_radius (t : ℝ) (i : Idx) :
    nrm (pt t i) * dot (witness t i) (witness t i) = 1 := by
  rw [nrm_pt, (facet_distance t i).2]
  have := one_add_sq_pos t
  field_simp

/-! ## §4 — the position symmetries act transitively -/

/-- The **rotation of the positions**, on indices and on points. -/
def rotIdx (i : Idx) : Idx := (i.1 + 1, i.2)
def rotP (p : Pt) : Pt := (p.2.2, p.1, p.2.1)

/-- The **half-turn about the first axis**. -/
def flipXIdx (i : Idx) : Idx :=
  if i.1 = 0 then (0, !i.2.1, !i.2.2) else if i.1 = 1 then (1, !i.2.1, i.2.2)
  else (2, i.2.1, !i.2.2)
def flipXP (p : Pt) : Pt := (p.1, -p.2.1, -p.2.2)

/-- The **half-turn about the second axis**. -/
def flipYIdx (i : Idx) : Idx :=
  if i.1 = 0 then (0, i.2.1, !i.2.2) else if i.1 = 1 then (1, !i.2.1, !i.2.2)
  else (2, !i.2.1, i.2.2)
def flipYP (p : Pt) : Pt := (-p.1, p.2.1, -p.2.2)

theorem rot_pt (t : ℝ) (i : Idx) : pt t (rotIdx i) = rotP (pt t i) := by
  obtain ⟨k, a, b⟩ := i
  fin_cases k <;> simp [pt, rotIdx, rotP]

theorem flipX_pt (t : ℝ) (i : Idx) : pt t (flipXIdx i) = flipXP (pt t i) := by
  obtain ⟨k, a, b⟩ := i
  fin_cases k <;> cases a <;> cases b <;> simp [pt, flipXIdx, flipXP, sgn]

theorem flipY_pt (t : ℝ) (i : Idx) : pt t (flipYIdx i) = flipYP (pt t i) := by
  obtain ⟨k, a, b⟩ := i
  fin_cases k <;> cases a <;> cases b <;> simp [pt, flipYIdx, flipYP, sgn]

/-- A **symmetry** of the twelve: a bijection of the indices preserving every inner product. -/
def IsSymmetry (t : ℝ) (σ : Idx → Idx) : Prop :=
  Function.Bijective σ ∧ ∀ k l, dot (pt t (σ k)) (pt t (σ l)) = dot (pt t k) (pt t l)

theorem rot_isSymmetry (t : ℝ) : IsSymmetry t rotIdx := by
  refine ⟨by decide, fun k l => ?_⟩
  rw [rot_pt, rot_pt, dot_eq, dot_eq]; simp only [rotP]; ring

theorem flipX_isSymmetry (t : ℝ) : IsSymmetry t flipXIdx := by
  refine ⟨by decide, fun k l => ?_⟩
  rw [flipX_pt, flipX_pt, dot_eq, dot_eq]; simp only [flipXP]; ring

theorem flipY_isSymmetry (t : ℝ) : IsSymmetry t flipYIdx := by
  refine ⟨by decide, fun k l => ?_⟩
  rw [flipY_pt, flipY_pt, dot_eq, dot_eq]; simp only [flipYP]; ring

theorem isSymmetry_comp {t : ℝ} {σ τ : Idx → Idx} (hσ : IsSymmetry t σ) (hτ : IsSymmetry t τ) :
    IsSymmetry t (σ ∘ τ) :=
  ⟨hσ.1.comp hτ.1, fun k l => by simp only [Function.comp]; rw [hσ.2, hτ.2]⟩

theorem id_isSymmetry (t : ℝ) : IsSymmetry t id := ⟨Function.bijective_id, fun _ _ => rfl⟩

/-- The symmetries built from the rotation and the two half-turns. -/
def word : ℕ → Bool → Bool → Idx → Idx :=
  fun r x y => rotIdx^[r] ∘ (if x then flipXIdx else id) ∘ (if y then flipYIdx else id)

theorem word_isSymmetry (t : ℝ) (r : ℕ) (x y : Bool) : IsSymmetry t (word r x y) := by
  unfold word
  refine isSymmetry_comp ?_ (isSymmetry_comp ?_ ?_)
  · induction r with
    | zero => exact id_isSymmetry t
    | succ n ih => rw [Function.iterate_succ']; exact isSymmetry_comp (rot_isSymmetry t) ih
  · cases x
    · exact id_isSymmetry t
    · exact flipX_isSymmetry t
  · cases y
    · exact id_isSymmetry t
    · exact flipY_isSymmetry t

/-- **F — THE SYMMETRIES ACT TRANSITIVELY.** Every point is reached from the first by a symmetry. -/
theorem transitive (t : ℝ) (i : Idx) : ∃ σ, IsSymmetry t σ ∧ σ (0, false, false) = i := by
  have h : ∀ i : Idx, ∃ r : Fin 3, ∃ x y : Bool, word r x y (0, false, false) = i := by decide
  obtain ⟨r, x, y, hw⟩ := h i
  exact ⟨word r x y, word_isSymmetry t r x y, hw⟩

/-- **F — so every point has as many points at each inner product as every other.** -/
theorem neighbour_count_uniform (t : ℝ) (i j : Idx) (c : ℝ) :
    (Finset.univ.filter (fun l => dot (pt t i) (pt t l) = c)).card =
      (Finset.univ.filter (fun l => dot (pt t j) (pt t l) = c)).card := by
  have key : ∀ i : Idx, (Finset.univ.filter (fun l => dot (pt t i) (pt t l) = c)).card =
      (Finset.univ.filter (fun l => dot (pt t (0, false, false)) (pt t l) = c)).card := by
    intro i
    obtain ⟨σ, ⟨hb, hd⟩, hσ⟩ := transitive t i
    rw [← hσ]
    apply Finset.card_bij (fun l _ => (Function.surjInv hb.2) l)
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      rw [← hd, Function.surjInv_eq hb.2]; exact hl
    · intro a _ b _ h
      have := congrArg σ h
      rwa [Function.surjInv_eq hb.2, Function.surjInv_eq hb.2] at this
    · intro m hm
      refine ⟨σ m, ?_, hb.1 (Function.surjInv_eq hb.2 (σ m))⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      rw [hd]; exact hm
  rw [key i, key j]

/-! ## §5 — what the flex keeps -/

/-- **F — at every parameter there are twelve vertices and twelve facets.** -/
theorem the_twelve_at_every_parameter {t : ℝ} (ht : t ≠ 0) :
    (Finset.univ.image (pt t)).card = 12 ∧
    (∀ i, IsVertex (body t) (pt t i)) ∧
    (∀ i, IsFacet t i) :=
  ⟨card_points ht, every_point_is_a_vertex ht, every_plane_is_a_facet ht⟩

/-- **F — WHAT THE FLEX KEEPS IS THE TWELVE POINTS.** The count each corner's leg reads first — the
vertices forward, the faces in return — is the number of the family's points, at every parameter. -/
theorem what_the_flex_keeps_is_the_twelve_points (c : Corner) {t : ℝ} (ht : t ≠ 0) :
    RET.Convergence.TheLegIsTheReadingDirection.readIn
        (RET.Convergence.TheCornersAreTheLegPresentations.cornerLeg c)
        (RET.Convergence.TheDualIsThePassageReversed.bodyReading c.count) 1 =
      (Finset.univ.image (pt t)).card := by
  rw [RET.Convergence.TheLegIsTheReadingDirection.what_the_flex_keeps_is_twelve, card_points ht]

/-! ## §6 — capstone -/

/-- **F (capstone) — the twelve points are what the flex keeps.**

(i) The twelve points are the body; the inner product is read from the doubling's norm; for `t ≠ 0` they
are twelve distinct points of squared norm `1 + t²`.
(ii) Built from them, every point is a vertex, read above the rest by its own direction.
(iii) Cut by their planes, every plane is a facet of the polar body, and vertex radius² × facet
distance² = 1.
(iv) The rotation and the half-turns are symmetries acting transitively, so the count of points at each
inner product is the same at every point.
(v) The count each corner's leg reads first is the number of the family's points. -/
theorem the_twelve_points_are_what_the_flex_keeps :
    (∀ t : ℝ, Set.range (pt t) = body t) ∧
    (∀ t : ℝ, t ≠ 0 → (Finset.univ.image (pt t)).card = 12) ∧
    (∀ t : ℝ, ∀ i, nrm (pt t i) = 1 + t ^ 2) ∧
    (∀ t : ℝ, t ≠ 0 → ∀ i, IsVertex (body t) (pt t i)) ∧
    (∀ t : ℝ, t ≠ 0 → ∀ i, IsFacet t i) ∧
    (∀ t : ℝ, ∀ i, nrm (pt t i) * dot (witness t i) (witness t i) = 1) ∧
    (∀ t : ℝ, ∀ i, ∃ σ, IsSymmetry t σ ∧ σ (0, false, false) = i) ∧
    (∀ (c : Corner) (t : ℝ), t ≠ 0 →
      RET.Convergence.TheLegIsTheReadingDirection.readIn
          (RET.Convergence.TheCornersAreTheLegPresentations.cornerLeg c)
          (RET.Convergence.TheDualIsThePassageReversed.bodyReading c.count) 1 =
        (Finset.univ.image (pt t)).card) :=
  ⟨range_pt, fun _ ht => card_points ht, nrm_pt, fun _ ht => every_point_is_a_vertex ht,
   fun _ ht => every_plane_is_a_facet ht, reciprocal_radius, transitive,
   fun c _ ht => what_the_flex_keeps_is_the_twelve_points c ht⟩

end

/-! ## Axiom footprint -/

#print axioms range_pt
#print axioms pt_injective
#print axioms every_point_is_a_vertex
#print axioms every_plane_is_a_facet
#print axioms facet_distance
#print axioms reciprocal_radius
#print axioms transitive
#print axioms neighbour_count_uniform
#print axioms what_the_flex_keeps_is_the_twelve_points
#print axioms the_twelve_points_are_what_the_flex_keeps

end RET.Convergence.TheTwelvePointsAreWhatTheFlexKeeps
