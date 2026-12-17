/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheWholeLevelsDoubleCoverTheTurns — the forty-eight whole-level elements at unit magnitude compose,
  with the radial factor divided out, into a group of order forty-eight; each turn is given by exactly
  two of them, an element and its negative; a turn of order four is given by elements of order eight,
  whose fourth power is the negative of the real unit, lying over the identity turn; and the turns do not
  commute

## §1 — composing whole levels

The product of two whole-level elements, with its single magnitude divided out (`normalize`), is again a
whole-level element at unit magnitude (`comp_closed`). Turning by a product is turning by the second
factor and then by the first (`turn_mul`, over every pair of depth-2 elements), so the composed element's
turn is the composite of the two turns (`comp_turns`).

Both are proved from the classification, with no enumeration. A product of elements carrying the axes
carries them (`carries_mul`), so by `whole_level_of_carries` it is a whole level; dividing out its one
magnitude lands at the unit level (`normalize_spec`), and the turn, divided by the norm, is unchanged
(`rotOn_comp`).

## §2 — two elements per turn

Two whole-level elements give the same turn exactly when they are equal or negatives
(`same_turn_iff`). If `s` and `t` turn the axes alike, the turn by `conj s * t` scales each axis by the
two norms (`turn_conj_mul_axis`), which forces `conj s * t` to be real (`quotient_is_real`); then
`normOf s · t` is a real multiple of `s`, and at the unit level that multiple is `±normOf s`
(`pm_of_scaled`). The two giving the identity turn are the real unit and its negative
(`identity_turn_iff`).

## §3 — order eight, and the negative over the identity

The element `1 + i` of the pair stratum, composed with itself, gives `i`, then `−1`, then `−i`, and
returns to `1` only after eight compositions (`one_plus_i_has_order_eight`). Its turn has order four
(`its_turn_has_order_four`). So four quarter-turns, which return every axis, lift to `−1`.

## §4 — the turns do not commute

There are two whole-level elements whose turns, composed in the two orders, differ
(`the_turns_do_not_commute`): at depth 2, `i·j ≠ j·i`.

## §5 — the single-address and whole-level elements are the closing figure's cover

The elements supported on one address or on the whole level are closed under composition
(`the_odd_part_is_closed`), by norms: their norms are `1` and `4`, and a pair-supported composite of
magnitude `τ` would need `2τ²` to be `1`, `4` or `16` (`odd_closed`); number twenty-four, and have no element of order eight
(`no_order_eight_there`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels
import Mathlib

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace RET.Convergence.TheWholeLevelsDoubleCoverTheTurns

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (HH conj)
open RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels
  (mk mul_mk conj_mk turn turn_mk levelElements turnTriple rotOn ndiv supportSize axis vD vS vB eq_mk
   mk_ext nsc nsc_mk nsc_nsc nsc_injective normOf normOf_mk mk_ne_zero_iff sAxis CarriesTheAxes
   IsWholeLevel coef support support_card_mk nz unitCoeffs whole_level_of_carries carries_of_whole_level
   turn_scale norm_scale axis_D axis_S turn_axis_D turn_axis_S)
open RET.Convergence.ElementaryOperationsAreTheTrinarySubsets (TrinaryVertex)

/-! ## §1 — composing whole levels -/

/-- The largest coefficient magnitude: the single magnitude of a whole-level element. -/
def maxAbs (q : HH) : ℤ := max (max |q.re.re| |q.re.im|) (max |q.im.re| |q.im.im|)

/-- A whole-level element with its magnitude divided out. -/
def normalize (q : HH) : HH := ndiv q (maxAbs q)

/-- **Composition** of whole-level elements: the product, its magnitude divided out. -/
def comp (s t : HH) : HH := normalize (s * t)

/-- **F — turning by a product is turning by the second factor, then by the first.** -/
theorem turn_mul (q r x : HH) : turn (q * r) x = turn q (turn r x) := by
  rw [eq_mk q, eq_mk r, eq_mk x]
  simp only [turn, mul_mk, conj_mk, mk_ext]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-! ### quaternion identities, in coordinates -/

theorem neg_mk (a b c d : ℤ) : -mk a b c d = mk (-a) (-b) (-c) (-d) := rfl

theorem nsc_neg (n : ℤ) (x : HH) : nsc n (-x) = -nsc n x := by
  rw [eq_mk x, neg_mk, nsc_mk, nsc_mk, neg_mk, mk_ext]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem turn_nsc (q : HH) (n : ℤ) (y : HH) : turn q (nsc n y) = nsc n (turn q y) := by
  rw [eq_mk q, eq_mk y, nsc_mk, turn_mk, turn_mk, mul_mk, mul_mk, mul_mk, mul_mk, nsc_mk, mk_ext]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem turn_neg (q y : HH) : turn q (-y) = -turn q y := by
  rw [eq_mk q, eq_mk y, neg_mk, turn_mk, turn_mk, mul_mk, mul_mk, mul_mk, mul_mk, neg_mk, mk_ext]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem turn_neg_left (q y : HH) : turn (-q) y = turn q y := by
  rw [eq_mk q, eq_mk y, neg_mk, turn_mk, turn_mk, mul_mk, mul_mk, mul_mk, mul_mk, mk_ext]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem turn_one (y : HH) : turn (mk 1 0 0 0) y = y := by
  rw [eq_mk y, turn_mk, mul_mk, mul_mk, mk_ext]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem normOf_mul (x y : HH) : normOf (x * y) = normOf x * normOf y := by
  rw [eq_mk x, eq_mk y, mul_mk, normOf_mk, normOf_mk, normOf_mk]; ring

theorem normOf_neg (x : HH) : normOf (-x) = normOf x := by
  rw [eq_mk x, neg_mk, normOf_mk, normOf_mk]; ring

theorem normOf_conj (x : HH) : normOf (conj x) = normOf x := by
  rw [eq_mk x, conj_mk, normOf_mk, normOf_mk]; ring

theorem normOf_zero : normOf (0 : HH) = 0 := rfl

theorem nsc_zero (n : ℤ) : nsc n (0 : HH) = 0 := by
  show mk (n * 0) (n * 0) (n * 0) (n * 0) = mk 0 0 0 0
  simp only [mul_zero]

theorem normOf_pos {q : HH} (hq : q ≠ 0) : 0 < normOf q := by
  rw [eq_mk q, mk_ne_zero_iff] at hq
  rw [normOf]
  by_contra hle
  apply hq
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg q.re.re, sq_nonneg q.re.im, sq_nonneg q.im.re,
    sq_nonneg q.im.im]

/-- Conjugating `t`'s turn by `s` is the turn by `conj s * t`, read through `s`. -/
theorem turn_conj_mul (s t x : HH) : turn (conj s * t) x = conj s * (turn t x * s) := by
  rw [eq_mk s, eq_mk t, eq_mk x]
  simp only [turn, conj_mk, mul_mk, mk_ext]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem conj_turn_self (s x : HH) : conj s * (turn s x * s) = nsc (normOf s * normOf s) x := by
  rw [eq_mk s, eq_mk x]
  simp only [turn, conj_mk, mul_mk, nsc_mk, normOf_mk, mk_ext]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem conj_nsc_mul (s y : HH) (n : ℤ) : conj s * (nsc n y * s) = nsc n (conj s * (y * s)) := by
  rw [eq_mk s, eq_mk y]
  simp only [conj_mk, mul_mk, nsc_mk, mk_ext]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem mul_conj_mul (s t : HH) : s * (conj s * t) = nsc (normOf s) t := by
  rw [eq_mk s, eq_mk t]
  simp only [conj_mk, mul_mk, nsc_mk, normOf_mk, mk_ext]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem mul_real (s : HH) (r : ℤ) : s * mk r 0 0 0 = nsc r s := by
  rw [eq_mk s, mul_mk, nsc_mk, mk_ext]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-! ### dividing out a magnitude -/

theorem ndiv_nsc {n : ℤ} (hn : n ≠ 0) (z : HH) : ndiv (nsc n z) n = z := by
  rw [eq_mk z, nsc_mk]
  simp only [ndiv, mk]
  rw [Int.mul_ediv_cancel_left _ hn, Int.mul_ediv_cancel_left _ hn, Int.mul_ediv_cancel_left _ hn,
    Int.mul_ediv_cancel_left _ hn]

/-- **The turn with its norm divided out is the signed axis the turn lands on.** -/
theorem rotOn_of {q y z : HH} (hq : q ≠ 0) (h : turn q y = nsc (normOf q) z) : rotOn q y = z := by
  unfold rotOn; rw [h]; exact ndiv_nsc (normOf_pos hq).ne' z

/-! ### carrying the axes is closed under products -/

theorem sAxis_not (w : TrinaryVertex) (s : Bool) : sAxis w (!s) = -sAxis w s := by
  cases s <;> simp [sAxis]

theorem carries_sAxis {q : HH} (h : CarriesTheAxes q) (w : TrinaryVertex) (s : Bool) :
    ∃ w' s', turn q (sAxis w s) = nsc (normOf q) (sAxis w' s') := by
  obtain ⟨w', s', e⟩ := h.2 w
  cases s
  · exact ⟨w', s', e⟩
  · refine ⟨w', !s', ?_⟩
    show turn q (-axis w) = _
    rw [turn_neg, e, sAxis_not, nsc_neg]

/-- **A PRODUCT OF ELEMENTS CARRYING THE AXES CARRIES THEM.** -/
theorem carries_mul {s t : HH} (hs : CarriesTheAxes s) (ht : CarriesTheAxes t) :
    CarriesTheAxes (s * t) := by
  refine ⟨fun h0 => ?_, fun v => ?_⟩
  · have e := normOf_mul s t
    rw [h0, normOf_zero] at e
    exact (mul_pos (normOf_pos hs.1) (normOf_pos ht.1)).ne' e.symm
  · obtain ⟨w, σ, e⟩ := ht.2 v
    obtain ⟨w', σ', e'⟩ := carries_sAxis hs w σ
    refine ⟨w', σ', ?_⟩
    rw [turn_mul, e, turn_nsc, e', nsc_nsc, normOf_mul, mul_comm]

/-- Its turn of an axis, divided by its norm, is the composite of the two. -/
theorem turn_mul_axis {s t : HH} (hs : CarriesTheAxes s) (ht : CarriesTheAxes t) (v : TrinaryVertex) :
    turn (s * t) (axis v) = nsc (normOf (s * t)) (rotOn s (rotOn t (axis v))) := by
  obtain ⟨w, σ, e⟩ := ht.2 v
  obtain ⟨w', σ', e'⟩ := carries_sAxis hs w σ
  rw [rotOn_of ht.1 e, rotOn_of hs.1 e', turn_mul, e, turn_nsc, e', nsc_nsc, normOf_mul, mul_comm]



/-! ### the unit-level elements, characterized -/

theorem mem_unitCoeffs {x : ℤ} : x ∈ unitCoeffs ↔ x = 0 ∨ x = 1 ∨ x = -1 := by
  simp only [unitCoeffs, List.mem_cons, List.not_mem_nil, or_false]; omega

/-- **Membership in `levelElements`, stated**: coefficients in `{−1, 0, 1}`, not zero, a support count
other than three. -/
theorem mem_levelElements_iff (x : HH) :
    x ∈ levelElements ↔
      (x.re.re ∈ unitCoeffs ∧ x.re.im ∈ unitCoeffs ∧ x.im.re ∈ unitCoeffs ∧ x.im.im ∈ unitCoeffs) ∧
        x ≠ 0 ∧ supportSize x ≠ 3 := by
  unfold levelElements
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b, c, d⟩, hm, hx⟩
    simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hm
    obtain ⟨a', ha, b', hb, c', hc, d', hd, rfl, rfl, rfl, rfl⟩ := hm
    split_ifs at hx with hcond
    · cases hx
      exact ⟨⟨ha, hb, hc, hd⟩, (mk_ne_zero_iff _ _ _ _).mpr hcond.1, hcond.2⟩
  · rintro ⟨⟨ha, hb, hc, hd⟩, hne, h3⟩
    refine ⟨(x.re.re, x.re.im, x.im.re, x.im.im), ?_, ?_⟩
    · simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
      exact ⟨_, ha, _, hb, _, hc, _, hd, rfl, rfl, rfl, rfl⟩
    · rw [eq_mk x, mk_ne_zero_iff] at hne
      rw [if_pos ⟨hne, h3⟩]; rfl

theorem nz_pos {a b c d : ℤ} (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) : 0 < nz a b c d := by
  unfold nz
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> by_cases hd : d = 0 <;>
    simp_all

theorem nz_le (a b c d : ℤ) : nz a b c d ≤ 4 := by
  unfold nz; split_ifs <;> omega

/-- **A unit-level element is a whole level of magnitude one.** -/
theorem whole_of_mem {x : HH} (h : x ∈ levelElements) : IsWholeLevel x := by
  obtain ⟨⟨ha, hb, hc, hd⟩, hne, h3⟩ := (mem_levelElements_iff x).mp h
  refine ⟨1, one_pos, ?_, ?_, ?_⟩
  · rintro ⟨_ | _, _ | _⟩
    · rcases mem_unitCoeffs.mp ha with h | h | h <;> simp [coef, h]
    · rcases mem_unitCoeffs.mp hb with h | h | h <;> simp [coef, h]
    · rcases mem_unitCoeffs.mp hc with h | h | h <;> simp [coef, h]
    · rcases mem_unitCoeffs.mp hd with h | h | h <;> simp [coef, h]
  · rw [eq_mk x, mk_ne_zero_iff] at hne
    rw [← Finset.card_pos, eq_mk x, support_card_mk]; exact nz_pos hne
  · rw [eq_mk x, support_card_mk]; exact h3

theorem carries_of_mem {x : HH} (h : x ∈ levelElements) : CarriesTheAxes x :=
  carries_of_whole_level x (whole_of_mem h)

/-! ### a whole level, its magnitude divided out -/

theorem abs_of_level {x τ : ℤ} (hτ : 0 < τ) (hx : x = 0 ∨ x = τ ∨ x = -τ) :
    |x| ≤ τ ∧ (x ≠ 0 → |x| = τ) := by
  rcases hx with rfl | rfl | rfl
  · simp [hτ.le]
  · simp [abs_of_pos hτ]
  · simp [abs_of_pos hτ]

theorem div_of_level {x τ : ℤ} (hτ : 0 < τ) (hx : x = 0 ∨ x = τ ∨ x = -τ) :
    (x / τ = 0 ∨ x / τ = 1 ∨ x / τ = -1) ∧ (x / τ = 0 ↔ x = 0) ∧ τ * (x / τ) = x := by
  rcases hx with rfl | rfl | rfl
  · simp
  · simp [hτ.ne']
  · simp [Int.neg_ediv_of_dvd (dvd_refl τ), hτ.ne']

theorem nz_congr {a b c d a' b' c' d' : ℤ} (ha : a' = 0 ↔ a = 0) (hb : b' = 0 ↔ b = 0)
    (hc : c' = 0 ↔ c = 0) (hd : d' = 0 ↔ d = 0) : nz a' b' c' d' = nz a b c d := by
  unfold nz; simp only [ha, hb, hc, hd]

/-- **A whole level, divided by its magnitude, is a unit-level element, and scaling it back gives the
whole level.** -/
theorem normalize_spec {q : HH} (h : IsWholeLevel q) :
    ∃ τ : ℤ, 0 < τ ∧ normalize q ∈ levelElements ∧ nsc τ (normalize q) = q := by
  obtain ⟨τ, hτ, hc, hne, hcard⟩ := h
  have ha : q.re.re = 0 ∨ q.re.re = τ ∨ q.re.re = -τ := hc (false, false)
  have hb : q.re.im = 0 ∨ q.re.im = τ ∨ q.re.im = -τ := hc (false, true)
  have hc' : q.im.re = 0 ∨ q.im.re = τ ∨ q.im.re = -τ := hc (true, false)
  have hd : q.im.im = 0 ∨ q.im.im = τ ∨ q.im.im = -τ := hc (true, true)
  have hnz : ¬ (q.re.re = 0 ∧ q.re.im = 0 ∧ q.im.re = 0 ∧ q.im.im = 0) := by
    rintro ⟨h1, h2, h3, h4⟩
    rw [← Finset.card_pos, eq_mk q, support_card_mk, h1, h2, h3, h4] at hne
    exact absurd hne (by decide)
  have hmax : maxAbs q = τ := by
    obtain ⟨a1, a2⟩ := abs_of_level hτ ha
    obtain ⟨b1, b2⟩ := abs_of_level hτ hb
    obtain ⟨c1, c2⟩ := abs_of_level hτ hc'
    obtain ⟨d1, d2⟩ := abs_of_level hτ hd
    unfold maxAbs
    apply le_antisymm (max_le (max_le a1 b1) (max_le c1 d1))
    by_cases h1 : q.re.re = 0
    · by_cases h2 : q.re.im = 0
      · by_cases h3 : q.im.re = 0
        · have h4 : q.im.im ≠ 0 := fun h4 => hnz ⟨h1, h2, h3, h4⟩
          rw [← d2 h4]; exact le_max_of_le_right (le_max_right _ _)
        · rw [← c2 h3]; exact le_max_of_le_right (le_max_left _ _)
      · rw [← b2 h2]; exact le_max_of_le_left (le_max_right _ _)
    · rw [← a2 h1]; exact le_max_of_le_left (le_max_left _ _)
  obtain ⟨da, za, ma⟩ := div_of_level hτ ha
  obtain ⟨db, zb, mb⟩ := div_of_level hτ hb
  obtain ⟨dc, zc, mc⟩ := div_of_level hτ hc'
  obtain ⟨dd, zd, md⟩ := div_of_level hτ hd
  have hn : normalize q = mk (q.re.re / τ) (q.re.im / τ) (q.im.re / τ) (q.im.im / τ) := by
    unfold normalize ndiv; rw [hmax]
  refine ⟨τ, hτ, ?_, ?_⟩
  · rw [mem_levelElements_iff, hn]
    refine ⟨⟨mem_unitCoeffs.mpr da, mem_unitCoeffs.mpr db, mem_unitCoeffs.mpr dc,
      mem_unitCoeffs.mpr dd⟩, ?_, ?_⟩
    · rw [mk_ne_zero_iff]
      rintro ⟨h1, h2, h3, h4⟩
      exact hnz ⟨za.mp h1, zb.mp h2, zc.mp h3, zd.mp h4⟩
    · show nz (q.re.re / τ) (q.re.im / τ) (q.im.re / τ) (q.im.im / τ) ≠ 3
      rw [nz_congr za zb zc zd, ← support_card_mk, ← eq_mk]; exact hcard
  · rw [hn, nsc_mk, ma, mb, mc, md]; rfl

/-! ### composing whole levels -/

/-- **F — WHOLE LEVELS COMPOSE TO WHOLE LEVELS**, from the classification: the product carries the axes,
so it is a whole level, and dividing out its magnitude lands at the unit level. -/
theorem comp_closed : ∀ s ∈ levelElements, ∀ t ∈ levelElements, comp s t ∈ levelElements := by
  intro s hs t ht
  obtain ⟨τ, -, hmem, -⟩ :=
    normalize_spec (whole_level_of_carries _ (carries_mul (carries_of_mem hs) (carries_of_mem ht)))
  exact hmem

theorem comp_spec {s t : HH} (hs : s ∈ levelElements) (ht : t ∈ levelElements) :
    ∃ τ : ℤ, 0 < τ ∧ nsc τ (comp s t) = s * t :=
  let ⟨τ, hτ, _, h⟩ :=
    normalize_spec (whole_level_of_carries _ (carries_mul (carries_of_mem hs) (carries_of_mem ht)))
  ⟨τ, hτ, h⟩

/-- The composite's turn of an axis is the two turns composed. -/
theorem rotOn_comp {s t : HH} (hs : s ∈ levelElements) (ht : t ∈ levelElements) (v : TrinaryVertex) :
    rotOn (comp s t) (axis v) = rotOn s (rotOn t (axis v)) := by
  obtain ⟨τ, hτ, hq⟩ := comp_spec hs ht
  have hst := carries_mul (carries_of_mem hs) (carries_of_mem ht)
  have hc0 : comp s t ≠ 0 := fun h0 => hst.1 (by rw [← hq, h0, nsc_zero])
  have hττ : τ * τ ≠ 0 := mul_ne_zero hτ.ne' hτ.ne'
  have e := turn_mul_axis (carries_of_mem hs) (carries_of_mem ht) v
  have e' : nsc (τ * τ) (turn (comp s t) (axis v)) =
      nsc (τ * τ) (nsc (normOf (comp s t)) (rotOn s (rotOn t (axis v)))) := by
    rw [← turn_scale, hq, e, nsc_nsc, ← norm_scale, hq]
  exact rotOn_of hc0 (nsc_injective hττ e')


/-- The turn of a composite, on the three axes. -/
def composeTriples (s t : HH) : HH × HH × HH :=
  (rotOn s (rotOn t (axis vD)), rotOn s (rotOn t (axis vS)), rotOn s (rotOn t (axis vB)))

/-- **F — the composed element's turn is the composite of the two turns.** -/
theorem comp_turns : ∀ s ∈ levelElements, ∀ t ∈ levelElements,
    turnTriple (comp s t) = composeTriples s t := by
  intro s hs t ht
  simp only [turnTriple, composeTriples, rotOn_comp hs ht]

/-! ## §2 — two elements per turn -/

theorem turn_eq_of_carries {s : HH} (hs : CarriesTheAxes s) (v : TrinaryVertex) :
    turn s (axis v) = nsc (normOf s) (rotOn s (axis v)) := by
  obtain ⟨w, σ, e⟩ := hs.2 v
  rw [rotOn_of hs.1 e]; exact e

/-- Two elements turning an axis alike: the turn by `conj s * t` scales that axis by both norms. -/
theorem turn_conj_mul_axis {s t : HH} (hs : CarriesTheAxes s) (ht : CarriesTheAxes t) (v : TrinaryVertex)
    (h : rotOn s (axis v) = rotOn t (axis v)) :
    turn (conj s * t) (axis v) = nsc (normOf s * normOf t) (axis v) := by
  have hN : normOf s ≠ 0 := (normOf_pos hs.1).ne'
  apply nsc_injective hN
  rw [turn_conj_mul, ← conj_nsc_mul, turn_eq_of_carries ht, nsc_nsc, ← h, mul_comm, ← nsc_nsc,
    ← turn_eq_of_carries hs, conj_nsc_mul, conj_turn_self]
  simp only [nsc_nsc]
  congr 1; ring

theorem sq_eq_zero_of_add {x y : ℤ} (h : x ^ 2 + y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  constructor
  · exact pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg x, sq_nonneg y])
  · exact pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg x, sq_nonneg y])

/-- **Turning the axes alike forces a real quotient**: `conj s * t` is a real multiple of the unit. -/
theorem quotient_is_real {s t : HH} (hs : CarriesTheAxes s) (ht : CarriesTheAxes t)
    (hD : rotOn s (axis vD) = rotOn t (axis vD)) (hS : rotOn s (axis vS) = rotOn t (axis vS)) :
    conj s * t = mk (conj s * t).re.re 0 0 0 := by
  have eD := turn_conj_mul_axis hs ht vD hD
  have eS := turn_conj_mul_axis hs ht vS hS
  have hN : normOf s * normOf t = normOf (conj s * t) := by rw [normOf_mul, normOf_conj]
  rw [hN] at eD eS
  generalize conj s * t = p at eD eS ⊢
  rw [eq_mk p] at eD eS ⊢
  have hvD : axis vD = mk 0 1 0 0 := axis_D
  have hvS : axis vS = mk 0 0 1 0 := axis_S
  rw [hvD, turn_axis_D, nsc_mk, normOf_mk, mk_ext] at eD
  rw [hvS, turn_axis_S, nsc_mk, normOf_mk, mk_ext] at eS
  obtain ⟨h2, h3⟩ := sq_eq_zero_of_add (x := p.im.re) (y := p.im.im) (by linarith [eD.2.1])
  obtain ⟨h1, -⟩ := sq_eq_zero_of_add (x := p.re.im) (y := p.im.im) (by linarith [eS.2.2.1])
  rw [mk_ext]; exact ⟨rfl, h1, h2, h3⟩

theorem unit_sq {x : ℤ} (h : x ∈ unitCoeffs) : x ^ 2 = if x = 0 then 0 else 1 := by
  rcases mem_unitCoeffs.mp h with rfl | rfl | rfl <;> norm_num

/-- **At the unit level, a real multiple of the other is the other or its negative.** -/
theorem pm_of_scaled {s t : HH} (hs : s ∈ levelElements) (ht : t ∈ levelElements) {r : ℤ}
    (h : nsc (normOf s) t = nsc r s) : t = s ∨ t = -s := by
  obtain ⟨⟨sa, sb, sc, sd⟩, hs0, -⟩ := (mem_levelElements_iff s).mp hs
  obtain ⟨⟨ta, tb, tc, td⟩, ht0, -⟩ := (mem_levelElements_iff t).mp ht
  have hn := normOf_pos hs0
  rw [eq_mk s, eq_mk t] at h ⊢
  rw [eq_mk s, mk_ne_zero_iff] at hs0
  rw [eq_mk t, mk_ne_zero_iff] at ht0
  rw [eq_mk s] at hn
  rw [neg_mk, mk_ext, mk_ext]
  generalize s.re.re = a, s.re.im = b, s.im.re = c, s.im.im = d at *
  generalize t.re.re = e, t.re.im = f, t.im.re = g, t.im.im = k at *
  rw [nsc_mk, nsc_mk, mk_ext, normOf_mk] at h
  rw [normOf_mk] at hn
  set n := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 with hn_def
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hn0 : n ≠ 0 := hn.ne'
  have hr : r ≠ 0 := by
    rintro rfl
    apply ht0
    simp only [zero_mul, mul_eq_zero, hn0, false_or] at h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have z : ∀ {x y : ℤ}, n * x = r * y → (x = 0 ↔ y = 0) := fun {x y} e => by
    constructor
    · intro hx; rw [hx, mul_zero] at e; exact (mul_eq_zero.mp e.symm).resolve_left hr
    · intro hy; rw [hy, mul_zero] at e; exact (mul_eq_zero.mp e).resolve_left hn0
  have sq : ∀ {x y : ℤ}, x ∈ unitCoeffs → y ∈ unitCoeffs → (x = 0 ↔ y = 0) → x ^ 2 = y ^ 2 :=
    fun hx hy hxy => by rw [unit_sq hx, unit_sq hy]; simp only [hxy]
  have hNt : e ^ 2 + f ^ 2 + g ^ 2 + k ^ 2 = n := by
    rw [hn_def, sq ta sa (z h1), sq tb sb (z h2), sq tc sc (z h3), sq td sd (z h4)]
  have hrr : r * r = n * n := by
    have hsum : n * (n * n) = r * r * n := by
      have := congrArg (· ^ 2) h1; have := congrArg (· ^ 2) h2
      have := congrArg (· ^ 2) h3; have := congrArg (· ^ 2) h4
      simp only at *
      nlinarith
    have := mul_right_cancel₀ hn0 (by linarith [hsum] : n * n * n = r * r * n)
    linarith
  rcases mul_self_eq_mul_self_iff.mp hrr with hrn | hrn
  · left
    rw [hrn] at h1 h2 h3 h4
    exact ⟨mul_left_cancel₀ hn0 h1, mul_left_cancel₀ hn0 h2, mul_left_cancel₀ hn0 h3,
      mul_left_cancel₀ hn0 h4⟩
  · right
    rw [hrn] at h1 h2 h3 h4
    refine ⟨mul_left_cancel₀ hn0 (by linarith), mul_left_cancel₀ hn0 (by linarith),
      mul_left_cancel₀ hn0 (by linarith), mul_left_cancel₀ hn0 (by linarith)⟩

theorem turnTriple_neg (s : HH) : turnTriple (-s) = turnTriple s := by
  simp only [turnTriple, rotOn, turn_neg_left, normOf_neg]

/-- **F — TWO ELEMENTS PER TURN.** -/
theorem same_turn_iff : ∀ s ∈ levelElements, ∀ t ∈ levelElements,
    (turnTriple s = turnTriple t ↔ (t = s ∨ t = -s)) := by
  intro s hs t ht
  constructor
  · intro h
    simp only [turnTriple, Prod.mk.injEq] at h
    have hcs := carries_of_mem hs
    have hct := carries_of_mem ht
    have hp := quotient_is_real hcs hct h.1 h.2.1
    have e := mul_conj_mul s t
    rw [hp, mul_real] at e
    exact pm_of_scaled hs ht e.symm
  · rintro (rfl | rfl)
    · rfl
    · exact (turnTriple_neg s).symm

theorem nsc_one (y : HH) : nsc 1 y = y := by
  rw [eq_mk y, nsc_mk, mk_ext]; simp

theorem one_mem : mk 1 0 0 0 ∈ levelElements := by
  rw [mem_levelElements_iff]
  exact ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide⟩

theorem turnTriple_one : turnTriple (mk 1 0 0 0) = (axis vD, axis vS, axis vB) := by
  have h : ∀ y, rotOn (mk 1 0 0 0) y = y := fun y =>
    rotOn_of (by decide) (by rw [turn_one, show normOf (mk 1 0 0 0) = 1 from rfl, nsc_one])
  simp only [turnTriple, h]

/-- **F — the identity turn is given by the real unit and its negative.** -/
theorem identity_turn_iff : ∀ s ∈ levelElements,
    (turnTriple s = (axis vD, axis vS, axis vB) ↔ (s = mk 1 0 0 0 ∨ s = mk (-1) 0 0 0)) := by
  intro s hs
  rw [← turnTriple_one, eq_comm, same_turn_iff _ one_mem s hs]
  rfl

/-! ## §3 — order eight, and the negative over the identity -/

/-- Composing an element with itself `n` times. -/
def cpow (s : HH) : ℕ → HH
  | 0 => mk 1 0 0 0
  | n + 1 => comp s (cpow s n)

/-- **F — `1 + i` HAS ORDER EIGHT**: its powers are `1 + i`, `i`, …, its fourth power is `−1`, and only its
eighth is `1`. -/
theorem one_plus_i_has_order_eight :
    cpow (mk 1 1 0 0) 2 = mk 0 1 0 0 ∧ cpow (mk 1 1 0 0) 4 = mk (-1) 0 0 0 ∧
    cpow (mk 1 1 0 0) 8 = mk 1 0 0 0 ∧ ∀ n ∈ [1, 2, 3, 4, 5, 6, 7], cpow (mk 1 1 0 0) n ≠ mk 1 0 0 0 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- **F — its turn has order four, and its fourth power, `−1`, gives the identity turn.** -/
theorem its_turn_has_order_four :
    turnTriple (cpow (mk 1 1 0 0) 4) = (axis vD, axis vS, axis vB) ∧
    turnTriple (cpow (mk 1 1 0 0) 2) ≠ (axis vD, axis vS, axis vB) ∧
    mk 1 1 0 0 ∈ levelElements ∧ supportSize (mk 1 1 0 0) = 2 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ## §4 — the turns do not commute -/

/-- **F — THE TURNS DO NOT COMMUTE.** -/
theorem the_turns_do_not_commute :
    mk 0 1 0 0 * mk 0 0 1 0 ≠ mk 0 0 1 0 * mk 0 1 0 0 ∧
    composeTriples (mk 1 1 0 0) (mk 1 0 1 0) ≠ composeTriples (mk 1 0 1 0) (mk 1 1 0 0) := by
  refine ⟨by decide, by decide⟩

/-! ## §5 — the single-address and whole-level elements -/

/-- The elements supported on one address or on the whole level. -/
def oddPart : List HH := levelElements.filter (fun s => supportSize s ≠ 2)

/-! ### the odd part, by norms -/

theorem normOf_of_mem {x : HH} (h : x ∈ levelElements) : normOf x = (supportSize x : ℤ) := by
  obtain ⟨⟨ha, hb, hc, hd⟩, -, -⟩ := (mem_levelElements_iff x).mp h
  rw [normOf, unit_sq ha, unit_sq hb, unit_sq hc, unit_sq hd]
  unfold supportSize nz
  split_ifs <;> simp

theorem supportSize_cases {x : HH} (h : x ∈ levelElements) :
    supportSize x = 1 ∨ supportSize x = 2 ∨ supportSize x = 4 := by
  obtain ⟨-, h0, h3⟩ := (mem_levelElements_iff x).mp h
  rw [eq_mk x, mk_ne_zero_iff] at h0
  have := nz_pos h0
  have := nz_le x.re.re x.re.im x.im.re x.im.im
  unfold supportSize at h3 ⊢
  omega

theorem mem_oddPart {x : HH} : x ∈ oddPart ↔ x ∈ levelElements ∧ supportSize x ≠ 2 := by
  unfold oddPart; simp [List.mem_filter]

/-- **F — the odd part is closed**: norms `1` and `4` multiply to `1`, `4` or `16`, and a pair-supported
composite would need its magnitude squared times two to be one of them. -/
theorem odd_closed : ∀ s ∈ oddPart, ∀ t ∈ oddPart, comp s t ∈ oddPart := by
  intro s hs t ht
  obtain ⟨hs, hs2⟩ := mem_oddPart.mp hs
  obtain ⟨ht, ht2⟩ := mem_oddPart.mp ht
  have hc := comp_closed s hs t ht
  refine mem_oddPart.mpr ⟨hc, fun hc2 => ?_⟩
  obtain ⟨τ, hτ, hq⟩ := comp_spec hs ht
  have e := normOf_mul s t
  rw [← hq, norm_scale, normOf_of_mem hc, normOf_of_mem hs, normOf_of_mem ht, hc2] at e
  have hs' := supportSize_cases hs
  have ht' := supportSize_cases ht
  rcases le_or_gt τ 2 with h2 | h2
  · rcases le_or_gt τ 1 with h1 | h1
    · have : τ = 1 := by omega
      subst this
      rcases hs' with h | h | h <;> rcases ht' with h' | h' | h' <;> simp_all <;> omega
    · have : τ = 2 := by omega
      subst this
      rcases hs' with h | h | h <;> rcases ht' with h' | h' | h' <;> simp_all <;> omega
  · have : 9 ≤ τ * τ := by nlinarith
    rcases hs' with h | h | h <;> rcases ht' with h' | h' | h' <;> simp_all <;> nlinarith

/-- **F — they are closed under composition and number twenty-four.** -/
theorem the_odd_part_is_closed :
    (∀ s ∈ oddPart, ∀ t ∈ oddPart, comp s t ∈ oddPart) ∧ oddPart.length = 24 := by
  exact ⟨odd_closed, by decide⟩

/-- **F — and none of them has order eight**: each returns to `1` after four or after six
compositions. -/
theorem no_order_eight_there : ∀ s ∈ oddPart, cpow s 4 = mk 1 0 0 0 ∨ cpow s 6 = mk 1 0 0 0 := by
  decide

/-- **F — while `1 + i` returns after neither.** -/
theorem one_plus_i_is_not_there : cpow (mk 1 1 0 0) 4 ≠ mk 1 0 0 0 ∧ cpow (mk 1 1 0 0) 6 ≠ mk 1 0 0 0 := by
  refine ⟨by decide, by decide⟩

/-! ## §6 — capstone -/

/-- **F (capstone) — the whole levels double-cover the turns.**

(i) Turning by a product is turning by one factor and then the other; whole levels compose to whole
levels, and the composite's turn is the composite of the turns.
(ii) Two whole-level elements give the same turn exactly when they are equal or negatives; the identity
turn is given by `1` and `−1`.
(iii) `1 + i` has order eight; its fourth power is `−1`, over the identity turn; its turn has order four.
(iv) The turns do not commute.
(v) The single-address and whole-level elements form a closed set of twenty-four with no element of order
eight. -/
theorem the_whole_levels_double_cover_the_turns :
    (∀ q r x : HH, turn (q * r) x = turn q (turn r x)) ∧
    (∀ s ∈ levelElements, ∀ t ∈ levelElements, comp s t ∈ levelElements) ∧
    (∀ s ∈ levelElements, ∀ t ∈ levelElements, turnTriple (comp s t) = composeTriples s t) ∧
    (∀ s ∈ levelElements, ∀ t ∈ levelElements, (turnTriple s = turnTriple t ↔ (t = s ∨ t = -s))) ∧
    (cpow (mk 1 1 0 0) 4 = mk (-1) 0 0 0 ∧ cpow (mk 1 1 0 0) 8 = mk 1 0 0 0) ∧
    (composeTriples (mk 1 1 0 0) (mk 1 0 1 0) ≠ composeTriples (mk 1 0 1 0) (mk 1 1 0 0)) ∧
    ((∀ s ∈ oddPart, ∀ t ∈ oddPart, comp s t ∈ oddPart) ∧ oddPart.length = 24) :=
  ⟨turn_mul, comp_closed, comp_turns, same_turn_iff,
   ⟨one_plus_i_has_order_eight.2.1, one_plus_i_has_order_eight.2.2.1⟩,
   the_turns_do_not_commute.2, the_odd_part_is_closed⟩

/-! ## Axiom footprint -/

#print axioms turn_mul
#print axioms comp_closed
#print axioms comp_turns
#print axioms same_turn_iff
#print axioms identity_turn_iff
#print axioms one_plus_i_has_order_eight
#print axioms its_turn_has_order_four
#print axioms the_turns_do_not_commute
#print axioms the_odd_part_is_closed
#print axioms no_order_eight_there
#print axioms one_plus_i_is_not_there
#print axioms the_whole_levels_double_cover_the_turns

end RET.Convergence.TheWholeLevelsDoubleCoverTheTurns
