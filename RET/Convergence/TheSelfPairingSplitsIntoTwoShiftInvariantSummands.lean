/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheSelfPairingSplitsIntoTwoShiftInvariantSummands — the shift of the three positions fixes no line of
  the plane perpendicular to the axis, and the only line it fixes is the axis; the self-pairing of a
  reading is the axis summand `(Σ f)²/3` plus the plane summand `2 N(f)/3`, which on a pair reading are
  `3s²` and `(3/2) r²` at every phase; the plane summand is the sum of the two non-constant characters'
  summands, which the exchange of two positions swaps; equal axis and plane summands is `(r/s)² = 2`,
  which is the vanishing of the central part of the square of the reading times the axis; equal summands
  of the three characters is `(r/s)² = 4`

## §1 — the lines the shift fixes

If `v (a + 1) = λ v a` for every position and `Σ v = 0`, then `v = 0`
(`the_shift_fixes_no_line_of_the_plane`): `1 + λ + λ² > 0`. If `v (a + 1) = λ v a` for every position and
`v ≠ 0`, then `λ = 1` and `v` is constant (`the_only_line_the_shift_fixes_is_the_axis`). So the
shift-invariant orthogonal splitting of the readings into lines and planes is the axis and its
perpendicular plane.

## §2 — the two summands

For every reading, `Σ f² = (Σ f)²/3 + 2 N(f)/3`, with `N = EachNativeReadingOfThePositionsKeepsTwoAlike.eis`
(`the_self_pairing_splits`), and the carried reading pairs with itself to `Σ f²`
(`TheThreePositionReadingIsASingletAndARotatingPair.carried_self_pairing`). On `pairReading s r δ` the
axis summand is `3s²` and the plane summand `(3/2) r²`, for every `δ` (`the_summands_of_a_pair_reading`).

## §3 — the characters

With `exch` the three-position exchange of `EachNativeReadingOfThePositionsKeepsTwoAlike`,
`|exch f 0|² = (Σ f)²/3` and `|exch f 1|² = |exch f 2|² = N(f)/3` (`the_character_summands`), so the plane
summand is `|exch f 1|² + |exch f 2|²`. Exchanging positions `1` and `2` swaps `exch f 1` and `exch f 2`
and keeps `exch f 0` (`the_exchange_swaps_the_two_characters`).

## §4 — the balances

For `Σ f ≠ 0`:

  * the axis summand equals the plane summand exactly when `ampSq f = 2`
    (`equal_invariant_summands_iff`);
  * `ampSq f = 2` exactly when the central part of `(carryTriple f · axis)²` vanishes
    (`ratio_two_iff_the_square_against_the_axis_is_pure`), that central part being
    `2 (Σ f)² − 3 Σ f²` (`the_square_against_the_axis`);
  * the three characters' summands are equal exactly when `ampSq f = 4`
    (`equal_character_summands_iff`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.EachNativeReadingOfThePositionsKeepsTwoAlike

namespace RET.Convergence.TheSelfPairingSplitsIntoTwoShiftInvariantSummands

open Real
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
open RET.Convergence.ThePositionsAreTheAnticommutingUnits (pureQ conj_CD conjR)
open RET.Convergence.TheThreePositionReadingIsASingletAndARotatingPair
  (pairReading pair_sums carryTriple axis carried_self_pairing)
open RET.Convergence.EachNativeReadingOfThePositionsKeepsTwoAlike
  (ampSq eis ampSq_eq_eis exch exch_zero exch_one exch_two)

/-! ## §1 — the lines the shift fixes -/

theorem shift_relations (v : Fin 3 → ℝ) (l : ℝ) (h : ∀ a : Fin 3, v (a + 1) = l * v a) :
    v 1 = l * v 0 ∧ v 2 = l * v 1 ∧ v 0 = l * v 2 :=
  ⟨h 0, h 1, h 2⟩

/-- **F — THE SHIFT FIXES NO LINE OF THE PLANE PERPENDICULAR TO THE AXIS.** -/
theorem the_shift_fixes_no_line_of_the_plane (v : Fin 3 → ℝ) (hv : v 0 + v 1 + v 2 = 0) (l : ℝ)
    (h : ∀ a : Fin 3, v (a + 1) = l * v a) : v = 0 := by
  obtain ⟨h0, h1, h2⟩ := shift_relations v l h
  have hq : v 0 * (1 + l + l ^ 2) = 0 := by
    rw [h1, h0] at hv; linear_combination hv
  have hpos : 0 < 1 + l + l ^ 2 := by nlinarith [sq_nonneg (l + 1 / 2)]
  have hv0 : v 0 = 0 := (mul_eq_zero.mp hq).resolve_right hpos.ne'
  have hv1 : v 1 = 0 := by rw [h0, hv0, mul_zero]
  have hv2 : v 2 = 0 := by rw [h1, hv1, mul_zero]
  funext a
  fin_cases a
  · exact hv0
  · exact hv1
  · exact hv2

/-- **F — THE ONLY LINE THE SHIFT FIXES IS THE AXIS.** -/
theorem the_only_line_the_shift_fixes_is_the_axis (v : Fin 3 → ℝ) (hv : v ≠ 0) (l : ℝ)
    (h : ∀ a : Fin 3, v (a + 1) = l * v a) : l = 1 ∧ v 1 = v 0 ∧ v 2 = v 0 := by
  obtain ⟨h0, h1, h2⟩ := shift_relations v l h
  have hv0 : v 0 ≠ 0 := by
    intro h00
    apply hv
    funext a
    fin_cases a
    · exact h00
    · show v 1 = 0; rw [h0, h00, mul_zero]
    · show v 2 = 0; rw [h1, h0, h00]; ring
  have hc : v 0 * (l ^ 3 - 1) = 0 := by
    rw [h1, h0] at h2; linear_combination -h2
  have hl3 : l ^ 3 - 1 = 0 := (mul_eq_zero.mp hc).resolve_left hv0
  have hl : l = 1 := by
    have hpos : 0 < l ^ 2 + l + 1 := by nlinarith [sq_nonneg (l + 1 / 2)]
    have : (l - 1) * (l ^ 2 + l + 1) = 0 := by linear_combination hl3
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · linarith
  subst hl
  refine ⟨rfl, by rw [h0, one_mul], by rw [h1, h0, one_mul, one_mul]⟩

/-! ## §2 — the two summands -/

/-- **F — THE SELF-PAIRING SPLITS INTO THE AXIS SUMMAND AND THE PLANE SUMMAND.** -/
theorem the_self_pairing_splits (f : Fin 3 → ℝ) :
    f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 = (f 0 + f 1 + f 2) ^ 2 / 3 + 2 * eis f / 3 := by
  unfold eis; ring

/-- **F — on a pair reading the axis summand is `3s²` and the plane summand `(3/2) r²`, at every
phase.** -/
theorem the_summands_of_a_pair_reading (s r δ : ℝ) :
    (pairReading s r δ 0 + pairReading s r δ 1 + pairReading s r δ 2) ^ 2 / 3 = 3 * s ^ 2 ∧
    2 * eis (pairReading s r δ) / 3 = 3 / 2 * r ^ 2 := by
  have h1 := (pair_sums s r δ).1
  have h2 := (pair_sums s r δ).2
  have hs := the_self_pairing_splits (pairReading s r δ)
  constructor
  · rw [h1]; ring
  · rw [h1, h2] at hs; linarith

/-! ## §3 — the characters -/

theorem sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- **F — THE CHARACTER SUMMANDS.** `|exch f 0|² = (Σ f)²/3` and `|exch f 1|² = |exch f 2|² = N(f)/3`. -/
theorem the_character_summands (f : Fin 3 → ℝ) :
    Complex.normSq (exch f 0) = (f 0 + f 1 + f 2) ^ 2 / 3 ∧
    Complex.normSq (exch f 1) = eis f / 3 ∧ Complex.normSq (exch f 2) = eis f / 3 := by
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have h3sq := sqrt3_sq
  refine ⟨?_, ?_, ?_⟩
  · rw [exch_zero, Complex.normSq_mk]
    field_simp
    rw [h3sq]; ring
  · rw [exch_one, Complex.normSq_mk]
    unfold eis
    field_simp
    rw [h3sq]; ring
  · rw [exch_two, Complex.normSq_mk]
    unfold eis
    field_simp
    rw [h3sq]; ring

/-- **F — the plane summand is the sum of the two non-constant characters' summands.** -/
theorem the_plane_summand_is_the_two_characters (f : Fin 3 → ℝ) :
    2 * eis f / 3 = Complex.normSq (exch f 1) + Complex.normSq (exch f 2) := by
  rw [(the_character_summands f).2.1, (the_character_summands f).2.2]; ring

/-- **F — THE EXCHANGE OF TWO POSITIONS SWAPS THE TWO NON-CONSTANT CHARACTERS.** -/
theorem the_exchange_swaps_the_two_characters (f : Fin 3 → ℝ) :
    exch (f ∘ Equiv.swap 1 2) 0 = exch f 0 ∧ exch (f ∘ Equiv.swap 1 2) 1 = exch f 2 ∧
      exch (f ∘ Equiv.swap 1 2) 2 = exch f 1 := by
  have e0 : (f ∘ Equiv.swap 1 2) 0 = f 0 := by simp [Function.comp, Equiv.swap_apply_def]
  have e1 : (f ∘ Equiv.swap 1 2) 1 = f 2 := by simp [Function.comp]
  have e2 : (f ∘ Equiv.swap 1 2) 2 = f 1 := by simp [Function.comp]
  refine ⟨?_, ?_, ?_⟩
  · rw [exch_zero, exch_zero, e0, e1, e2]
    apply Complex.ext <;> ring
  · rw [exch_one, exch_two, e0, e1, e2]
    apply Complex.ext <;> ring
  · rw [exch_two, exch_one, e0, e1, e2]
    apply Complex.ext <;> ring

/-! ## §4 — the balances -/

/-- **F — EQUAL AXIS AND PLANE SUMMANDS IS `ampSq = 2`.** -/
theorem equal_invariant_summands_iff (f : Fin 3 → ℝ) (hS : f 0 + f 1 + f 2 ≠ 0) :
    (f 0 + f 1 + f 2) ^ 2 / 3 = 2 * eis f / 3 ↔ ampSq f = 2 := by
  have he := ampSq_eq_eis f hS
  have hS2 : (f 0 + f 1 + f 2) ^ 2 ≠ 0 := pow_ne_zero 2 hS
  constructor
  · intro h
    have : ampSq f * (f 0 + f 1 + f 2) ^ 2 = 2 * (f 0 + f 1 + f 2) ^ 2 := by
      rw [he]; linarith
    exact mul_right_cancel₀ hS2 this
  · intro h
    rw [h] at he; linarith

/-- **F — THE CENTRAL PART OF THE SQUARE OF THE READING TIMES THE AXIS IS `2 (Σ f)² − 3 Σ f²`.** -/
theorem the_square_against_the_axis (f : Fin 3 → ℝ) :
    ((carryTriple f * axis) * (carryTriple f * axis)).re.re =
      2 * (f 0 + f 1 + f 2) ^ 2 - 3 * (f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2) := by
  simp only [carryTriple, axis, pureQ, re_mul, im_mul, conj_CD, conjR, sub_eq_add_neg,
    re_neg, im_neg, re_add, im_add]
  ring

/-- **F — `ampSq = 2` EXACTLY WHEN THE SQUARE OF THE READING TIMES THE AXIS HAS NO CENTRAL PART.** -/
theorem ratio_two_iff_the_square_against_the_axis_is_pure (f : Fin 3 → ℝ)
    (hS : f 0 + f 1 + f 2 ≠ 0) :
    ampSq f = 2 ↔ ((carryTriple f * axis) * (carryTriple f * axis)).re.re = 0 := by
  rw [the_square_against_the_axis, ← equal_invariant_summands_iff f hS]
  unfold eis
  constructor <;> intro h <;> linarith

/-- **F — EQUAL SUMMANDS OF THE THREE CHARACTERS IS `ampSq = 4`.** -/
theorem equal_character_summands_iff (f : Fin 3 → ℝ) (hS : f 0 + f 1 + f 2 ≠ 0) :
    Complex.normSq (exch f 0) = Complex.normSq (exch f 1) ↔ ampSq f = 4 := by
  rw [(the_character_summands f).1, (the_character_summands f).2.1]
  have he := ampSq_eq_eis f hS
  have hS2 : (f 0 + f 1 + f 2) ^ 2 ≠ 0 := pow_ne_zero 2 hS
  constructor
  · intro h
    have : ampSq f * (f 0 + f 1 + f 2) ^ 2 = 4 * (f 0 + f 1 + f 2) ^ 2 := by
      rw [he]; linarith
    exact mul_right_cancel₀ hS2 this
  · intro h
    rw [h] at he; linarith

/-! ## §5 — capstone -/

/-- **F (capstone) — the self-pairing splits into two shift-invariant summands.**

(i) The shift of the three positions fixes no line of the plane `Σ v = 0`, and every line it fixes is
the axis.
(ii) The self-pairing is the axis summand `(Σ f)²/3` plus the plane summand `2 N(f)/3`; on a pair reading
these are `3s²` and `(3/2) r²` at every phase.
(iii) The plane summand is the sum of the two non-constant characters' summands, and the exchange of
two positions swaps those characters.
(iv) For `Σ f ≠ 0`: equal axis and plane summands is `ampSq f = 2`, which is the vanishing of the
central part of `(carryTriple f · axis)²`; equal summands of the three characters is `ampSq f = 4`. -/
theorem the_self_pairing_splits_into_two_shift_invariant_summands :
    (∀ v : Fin 3 → ℝ, v 0 + v 1 + v 2 = 0 → ∀ l : ℝ, (∀ a : Fin 3, v (a + 1) = l * v a) → v = 0) ∧
    (∀ v : Fin 3 → ℝ, v ≠ 0 → ∀ l : ℝ, (∀ a : Fin 3, v (a + 1) = l * v a) →
      l = 1 ∧ v 1 = v 0 ∧ v 2 = v 0) ∧
    (∀ f : Fin 3 → ℝ, f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 = (f 0 + f 1 + f 2) ^ 2 / 3 + 2 * eis f / 3) ∧
    (∀ s r δ : ℝ,
      (pairReading s r δ 0 + pairReading s r δ 1 + pairReading s r δ 2) ^ 2 / 3 = 3 * s ^ 2 ∧
      2 * eis (pairReading s r δ) / 3 = 3 / 2 * r ^ 2) ∧
    (∀ f : Fin 3 → ℝ, 2 * eis f / 3 = Complex.normSq (exch f 1) + Complex.normSq (exch f 2)) ∧
    (∀ f : Fin 3 → ℝ, exch (f ∘ Equiv.swap 1 2) 1 = exch f 2 ∧ exch (f ∘ Equiv.swap 1 2) 2 = exch f 1) ∧
    (∀ f : Fin 3 → ℝ, f 0 + f 1 + f 2 ≠ 0 →
      ((f 0 + f 1 + f 2) ^ 2 / 3 = 2 * eis f / 3 ↔ ampSq f = 2) ∧
      (ampSq f = 2 ↔ ((carryTriple f * axis) * (carryTriple f * axis)).re.re = 0) ∧
      (Complex.normSq (exch f 0) = Complex.normSq (exch f 1) ↔ ampSq f = 4)) :=
  ⟨the_shift_fixes_no_line_of_the_plane, the_only_line_the_shift_fixes_is_the_axis,
   the_self_pairing_splits, the_summands_of_a_pair_reading, the_plane_summand_is_the_two_characters,
   fun f => ⟨(the_exchange_swaps_the_two_characters f).2.1, (the_exchange_swaps_the_two_characters f).2.2⟩,
   fun f hS => ⟨equal_invariant_summands_iff f hS,
     ratio_two_iff_the_square_against_the_axis_is_pure f hS, equal_character_summands_iff f hS⟩⟩

/-! ## Axiom footprint -/

#print axioms the_shift_fixes_no_line_of_the_plane
#print axioms the_only_line_the_shift_fixes_is_the_axis
#print axioms the_self_pairing_splits
#print axioms the_summands_of_a_pair_reading
#print axioms the_character_summands
#print axioms the_plane_summand_is_the_two_characters
#print axioms the_exchange_swaps_the_two_characters
#print axioms equal_invariant_summands_iff
#print axioms the_square_against_the_axis
#print axioms ratio_two_iff_the_square_against_the_axis_is_pure
#print axioms equal_character_summands_iff
#print axioms the_self_pairing_splits_into_two_shift_invariant_summands

end RET.Convergence.TheSelfPairingSplitsIntoTwoShiftInvariantSummands
