/-
Copyright (c) 2026 RET program. GPL-3.0.

# EntireOfOrderLessThanOneIsAProduct — an entire function of order less than one is a constant
  times a power of `w` times the product of `1 − w/wₖ` over its nonzero zeros

For entire `G`, not identically zero, with `‖G w‖ ≤ A · e^{B ‖w‖^σ}` for some `σ < 1`:

  > `∑ₖ 1/|wₖ| < ∞`, `∏ₖ (1 − w/wₖ)` converges locally uniformly on `ℂ`, and
  > `G w = c · w^m · ∏ₖ (1 − w/wₖ)` with `c ≠ 0`, `m` the order of `G` at `0`

(`entire_of_order_lt_one_is_a_product`). The nonzero zeros are indexed with multiplicity by
`zeroIndex G`: pairs `(u, k)` with `u ≠ 0` and `k < analyticOrderNatAt G u`. Mathlib-only.

## §1 — the growth bound, normalized

The hypothesis is brought to `1 ≤ A`, `0 ≤ B`, `0 < σ < 1` (`growth_normalize`).

## §2 — orders, and dividing out finitely many zeros

Every order of `G` is finite (`order_ne_top`). A zero `u` of an entire `F` splits off as
`F w = (w − u) · dslope F u w` (`exists_mul_sub`), and any multiset of points whose counts are
bounded by the orders of `G` splits off with the orders of the cofactor reduced by the counts
(`exists_factor_multiset`).

## §3 — the zeros in a disk, with multiplicity

The members of `zeroIndex G` of norm at most `R` form a finite set (`finite_zerosIn`, `zerosIn`); at a
nonzero point `v` with `‖v‖ ≤ R` there are exactly `analyticOrderNatAt G v` of them
(`card_fiber_zerosIn`), and a finset of them inside a compact `U` has at most as many members as the
divisor of `G` on `U` sums to (`card_le_finsum_divisor`).

## §4 — finitely many zeros factor out

For every `R`, `G w = w^m · ∏_{‖wₖ‖ ≤ R} (1 − w/wₖ) · K_R w` with `K_R` entire and zero-free on
`closedBall 0 R` (`finite_factorization`).

## §5 — Jensen: the zeros of norm at most `ρ` number `O(ρ^σ)`

From Mathlib's `AnalyticOnNhd.sum_divisor_le`, centred at a point where `G ≠ 0` (`zero_count`).

## §6 — the reciprocal moduli of the zeros are summable

Summing over dyadic shells `2^{j−1} ≤ ‖wₖ‖ < 2^j` against the count of §5 gives a geometric series in
`2^{σ−1}` (`dyadic_shell`, `summable_inv_point`).

## §7 — the product converges locally uniformly

From Mathlib's `Summable.hasProdUniformlyOn_one_add` on each compact set
(`hasProdLocallyUniformlyOn_zeros`).

## §8 — a zero-free function on a disk is an exponential there

A primitive of `h'/h` on `ball 0 R` (Mathlib's `DifferentiableOn.isExactOn_ball`) gives `h = exp g`
there with `g 0 = 0` (`exists_log_on_ball`).

## §9 — Borel–Carathéodory: a family with sub-linear log-growth tends to `1`

If `h_R` is entire, `h_R 0 = 1`, zero-free on `ball 0 R`, and, for `R ≥ 1`, `‖h_R‖ ≤ e^{C + D R^σ}`
there with `C, D ≥ 0` and `σ < 1`, then `h_R w → 1` as `R → ∞` for every `w` (`tendsto_one_of_log_bound`), by Mathlib's
`Complex.borelCaratheodory_zero` applied to `g_R` of §8.

## §10 — the factorization

On `‖z‖ = 2R` every factor `1 − z/wₖ` with `‖wₖ‖ ≤ R` has norm at least `1` (`factor_bound`), so the
maximum modulus principle bounds `K_R` on `closedBall 0 (2R)` by the growth of `G`; `K_R 0` does not
depend on `R`, so `K_R / K_R 0` satisfies §9, and letting `R → ∞` in §4 gives the factorization.

0-sorry, standard trio, no `native_decide`.
-/

import Mathlib

namespace RET.Convergence.EntireOfOrderLessThanOneIsAProduct

open Complex Filter Topology Set Metric

/-- For entire `G` not identically zero, the nonzero zeros of `G` repeated by multiplicity: a pair
`(u, k)` with `u ≠ 0` and `k < analyticOrderNatAt G u`. Outside that case it is empty (Mathlib's
order is `0` off analyticity and `⊤` for the zero function, whose `toNat` is `0`). -/
def zeroIndex (G : ℂ → ℂ) : Type :=
  {p : ℂ × ℕ // p.1 ≠ 0 ∧ p.2 < analyticOrderNatAt G p.1}

/-- The zero that a member of `zeroIndex G` names. -/
def zeroIndex.point {G : ℂ → ℂ} (i : zeroIndex G) : ℂ := i.1.1

theorem zeroIndex.point_ne_zero {G : ℂ → ℂ} (i : zeroIndex G) : i.point ≠ 0 := i.2.1

/-! ## §1 — the growth bound, normalized -/

theorem growth_normalize {G : ℂ → ℂ} (hG : Differentiable ℂ G) {σ A B : ℝ} (hσ : σ < 1)
    (hgrowth : ∀ w : ℂ, ‖G w‖ ≤ A * Real.exp (B * ‖w‖ ^ σ)) :
    ∃ A' B' σ' : ℝ, 1 ≤ A' ∧ 0 ≤ B' ∧ 0 < σ' ∧ σ' < 1 ∧
      ∀ w : ℂ, ‖G w‖ ≤ A' * Real.exp (B' * ‖w‖ ^ σ') := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hG.continuous.continuousOn
  refine ⟨max (max M₀ |A|) 1, |B|, max σ (1 / 2), le_max_right _ _, abs_nonneg _,
    lt_max_of_lt_right (by norm_num), max_lt hσ (by norm_num), fun w => ?_⟩
  have hE : 1 ≤ Real.exp (|B| * ‖w‖ ^ max σ (1 / 2)) := Real.one_le_exp (by positivity)
  have hA0 : 0 ≤ max (max M₀ |A|) 1 := le_trans zero_le_one (le_max_right _ _)
  rcases le_or_gt ‖w‖ 1 with hw | hw
  · have h1 : ‖G w‖ ≤ M₀ := by
      have := hM₀ w (by simpa using hw)
      simpa using this
    calc ‖G w‖ ≤ M₀ := h1
      _ ≤ max (max M₀ |A|) 1 := le_trans (le_max_left _ _) (le_max_left _ _)
      _ ≤ max (max M₀ |A|) 1 * Real.exp (|B| * ‖w‖ ^ max σ (1 / 2)) := le_mul_of_one_le_right hA0 hE
  · have hexp : B * ‖w‖ ^ σ ≤ |B| * ‖w‖ ^ max σ (1 / 2) := by
      calc B * ‖w‖ ^ σ ≤ |B| * ‖w‖ ^ σ :=
            mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)
        _ ≤ |B| * ‖w‖ ^ max σ (1 / 2) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hw.le (le_max_left _ _)) (abs_nonneg _)
    calc ‖G w‖ ≤ A * Real.exp (B * ‖w‖ ^ σ) := hgrowth w
      _ ≤ |A| * Real.exp (B * ‖w‖ ^ σ) :=
          mul_le_mul_of_nonneg_right (le_abs_self A) (Real.exp_pos _).le
      _ ≤ max (max M₀ |A|) 1 * Real.exp (|B| * ‖w‖ ^ max σ (1 / 2)) :=
          mul_le_mul (le_trans (le_max_right _ _) (le_max_left _ _))
            (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le hA0

/-! ## §2 — orders, and dividing out finitely many zeros -/

theorem order_ne_top {G : ℂ → ℂ} (hG : Differentiable ℂ G) (hne : ∃ w, G w ≠ 0) (v : ℂ) :
    analyticOrderAt G v ≠ ⊤ := by
  rw [Ne, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero v (fun z => hG.analyticAt z)]
  rintro rfl
  obtain ⟨w, hw⟩ := hne
  exact hw rfl

theorem exists_mul_sub {F : ℂ → ℂ} (hF : Differentiable ℂ F) {u : ℂ} (hu : F u = 0) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ w, F w = (w - u) * H w := by
  refine ⟨dslope F u, ?_, fun w => ?_⟩
  · have := (differentiableOn_dslope (s := univ) (c := u) univ_mem).mpr hF.differentiableOn
    exact differentiableOn_univ.mp this
  · have := sub_smul_dslope F u w
    rw [hu, sub_zero, smul_eq_mul] at this
    exact this.symm

theorem order_sub_const (u v : ℂ) :
    analyticOrderAt (fun w => w - u) v = if v = u then 1 else 0 := by
  by_cases h : v = u
  · subst h
    have := analyticOrderAt_centeredMonomial (z₀ := v) (n := 1)
    simpa using this
  · rw [if_neg h, analyticOrderAt_eq_zero]
    right
    simpa [sub_eq_zero] using h

theorem exists_factor_multiset {G : ℂ → ℂ} (hG : Differentiable ℂ G) :
    ∀ L : Multiset ℂ, (∀ v, (L.count v : ℕ∞) ≤ analyticOrderAt G v) →
      ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ w, G w = (L.map (fun u => w - u)).prod * H w) ∧
        ∀ v, analyticOrderAt H v + L.count v = analyticOrderAt G v := by
  intro L
  induction L using Multiset.induction_on with
  | empty => intro _; exact ⟨G, hG, by simp, by simp⟩
  | cons u L ih =>
    intro hc
    obtain ⟨H', hH', hfac, hord⟩ := ih (fun v => le_trans
      (by exact_mod_cast Multiset.count_le_count_cons v u L) (hc v))
    have h1 : analyticOrderAt H' u ≠ 0 := by
      intro h0
      have e := hord u
      rw [h0, zero_add] at e
      have c := hc u
      rw [Multiset.count_cons_self, ← e] at c
      norm_cast at c
      omega
    have hu : H' u = 0 := apply_eq_zero_of_analyticOrderAt_ne_zero h1
    obtain ⟨H, hH, hdiv⟩ := exists_mul_sub hH' hu
    refine ⟨H, hH, fun w => ?_, fun v => ?_⟩
    · rw [hfac w, hdiv w, Multiset.map_cons, Multiset.prod_cons]; ring
    · have hmul : H' = (fun w => w - u) * H := funext hdiv
      have e := hord v
      rw [hmul, analyticOrderAt_mul (by fun_prop) (hH.analyticAt v), order_sub_const] at e
      rw [Multiset.count_cons, ← e]
      split_ifs <;> push_cast <;> ring

/-! ## §3 — the zeros in a disk, with multiplicity -/

section Zeros

variable {G : ℂ → ℂ}

theorem divisor_eq_order (hG : Differentiable ℂ G) (hne : ∃ w, G w ≠ 0) {U : Set ℂ} {u : ℂ}
    (hu : u ∈ U) : MeromorphicOn.divisor G U u = (analyticOrderNatAt G u : ℤ) := by
  have hA : AnalyticOnNhd ℂ G U := fun z _ => hG.analyticAt z
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hA hu]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (order_ne_top hG hne u)
  rw [← hn, analyticOrderNatAt, ← hn]
  simp

theorem order_pos_of_index (i : zeroIndex G) : 0 < analyticOrderNatAt G i.point :=
  lt_of_le_of_lt (Nat.zero_le _) i.2.2

theorem card_fiber_le (s : Finset (zeroIndex G)) (u : ℂ) :
    (s.filter (fun i => i.point = u)).card ≤ analyticOrderNatAt G u := by
  have := Finset.card_le_card_of_injOn (fun i : zeroIndex G => i.1.2)
    (t := Finset.range (analyticOrderNatAt G u)) (s := s.filter (fun i => i.point = u))
    (fun i hi => by
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hi
      simp only [Finset.coe_range, Set.mem_Iio]
      rw [← hi.2]; exact i.2.2)
    (fun i hi j hj hij => by
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hi hj
      apply Subtype.ext
      apply Prod.ext
      · exact hi.2.trans hj.2.symm
      · exact hij)
  simpa using this

/-- The index set of the zeros of norm at most `R` is finite. -/
theorem finite_zerosIn (hG : Differentiable ℂ G) (hne : ∃ w, G w ≠ 0) (R : ℝ) :
    {i : zeroIndex G | ‖i.point‖ ≤ R}.Finite := by
  set D := MeromorphicOn.divisor G (closedBall (0 : ℂ) R)
  have hD : D.support.Finite := D.finiteSupport (isCompact_closedBall _ _)
  have hT : (⋃ u ∈ D.support, ({u} ×ˢ Set.Iio (analyticOrderNatAt G u))).Finite :=
    hD.biUnion fun u _ => (Set.finite_singleton u).prod (Set.finite_Iio _)
  refine Set.Finite.of_finite_image (f := fun i : zeroIndex G => i.1) (hT.subset ?_)
    (Subtype.val_injective.injOn)
  rintro _ ⟨i, hi, rfl⟩
  simp only [Set.mem_setOf_eq] at hi
  have hmem : i.point ∈ closedBall (0 : ℂ) R := by simpa using hi
  refine Set.mem_biUnion (x := i.point) ?_ ?_
  · rw [Function.mem_support, divisor_eq_order hG hne hmem]
    exact_mod_cast (order_pos_of_index i).ne'
  · exact ⟨rfl, i.2.2⟩

/-- The finset of zeros of norm at most `R`. -/
noncomputable def zerosIn (hG : Differentiable ℂ G) (hne : ∃ w, G w ≠ 0) (R : ℝ) :
    Finset (zeroIndex G) :=
  (finite_zerosIn hG hne R).toFinset

theorem mem_zerosIn (hG : Differentiable ℂ G) (hne : ∃ w, G w ≠ 0) {R : ℝ} {i : zeroIndex G} :
    i ∈ zerosIn hG hne R ↔ ‖i.point‖ ≤ R := by
  simp [zerosIn]

theorem card_fiber_zerosIn (hG : Differentiable ℂ G) (hne : ∃ w, G w ≠ 0) {R : ℝ} {v : ℂ}
    (hv0 : v ≠ 0) (hvR : ‖v‖ ≤ R) :
    ((zerosIn hG hne R).filter (fun i => i.point = v)).card = analyticOrderNatAt G v := by
  refine le_antisymm (card_fiber_le _ _) ?_
  have := Finset.card_le_card_of_injOn
    (fun k : {k // k ∈ Finset.range (analyticOrderNatAt G v)} =>
        (⟨(v, k.1), hv0, Finset.mem_range.mp k.2⟩ : zeroIndex G))
    (s := (Finset.range (analyticOrderNatAt G v)).attach)
    (t := (zerosIn hG hne R).filter (fun i => i.point = v))
    (fun k _ => by
      simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_zerosIn]
      exact ⟨hvR, rfl⟩)
    (fun k _ l _ hkl => by
      have := congrArg (fun i : zeroIndex G => i.1.2) hkl
      exact Subtype.ext this)
  simpa using this

/-- Counting: a finset of zeros lying in a compact `U` has at most as many members as the divisor
of `G` on `U` sums to. -/
theorem card_le_finsum_divisor (hG : Differentiable ℂ G) (hne : ∃ w, G w ≠ 0)
    (s : Finset (zeroIndex G)) {U : Set ℂ} (hU : IsCompact U)
    (hs : ∀ i ∈ s, i.point ∈ U) :
    (s.card : ℝ) ≤ ∑ᶠ u, (MeromorphicOn.divisor G U u : ℝ) := by
  classical
  set D := MeromorphicOn.divisor G U
  have hD : D.support.Finite := D.finiteSupport hU
  set T := s.image (fun i => i.point)
  have hsupp : Function.support (fun u => (D u : ℝ)) ⊆ ↑(T ∪ hD.toFinset) := by
    intro u hu
    simp only [Function.mem_support, ne_eq, Int.cast_eq_zero] at hu
    simp [hu]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hDnn : ∀ u, (0 : ℝ) ≤ D u := fun u => by
    have := (MeromorphicOn.AnalyticOnNhd.divisor_nonneg (f := G) (U := U) (fun z _ => hG.analyticAt z)) u
    exact_mod_cast this
  calc (s.card : ℝ) = ∑ u ∈ T, ((s.filter (fun i => i.point = u)).card : ℝ) := by
        rw [Finset.card_eq_sum_card_image (fun i => i.point) s]; push_cast; rfl
    _ ≤ ∑ u ∈ T, (D u : ℝ) := by
        apply Finset.sum_le_sum
        intro u hu
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
        rw [divisor_eq_order hG hne (hs i hi)]
        exact_mod_cast card_fiber_le s _
    _ ≤ ∑ u ∈ T ∪ hD.toFinset, (D u : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun u _ _ => hDnn u)

end Zeros

/-! ## §4 — finitely many zeros factor out -/

theorem finite_factorization {G : ℂ → ℂ} (hG : Differentiable ℂ G) (hne : ∃ w, G w ≠ 0) (R : ℝ) :
    ∃ K : ℂ → ℂ, Differentiable ℂ K ∧ (∀ w ∈ closedBall (0 : ℂ) R, K w ≠ 0) ∧
      ∀ w, G w = w ^ analyticOrderNatAt G 0 *
        (∏ i ∈ zerosIn hG hne R, (1 - w / i.point)) * K w := by
  classical
  set s := zerosIn hG hne R
  set m := analyticOrderNatAt G 0
  set L : Multiset ℂ := Multiset.replicate m 0 + s.val.map (fun i => i.point)
  have hm : (m : ℕ∞) = analyticOrderAt G 0 := ENat.coe_toNat (order_ne_top hG hne 0)
  have hcount : ∀ v, L.count v =
      (if v = 0 then m else 0) + (s.filter (fun i => i.point = v)).card := by
    intro v
    have h1 : Multiset.count v (Multiset.replicate m (0 : ℂ)) = if v = 0 then m else 0 := by
      rw [Multiset.count_replicate]
      by_cases hv : v = 0
      · rw [if_pos hv.symm, if_pos hv]
      · rw [if_neg (Ne.symm hv), if_neg hv]
    have h2 : Multiset.count v (s.val.map (fun i => i.point)) =
        (s.filter (fun i => i.point = v)).card := by
      rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
      congr 1
      exact Multiset.filter_congr (fun i _ => eq_comm)
    show Multiset.count v (Multiset.replicate m 0 + s.val.map (fun i => i.point)) = _
    rw [Multiset.count_add, h1, h2]
  have hfib0 : (s.filter (fun i => i.point = 0)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i _ => i.point_ne_zero
  have hle : ∀ v, (L.count v : ℕ∞) ≤ analyticOrderAt G v := by
    intro v
    rw [hcount v]
    by_cases hv : v = 0
    · subst hv; rw [if_pos rfl, hfib0, add_zero, hm]
    · rw [if_neg hv, zero_add, ← ENat.coe_toNat (order_ne_top hG hne v)]
      exact_mod_cast card_fiber_le s v
  obtain ⟨H, hH, hfac, hord⟩ := exists_factor_multiset hG L hle
  refine ⟨fun w => (∏ i ∈ s, (-i.point)) * H w, (differentiable_const _).mul hH, ?_, ?_⟩
  · intro w hw
    have hw' : ‖w‖ ≤ R := by simpa using hw
    have hcw : (L.count w : ℕ∞) = analyticOrderAt G w := by
      rw [hcount w]
      by_cases hv : w = 0
      · subst hv; rw [if_pos rfl, hfib0, add_zero, hm]
      · rw [if_neg hv, zero_add, card_fiber_zerosIn hG hne hv hw']
        exact ENat.coe_toNat (order_ne_top hG hne w)
    have h0 : analyticOrderAt H w = 0 := by
      have e := hord w
      rw [← hcw] at e
      have hfinite : (L.count w : ℕ∞) ≠ ⊤ := ENat.coe_ne_top _
      clear hfinite
      revert e
      generalize analyticOrderAt H w = a
      induction a using ENat.recTopCoe with
      | top => intro e; simp at e
      | coe n => intro e; norm_cast at e ⊢; omega
    have hHw : H w ≠ 0 := by
      rcases analyticOrderAt_eq_zero.mp h0 with h | h
      · exact absurd (hH.analyticAt w) h
      · exact h
    refine mul_ne_zero ?_ hHw
    exact Finset.prod_ne_zero_iff.mpr fun i _ => neg_ne_zero.mpr i.point_ne_zero
  · intro w
    rw [hfac w]
    simp only [L, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
      Multiset.prod_replicate, sub_zero, Multiset.map_map, Function.comp_def]
    have hprod : (s.val.map (fun i => w - i.point)).prod =
        (∏ i ∈ s, (-i.point)) * ∏ i ∈ s, (1 - w / i.point) := by
      rw [← Finset.prod_mul_distrib]
      change ∏ i ∈ s, (w - i.point) = _
      refine Finset.prod_congr rfl fun i _ => ?_
      field_simp [i.point_ne_zero]
      ring
    rw [hprod]; ring

/-! ## §5 — Jensen: the zeros of norm at most `ρ` number `O(ρ^σ)` -/

theorem zero_count {G : ℂ → ℂ} (hG : Differentiable ℂ G) (hne : ∃ w, G w ≠ 0)
    {A B σ : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) (hσ : 0 < σ)
    (hgrowth : ∀ w : ℂ, ‖G w‖ ≤ A * Real.exp (B * ‖w‖ ^ σ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ρ : ℝ, 1 ≤ ρ → ∀ s : Finset (zeroIndex G),
      (∀ i ∈ s, ‖i.point‖ ≤ ρ) → (s.card : ℝ) ≤ K * ρ ^ σ := by
  obtain ⟨c, hc⟩ := hne
  have hGc : 0 < ‖G c‖ := norm_pos_iff.mpr hc
  set K : ℝ := (|Real.log A - Real.log ‖G c‖| + B * (2 + 3 * ‖c‖) ^ σ) / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨K, by positivity, fun ρ hρ s hs => ?_⟩
  set r : ℝ := ρ + ‖c‖
  have hr1 : 1 ≤ r := by have := norm_nonneg c; linarith
  have hr0 : 0 < r := by linarith
  set M : ℝ := A * Real.exp (B * (2 * r + ‖c‖) ^ σ)
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le hA (Real.one_le_exp (by positivity))
  -- the zeros lie in `closedBall c |r|`
  have hsU : ∀ i ∈ s, i.point ∈ closedBall c |r| := by
    intro i hi
    rw [mem_closedBall, abs_of_pos hr0, dist_eq_norm]
    calc ‖i.point - c‖ ≤ ‖i.point‖ + ‖c‖ := norm_sub_le _ _
      _ ≤ r := by have := hs i hi; simp only [r]; linarith
  have hcard := card_le_finsum_divisor hG ⟨c, hc⟩ s (isCompact_closedBall c |r|) hsU
  have hJ := AnalyticOnNhd.sum_divisor_le (c := c) (r := r) (R := 2 * r) (M := M) (f := G)
    (by rw [abs_of_pos hr0]; exact hr0)
    (by rw [abs_of_pos hr0, abs_of_pos (by linarith)]; linarith) hM1
    (fun z _ => hG.analyticAt z) hc
    (fun z hz => by
      rw [mem_sphere, abs_of_pos (by linarith : (0 : ℝ) < 2 * r), dist_eq_norm] at hz
      have hz' : ‖z‖ ≤ 2 * r + ‖c‖ := by
        calc ‖z‖ = ‖(z - c) + c‖ := by rw [sub_add_cancel]
          _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
          _ = 2 * r + ‖c‖ := by rw [hz]
      exact (hgrowth z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hz' hσ.le) hB))
        (by linarith)))
  have hcast : (∑ᶠ u, (MeromorphicOn.divisor G (closedBall c |r|) u : ℝ)) =
      ((∑ᶠ u, MeromorphicOn.divisor G (closedBall c |r|) u : ℤ) : ℝ) :=
    (map_finsum (Int.castRingHom ℝ)
      ((MeromorphicOn.divisor G _).finiteSupport (isCompact_closedBall _ _))).symm
  have hRr : (2 * r) / r = 2 := by field_simp
  rw [hRr] at hJ
  have hρσ : 1 ≤ ρ ^ σ := Real.one_le_rpow hρ hσ.le
  have hbase : (2 * r + ‖c‖) ^ σ ≤ (2 + 3 * ‖c‖) ^ σ * ρ ^ σ := by
    rw [← Real.mul_rpow (by positivity) (by linarith)]
    apply Real.rpow_le_rpow (by positivity) _ hσ.le
    have := norm_nonneg c
    simp only [r]; nlinarith
  have hlogM : Real.log (M / ‖G c‖) ≤
      (|Real.log A - Real.log ‖G c‖| + B * (2 + 3 * ‖c‖) ^ σ) * ρ ^ σ := by
    rw [Real.log_div (by positivity) hGc.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_exp]
    have h1 : Real.log A - Real.log ‖G c‖ ≤ |Real.log A - Real.log ‖G c‖| * ρ ^ σ :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hρσ)
    have h2 : B * (2 * r + ‖c‖) ^ σ ≤ B * ((2 + 3 * ‖c‖) ^ σ * ρ ^ σ) :=
      mul_le_mul_of_nonneg_left hbase hB
    nlinarith
  calc (s.card : ℝ) ≤ _ := hcard
    _ = _ := hcast
    _ ≤ Real.log (M / ‖G c‖) / Real.log 2 := hJ
    _ ≤ (|Real.log A - Real.log ‖G c‖| + B * (2 + 3 * ‖c‖) ^ σ) * ρ ^ σ / Real.log 2 :=
        div_le_div_of_nonneg_right hlogM hlog2.le
    _ = K * ρ ^ σ := by simp only [K]; ring

/-! ## §6 — the reciprocal moduli of the zeros are summable -/

theorem dyadic_shell {x : ℝ} (hx : 1 < x) :
    x ≤ 2 ^ (Nat.log 2 ⌊x⌋₊ + 1) ∧ x⁻¹ ≤ 2 * (1 / 2) ^ (Nat.log 2 ⌊x⌋₊ + 1) := by
  set n := ⌊x⌋₊
  have hn1 : 1 ≤ n := Nat.le_floor (by norm_num; linarith)
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hsucc : (n : ℝ) + 1 ≤ 2 ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxn : x < n + 1 := Nat.lt_floor_add_one x
  refine ⟨by linarith, ?_⟩
  have hpos : (0 : ℝ) < 2 ^ Nat.log 2 n := by positivity
  calc x⁻¹ ≤ ((2 : ℝ) ^ Nat.log 2 n)⁻¹ := inv_anti₀ hpos (hpow.trans hnx)
    _ = 2 * (1 / 2) ^ (Nat.log 2 n + 1) := by
        rw [one_div, inv_pow, pow_succ]; field_simp

theorem summable_inv_point {G : ℂ → ℂ} (hG : Differentiable ℂ G) (hne : ∃ w, G w ≠ 0)
    {K σ : ℝ} (hK : 0 ≤ K) (hσ1 : σ < 1)
    (hcount : ∀ ρ : ℝ, 1 ≤ ρ → ∀ s : Finset (zeroIndex G),
      (∀ i ∈ s, ‖i.point‖ ≤ ρ) → (s.card : ℝ) ≤ K * ρ ^ σ) :
    Summable (fun i : zeroIndex G => ‖i.point‖⁻¹) := by
  classical
  set q : ℝ := 2 ^ σ / 2
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    have : (2 : ℝ) ^ σ < 2 ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hσ1
    rw [Real.rpow_one] at this
    simp only [q]; rw [div_lt_one (by norm_num)]; exact this
  have hgeo : Summable (fun j : ℕ => q ^ j) := summable_geometric_of_lt_one hq0 hq1
  set Z := zerosIn hG hne 1
  refine summable_of_sum_le (c := ∑ i ∈ Z, ‖i.point‖⁻¹ + 2 * K * ∑' j, q ^ j)
    (fun i => inv_nonneg.mpr (norm_nonneg _)) fun s => ?_
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => ‖i.point‖ ≤ 1)]
  gcongr
  · -- the zeros of norm at most `1`
    intro i hi
    rw [mem_zerosIn]
    exact (Finset.mem_filter.mp hi).2
  · -- the zeros of norm above `1`, by dyadic shells
    set s₂ := s.filter (fun i => ¬ ‖i.point‖ ≤ 1)
    set J : zeroIndex G → ℕ := fun i => Nat.log 2 ⌊‖i.point‖⌋₊ + 1
    have hshell : ∀ i ∈ s₂, ‖i.point‖ ≤ 2 ^ J i ∧ ‖i.point‖⁻¹ ≤ 2 * (1 / 2) ^ J i := by
      intro i hi
      exact dyadic_shell (lt_of_not_ge (Finset.mem_filter.mp hi).2)
    calc ∑ i ∈ s₂, ‖i.point‖⁻¹ ≤ ∑ i ∈ s₂, 2 * (1 / 2 : ℝ) ^ J i :=
          Finset.sum_le_sum fun i hi => (hshell i hi).2
      _ = ∑ j ∈ s₂.image J, ((s₂.filter (fun i => J i = j)).card : ℝ) * (2 * (1 / 2) ^ j) := by
          rw [Finset.sum_comp (fun j => 2 * (1 / 2 : ℝ) ^ j) J]
          simp [nsmul_eq_mul]
      _ ≤ ∑ j ∈ s₂.image J, 2 * K * q ^ j := by
          apply Finset.sum_le_sum
          intro j _
          have hc := hcount (2 ^ j) (one_le_pow₀ (by norm_num)) (s₂.filter (fun i => J i = j))
            (fun i hi => by
              obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
              rw [← hi2]; exact (hshell i hi1).1)
          have hpow : ((2 : ℝ) ^ j) ^ σ = (2 ^ σ) ^ j := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
              Real.rpow_mul (by norm_num), Real.rpow_natCast]
          rw [hpow] at hc
          calc ((s₂.filter (fun i => J i = j)).card : ℝ) * (2 * (1 / 2) ^ j)
              ≤ K * (2 ^ σ) ^ j * (2 * (1 / 2) ^ j) :=
                mul_le_mul_of_nonneg_right hc (by positivity)
            _ = 2 * K * q ^ j := by simp only [q, div_pow, one_pow]; field_simp
      _ = 2 * K * ∑ j ∈ s₂.image J, q ^ j := by rw [Finset.mul_sum]
      _ ≤ 2 * K * ∑' j, q ^ j :=
          mul_le_mul_of_nonneg_left (hgeo.sum_le_tsum _ fun j _ => pow_nonneg hq0 j)
            (by positivity)

/-! ## §7 — the product converges locally uniformly -/

theorem hasProdLocallyUniformlyOn_zeros {G : ℂ → ℂ}
    (hsum : Summable (fun i : zeroIndex G => ‖i.point‖⁻¹)) :
    HasProdLocallyUniformlyOn (fun (i : zeroIndex G) (w : ℂ) => 1 - w / i.point)
      (fun w => ∏' i : zeroIndex G, (1 - w / i.point)) Set.univ := by
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro S _ hS
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  have h := Summable.hasProdUniformlyOn_one_add (f := fun (i : zeroIndex G) (w : ℂ) => -(w / i.point))
    (u := fun i => |R| * ‖i.point‖⁻¹) hS (hsum.mul_left |R|)
    (Eventually.of_forall fun i w hw => by
      rw [norm_neg, norm_div]
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right ((hR w hw).trans (le_abs_self R)) (by positivity))
    (fun i => by fun_prop)
  simpa [← sub_eq_add_neg] using h

/-! ## §8 — a zero-free function on a disk is an exponential there -/

theorem exists_log_on_ball {h : ℂ → ℂ} (hh : Differentiable ℂ h) {R : ℝ}
    (hne : ∀ w ∈ ball (0 : ℂ) R, h w ≠ 0) (h0 : h 0 = 1) (hR : 0 < R) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 R) ∧ g 0 = 0 ∧
      ∀ w ∈ ball (0 : ℂ) R, h w = Complex.exp (g w) := by
  set φ : ℂ → ℂ := fun w => deriv h w / h w
  have hφ : DifferentiableOn ℂ φ (ball 0 R) :=
    ((hh.differentiableOn.deriv isOpen_univ).mono (subset_univ _)).div
      hh.differentiableOn hne
  obtain ⟨g, hg0, hg⟩ := hφ.isExactOn_ball.with_val_at 0 0
  have hdg : DifferentiableOn ℂ g (ball 0 R) := fun x hx => (hg x hx).differentiableAt.differentiableWithinAt
  set ψ : ℂ → ℂ := fun w => h w * Complex.exp (-g w)
  have hψ : ∀ w ∈ ball (0 : ℂ) R, HasDerivAt ψ 0 w := by
    intro w hw
    have h1 := (hh w).hasDerivAt.mul ((hg w hw).neg.cexp)
    convert h1 using 1
    simp only [φ]
    field_simp [hne w hw]
    ring
  have hconst : ∀ w ∈ ball (0 : ℂ) R, ψ w = ψ 0 := by
    intro w hw
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 R).isPreconnected
      (fun x hx => (hψ x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hψ x hx).deriv) hw (mem_ball_self hR)
  refine ⟨g, hdg, hg0, fun w hw => ?_⟩
  have e := hconst w hw
  simp only [ψ, hg0, h0, neg_zero, Complex.exp_zero, mul_one] at e
  have := congrArg (· * Complex.exp (g w)) e
  simp only [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one,
    one_mul] at this
  exact this

/-! ## §9 — Borel–Carathéodory: a family with sub-linear log-growth tends to `1` -/

theorem tendsto_rpow_div_zero {σ C D a : ℝ} (hσ : σ < 1) :
    Tendsto (fun R : ℝ => 2 * (C + D * R ^ σ) * a / (R - a)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℝ => R ^ (σ - 1)) atTop (𝓝 0) := by
    have := tendsto_rpow_neg_atTop (y := 1 - σ) (by linarith)
    simpa using this
  have h2 : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hlim : Tendsto (fun R : ℝ => (2 * C * a) * (R⁻¹ / (1 - a * R⁻¹)) +
      (2 * D * a) * (R ^ (σ - 1) / (1 - a * R⁻¹))) atTop (𝓝 0) := by
    have hden : Tendsto (fun R : ℝ => 1 - a * R⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (h2.const_mul a)
    have := ((h2.div hden one_ne_zero).const_mul (2 * C * a)).add
      ((h1.div hden one_ne_zero).const_mul (2 * D * a))
    simpa using this
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (max a 0)] with R hR
  have hR0 : 0 < R := lt_of_le_of_lt (le_max_right _ _) hR
  have hRa : R - a ≠ 0 := by have := le_max_left a 0; linarith
  have hRa' : 1 - a * R⁻¹ = (R - a) / R := by field_simp
  rw [hRa', Real.rpow_sub_one hR0.ne']
  field_simp

theorem tendsto_one_of_log_bound {h : ℝ → ℂ → ℂ} (hd : ∀ R, Differentiable ℂ (h R))
    (h0 : ∀ R, h R 0 = 1) (hnz : ∀ R, ∀ w ∈ ball (0 : ℂ) R, h R w ≠ 0)
    {C D σ : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hσ : σ < 1)
    (hbd : ∀ R : ℝ, 1 ≤ R → ∀ w ∈ ball (0 : ℂ) R, ‖h R w‖ ≤ Real.exp (C + D * R ^ σ)) (w : ℂ) :
    Tendsto (fun R => h R w) atTop (𝓝 1) := by
  set a := ‖w‖
  set ε : ℝ → ℝ := fun R => 2 * ((C + 1) + D * R ^ σ) * a / (R - a)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_rpow_div_zero (C := C + 1) (D := D) (a := a) hσ
  have key : ∀ᶠ R in atTop, ‖h R w - 1‖ ≤ 2 * ε R := by
    filter_upwards [eventually_gt_atTop (max a 1), hε.eventually (Iio_mem_nhds one_pos)]
      with R hR hsmall
    have hR1 : 1 < R := lt_of_le_of_lt (le_max_right _ _) hR
    have hR0 : 0 < R := by linarith
    have hwR : w ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff]; exact lt_of_le_of_lt (le_max_left _ _) hR
    obtain ⟨g, hgd, hg0, hgexp⟩ := exists_log_on_ball (hd R) (hnz R) (h0 R) hR0
    have hRσ : 0 ≤ R ^ σ := Real.rpow_nonneg hR0.le σ
    have hM : 0 < C + 1 + D * R ^ σ := by nlinarith
    have hre : Set.MapsTo g (ball 0 R) {z | z.re ≤ C + 1 + D * R ^ σ} := by
      intro z hz
      have hb := hbd R hR1.le z hz
      rw [hgexp z hz, Complex.norm_exp, Real.exp_le_exp] at hb
      show (g z).re ≤ _
      linarith
    have hBC := Complex.borelCaratheodory_zero hM hgd hre hR0 hwR hg0
    have hgε : ‖g w‖ ≤ ε R := by simpa [ε, add_assoc] using hBC
    have hg1 : ‖g w‖ ≤ 1 := hgε.trans (le_of_lt hsmall)
    rw [hgexp w hwR]
    exact (Complex.norm_exp_sub_one_le hg1).trans (by linarith)
  have hsub : Tendsto (fun R => h R w - 1) atTop (𝓝 0) :=
    squeeze_zero_norm' key (by simpa using hε.const_mul 2)
  simpa using hsub.add_const 1

/-! ## §10 — the factorization -/

theorem factor_bound {u z : ℂ} {R : ℝ} (hu0 : u ≠ 0) (hu : ‖u‖ ≤ R) (hz : ‖z‖ = 2 * R) :
    1 ≤ ‖1 - z / u‖ := by
  rw [show 1 - z / u = (u - z) / u by field_simp, norm_div, le_div_iff₀ (norm_pos_iff.mpr hu0),
    one_mul]
  have := norm_sub_norm_le z u
  rw [norm_sub_rev] at this
  linarith

/-- **An entire function of order less than one is a product over its zeros.** -/
theorem entire_of_order_lt_one_is_a_product {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hne : ∃ w, G w ≠ 0) {σ A B : ℝ} (hσ : σ < 1)
    (hgrowth : ∀ w : ℂ, ‖G w‖ ≤ A * Real.exp (B * ‖w‖ ^ σ)) :
    Summable (fun i : zeroIndex G => ‖i.point‖⁻¹) ∧
    HasProdLocallyUniformlyOn (fun (i : zeroIndex G) (w : ℂ) => 1 - w / i.point)
      (fun w => ∏' i : zeroIndex G, (1 - w / i.point)) Set.univ ∧
    ∃ c : ℂ, c ≠ 0 ∧ ∀ w : ℂ,
      G w = c * w ^ analyticOrderNatAt G 0 * ∏' i : zeroIndex G, (1 - w / i.point) := by
  classical
  obtain ⟨A', B', σ', hA', hB', hσ0, hσ1, hgr⟩ := growth_normalize hG hσ hgrowth
  obtain ⟨K, hK, hcount⟩ := zero_count hG hne hA' hB' hσ0 hgr
  have hsum := summable_inv_point hG hne hK hσ1 hcount
  have hprod := hasProdLocallyUniformlyOn_zeros hsum
  refine ⟨hsum, hprod, ?_⟩
  set m := analyticOrderNatAt G 0
  choose Kf hKd hKne hKfac using finite_factorization hG hne
  set F : ℝ → ℂ → ℂ := fun R w => ∏ i ∈ zerosIn hG hne R, (1 - w / i.point)
  have hKfac' : ∀ R w, G w = w ^ m * F R w * Kf R w := fun R w => hKfac R w
  have hF0 : ∀ R, F R 0 = 1 := by intro R; simp [F]
  have hFc : ∀ R, Continuous (F R) := fun R => by
    simp only [F]; exact continuous_finsetProd _ fun i _ => by fun_prop
  have hKconst : ∀ R R', Kf R 0 = Kf R' 0 := by
    intro R R'
    have hfun : (fun w => F R w * Kf R w) = (fun w => F R' w * Kf R' w) := by
      refine Continuous.ext_on (dense_compl_singleton 0) ((hFc R).mul (hKd R).continuous)
        ((hFc R').mul (hKd R').continuous) ?_
      intro w hw
      have hw0 : w ≠ 0 := hw
      have e := (hKfac' R w).symm.trans (hKfac' R' w)
      simp only [mul_assoc] at e
      exact mul_left_cancel₀ (pow_ne_zero _ hw0) e
    have := congrFun hfun 0
    simpa [hF0] using this
  set c := Kf 0 0
  have hc : c ≠ 0 := hKne 0 0 (by simp)
  set h : ℝ → ℂ → ℂ := fun R w => Kf R w / c
  have hfac : ∀ R w, G w = c * w ^ m * F R w * h R w := by
    intro R w; rw [hKfac' R w]; simp only [h]; field_simp
  have hlim1 : ∀ w, Tendsto (fun R => h R w) atTop (𝓝 1) := by
    refine tendsto_one_of_log_bound (C := |Real.log A' - Real.log ‖c‖|) (D := B' * 2 ^ σ')
      (fun R => (hKd R).div_const c) (fun R => ?_) (fun R w hw => ?_) (abs_nonneg _)
      (by positivity) hσ1 (fun R hR w hw => ?_)
    · simp only [h]; rw [hKconst R 0]; exact div_self hc
    · exact div_ne_zero (hKne R w (ball_subset_closedBall hw)) hc
    · have hR0 : 0 < R := by linarith
      have hsphere : ∀ z ∈ frontier (ball (0 : ℂ) (2 * R)),
          ‖Kf R z‖ ≤ A' * Real.exp (B' * (2 * R) ^ σ') := by
        intro z hz
        rw [frontier_ball 0 (by positivity : (2 : ℝ) * R ≠ 0)] at hz
        have hzn : ‖z‖ = 2 * R := by simpa using hz
        have hFz : 1 ≤ ‖F R z‖ := by
          simp only [F]
          rw [norm_prod]
          calc (1 : ℝ) = ∏ i ∈ zerosIn hG hne R, (1 : ℝ) := by simp
            _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one)
                (fun i hi => factor_bound i.point_ne_zero ((mem_zerosIn hG hne).mp hi) hzn)
        have hzm : 1 ≤ ‖z ^ m‖ := by
          rw [norm_pow, hzn]; exact one_le_pow₀ (by linarith)
        calc ‖Kf R z‖ ≤ ‖z ^ m‖ * ‖F R z‖ * ‖Kf R z‖ :=
              le_mul_of_one_le_left (norm_nonneg _) (one_le_mul_of_one_le_of_one_le hzm hFz)
          _ = ‖G z‖ := by rw [hKfac' R z, norm_mul, norm_mul]
          _ ≤ A' * Real.exp (B' * ‖z‖ ^ σ') := hgr z
          _ = A' * Real.exp (B' * (2 * R) ^ σ') := by rw [hzn]
      have hKw := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
        (hKd R).diffContOnCl hsphere (subset_closure (ball_subset_ball (by linarith) hw))
      simp only [h, norm_div]
      rw [div_le_iff₀ (norm_pos_iff.mpr hc)]
      refine hKw.trans ?_
      rw [Real.mul_rpow (by norm_num) hR0.le]
      have hA'e : A' = Real.exp (Real.log A') := (Real.exp_log (by linarith)).symm
      have hce : ‖c‖ = Real.exp (Real.log ‖c‖) := (Real.exp_log (norm_pos_iff.mpr hc)).symm
      conv_lhs => rw [hA'e]
      conv_rhs => rw [hce]
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [Real.log_exp]
      have := le_abs_self (Real.log A' - Real.log ‖c‖)
      nlinarith
  have hmono : Monotone (fun R => zerosIn hG hne R) := fun R R' hRR' i hi => by
    rw [mem_zerosIn] at hi ⊢; linarith
  have hfin : Tendsto (fun R => zerosIn hG hne R) atTop atTop :=
    tendsto_atTop_finset_of_monotone hmono (fun i => ⟨‖i.point‖, (mem_zerosIn hG hne).mpr le_rfl⟩)
  refine ⟨c, hc, fun w => ?_⟩
  have hP : Tendsto (fun R => F R w) atTop (𝓝 (∏' i : zeroIndex G, (1 - w / i.point))) :=
    (hprod.hasProd (mem_univ w)).comp hfin
  have hlim : Tendsto (fun R => c * w ^ m * F R w * h R w) atTop
      (𝓝 (c * w ^ m * (∏' i : zeroIndex G, (1 - w / i.point)) * 1)) :=
    (tendsto_const_nhds.mul hP).mul (hlim1 w)
  rw [mul_one] at hlim
  have hconst : Tendsto (fun R => c * w ^ m * F R w * h R w) atTop (𝓝 (G w)) :=
    tendsto_const_nhds.congr fun R => hfac R w
  exact tendsto_nhds_unique hconst hlim

/-! ## Axiom footprint -/

#print axioms growth_normalize
#print axioms exists_factor_multiset
#print axioms finite_zerosIn
#print axioms card_fiber_zerosIn
#print axioms card_le_finsum_divisor
#print axioms finite_factorization
#print axioms zero_count
#print axioms summable_inv_point
#print axioms hasProdLocallyUniformlyOn_zeros
#print axioms exists_log_on_ball
#print axioms tendsto_one_of_log_bound
#print axioms entire_of_order_lt_one_is_a_product

end RET.Convergence.EntireOfOrderLessThanOneIsAProduct
