/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheDriftReturnsToTheWeld — the covers' orientation is forced; composed with the whole it lands exactly
  on the self-relations; its running balance's drift is a content on the scale ruler, whose ends'
  exchange reflects its depth; the hyperbola split at the weld is a sink; and the region's composite
  reading returns into the ambient while its factor reading needs a carrier

## §1 — the orientation of the covers is forced

A character of the covers' composition into the orientation group `ℤˣ` (Move 5's binary) that
privileges no indecomposable and is not trivial is `λ(n) = (−1)^Ω(n)` (`the_orientation_is_forced`).

## §2 — composed with the whole, the orientation lands on the self-relations

`∑_{n ≤ N} λ(n)⌊N/n⌋ = ⌊√N⌋` (`the_orientation_against_the_covers_is_the_doubled_covers`): over the region
`nm ≤ N` the orientation sums to the number of self-composed covers `frob (k²)`, the fixed locus of the
exchange `n ↔ m`.

## Step 1 — the drift as a content

`L N` is the running balance; `driftDepth` the least depth bounding it (`driftDepth_mem_ruler`: on the
ruler `[0, 1]`, the lower end from `L N`'s parity); `driftDepth ≤ ½ ↔ ∀ ε > 0, L = O(N^{½+ε})`
(`driftDepth_le_half_iff`, Landau's form); `driftContent t := ⟨driftDepth, t⟩`.

## Step 2 — the ends' exchange reflects the depth; the split at the weld

`x ↦ N/x` is `σ ↦ 1 − σ` on the scale ruler (`the_end_exchange_reflects_the_depth`), with `√N` at depth `½`
(`the_weld_of_the_ruler`). The region splits at the weld into its source side, its sink side and the
square where they meet (`the_hyperbola_split_at_the_weld`).

## Step 3 — the return into the ambient fixes the drift

`returning_into_the_ambient_fixes_the_content`, unchanged, gives `driftDepth = ½`
(`the_drift_returning_into_the_ambient_is_at_the_weld`). Its hypothesis
`ReturnsIntoTheAmbient (driftContent t)` is equivalent to `driftDepth = ½`
(`returning_into_the_ambient_iff_drift_at_the_weld`); §4 is the construction toward discharging it.

## §4 — the hyperbola split as a sink; which reading returns into the ambient

* `hyperbolaSink`: the whole's reading of the region from its two sides is a `Sink` whose carrier is the
  source side, and on the actual sides it recovers the sink side from the whole's value `⌊√N⌋`
  (`the_hyperbola_sink_recovers_the_sides`).
* **Factor reading** (`λ(n)`, one factor's orientation). The region's two presentations are its source
  side and its sink side; the return sends each to the whole. A sink for that return with an
  undifferentiated carrier exists exactly when the two sides are equal
  (`factor_reading_returns_into_the_ambient_iff`).
* **Composite reading** (`λ(nm)`, the composed cover's orientation). The exchange `n ↔ m` carries the
  source side onto the sink side and they are equal (`the_exchange_identifies_the_composite_sides`), so
  the return into the ambient exists (`the_composite_reading_returns_into_the_ambient`), and the whole is
  twice one side less the square at the weld (`the_composite_split_at_the_weld`).

## §5 — where the drift's two presentations sit

The factor reading's source side reads the source half of the ruler, every `n ≤ √N` at depth `≤ ½`
(`the_source_side_reads_the_source_half`), and its sink side reads the sink half, every scale `N/m` at
depth `≥ ½` (`the_sink_side_reads_the_sink_half`): the drift's two presentations, exchanged by
`σ ↦ 1 − σ`, are the factor reading's two sides. The composite reading's equality of sides is the
reading's commutativity and holds for every reading (`the_composite_sides_agree_for_every_reading`); the
trivial reading has it and drifts at depth one (`the_trivial_reading_drifts_at_one`), so the composite
symmetry alone does not place a drift (`the_composite_symmetry_does_not_place_the_drift`). A link from the
drift to the weld carries what is specific to the orientation: its forcing (§1) and its exact landing on
the self-relations (§2).

## §6 — the balance at every sink-side scale is the self-relations

`∑_{m ≤ N} L(⌊N/m⌋) = ⌊√N⌋` (`the_balance_at_every_scale_is_the_self_relations`): the running balance itself,
read at every scale `N/m`, lands exactly on the count of self-composed covers. It is the orientation's own:
the trivial reading's balance at the first scale alone already exceeds `⌊√N⌋`
(`the_trivial_reading_misses_the_self_relations`).

## §7 — the drift's sink presentation, and the source recovered from it

`sinkPresentation N := ∑_{m ≤ N} L(⌊N/m⌋)`, the running balance read at every sink-side scale. It equals
`⌊√N⌋` (§6) and sits exactly at the weld: `½` is the least depth bounding it
(`the_sink_presentation_is_at_the_weld`). The source presentation is recovered from it exactly, read by
the Möbius orientation: `L(N) = ∑_{n ≤ N} μ(n) · sinkPresentation(⌊N/n⌋)`
(`the_source_is_recovered_from_the_sink`). The source's depth is therefore the depth of the Möbius
orientation's reading of the self-relation counts across the scales.

## §8 — the two orientations, one depth above the weld

With `M` the running balance of the Möbius orientation (the orientation on covers with no
self-composition): `L(N) = ∑_{k ≤ √N} M(⌊N/k²⌋)` (`the_source_is_the_free_balance_along_the_doubled_covers`)
and conversely `M(N) = ∑_{k ≤ √N} μ(k) L(⌊N/k²⌋)` (`the_free_balance_is_recovered_from_the_source`). Read
along the doubled covers with weights of size at most one, a balance keeps its depth above the weld, because
the doubled covers' weights `k^{−2σ}` are summable exactly for `σ > ½` (`transfer_along_the_doubled_covers`).
So for every `σ > ½` the two balances are `O(N^σ)` together
(`the_two_orientations_have_one_depth_above_the_weld`), and the drift is at the weld exactly when the
self-relation-free balance is (`the_drift_is_at_the_weld_iff_the_free_balance_is`).

## §9 — the self-relation-free orientation lands on the bedrock

`∑_{n ≤ N} μ(n)⌊N/n⌋ = 1` (`the_free_orientation_against_the_covers_is_the_bedrock`) and
`∑_{m ≤ N} M(⌊N/m⌋) = 1` (`the_free_balance_at_every_scale_is_the_bedrock`): where the orientation composed
with the whole lands on the self-relations (§2, §6), the self-relation-free orientation lands on the single
cover `1`.

0-sorry, standard trio, no `native_decide`.
-/

import Mathlib
import RET.Convergence.TheTotalsZeroIsTheClosure

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Omega ArithmeticFunction.zeta

open RET.Convergence

namespace RET.Convergence.TheDriftReturnsToTheWeld


/-! ## §1 — the orientation of the covers is forced -/

/-- A character of the covers' composition into the orientation group `ℤˣ` that privileges no
indecomposable and is not trivial sends every cover `n` to `(−1)^Ω(n)`. -/
theorem the_orientation_is_forced (χ : ℕ → ℤˣ)
    (hmul : ∀ m n, m ≠ 0 → n ≠ 0 → χ (m * n) = χ m * χ n)
    (hnp : ∀ p q, p.Prime → q.Prime → χ p = χ q)
    (hnt : ∃ p, p.Prime ∧ χ p ≠ 1) :
    ∀ n, n ≠ 0 → χ n = (-1) ^ (Ω n) := by
  obtain ⟨p₀, hp₀, hχ₀⟩ := hnt
  have hprime : ∀ p, p.Prime → χ p = -1 := fun p hp => by
    rcases Int.units_eq_one_or (χ p) with h | h
    · exact absurd ((hnp p₀ p hp₀ hp).trans h) hχ₀
    · exact h
  have hone : χ 1 = 1 := by
    have h := hmul 1 1 one_ne_zero one_ne_zero
    simp only [mul_one] at h
    exact (mul_eq_left.mp h.symm)
  intro n
  induction n using Nat.recOnMul with
  | zero => intro h; exact absurd rfl h
  | one => intro _; simp [hone]
  | prime p hp => intro _; rw [hprime p hp, cardFactors_apply_prime hp]; exact (pow_one _).symm
  | mul a b ha hb =>
    intro hab
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hab
    rw [hmul a b ha0 hb0, ha ha0, hb hb0, cardFactors_mul ha0 hb0]; exact (pow_add _ _ _).symm

/-! ## §2 — the orientation summed against the whole count of covers is the doubled covers -/

/-- The orientation of the covers as an arithmetic function. -/
def orient : ArithmeticFunction ℤ := ⟨fun n => if n = 0 then 0 else (-1) ^ (Ω n), if_pos rfl⟩

theorem orient_apply {n : ℕ} (hn : n ≠ 0) : orient n = (-1) ^ (Ω n) := if_neg hn

theorem orient_isMultiplicative : IsMultiplicative orient := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [orient], fun {m n} hm hn _ => ?_⟩
  rw [orient_apply (mul_ne_zero hm hn), orient_apply hm, orient_apply hn, cardFactors_mul hm hn,
    pow_add]

theorem alternating_sum (k : ℕ) :
    ∑ j ∈ range (k + 1), ((-1 : ℤ) ^ j) = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    rcases Nat.even_or_odd k with hk | hk
    · have : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr hk.add_one
      simp [hk, this, hk.add_one.neg_one_pow]
    · have : Even (k + 1) := hk.add_one
      simp [Nat.not_even_iff_odd.mpr hk, this, this.neg_one_pow]

theorem orient_zeta_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (orient * (ζ : ArithmeticFunction ℤ)) (p ^ k) = if Even k then 1 else 0 := by
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, ← alternating_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [orient_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp]

open Classical in
theorem orient_zeta_apply {n : ℕ} (hn : n ≠ 0) :
    (orient * (ζ : ArithmeticFunction ℤ)) n = if ∀ p, Even (n.factorization p) then 1 else 0 := by
  classical
  have hm : IsMultiplicative (orient * (ζ : ArithmeticFunction ℤ)) := orient_isMultiplicative.mul isMultiplicative_zeta.natCast
  rw [IsMultiplicative.multiplicative_factorization _ hm hn, Finsupp.prod]
  rw [prod_congr rfl (g := fun p => if Even (n.factorization p) then (1:ℤ) else 0)
    (fun p hp => orient_zeta_prime_pow (Nat.prime_of_mem_primeFactors
      (by simpa using hp)) _), prod_boole]
  congr 1
  apply propext
  constructor
  · intro h p
    by_cases hp : p ∈ n.factorization.support
    · exact h p hp
    · rw [Finsupp.notMem_support_iff.mp hp]; exact Even.zero
  · intro h p _; exact h p

theorem even_factorization_iff_isSquare {n : ℕ} (hn : n ≠ 0) :
    (∀ p, Even (n.factorization p)) ↔ IsSquare n := by
  constructor
  · intro h
    refine ⟨n.factorization.prod fun p k => p ^ (k / 2), ?_⟩
    rw [← Finsupp.prod_mul]
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    refine Finsupp.prod_congr fun p _ => ?_
    rw [← pow_add, ← two_mul, Nat.two_mul_div_two_of_even (h p)]
  · rintro ⟨r, rfl⟩ p
    have hr : r ≠ 0 := by rintro rfl; exact hn rfl
    rw [Nat.factorization_mul hr hr, Finsupp.add_apply]
    exact ⟨_, rfl⟩

theorem card_squares (N : ℕ) :
    #((Ioc 0 N).filter IsSquare) = Nat.sqrt N := by
  classical
  have : (Ioc 0 N).filter IsSquare = (Ioc 0 (Nat.sqrt N)).image (fun k => k * k) := by
    ext m
    simp only [mem_filter, mem_Ioc, mem_image]
    constructor
    · rintro ⟨⟨hm0, hmN⟩, r, rfl⟩
      refine ⟨r, ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at hm0), Nat.le_sqrt.mpr hmN⟩, rfl⟩
    · rintro ⟨k, ⟨hk0, hkN⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hk0 hk0, Nat.le_sqrt.mp hkN⟩, k, rfl⟩
  rw [this, card_image_of_injective _ (fun a b h => Nat.mul_self_inj.mp h), Nat.card_Ioc, Nat.sub_zero]

/-- **The orientation, summed against the whole count of covers, is exactly the number of doubled
covers.** `∑_{n ≤ N} λ(n) ⌊N/n⌋ = ⌊√N⌋`. -/
theorem the_orientation_against_the_covers_is_the_doubled_covers (N : ℕ) :
    ∑ n ∈ Ioc 0 N, orient n * ((N / n : ℕ) : ℤ) = Nat.sqrt N := by
  classical
  rw [← sum_Ioc_mul_zeta_eq_sum, ← card_squares, card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_congr rfl fun n hn => ?_
  have hn0 : n ≠ 0 := (mem_Ioc.mp hn).1.ne'
  rw [orient_zeta_apply hn0]
  simp only [even_factorization_iff_isSquare hn0]; split_ifs <;> simp


/-! ## Step 1 — the running balance, its drift depth, and the drift as a content -/

/-- The running balance of the covers' orientation: reinforcing minus non-reinforcing, up to `N`. -/
def L (N : ℕ) : ℤ := ∑ n ∈ Ioc 0 N, orient n

theorem orient_sq {n : ℕ} (hn : n ≠ 0) : orient n = 1 ∨ orient n = -1 := by
  rw [orient_apply hn]; exact neg_one_pow_eq_or ℤ _

theorem abs_L_le (N : ℕ) : |(L N : ℝ)| ≤ N := by
  have : |L N| ≤ N := by
    unfold L
    calc |∑ n ∈ Ioc 0 N, orient n| ≤ ∑ n ∈ Ioc 0 N, |orient n| := abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ Ioc 0 N, (1 : ℤ) := sum_congr rfl fun n hn => by
            rcases orient_sq (mem_Ioc.mp hn).1.ne' with h | h <;> simp [h]
      _ = N := by simp
  exact_mod_cast this

theorem L_add_self_even (N : ℕ) : Even (L N + N) := by
  induction N with
  | zero => simp [L]
  | succ k ih =>
    have hs : L (k + 1) = L k + orient (k + 1) := by
      unfold L; rw [Finset.sum_Ioc_succ_top (Nat.zero_le k)]
    rw [hs]
    rcases orient_sq (Nat.succ_ne_zero k) with h | h
    · rw [h]; have : L k + 1 + ((k + 1 : ℕ) : ℤ) = (L k + k) + 2 := by push_cast; ring
      rw [this]; exact ih.add even_two
    · rw [h]; have : L k + -1 + ((k + 1 : ℕ) : ℤ) = L k + k := by push_cast; ring
      rw [this]; exact ih

/-- A depth `σ` bounds the drift when the running balance stays within `C · N^σ`. -/
def DriftBound (σ : ℝ) : Prop := ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → |(L N : ℝ)| ≤ C * (N : ℝ) ^ σ

theorem driftBound_one : DriftBound 1 := ⟨1, fun N _ => by simpa using abs_L_le N⟩

theorem driftBound_C_nonneg {σ C : ℝ} (h : ∀ N : ℕ, 1 ≤ N → |(L N : ℝ)| ≤ C * (N : ℝ) ^ σ) :
    0 ≤ C := by
  have := h 1 le_rfl; simp at this; linarith [abs_nonneg ((L 1 : ℤ) : ℝ)]

theorem driftBound_mono {σ τ : ℝ} (hστ : σ ≤ τ) (h : DriftBound σ) : DriftBound τ := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun N hN => (hC N hN).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hστ) (driftBound_C_nonneg hC)

/-- The running balance is odd at every odd `N`, so it never decays: no negative depth bounds it. -/
theorem not_driftBound_of_neg {σ : ℝ} (hσ : σ < 0) : ¬ DriftBound σ := by
  rintro ⟨C, hC⟩
  have h0 : Filter.Tendsto (fun x : ℝ => x ^ σ) Filter.atTop (nhds 0) := by
    have := tendsto_rpow_neg_atTop (y := -σ) (by linarith); simpa using this
  have ht := h0.const_mul C
  rw [mul_zero] at ht
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds one_pos))
  set N := 2 * (⌈M⌉₊ + 1) + 1 with hNdef
  have hNM : M ≤ (N : ℝ) := by
    have := Nat.le_ceil M
    have : (⌈M⌉₊ : ℝ) ≤ N := by rw [hNdef]; push_cast; linarith
    linarith
  have hodd : Odd (L N) := by
    have he := L_add_self_even N
    have hNo : Odd (N : ℤ) := by rw [hNdef]; push_cast; exact ⟨_, rfl⟩
    by_contra hL
    rw [Int.not_odd_iff_even] at hL
    exact (Int.not_even_iff_odd.mpr hNo) ((Int.even_add.mp he).mp hL)
  have hne : L N ≠ 0 := by
    rintro h0; rw [h0] at hodd; obtain ⟨k, hk⟩ := hodd; omega
  have h1 : (1 : ℝ) ≤ |(L N : ℝ)| := by
    have := Int.one_le_abs hne; exact_mod_cast this
  have := hC N (by omega)
  linarith [hM N hNM]

theorem driftBound_nonneg {σ : ℝ} (h : DriftBound σ) : 0 ≤ σ :=
  le_of_not_gt fun hσ => not_driftBound_of_neg hσ h

theorem bdd : BddBelow {σ | DriftBound σ} := ⟨0, fun _ h => driftBound_nonneg h⟩
theorem nonempty : ({σ | DriftBound σ} : Set ℝ).Nonempty := ⟨1, driftBound_one⟩

/-- **The drift depth** of the running balance: the least depth on the scale ruler bounding it. -/
noncomputable def driftDepth : ℝ := sInf {σ | DriftBound σ}

theorem driftDepth_mem_ruler : 0 ≤ driftDepth ∧ driftDepth ≤ 1 :=
  ⟨le_csInf nonempty fun _ h => driftBound_nonneg h, csInf_le bdd driftBound_one⟩

/-- The drift at depth `≤ ½` is exactly the running balance being `O(N^{½+ε})` for every `ε`. -/
theorem driftDepth_le_half_iff :
    driftDepth ≤ 1 / 2 ↔ ∀ ε > 0, DriftBound (1 / 2 + ε) := by
  constructor
  · intro h ε hε
    obtain ⟨σ, hσ, hlt⟩ := exists_lt_of_csInf_lt nonempty (by
      show driftDepth < 1 / 2 + ε; linarith)
    exact driftBound_mono hlt.le hσ
  · intro h
    exact le_of_forall_pos_le_add fun ε hε => csInf_le bdd (h ε hε)

/-- **The drift as a content**: depth `driftDepth` on the ruler, height `t` on the isometric register. -/
noncomputable def driftContent (t : ℝ) : ℂ := ⟨driftDepth, t⟩

/-! ## Step 2 — the end-exchange acts as `σ ↦ 1 − σ`; the return identifies the presentations;
the hyperbola split at the weld -/

/-- Depth on the scale ruler of `N`: `log x / log N` (`0` at the source `1`, `1` at the sink `N`). -/
noncomputable def rulerDepth (N x : ℝ) : ℝ := Real.log x / Real.log N

theorem the_end_exchange_reflects_the_depth {N x : ℝ} (hN : 1 < N) (hx : 0 < x) :
    rulerDepth N (N / x) = 1 - rulerDepth N x := by
  have hl : Real.log N ≠ 0 := (Real.log_pos hN).ne'
  unfold rulerDepth
  rw [Real.log_div (by linarith) hx.ne']
  field_simp

theorem the_weld_of_the_ruler {N : ℝ} (hN : 1 < N) : rulerDepth N (Real.sqrt N) = 1 / 2 := by
  have hl : Real.log N ≠ 0 := (Real.log_pos hN).ne'
  unfold rulerDepth; rw [Real.log_sqrt (by linarith)]; field_simp

/-- The drift's two presentations: the end-exchange carries depth `δ` to `1 − δ`. -/
theorem the_drifts_presentations (t : ℝ) :
    (RHConverterFixedPointAssembly.zUnifier (driftContent t)).re = 1 - driftDepth := by
  simp [RHConverterFixedPointAssembly.zUnifier, driftContent]

/-- The return at the drift identifies its two presentations (shipped, applied to the drift). -/
theorem the_return_identifies_the_drifts_presentations (t : ℝ) :
    TheTotalsZeroIsTheClosure.returnAt (driftContent t)
        (TheTotalsZeroIsTheClosure.partner (driftContent t)) =
      TheTotalsZeroIsTheClosure.returnAt (driftContent t)
        (TheTotalsZeroIsTheClosure.here (driftContent t)) :=
  TheTotalsZeroIsTheClosure.the_return_identifies_the_presentations _

theorem filter_mul_le_right {N n : ℕ} (hn : 0 < n) :
    (Ioc 0 N).filter (fun m => n * m ≤ N) = Ioc 0 (N / n) := by
  ext m
  simp only [mem_filter, mem_Ioc, Nat.le_div_iff_mul_le hn]
  constructor
  · rintro ⟨⟨h0, _⟩, h⟩; exact ⟨h0, by rw [mul_comm]; exact h⟩
  · rintro ⟨h0, h⟩
    refine ⟨⟨h0, ?_⟩, by rw [mul_comm]; exact h⟩
    exact le_trans (Nat.le_mul_of_pos_right m hn) h

theorem filter_mul_le_left {N m : ℕ} (hm : 0 < m) :
    (Ioc 0 N).filter (fun n => n * m ≤ N) = Ioc 0 (N / m) := by
  have := filter_mul_le_right (N := N) hm
  simpa [mul_comm] using this

theorem filter_le_sqrt (N : ℕ) : (Ioc 0 N).filter (fun n => n ≤ Nat.sqrt N) = Ioc 0 (Nat.sqrt N) := by
  ext n; simp only [mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨h0, _⟩, h⟩; exact ⟨h0, h⟩
  · rintro ⟨h0, h⟩; exact ⟨⟨h0, h.trans (Nat.sqrt_le_self N)⟩, h⟩

/-- The region `n·m ≤ N` is the union of its source side `n ≤ √N` and sink side `m ≤ √N`, meeting in
the square at the weld. -/
theorem region_split (N n m : ℕ) :
    (if n * m ≤ N then (1 : ℤ) else 0) =
      (if n * m ≤ N ∧ n ≤ Nat.sqrt N then 1 else 0) + (if n * m ≤ N ∧ m ≤ Nat.sqrt N then 1 else 0)
        - (if n ≤ Nat.sqrt N ∧ m ≤ Nat.sqrt N then 1 else 0) := by
  have h1 : n * m ≤ N → n ≤ Nat.sqrt N ∨ m ≤ Nat.sqrt N := fun h => by
    by_contra hc; push_neg at hc
    have h3 := Nat.mul_le_mul (Nat.succ_le_of_lt hc.1) (Nat.succ_le_of_lt hc.2)
    have h4 := Nat.lt_succ_sqrt N
    omega
  have h2 : n ≤ Nat.sqrt N → m ≤ Nat.sqrt N → n * m ≤ N := fun a b =>
    (Nat.mul_le_mul a b).trans (Nat.sqrt_le N)
  generalize n * m = k at *
  split_ifs <;> omega

/-- **The hyperbola split at the weld.** The orientation over the whole region (`= ⌊√N⌋`, the
self-relations) is its source side plus its sink side less the square at the weld:
`⌊√N⌋ = Σ_{n ≤ √N} λ(n)⌊N/n⌋ + Σ_{m ≤ √N} L(N/m) − L(√N)·⌊√N⌋`. -/
theorem the_hyperbola_split_at_the_weld (N : ℕ) :
    (Nat.sqrt N : ℤ) =
      ∑ n ∈ Ioc 0 (Nat.sqrt N), orient n * ((N / n : ℕ) : ℤ)
        + ∑ m ∈ Ioc 0 (Nat.sqrt N), L (N / m) - L (Nat.sqrt N) * Nat.sqrt N := by
  classical
  have total : ((Nat.sqrt N : ℕ) : ℤ)
      = ∑ n ∈ Ioc 0 N, ∑ m ∈ Ioc 0 N, orient n * (if n * m ≤ N then 1 else 0) := by
    rw [← the_orientation_against_the_covers_is_the_doubled_covers N]
    refine sum_congr rfl fun n hn => ?_
    rw [← mul_sum, ← sum_filter, sum_const, filter_mul_le_right (mem_Ioc.mp hn).1]
    simp
  have A : ∑ n ∈ Ioc 0 N, ∑ m ∈ Ioc 0 N, orient n * (if n * m ≤ N ∧ n ≤ Nat.sqrt N then 1 else 0)
      = ∑ n ∈ Ioc 0 (Nat.sqrt N), orient n * ((N / n : ℕ) : ℤ) := by
    rw [← filter_le_sqrt N, sum_filter]
    refine sum_congr rfl fun n hn => ?_
    by_cases hs : n ≤ Nat.sqrt N
    · simp only [hs, and_true, if_true]
      rw [← mul_sum, ← sum_filter, sum_const, filter_mul_le_right (mem_Ioc.mp hn).1]; simp
    · simp only [hs, and_false, if_false, mul_zero, sum_const_zero]
  have B : ∑ n ∈ Ioc 0 N, ∑ m ∈ Ioc 0 N, orient n * (if n * m ≤ N ∧ m ≤ Nat.sqrt N then 1 else 0)
      = ∑ m ∈ Ioc 0 (Nat.sqrt N), L (N / m) := by
    rw [sum_comm, ← filter_le_sqrt N, sum_filter]
    refine sum_congr rfl fun m hm => ?_
    by_cases hs : m ≤ Nat.sqrt N
    · simp only [hs, and_true, if_true, mul_ite, mul_one, mul_zero]
      rw [← sum_filter, filter_mul_le_left (mem_Ioc.mp hm).1]; rfl
    · simp only [hs, and_false, if_false, mul_zero, sum_const_zero]
  have C : ∑ n ∈ Ioc 0 N, ∑ m ∈ Ioc 0 N, orient n * (if n ≤ Nat.sqrt N ∧ m ≤ Nat.sqrt N then 1 else 0)
      = L (Nat.sqrt N) * Nat.sqrt N := by
    have h : ∀ n m : ℕ, orient n * (if n ≤ Nat.sqrt N ∧ m ≤ Nat.sqrt N then (1:ℤ) else 0)
        = (if n ≤ Nat.sqrt N then orient n else 0) * (if m ≤ Nat.sqrt N then 1 else 0) := by
      intro n m; split_ifs <;> simp_all
    simp_rw [h, ← mul_sum, ← sum_mul, ← sum_filter, filter_le_sqrt N, sum_const]
    simp [L]
  conv_lhs => rw [total]
  simp_rw [region_split N, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  rw [A, B, C]

/-! ## Step 3 — the return into the ambient fixes the drift: `returning_into_the_ambient_fixes_the_content`,
unchanged -/

theorem the_drift_returning_into_the_ambient_is_at_the_weld (t : ℝ)
    (h : TheTotalsZeroIsTheClosure.ReturnsIntoTheAmbient (driftContent t)) :
    RHConverterFixedPointAssembly.zUnifier (driftContent t) = driftContent t ∧
      driftDepth = 1 / 2 ∧ ∀ ε > 0, DriftBound (1 / 2 + ε) := by
  have hfix := TheTotalsZeroIsTheClosure.returning_into_the_ambient_fixes_the_content h
  have hre : driftDepth = 1 / 2 := by
    have := congrArg Complex.re hfix
    rw [the_drifts_presentations] at this
    simp [driftContent] at this; linarith
  exact ⟨hfix, hre, driftDepth_le_half_iff.mp hre.le⟩

/-- What the hypothesis of step 3 is, in the kernel. -/
theorem returning_into_the_ambient_iff_drift_at_the_weld (t : ℝ) :
    TheTotalsZeroIsTheClosure.ReturnsIntoTheAmbient (driftContent t) ↔ driftDepth = 1 / 2 := by
  rw [TheTotalsZeroIsTheClosure.returning_into_the_ambient_iff_the_weld]; rfl

#print axioms the_orientation_is_forced
#print axioms driftDepth_le_half_iff
#print axioms the_end_exchange_reflects_the_depth
#print axioms the_hyperbola_split_at_the_weld
#print axioms the_drift_returning_into_the_ambient_is_at_the_weld
#print axioms returning_into_the_ambient_iff_drift_at_the_weld

/-! ## §4 — the hyperbola split as a sink; which reading returns into the ambient -/

open RET.Neuro.PlasticRegisterIsForced (Sink sink_subsingleton_forces_injective)

/-- The region's source side under the factor reading. -/
def sourceSide (N : ℕ) : ℤ := ∑ n ∈ Ioc 0 (Nat.sqrt N), orient n * ((N / n : ℕ) : ℤ)
/-- The region's sink side under the factor reading. -/
def sinkSide (N : ℕ) : ℤ := ∑ m ∈ Ioc 0 (Nat.sqrt N), L (N / m)
/-- The square at the weld, where the two sides meet. -/
def corner (N : ℕ) : ℤ := L (Nat.sqrt N) * Nat.sqrt N

theorem the_whole_is_its_two_sides (N : ℕ) : sourceSide N + sinkSide N - corner N = Nat.sqrt N :=
  (the_hyperbola_split_at_the_weld N).symm

/-- The whole's reading of the region from its two sides. -/
def wholeReading (N : ℕ) (p : ℤ × ℤ) : ℤ := p.1 + p.2 - corner N

/-- **The hyperbola split as a sink**: the carrier holds the source side; from it and the whole's value
the sink side is recovered. -/
def hyperbolaSink (N : ℕ) : Sink (wholeReading N) where
  Carrier := ℤ
  send := Prod.fst
  recover w a := (a, w - a + corner N)
  recovers := by intro p; ext <;> simp [wholeReading] <;> ring

/-- **F — on the actual sides the sink recovers the sink side from the whole's value `⌊√N⌋`.** -/
theorem the_hyperbola_sink_recovers_the_sides (N : ℕ) :
    (hyperbolaSink N).recover (Nat.sqrt N) (sourceSide N) = (sourceSide N, sinkSide N) := by
  have := the_whole_is_its_two_sides N
  ext <;> simp [hyperbolaSink] <;> linarith

/-- The region's two presentations under a reading: its source side and its sink side. -/
def SidePres (a b : ℤ) : Type := {x : ℤ // x = a ∨ x = b}

/-- The return sends each presentation to the whole it belongs to. -/
def sideReturn (a b w : ℤ) (_ : SidePres a b) : ℤ := w

/-- **F — a sink of the return with an undifferentiated carrier exists exactly when the two sides are
one.** -/
theorem returns_into_the_ambient_iff_sides_equal (a b w : ℤ) :
    (∃ E : Sink (sideReturn a b w), Subsingleton E.Carrier) ↔ a = b := by
  constructor
  · rintro ⟨E, hE⟩
    have hinj := sink_subsingleton_forces_injective E hE
    have := hinj (a₁ := ⟨a, Or.inl rfl⟩) (a₂ := ⟨b, Or.inr rfl⟩) rfl
    exact congrArg Subtype.val this
  · intro hab
    refine ⟨⟨PUnit, fun _ => PUnit.unit, fun _ _ => ⟨a, Or.inl rfl⟩, fun z => ?_⟩, inferInstance⟩
    apply Subtype.ext
    rcases z.2 with h | h <;> simp [h, hab]

/-- **F — the factor reading returns into the ambient exactly when its source and sink sides agree.** -/
theorem factor_reading_returns_into_the_ambient_iff (N : ℕ) :
    (∃ E : Sink (sideReturn (sourceSide N) (sinkSide N) (Nat.sqrt N)), Subsingleton E.Carrier) ↔
      sourceSide N = sinkSide N :=
  returns_into_the_ambient_iff_sides_equal _ _ _

/-- The composite reading's source side: the region over `n ≤ √N`, each point read by `λ(nm)`. -/
def compSourceSide (N : ℕ) : ℤ :=
  ∑ n ∈ Ioc 0 (Nat.sqrt N), ∑ m ∈ Ioc 0 N, orient n * orient m * (if n * m ≤ N then 1 else 0)
/-- The composite reading's sink side: the region over `m ≤ √N`. -/
def compSinkSide (N : ℕ) : ℤ :=
  ∑ m ∈ Ioc 0 (Nat.sqrt N), ∑ n ∈ Ioc 0 N, orient n * orient m * (if n * m ≤ N then 1 else 0)

/-- **F — the exchange `n ↔ m` carries the composite source side onto the sink side, and they are
equal.** -/
theorem the_exchange_identifies_the_composite_sides (N : ℕ) : compSourceSide N = compSinkSide N := by
  unfold compSourceSide compSinkSide
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [mul_comm (orient a) (orient b), mul_comm a b]

/-- **F — the composite reading returns into the ambient**: its two presentations are one, so the
return destroys nothing with the undifferentiated sink as carrier. -/
theorem the_composite_reading_returns_into_the_ambient (N : ℕ) :
    ∃ E : Sink (sideReturn (compSourceSide N) (compSinkSide N) (compSourceSide N)),
      Subsingleton E.Carrier :=
  (returns_into_the_ambient_iff_sides_equal _ _ _).mpr (the_exchange_identifies_the_composite_sides N)

theorem compSourceSide_eq (N : ℕ) :
    compSourceSide N = ∑ n ∈ Ioc 0 (Nat.sqrt N), orient n * L (N / n) := by
  unfold compSourceSide
  refine sum_congr rfl fun n hn => ?_
  have hn0 : 0 < n := (mem_Ioc.mp hn).1
  simp only [mul_assoc, ← mul_sum]
  congr 1
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, filter_mul_le_right hn0]; rfl

/-- **F — the composite split at the weld**: the whole region under the composite reading is its source
side plus its (equal) sink side less the square at the weld. -/
theorem the_composite_split_at_the_weld (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ∑ m ∈ Ioc 0 N, orient n * orient m * (if n * m ≤ N then 1 else 0)
      = 2 * compSourceSide N - L (Nat.sqrt N) * L (Nat.sqrt N) := by
  classical
  have A : ∑ n ∈ Ioc 0 N, ∑ m ∈ Ioc 0 N,
      orient n * orient m * (if n * m ≤ N ∧ n ≤ Nat.sqrt N then 1 else 0) = compSourceSide N := by
    unfold compSourceSide
    rw [← filter_le_sqrt N, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hs : n ≤ Nat.sqrt N
    · simp only [hs, and_true, if_true]
    · simp only [hs, and_false, if_false, mul_zero, sum_const_zero]
  have B : ∑ n ∈ Ioc 0 N, ∑ m ∈ Ioc 0 N,
      orient n * orient m * (if n * m ≤ N ∧ m ≤ Nat.sqrt N then 1 else 0) = compSinkSide N := by
    unfold compSinkSide
    rw [sum_comm, ← filter_le_sqrt N, sum_filter]
    refine sum_congr rfl fun m _ => ?_
    by_cases hs : m ≤ Nat.sqrt N
    · simp only [hs, and_true, if_true]
    · simp only [hs, and_false, if_false, mul_zero, sum_const_zero]
  have C : ∑ n ∈ Ioc 0 N, ∑ m ∈ Ioc 0 N,
      orient n * orient m * (if n ≤ Nat.sqrt N ∧ m ≤ Nat.sqrt N then 1 else 0)
        = L (Nat.sqrt N) * L (Nat.sqrt N) := by
    have h : ∀ n m : ℕ, orient n * orient m * (if n ≤ Nat.sqrt N ∧ m ≤ Nat.sqrt N then (1:ℤ) else 0)
        = (if n ≤ Nat.sqrt N then orient n else 0) * (if m ≤ Nat.sqrt N then orient m else 0) := by
      intro n m; split_ifs <;> simp_all
    simp_rw [h, ← mul_sum, ← sum_mul, ← sum_filter, filter_le_sqrt N]
    rfl
  simp_rw [region_split N, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  rw [A, B, C, ← the_exchange_identifies_the_composite_sides]; ring

#print axioms the_hyperbola_sink_recovers_the_sides
#print axioms factor_reading_returns_into_the_ambient_iff
#print axioms the_composite_reading_returns_into_the_ambient
#print axioms the_composite_split_at_the_weld

/-! ## §5 — where the drift's two presentations sit: the factor reading's two halves; and what the
composite symmetry carries -/

/-- **F — the factor reading's source side reads the source half of the ruler.** Every `n ≤ √N` sits at
depth at most `½`. -/
theorem the_source_side_reads_the_source_half {N n : ℕ} (hN : 1 < N) (hn : 0 < n)
    (hs : n ≤ Nat.sqrt N) : rulerDepth N n ≤ 1 / 2 := by
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hl : 0 < Real.log N := Real.log_pos hN'
  have hsq : (n : ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have := (Nat.mul_le_mul hs hs).trans (Nat.sqrt_le N)
    rw [sq]; exact_mod_cast this
  have hlog : Real.log n ≤ Real.log (Real.sqrt N) :=
    Real.log_le_log (by exact_mod_cast hn) hsq
  rw [Real.log_sqrt (by linarith)] at hlog
  unfold rulerDepth
  rw [div_le_iff₀ hl]; linarith

/-- **F — the factor reading's sink side reads the sink half.** Every scale `N/m` with `m ≤ √N` sits at
depth at least `½`: the ends' exchange carries the source half onto it. -/
theorem the_sink_side_reads_the_sink_half {N m : ℕ} (hN : 1 < N) (hm : 0 < m)
    (hs : m ≤ Nat.sqrt N) : 1 / 2 ≤ rulerDepth N ((N : ℝ) / m) := by
  rw [the_end_exchange_reflects_the_depth (by exact_mod_cast hN) (by exact_mod_cast hm)]
  linarith [the_source_side_reads_the_source_half hN hm hs]

/-- A reading of the covers, its running balance, and its drift bound. -/
def balanceOf (f : ℕ → ℤ) (N : ℕ) : ℤ := ∑ n ∈ Ioc 0 N, f n

def DriftBoundOf (f : ℕ → ℤ) (σ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → |(balanceOf f N : ℝ)| ≤ C * (N : ℝ) ^ σ

/-- The composite reading's two sides, for any reading `f`. -/
def compSourceOf (f : ℕ → ℤ) (N : ℕ) : ℤ :=
  ∑ n ∈ Ioc 0 (Nat.sqrt N), ∑ m ∈ Ioc 0 N, f n * f m * (if n * m ≤ N then 1 else 0)
def compSinkOf (f : ℕ → ℤ) (N : ℕ) : ℤ :=
  ∑ m ∈ Ioc 0 (Nat.sqrt N), ∑ n ∈ Ioc 0 N, f n * f m * (if n * m ≤ N then 1 else 0)

/-- **F — the composite symmetry is the reading's commutativity**: for every reading, the exchange
identifies the composite sides. -/
theorem the_composite_sides_agree_for_every_reading (f : ℕ → ℤ) (N : ℕ) :
    compSourceOf f N = compSinkOf f N := by
  unfold compSourceOf compSinkOf
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [mul_comm (f a) (f b), mul_comm a b]

theorem compSourceSide_is_the_orientations (N : ℕ) : compSourceSide N = compSourceOf orient N := rfl

/-- **F — the trivial reading drifts at depth one**: its balance is `N`, so no depth below `1` bounds
it. -/
theorem the_trivial_reading_drifts_at_one {σ : ℝ} (hσ : σ < 1) :
    ¬ DriftBoundOf (fun _ => 1) σ := by
  rintro ⟨C, hC⟩
  have hbal : ∀ N : ℕ, (balanceOf (fun _ => (1 : ℤ)) N : ℝ) = N := fun N => by simp [balanceOf]
  have ht : Filter.Tendsto (fun x : ℝ => x ^ (1 - σ)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by linarith)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (ht.eventually_gt_atTop C)
  set N := ⌈max M 1⌉₊ + 1
  have hN1 : (1 : ℝ) ≤ N := by simp [N]
  have hNM : M ≤ (N : ℝ) := by
    have := Nat.le_ceil (max M 1); simp only [N]; push_cast; linarith [le_max_left M 1]
  have hpos : (0 : ℝ) < N := by linarith
  have h := hC N (by exact_mod_cast hN1)
  rw [hbal, abs_of_pos hpos] at h
  have hsplit : (N : ℝ) ^ (1 - σ) = N / (N : ℝ) ^ σ := by
    rw [Real.rpow_sub hpos, Real.rpow_one]
  have hle : (N : ℝ) ^ (1 - σ) ≤ C := by
    rw [hsplit, div_le_iff₀ (Real.rpow_pos_of_pos hpos σ)]; linarith
  linarith [hM N hNM]

/-- **F — load-bearing check: the composite symmetry does not place a drift.** The trivial reading has
equal composite sides at every scale and its drift is not at the weld. So a link from the drift's
presentations to the composite sides must carry what is specific to the orientation (its forcing, §1,
and its exact landing on the self-relations, §2), not the exchange symmetry alone. -/
theorem the_composite_symmetry_does_not_place_the_drift :
    ∃ f : ℕ → ℤ, (∀ N, compSourceOf f N = compSinkOf f N) ∧ ¬ DriftBoundOf f (1 / 2 + 1 / 4) :=
  ⟨fun _ => 1, the_composite_sides_agree_for_every_reading _,
    the_trivial_reading_drifts_at_one (by norm_num)⟩

#print axioms the_source_side_reads_the_source_half
#print axioms the_sink_side_reads_the_sink_half
#print axioms the_composite_symmetry_does_not_place_the_drift

/-! ## §6 — the running balance read at every sink-side scale lands exactly on the self-relations -/

/-- **F — THE BALANCE AT EVERY SCALE IS THE SELF-RELATIONS.** The running balance read at every
sink-side scale `N/m` sums exactly to the number of self-composed covers:
`∑_{m ≤ N} L(⌊N/m⌋) = ⌊√N⌋`. -/
theorem the_balance_at_every_scale_is_the_self_relations (N : ℕ) :
    ∑ m ∈ Ioc 0 N, L (N / m) = Nat.sqrt N := by
  classical
  rw [← the_orientation_against_the_covers_is_the_doubled_covers N]
  have h1 : ∀ m ∈ Ioc 0 N, L (N / m) = ∑ n ∈ Ioc 0 N, if n * m ≤ N then orient n else 0 := by
    intro m hm; rw [← sum_filter, filter_mul_le_left (mem_Ioc.mp hm).1]; rfl
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [← sum_filter, filter_mul_le_right (mem_Ioc.mp hn).1, sum_const, Nat.card_Ioc, Nat.sub_zero,
    nsmul_eq_mul, mul_comm]

/-- **F — the trivial reading misses the self-relations.** Its balance read at every sink-side scale
already exceeds `⌊√N⌋` at the first scale (`m = 1` contributes `N`), for every `N ≥ 2`. -/
theorem the_trivial_reading_misses_the_self_relations {N : ℕ} (hN : 2 ≤ N) :
    (Nat.sqrt N : ℤ) < ∑ m ∈ Ioc 0 N, balanceOf (fun _ => 1) (N / m) := by
  have hterm : (N : ℤ) ≤ ∑ m ∈ Ioc 0 N, balanceOf (fun _ => 1) (N / m) := by
    have h1 : (1 : ℕ) ∈ Ioc 0 N := by simp; omega
    have := single_le_sum (f := fun m => balanceOf (fun _ => (1 : ℤ)) (N / m))
      (fun m _ => by unfold balanceOf; exact sum_nonneg fun _ _ => zero_le_one) h1
    simpa [balanceOf] using this
  have hlt : Nat.sqrt N < N := Nat.sqrt_lt_self (by omega)
  have : (Nat.sqrt N : ℤ) < N := by exact_mod_cast hlt
  linarith

#print axioms the_balance_at_every_scale_is_the_self_relations
#print axioms the_trivial_reading_misses_the_self_relations

/-! ## §7 — the drift's sink presentation: `L` read across every scale `N/m`; its depth is the weld;
the source presentation is recovered from it -/

/-- **The drift's sink presentation**: the running balance read at every sink-side scale `N/m`. -/
def sinkPresentation (N : ℕ) : ℤ := ∑ m ∈ Ioc 0 N, L (N / m)

theorem sinkPresentation_eq (N : ℕ) : sinkPresentation N = Nat.sqrt N :=
  the_balance_at_every_scale_is_the_self_relations N

/-- A reading of scale bounded at depth `σ` on the ruler. -/
def BoundedAtDepth (g : ℕ → ℤ) (σ : ℝ) : Prop := ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → |(g N : ℝ)| ≤ C * (N : ℝ) ^ σ

theorem sinkPresentation_bounded_at_the_weld : BoundedAtDepth sinkPresentation (1 / 2) := by
  refine ⟨1, fun N _ => ?_⟩
  rw [sinkPresentation_eq, one_mul, ← Real.sqrt_eq_rpow]
  have h : ((Nat.sqrt N : ℤ) : ℝ) = (Nat.sqrt N : ℝ) := by push_cast; rfl
  rw [h, abs_of_nonneg (by positivity), Real.le_sqrt (by positivity) (by positivity), sq]
  exact_mod_cast Nat.sqrt_le N

theorem sinkPresentation_not_bounded_below_the_weld {σ : ℝ} (hσ : σ < 1 / 2) :
    ¬ BoundedAtDepth sinkPresentation σ := by
  rintro ⟨C, hC⟩
  have ht : Filter.Tendsto (fun x : ℝ => x ^ (1 - 2 * σ)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by linarith)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (ht.eventually_gt_atTop C)
  set k := ⌈max M 1⌉₊ + 1
  have hk1n : 1 ≤ k := Nat.le_add_left 1 _
  have hkM : M ≤ (k : ℝ) := by
    have := Nat.le_ceil (max M 1); simp only [k]; push_cast; linarith [le_max_left M 1]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1n
  have h := hC (k * k) (Nat.mul_le_mul hk1n hk1n)
  rw [sinkPresentation_eq, Nat.sqrt_eq] at h
  have hsq : (((k * k : ℕ) : ℝ)) ^ σ = (k : ℝ) ^ (2 * σ) := by
    rw [show ((k * k : ℕ) : ℝ) = (k : ℝ) ^ (2 : ℝ) by push_cast; rw [Real.rpow_two]; ring,
      ← Real.rpow_mul hkpos.le]
  have hk' : ((k : ℤ) : ℝ) = (k : ℝ) := by push_cast; rfl
  rw [hsq, hk', abs_of_pos hkpos] at h
  have hsplit : (k : ℝ) ^ (1 - 2 * σ) = k / (k : ℝ) ^ (2 * σ) := by
    rw [Real.rpow_sub hkpos, Real.rpow_one]
  have hle : (k : ℝ) ^ (1 - 2 * σ) ≤ C := by
    rw [hsplit, div_le_iff₀ (Real.rpow_pos_of_pos hkpos _)]; linarith
  linarith [hM k hkM]

/-- **F — THE SINK PRESENTATION SITS EXACTLY AT THE WELD.** `½` is the least depth bounding it. -/
theorem the_sink_presentation_is_at_the_weld :
    IsLeast {σ | BoundedAtDepth sinkPresentation σ} (1 / 2) :=
  ⟨sinkPresentation_bounded_at_the_weld, fun _ h =>
    le_of_not_gt fun hlt => sinkPresentation_not_bounded_below_the_weld hlt h⟩

/-- **F — THE SOURCE PRESENTATION IS RECOVERED FROM THE SINK PRESENTATION.** The running balance is the
self-relation counts at every scale, read by the Möbius orientation: `L(N) = ∑_{n ≤ N} μ(n) ⌊√(N/n)⌋`. -/
theorem the_source_is_recovered_from_the_sink (N : ℕ) :
    L N = ∑ n ∈ Ioc 0 N, (ArithmeticFunction.moebius n : ℤ) * sinkPresentation (N / n) := by
  have h1 : orient = (ArithmeticFunction.moebius : ArithmeticFunction ℤ) * (orient * (ζ : ArithmeticFunction ℤ)) := by
    rw [mul_comm orient, ← mul_assoc, moebius_mul_coe_zeta, one_mul]
  have hsum : ∀ K : ℕ, ∑ m ∈ Ioc 0 K, (orient * (ζ : ArithmeticFunction ℤ)) m = sinkPresentation K :=
    fun K => by
      rw [sum_Ioc_mul_zeta_eq_sum, the_orientation_against_the_covers_is_the_doubled_covers,
        sinkPresentation_eq]
  unfold L
  conv_lhs => rw [h1]
  rw [sum_Ioc_mul_eq_sum_sum]
  simp_rw [hsum]

#print axioms the_sink_presentation_is_at_the_weld
#print axioms the_source_is_recovered_from_the_sink

/-! ## §8 — the source balance is the self-relation-free balance read along the doubled covers, and the
two orientations have one depth above the weld -/

/-- The Möbius orientation's running balance: the orientation on the covers with no self-composition. -/
def M (N : ℕ) : ℤ := ∑ n ∈ Ioc 0 N, (moebius n : ℤ)

theorem M_zero : M 0 = 0 := by simp [M]
theorem L_zero : L 0 = 0 := by simp [L]

theorem filter_sq_le {N n : ℕ} (hn : 0 < n) :
    (Ioc 0 (Nat.sqrt N)).filter (fun k => n * (k * k) ≤ N) = Ioc 0 (Nat.sqrt (N / n)) := by
  ext k
  simp only [mem_filter, mem_Ioc]
  have key : k ≤ Nat.sqrt (N / n) ↔ n * (k * k) ≤ N := by
    rw [Nat.le_sqrt, Nat.le_div_iff_mul_le hn, mul_comm (k * k) n]
  constructor
  · rintro ⟨⟨h0, _⟩, h⟩; exact ⟨h0, key.mpr h⟩
  · rintro ⟨h0, h⟩
    exact ⟨⟨h0, h.trans (Nat.sqrt_le_sqrt (Nat.div_le_self N n))⟩, key.mp h⟩

/-- **F — THE SOURCE BALANCE IS THE SELF-RELATION-FREE BALANCE ALONG THE DOUBLED COVERS.**
`L(N) = ∑_{k ≤ √N} M(⌊N/k²⌋)`. -/
theorem the_source_is_the_free_balance_along_the_doubled_covers (N : ℕ) :
    L N = ∑ k ∈ Ioc 0 (Nat.sqrt N), M (N / (k * k)) := by
  classical
  have h : ∀ n ∈ Ioc 0 N, (moebius n : ℤ) * sinkPresentation (N / n)
      = ∑ k ∈ Ioc 0 (Nat.sqrt N), if n * (k * k) ≤ N then (moebius n : ℤ) else 0 := by
    intro n hn
    rw [sinkPresentation_eq, ← sum_filter, filter_sq_le (mem_Ioc.mp hn).1, sum_const, Nat.card_Ioc,
      Nat.sub_zero, nsmul_eq_mul, mul_comm]
  rw [the_source_is_recovered_from_the_sink, sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have hk0 : 0 < k * k := Nat.mul_pos (mem_Ioc.mp hk).1 (mem_Ioc.mp hk).1
  rw [← sum_filter, filter_mul_le_left hk0]; rfl

theorem sqrt_div_sq {N k : ℕ} (hk : 0 < k) : Nat.sqrt (N / (k * k)) = Nat.sqrt N / k := by
  refine eq_of_forall_le_iff fun j => ?_
  rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (Nat.mul_pos hk hk), Nat.le_div_iff_mul_le hk, Nat.le_sqrt,
    show j * j * (k * k) = j * k * (j * k) by ring]

/-- Grouping the pairs `(k, j)` with `k · j ≤ R` by their product. -/
theorem reindex_by_product (R : ℕ) (f G : ℕ → ℤ) :
    ∑ k ∈ Ioc 0 R, ∑ j ∈ Ioc 0 (R / k), f k * G (k * j)
      = ∑ r ∈ Ioc 0 R, (∑ k ∈ r.divisors, f k) * G r := by
  simp_rw [sum_mul]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.1 * x.2, x.1⟩) (fun y _ => ⟨y.2, y.1 / y.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, j⟩ hx
    simp only [mem_sigma, mem_Ioc] at hx ⊢
    obtain ⟨⟨hk0, _⟩, hj0, hjR⟩ := hx
    rw [Nat.le_div_iff_mul_le hk0] at hjR
    refine ⟨⟨Nat.mul_pos hk0 hj0, by rw [mul_comm]; exact hjR⟩, ?_⟩
    rw [Nat.mem_divisors]; exact ⟨Dvd.intro j rfl, (Nat.mul_pos hk0 hj0).ne'⟩
  · rintro ⟨r, k⟩ hy
    simp only [mem_sigma, mem_Ioc] at hy ⊢
    obtain ⟨⟨hr0, hrR⟩, hk⟩ := hy
    have hk0 : 0 < k := Nat.pos_of_mem_divisors hk
    have hkr : k ≤ r := Nat.divisor_le hk
    exact ⟨⟨hk0, hkr.trans hrR⟩, Nat.div_pos hkr hk0, Nat.div_le_div_right hrR⟩
  · rintro ⟨k, j⟩ hx
    simp only [mem_sigma, mem_Ioc] at hx
    simp [Nat.mul_div_cancel_left _ hx.1.1]
  · rintro ⟨r, k⟩ hy
    simp only [mem_sigma] at hy
    simp [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hy.2)]
  · rintro ⟨k, j⟩ _; rfl

/-- **F — CONVERSELY, THE SELF-RELATION-FREE BALANCE IS RECOVERED FROM THE SOURCE BALANCE.**
`M(N) = ∑_{k ≤ √N} μ(k) L(⌊N/k²⌋)`. -/
theorem the_free_balance_is_recovered_from_the_source (N : ℕ) :
    M N = ∑ k ∈ Ioc 0 (Nat.sqrt N), (moebius k : ℤ) * L (N / (k * k)) := by
  classical
  have step : ∀ k ∈ Ioc 0 (Nat.sqrt N), (moebius k : ℤ) * L (N / (k * k))
      = ∑ j ∈ Ioc 0 (Nat.sqrt N / k),
          (fun k => (moebius k : ℤ)) k * (fun r => M (N / (r * r))) (k * j) := by
    intro k hk
    have hk0 := (mem_Ioc.mp hk).1
    rw [the_source_is_the_free_balance_along_the_doubled_covers, sqrt_div_sq hk0, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    dsimp only
    rw [Nat.div_div_eq_div_mul, show k * k * (j * j) = k * j * (k * j) by ring]
  rw [sum_congr rfl step,
    reindex_by_product (Nat.sqrt N) (fun k => (moebius k : ℤ)) (fun r => M (N / (r * r)))]
  have hdiv : ∀ r : ℕ, ∑ k ∈ r.divisors, (moebius k : ℤ) = if r = 1 then 1 else 0 := by
    intro r
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
  simp_rw [hdiv, ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq']
  split_ifs with h
  · simp
  · have h0 : Nat.sqrt N = 0 := by simp only [mem_Ioc, not_and, not_le] at h; omega
    rw [Nat.sqrt_eq_zero.mp h0, M_zero]

/-- **F — transfer along the doubled covers.** Above the weld, a balance read along the doubled covers
with weights of size at most one stays at the depth of the balance it reads: the doubled covers'
weights `k^{−2σ}` are summable exactly there. -/
theorem transfer_along_the_doubled_covers {F : ℕ → ℤ} (c : ℕ → ℤ) (hc : ∀ k, |c k| ≤ 1)
    {σ : ℝ} (hσ : 1 / 2 < σ) (hF : BoundedAtDepth F σ) :
    BoundedAtDepth (fun N => ∑ k ∈ Ioc 0 (Nat.sqrt N), c k * F (N / (k * k))) σ := by
  obtain ⟨C, hC⟩ := hF
  have hC0 : 0 ≤ C := by
    have := hC 1 le_rfl; simp at this; linarith [abs_nonneg ((F 1 : ℤ) : ℝ)]
  have hsum : Summable (fun k : ℕ => (k : ℝ) ^ (-(2 * σ))) := Real.summable_nat_rpow.mpr (by linarith)
  refine ⟨C * ∑' k : ℕ, (k : ℝ) ^ (-(2 * σ)), fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  show |(((∑ k ∈ Ioc 0 (Nat.sqrt N), c k * F (N / (k * k)) : ℤ)) : ℝ)| ≤ _
  calc |(((∑ k ∈ Ioc 0 (Nat.sqrt N), c k * F (N / (k * k)) : ℤ)) : ℝ)|
      ≤ ∑ k ∈ Ioc 0 (Nat.sqrt N), |((F (N / (k * k)) : ℤ) : ℝ)| := by
        push_cast
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
        rw [abs_mul]
        have : |((c k : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast hc k
        exact mul_le_of_le_one_left (abs_nonneg _) this
    _ ≤ ∑ k ∈ Ioc 0 (Nat.sqrt N), C * (N : ℝ) ^ σ * (k : ℝ) ^ (-(2 * σ)) := by
        refine sum_le_sum fun k hk => ?_
        have hk0 : 0 < k := (mem_Ioc.mp hk).1
        have hkk : 1 ≤ N / (k * k) := by
          rw [Nat.le_div_iff_mul_le (Nat.mul_pos hk0 hk0), one_mul]
          exact (Nat.mul_le_mul (mem_Ioc.mp hk).2 (mem_Ioc.mp hk).2).trans (Nat.sqrt_le N)
        refine (hC _ hkk).trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hC0
        have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
        have hfl : ((N / (k * k) : ℕ) : ℝ) ≤ (N : ℝ) / ((k : ℝ) * k) := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self N (k * k)
        calc ((N / (k * k) : ℕ) : ℝ) ^ σ ≤ ((N : ℝ) / ((k : ℝ) * k)) ^ σ :=
              Real.rpow_le_rpow (by positivity) hfl (by linarith)
          _ = (N : ℝ) ^ σ * (k : ℝ) ^ (-(2 * σ)) := by
              rw [Real.div_rpow hNpos.le (by positivity), Real.mul_rpow hkpos.le hkpos.le,
                ← Real.rpow_add hkpos, Real.rpow_neg hkpos.le, div_eq_mul_inv, two_mul]
    _ = C * (N : ℝ) ^ σ * ∑ k ∈ Ioc 0 (Nat.sqrt N), (k : ℝ) ^ (-(2 * σ)) := by rw [mul_sum]
    _ ≤ C * (N : ℝ) ^ σ * ∑' k : ℕ, (k : ℝ) ^ (-(2 * σ)) :=
        mul_le_mul_of_nonneg_left (Summable.sum_le_tsum _ (fun k _ => by positivity) hsum) (by positivity)
    _ = C * (∑' k : ℕ, (k : ℝ) ^ (-(2 * σ))) * (N : ℝ) ^ σ := by ring

theorem driftBound_iff (σ : ℝ) : DriftBound σ ↔ BoundedAtDepth L σ := Iff.rfl

/-- **F — THE TWO ORIENTATIONS HAVE ONE DEPTH ABOVE THE WELD.** For every `σ > ½`, the running balance
of the orientation is `O(N^σ)` exactly when the self-relation-free balance is. -/
theorem the_two_orientations_have_one_depth_above_the_weld {σ : ℝ} (hσ : 1 / 2 < σ) :
    DriftBound σ ↔ BoundedAtDepth M σ := by
  rw [driftBound_iff]
  constructor
  · intro h
    have := transfer_along_the_doubled_covers (fun k => (moebius k : ℤ))
      (fun k => abs_moebius_le_one) hσ h
    have hfun : M = fun N => ∑ k ∈ Ioc 0 (Nat.sqrt N), (moebius k : ℤ) * L (N / (k * k)) :=
      funext the_free_balance_is_recovered_from_the_source
    rw [hfun]; exact this
  · intro h
    have := transfer_along_the_doubled_covers (fun _ => (1 : ℤ)) (fun _ => by norm_num) hσ h
    have hfun : L = fun N => ∑ k ∈ Ioc 0 (Nat.sqrt N), (1 : ℤ) * M (N / (k * k)) :=
      funext fun N => by simp [the_source_is_the_free_balance_along_the_doubled_covers N]
    rw [hfun]; exact this

/-- **F — the drift is at the weld exactly when the self-relation-free balance is.** -/
theorem the_drift_is_at_the_weld_iff_the_free_balance_is :
    driftDepth ≤ 1 / 2 ↔ ∀ ε > 0, BoundedAtDepth M (1 / 2 + ε) :=
  driftDepth_le_half_iff.trans
    (forall₂_congr fun ε hε => the_two_orientations_have_one_depth_above_the_weld (by linarith))

#print axioms the_source_is_the_free_balance_along_the_doubled_covers
#print axioms the_free_balance_is_recovered_from_the_source
#print axioms the_two_orientations_have_one_depth_above_the_weld
#print axioms the_drift_is_at_the_weld_iff_the_free_balance_is

/-! ## §9 — the self-relation-free orientation composed with the whole lands on the bedrock -/

/-- **F — THE SELF-RELATION-FREE ORIENTATION AGAINST THE COVERS IS THE BEDROCK.**
`∑_{n ≤ N} μ(n)⌊N/n⌋ = 1` for `N ≥ 1`: composed with the whole, it lands exactly on the single cover `1`. -/
theorem the_free_orientation_against_the_covers_is_the_bedrock {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Ioc 0 N, (moebius n : ℤ) * ((N / n : ℕ) : ℤ) = 1 := by
  rw [← sum_Ioc_mul_zeta_eq_sum, moebius_mul_coe_zeta]
  simp only [one_apply]
  rw [sum_ite_eq']
  simp [mem_Ioc]; omega

/-- **F — THE FREE BALANCE AT EVERY SCALE IS THE BEDROCK.** `∑_{m ≤ N} M(⌊N/m⌋) = 1` for `N ≥ 1`. -/
theorem the_free_balance_at_every_scale_is_the_bedrock {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ Ioc 0 N, M (N / m) = 1 := by
  classical
  rw [← the_free_orientation_against_the_covers_is_the_bedrock hN]
  have h1 : ∀ m ∈ Ioc 0 N,
      M (N / m) = ∑ n ∈ Ioc 0 N, if n * m ≤ N then (moebius n : ℤ) else 0 := by
    intro m hm; rw [← sum_filter, filter_mul_le_left (mem_Ioc.mp hm).1]; rfl
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [← sum_filter, filter_mul_le_right (mem_Ioc.mp hn).1, sum_const, Nat.card_Ioc, Nat.sub_zero,
    nsmul_eq_mul, mul_comm]

#print axioms the_free_orientation_against_the_covers_is_the_bedrock
#print axioms the_free_balance_at_every_scale_is_the_bedrock

end RET.Convergence.TheDriftReturnsToTheWeld
