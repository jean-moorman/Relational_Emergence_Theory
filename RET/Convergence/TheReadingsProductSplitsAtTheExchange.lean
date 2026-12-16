/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheReadingsProductSplitsAtTheExchange — the product of the reading `heatSquare 0` over its nonzero
  zeros splits into the factors whose zeros the ends' exchange fixes and the factors whose zeros it
  does not fix; the second part is entire, `1` at `0`, positive on `[0, ∞)`, vanishes exactly at the
  zeros of the reading whose factor is not fixed, and is identically `1` exactly when
  `RiemannHypothesis` holds

## §1 — the exchange on a factor's zeros

The factor `1 − z²/w` vanishes at the square roots of `w`. `FactorIsFixed w`: the ends' exchange
`zUnifier`, read through the quarter turn, fixes every square root of `w`. Through the quarter turn the
exchange is conjugation (`zUnifier_quarterTurn`), so `FactorIsFixed w ↔ w.im = 0 ∧ 0 ≤ w.re`
(`factorIsFixed_iff`).

## §2 — the two parts

`fixedIndex` and `unfixedIndex` split `zeroIndex (heatSquare 0)` (the nonzero zeros of `heatSquare 0`
with multiplicity) by `FactorIsFixed`; `fixedPart` and `unfixedPart` are the products of `1 − w/wₖ` over
each. `heatSquare 0 w = c · w^m · fixedPart w · unfixedPart w`, `c ≠ 0`
(`heatSquare_eq_fixedPart_mul_unfixedPart`).

## §3 — the unfixed part

`unfixedPart` is entire (`unfixedPart_differentiable`), `unfixedPart 0 = 1` (`unfixedPart_zero`), and it
vanishes exactly at the zeros of `heatSquare 0` whose factor is not fixed (`unfixedPart_eq_zero_iff`).
Conjugate points carry equal orders of `heatSquare 0` (`order_conj`), so conjugation permutes
`unfixedIndex` (`unfixedConj`), `unfixedPart` is real on `ℝ`, and, being nonzero on `[0, ∞)` and `1` at
`0`, it is positive there (`unfixedPart_pos_of_nonneg`).

## §4 — the unfixed part and `RiemannHypothesis`

`unfixedIndex` is empty exactly when `RiemannHypothesis` holds (`isEmpty_unfixedIndex_iff`), and so
`unfixedPart` is identically `1` exactly when `RiemannHypothesis` holds (`unfixedPart_eq_one_iff`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheHeatFamilyIsAProduct
import RET.Convergence.TheReadingAlongAContentsFibre
import Mathlib

namespace RET.Convergence.TheReadingsProductSplitsAtTheExchange

open Complex Filter Topology Set
open scoped ComplexConjugate
open RET.Convergence.TheHeatFamilyIsAProduct (heatSquare heatSquare_sq heatSquare_differentiable
  heatSquare_ne_zero heatSquare_growth cosSquare_conj heatSquare_eq_cosSquare)
open RET.Convergence.TheHeatFamilyOfTheTotal (heatFamily heatFamily_zero_node_iff)
open RET.Convergence.EntireOfOrderLessThanOneIsAProduct (zeroIndex zeroIndex.point
  zeroIndex.point_ne_zero order_ne_top order_pos_of_index entire_of_order_lt_one_is_a_product)
open RET.Convergence.TheQuarterTurnReadsTheWeldAsTheReal (quarterTurn)
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier)

/-! ## §1 — the exchange on a factor's zeros -/

/-- The exchange fixes both zeros `±√w` of the factor `1 − z²/w`. -/
def FactorIsFixed (w : ℂ) : Prop :=
  ∀ z : ℂ, z ^ 2 = w → zUnifier (quarterTurn z) = quarterTurn z

/-- Through the quarter turn, the exchange is conjugation. -/
theorem zUnifier_quarterTurn (z : ℂ) : zUnifier (quarterTurn z) = quarterTurn (conj z) := by
  apply Complex.ext <;> simp [zUnifier, quarterTurn]; ring

theorem quarterTurn_fixed_iff (z : ℂ) : zUnifier (quarterTurn z) = quarterTurn z ↔ z.im = 0 := by
  rw [zUnifier_quarterTurn]
  constructor
  · intro h
    have := congrArg Complex.re h
    simp [quarterTurn] at this
    linarith
  · intro h
    rw [Complex.conj_eq_iff_im.mpr h]

theorem factorIsFixed_iff (w : ℂ) : FactorIsFixed w ↔ w.im = 0 ∧ 0 ≤ w.re := by
  unfold FactorIsFixed
  simp_rw [quarterTurn_fixed_iff]
  constructor
  · intro h
    obtain ⟨z, hz2⟩ : ∃ z : ℂ, z ^ 2 = w := ⟨w ^ (2⁻¹ : ℂ), by simp⟩
    have hz := h z hz2
    rw [← hz2]
    refine ⟨by simp [sq, hz], ?_⟩
    simp only [sq, mul_re, hz, mul_zero, sub_zero]
    exact mul_self_nonneg _
  · rintro ⟨him, hre⟩ z hz
    rw [← hz] at him hre
    simp only [sq, mul_re, mul_im] at him hre
    by_contra hb
    have ha : z.re = 0 := by
      have : 2 * z.re * z.im = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hb
    rw [ha] at hre
    have : 0 < z.im * z.im := mul_self_pos.mpr hb
    linarith

theorem factorIsFixed_zero : FactorIsFixed 0 := (factorIsFixed_iff 0).mpr ⟨rfl, le_rfl⟩

/-! ## §2 — the two parts -/

/-- The nonzero zeros of `heatSquare 0`, with multiplicity, whose factor the exchange fixes. -/
def fixedIndex : Type := {i : zeroIndex (heatSquare 0) // FactorIsFixed i.point}

/-- The nonzero zeros of `heatSquare 0`, with multiplicity, whose factor the exchange does not fix. -/
def unfixedIndex : Type := {i : zeroIndex (heatSquare 0) // ¬ FactorIsFixed i.point}

/-- The product over the factors the exchange fixes. -/
noncomputable def fixedPart (w : ℂ) : ℂ := ∏' i : fixedIndex, (1 - w / i.1.point)

/-- The product over the factors the exchange does not fix. -/
noncomputable def unfixedPart (w : ℂ) : ℂ := ∏' i : unfixedIndex, (1 - w / i.1.point)

theorem heatSquare_factorization :
    Summable (fun i : zeroIndex (heatSquare 0) => ‖i.point‖⁻¹) ∧
    ∃ c : ℂ, c ≠ 0 ∧ ∀ w : ℂ, heatSquare 0 w =
      c * w ^ analyticOrderNatAt (heatSquare 0) 0 * ∏' i : zeroIndex (heatSquare 0), (1 - w / i.point) := by
  obtain ⟨A, B, hgr⟩ := heatSquare_growth 0
  obtain ⟨hs, -, hc⟩ := entire_of_order_lt_one_is_a_product (heatSquare_differentiable 0)
    (heatSquare_ne_zero 0) (by norm_num : (3 / 4 : ℝ) < 1) hgr
  exact ⟨hs, hc⟩

theorem summable_inv_point : Summable (fun i : zeroIndex (heatSquare 0) => ‖i.point‖⁻¹) :=
  heatSquare_factorization.1

/-- A family `1 − w/pᵢ` with `∑ 1/‖pᵢ‖ < ∞` is multipliable. -/
theorem multipliable_factor {ι : Type*} {p : ι → ℂ} (hp : Summable (fun i => ‖p i‖⁻¹)) (w : ℂ) :
    Multipliable (fun i => 1 - w / p i) := by
  have h : Summable (fun i => ‖-(w / p i)‖) := by
    simpa [norm_div, div_eq_mul_inv] using hp.mul_left ‖w‖
  simpa [sub_eq_add_neg] using multipliable_one_add_of_summable h

theorem heatSquare_eq_fixedPart_mul_unfixedPart : ∃ c : ℂ, c ≠ 0 ∧ ∀ w : ℂ,
    heatSquare 0 w = c * w ^ analyticOrderNatAt (heatSquare 0) 0 * fixedPart w * unfixedPart w := by
  obtain ⟨hs, c, hc, hfac⟩ := heatSquare_factorization
  refine ⟨c, hc, fun w => ?_⟩
  set S : Set (zeroIndex (heatSquare 0)) := {i | FactorIsFixed i.point}
  have h1 : Multipliable ((fun i : zeroIndex (heatSquare 0) => 1 - w / i.point) ∘ (↑) : S → ℂ) :=
    multipliable_factor (p := fun i : S => i.1.point) (hs.subtype S) w
  have h2 : Multipliable ((fun i : zeroIndex (heatSquare 0) => 1 - w / i.point) ∘ (↑) : ↑Sᶜ → ℂ) :=
    multipliable_factor (p := fun i : ↑Sᶜ => i.1.point) (hs.subtype Sᶜ) w
  rw [hfac, ← h1.tprod_mul_tprod_compl h2, mul_assoc (c * _)]
  rfl

/-! ## §3 — the unfixed part -/

theorem summable_unfixed : Summable (fun i : unfixedIndex => ‖i.1.point‖⁻¹) :=
  summable_inv_point.subtype {i | ¬ FactorIsFixed i.point}

theorem unfixedPart_hasProdLocallyUniformlyOn :
    HasProdLocallyUniformlyOn (fun (i : unfixedIndex) (w : ℂ) => 1 - w / i.1.point)
      unfixedPart Set.univ := by
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro S _ hS
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  have h := Summable.hasProdUniformlyOn_one_add
    (f := fun (i : unfixedIndex) (w : ℂ) => -(w / i.1.point))
    (u := fun i => |R| * ‖i.1.point‖⁻¹) hS (summable_unfixed.mul_left |R|)
    (Eventually.of_forall fun i w hw => by
      rw [norm_neg, norm_div, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right ((hR w hw).trans (le_abs_self R)) (by positivity))
    (fun i => by fun_prop)
  simpa [← sub_eq_add_neg] using h

theorem unfixedPart_differentiable : Differentiable ℂ unfixedPart := by
  have h := unfixedPart_hasProdLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun s => by
      simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (u := s) (s := (Set.univ : Set ℂ))
        (f := fun (i : unfixedIndex) (w : ℂ) => 1 - w / i.1.point)
        (fun i _ => (by fun_prop : Differentiable ℂ (fun w : ℂ => 1 - w / i.1.point)).differentiableOn))
    isOpen_univ
  exact differentiableOn_univ.mp h

theorem unfixedPart_zero : unfixedPart 0 = 1 := by
  simp [unfixedPart]

/-- A product with a vanishing factor vanishes. -/
theorem hasProd_eq_zero_of_factor {ι : Type*} {f : ι → ℂ} {a : ℂ} (h : HasProd f a) (b : ι)
    (hb : f b = 0) : a = 0 := by
  classical
  refine tendsto_nhds_unique h ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop {b}] with s hs
  exact (Finset.prod_eq_zero (Finset.singleton_subset_iff.mp hs) hb).symm

theorem heatSquare_eq_zero_of_index (i : zeroIndex (heatSquare 0)) : heatSquare 0 i.point = 0 := by
  have hpos := order_pos_of_index i
  have hne : analyticOrderAt (heatSquare 0) i.point ≠ 0 := by
    intro h
    simp [analyticOrderNatAt, h] at hpos
  exact (analyticOrderAt_ne_zero.mp hne).2

/-- A zero of `heatSquare 0` off `0` names a member of `zeroIndex`. -/
noncomputable def indexOf {w : ℂ} (hw : w ≠ 0) (h : heatSquare 0 w = 0) : zeroIndex (heatSquare 0) :=
  ⟨(w, 0), hw, by
    have hne : analyticOrderAt (heatSquare 0) w ≠ 0 :=
      analyticOrderAt_ne_zero.mpr ⟨(heatSquare_differentiable 0).analyticAt w, h⟩
    have htop := order_ne_top (heatSquare_differentiable 0) (heatSquare_ne_zero 0) w
    unfold analyticOrderNatAt
    rcases ENat.ne_top_iff_exists.mp htop with ⟨n, hn⟩
    rw [← hn] at hne ⊢
    simp only [ENat.toNat_coe]
    exact Nat.pos_of_ne_zero (by exact_mod_cast hne)⟩

theorem unfixedPart_eq_zero_iff (w : ℂ) :
    unfixedPart w = 0 ↔ heatSquare 0 w = 0 ∧ ¬ FactorIsFixed w := by
  constructor
  · intro h
    by_contra hcon
    have hall : ∀ i : unfixedIndex, 1 + -(w / i.1.point) ≠ 0 := by
      intro i hi
      have hw : w = i.1.point := by
        have := i.1.point_ne_zero
        field_simp at hi
        linear_combination -hi
      apply hcon
      rw [hw]
      exact ⟨heatSquare_eq_zero_of_index i.1, i.2⟩
    have hsum : Summable (fun i : unfixedIndex => ‖-(w / i.1.point)‖) := by
      simpa [norm_div, div_eq_mul_inv] using summable_unfixed.mul_left ‖w‖
    have := tprod_one_add_ne_zero_of_summable hall hsum
    apply this
    simpa [unfixedPart, sub_eq_add_neg] using h
  · rintro ⟨h0, hfix⟩
    have hw : w ≠ 0 := fun h => hfix (h ▸ factorIsFixed_zero)
    let i : unfixedIndex := ⟨indexOf hw h0, hfix⟩
    exact hasProd_eq_zero_of_factor (multipliable_factor (p := fun i : unfixedIndex => i.1.point)
      summable_unfixed w).hasProd i (by simp [i, indexOf, zeroIndex.point, div_self hw])

/-- Conjugation carries an analytic germ to an analytic germ. -/
theorem analyticAt_conj_conj {g : ℂ → ℂ} {u : ℂ} (hg : AnalyticAt ℂ g u) :
    AnalyticAt ℂ (conj ∘ g ∘ conj) (conj u) := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at hg ⊢
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝 (conj u)) (𝓝 u) := by
    simpa using (Complex.continuous_conj.tendsto (conj u))
  filter_upwards [hc.eventually hg] with z hz
  simpa using hz.conj_conj

/-- Conjugate points carry equal orders of `heatSquare 0`. -/
theorem order_conj (u : ℂ) :
    analyticOrderNatAt (heatSquare 0) (conj u) = analyticOrderNatAt (heatSquare 0) u := by
  set G := heatSquare 0
  have hG := heatSquare_differentiable 0
  have hGc : ∀ z, G (conj z) = conj (G z) := fun z => by
    simp only [G, heatSquare_eq_cosSquare]; exact cosSquare_conj _ z
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (order_ne_top hG (heatSquare_ne_zero 0) u)
  obtain ⟨g, hga, hg0, hgev⟩ := ((hG.analyticAt u).analyticOrderAt_eq_natCast).mp hn.symm
  have hc : analyticOrderAt G (conj u) = n := by
    refine ((hG.analyticAt _).analyticOrderAt_eq_natCast).mpr
      ⟨conj ∘ g ∘ conj, analyticAt_conj_conj hga, by simpa using hg0, ?_⟩
    have hct : Tendsto (conj : ℂ → ℂ) (𝓝 (conj u)) (𝓝 u) := by
      simpa using (Complex.continuous_conj.tendsto (conj u))
    filter_upwards [hct.eventually hgev] with z hz
    have := congrArg conj hz
    rw [← hGc, Complex.conj_conj] at this
    refine (this : heatSquare 0 z = _).trans ?_
    simp [smul_eq_mul, map_mul, map_pow, map_sub, Function.comp_def]
  unfold analyticOrderNatAt
  rw [hc, ← hn]

theorem factorIsFixed_conj (w : ℂ) : FactorIsFixed (conj w) ↔ FactorIsFixed w := by
  simp [factorIsFixed_iff]

/-- Conjugation on a member of `unfixedIndex`. -/
noncomputable def conjIdx (i : unfixedIndex) : unfixedIndex :=
  ⟨⟨(conj i.1.1.1, i.1.1.2), (map_ne_zero _).mpr i.1.2.1, by
      show i.1.1.2 < analyticOrderNatAt (heatSquare 0) (conj i.1.1.1)
      rw [order_conj]; exact i.1.2.2⟩,
   fun h => i.2 ((factorIsFixed_conj i.1.1.1).mp h)⟩

theorem conjIdx_point (i : unfixedIndex) : (conjIdx i).1.point = conj i.1.point := rfl

theorem conjIdx_conjIdx (i : unfixedIndex) : conjIdx (conjIdx i) = i :=
  Subtype.ext (Subtype.ext (Prod.ext (Complex.conj_conj _) rfl))

/-- Conjugation permutes `unfixedIndex`. -/
noncomputable def unfixedConj : unfixedIndex ≃ unfixedIndex :=
  ⟨conjIdx, conjIdx, conjIdx_conjIdx, conjIdx_conjIdx⟩

/-- On `ℝ`, the unfixed part is real. -/
theorem unfixedPart_conj_real (x : ℝ) : conj (unfixedPart x) = unfixedPart x := by
  have hm := multipliable_factor (p := fun i : unfixedIndex => i.1.point) summable_unfixed (x : ℂ)
  have h1 := hm.hasProd.map (starRingEnd ℂ) Complex.continuous_conj
  have h2 : HasProd ((fun i : unfixedIndex => 1 - (x : ℂ) / i.1.point) ∘ unfixedConj)
      (conj (unfixedPart x)) := by
    convert h1 using 1
    funext i
    simp [unfixedConj, conjIdx_point, map_sub, map_div₀]
  have h3 := (Equiv.hasProd_iff unfixedConj).mp h2
  exact h3.unique hm.hasProd

theorem unfixedPart_ne_zero_of_nonneg (x : ℝ) (hx : 0 ≤ x) : unfixedPart x ≠ 0 := by
  intro h
  have := ((unfixedPart_eq_zero_iff x).mp h).2
  exact this ((factorIsFixed_iff _).mpr ⟨by simp, by simpa using hx⟩)

theorem unfixedPart_pos_of_nonneg (x : ℝ) (hx : 0 ≤ x) :
    ∃ r : ℝ, 0 < r ∧ unfixedPart (x : ℂ) = r := by
  have him : ∀ y : ℝ, (unfixedPart y).im = 0 := fun y =>
    Complex.conj_eq_iff_im.mp (unfixedPart_conj_real y)
  have hreal : ∀ y : ℝ, unfixedPart y = ((unfixedPart y).re : ℂ) := fun y =>
    Complex.ext (by simp) (by simp [him y])
  refine ⟨(unfixedPart x).re, ?_, hreal x⟩
  have hcont : Continuous (fun y : ℝ => (unfixedPart y).re) :=
    Complex.continuous_re.comp (unfixedPart_differentiable.continuous.comp Complex.continuous_ofReal)
  by_contra hle
  push Not at hle
  have h0 : (unfixedPart ((0 : ℝ) : ℂ)).re = 1 := by simp [unfixedPart_zero]
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hx hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc ((unfixedPart x).re) ((unfixedPart ((0 : ℝ) : ℂ)).re) by
      rw [h0]; exact ⟨hle, zero_le_one⟩)
  have hy0' : (unfixedPart y).re = 0 := hy0
  apply unfixedPart_ne_zero_of_nonneg y hy.1
  rw [hreal y, hy0', Complex.ofReal_zero]

/-! ## §4 — the unfixed part and `RiemannHypothesis` -/

theorem isEmpty_unfixedIndex_iff : IsEmpty unfixedIndex ↔ RiemannHypothesis := by
  rw [← RET.Convergence.TheReadingAlongAContentsFibre.readsNothingOnlyAtTheMediator_iff_riemannHypothesis,
    RET.Convergence.TheReadingAlongAContentsFibre.readsNothingOnlyAtTheMediator_iff]
  constructor
  · intro hE s hs
    by_contra hre
    set z : ℂ := (s - 1 / 2) / I
    have hqz : quarterTurn z = s := by
      simp only [quarterTurn, z]; field_simp; ring
    have hz0 : heatFamily 0 z = 0 := (heatFamily_zero_node_iff z).mpr (hqz ▸ hs)
    have hzim : z.im ≠ 0 := by
      intro h
      apply hre
      rw [← hqz]
      simp [quarterTurn, h]
    have hfix : ¬ FactorIsFixed (z ^ 2) := fun h => hzim ((quarterTurn_fixed_iff z).mp (h z rfl))
    have hw : z ^ 2 ≠ 0 := fun h => hfix (h ▸ factorIsFixed_zero)
    have h0 : heatSquare 0 (z ^ 2) = 0 := by rw [heatSquare_sq]; exact hz0
    exact hE.false ⟨indexOf hw h0, hfix⟩
  · intro h
    refine ⟨fun i => ?_⟩
    obtain ⟨z, hz, hzim⟩ : ∃ z : ℂ, z ^ 2 = i.1.point ∧ z.im ≠ 0 := by
      by_contra hc
      push Not at hc
      exact i.2 fun z hz => (quarterTurn_fixed_iff z).mpr (hc z hz)
    have hz0 : heatFamily 0 z = 0 := by
      rw [← heatSquare_sq, hz]; exact heatSquare_eq_zero_of_index i.1
    have := h _ ((heatFamily_zero_node_iff z).mp hz0)
    simp [quarterTurn] at this
    exact hzim this

theorem unfixedPart_eq_one_iff : (∀ w : ℂ, unfixedPart w = 1) ↔ RiemannHypothesis := by
  rw [← isEmpty_unfixedIndex_iff]
  constructor
  · intro h
    refine ⟨fun i => ?_⟩
    have h0 := (unfixedPart_eq_zero_iff i.1.point).mpr ⟨heatSquare_eq_zero_of_index i.1, i.2⟩
    rw [h] at h0
    exact one_ne_zero h0
  · intro hE w
    simp [unfixedPart, tprod_empty]

/-! ## §5 — capstone -/

/-- **Capstone — the reading's product splits at the exchange.** `heatSquare 0` is a nonzero constant
times `w^m` times the products over the fixed and the unfixed factors; the unfixed part is entire, `1`
at `0`, positive on `[0, ∞)`, vanishes exactly at the zeros of `heatSquare 0` whose factor is not fixed,
and is identically `1` exactly when `RiemannHypothesis` holds. -/
theorem the_readings_product_splits_at_the_exchange :
    (∀ w : ℂ, FactorIsFixed w ↔ w.im = 0 ∧ 0 ≤ w.re) ∧
    (∃ c : ℂ, c ≠ 0 ∧ ∀ w : ℂ, heatSquare 0 w =
      c * w ^ analyticOrderNatAt (heatSquare 0) 0 * fixedPart w * unfixedPart w) ∧
    Differentiable ℂ unfixedPart ∧
    unfixedPart 0 = 1 ∧
    (∀ x : ℝ, 0 ≤ x → ∃ r : ℝ, 0 < r ∧ unfixedPart (x : ℂ) = r) ∧
    (∀ w : ℂ, unfixedPart w = 0 ↔ heatSquare 0 w = 0 ∧ ¬ FactorIsFixed w) ∧
    (IsEmpty unfixedIndex ↔ RiemannHypothesis) ∧
    ((∀ w : ℂ, unfixedPart w = 1) ↔ RiemannHypothesis) :=
  ⟨factorIsFixed_iff, heatSquare_eq_fixedPart_mul_unfixedPart, unfixedPart_differentiable,
    unfixedPart_zero, unfixedPart_pos_of_nonneg, unfixedPart_eq_zero_iff, isEmpty_unfixedIndex_iff,
    unfixedPart_eq_one_iff⟩

/-! ## Axiom footprint -/

#print axioms factorIsFixed_iff
#print axioms heatSquare_eq_fixedPart_mul_unfixedPart
#print axioms unfixedPart_differentiable
#print axioms unfixedPart_zero
#print axioms unfixedPart_pos_of_nonneg
#print axioms unfixedPart_eq_zero_iff
#print axioms isEmpty_unfixedIndex_iff
#print axioms unfixedPart_eq_one_iff
#print axioms the_readings_product_splits_at_the_exchange

end RET.Convergence.TheReadingsProductSplitsAtTheExchange
