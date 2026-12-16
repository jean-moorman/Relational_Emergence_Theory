/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheFreeOrientationReadsTheBedrockThroughTheHeat — the covers' orientation is the half-return's determinant
  at the cover's depth; and the self-relation-free orientation, composed with the whole and read through
  the heat averages, lands exactly on the bedrock's heat reading

## §1 — the orientation in the return tower

The forced orientation of a cover (`TheDriftReturnsToTheWeld.orient`, `λ(n) = (−1)^Ω(n)`) is the return
tower's orientation character at the cover's indecomposable depth:
`λ(n) = det(Mφ^{Ω(n)}) = (det Mφ)^{Ω(n)}`, and on the phase circle it is the half-turn `e^{iπ Ω(n)}`
(`the_cover_orientation_is_the_return_determinant`, `the_cover_orientation_is_the_half_turn`).

## §2 — the whole's inverse, carried through the heat averages

`TheAveragedRulerRecursion` reads any weights through the heat averages, and carries a composition
`a ∗ 1` there by grouping the covers `n = d m` and absorbing each `d` into the kernel dilated by `d²`
(`tail_rescales`). Run with the self-relation-free orientation `μ`, whose composition with the whole is the
bedrock (`∑_{d ∣ n} μ(d) = [n = 1]`), the left side collapses to the bedrock's single heat reading:

  > `tailC 1 w 1 = ∑_{d ≥ 1} μ(d) d^{−s} (d²)^w ∫_{x > 1} heatC (d²) w x · stage s x dx`
  > (`the_free_orientation_through_the_heat_lands_on_the_bedrock`)

At the source end `w = s/2` each `d^{−s}` is absorbed into its dilation (`the_bedrock_at_the_source_end`).

## §3 — the exchange on the free reading

At both ends, the self-relation-free orientation's heat reading is the bedrock's heat reading at both
ends, and the exchange carries both sides to themselves (`the_free_reading_folds_onto_the_bedrock`). The
identity holds at every `s`: its convergence is the heat kernel's, from `‖μ(d)‖ ≤ d` alone
(`the_heat_supplies_the_convergence`), with no partial balance of `μ` entering.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheAveragedRulerRecursion
import RET.Convergence.TheFreeBalanceAtTheWeldIsTheRiemannHypothesis
import RET.Convergence.OrientationBinaryAndSystoleDoubling

open Complex Real MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega ArithmeticFunction.zeta

set_option linter.unusedVariables false

namespace RET.Convergence.TheFreeOrientationReadsTheBedrockThroughTheHeat

open RET.Convergence.TheAveragedRulerRecursion
open RET.Convergence.TheStageIsBuiltByComposition (stage)
open RET.Convergence.TheFoldPerCover (sq_cpow_half)

/-! ## §1 — the orientation in the return tower -/

/-- **F — the cover's orientation is the half-return's determinant at the cover's depth.** -/
theorem the_cover_orientation_is_the_return_determinant {n : ℕ} (hn : n ≠ 0) :
    RET.Convergence.TheDriftReturnsToTheWeld.orient n
      = RET.Convergence.OrientationBinaryAndSystoleDoubling.orient (Ω n) ∧
    RET.Convergence.TheDriftReturnsToTheWeld.orient n
      = (Matrix.det RET.Convergence.GL2ZMobiusOrbits.Mφ) ^ (Ω n) := by
  have h1 : RET.Convergence.TheDriftReturnsToTheWeld.orient n
      = RET.Convergence.OrientationBinaryAndSystoleDoubling.orient (Ω n) := by
    rw [RET.Convergence.TheDriftReturnsToTheWeld.orient_apply hn,
      RET.Convergence.OrientationBinaryAndSystoleDoubling.orient_eq_neg_one_pow]
  refine ⟨h1, ?_⟩
  rw [h1, RET.Convergence.OrientationBinaryAndSystoleDoubling.orient, Matrix.det_pow]

/-- **F — on the phase circle the cover's orientation is the half-turn at its depth.** -/
theorem the_cover_orientation_is_the_half_turn {n : ℕ} (hn : n ≠ 0) :
    RET.Convergence.OrientationBinaryAndSystoleDoubling.halfTurn (Ω n)
      = ((RET.Convergence.TheDriftReturnsToTheWeld.orient n : ℤ) : ℂ) := by
  rw [RET.Convergence.OrientationBinaryAndSystoleDoubling.halfTurn_eq_orient,
    (the_cover_orientation_is_the_return_determinant hn).1]

/-! ## §2 — the whole's inverse, carried through the heat averages -/

/-- The pair term with weights `f` on the channel: channel `d`, cover `m`, at the composite `d m`. -/
noncomputable def pairTermW (f : ℕ → ℂ) (s w : ℂ) (p : ℕ+ × ℕ+) : ℂ :=
  f (p.1 : ℕ) * ((((p.1 : ℕ) * (p.2 : ℕ) : ℕ)) : ℂ) ^ (-s)
    * tailC 1 w (((((p.1 : ℕ) * (p.2 : ℕ) : ℕ)) : ℝ) ^ 2)

/-- **F — the pair terms are absolutely summable for channel weights at most the channel.** -/
theorem summable_pairsW (f : ℕ → ℂ) (hf : ∀ d : ℕ, 1 ≤ d → ‖f d‖ ≤ d) (s w : ℂ) :
    Summable (fun p : ℕ+ × ℕ+ => ‖pairTermW f s w p‖) := by
  set C := ∫ y in Set.Ioi (1 : ℝ), halfProfile w y
  set k := Nat.ceil |s.re|
  have hC : 0 ≤ C := setIntegral_nonneg measurableSet_Ioi fun y hy =>
    halfProfile_nonneg w (le_of_lt (lt_trans one_pos hy))
  have hprod := (pnat_bound (k + 1)).mul_of_nonneg (pnat_bound k) (fun _ => by positivity)
    (fun _ => by positivity)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) (hprod.mul_right C)
  obtain ⟨d, m⟩ := p
  have hd1 : (1 : ℝ) ≤ ((d : ℕ) : ℝ) := by exact_mod_cast d.pos
  have hm1 : (1 : ℝ) ≤ ((m : ℕ) : ℝ) := by exact_mod_cast m.pos
  unfold pairTermW
  simp only
  rw [norm_mul, norm_mul]
  have hfd := hf (d : ℕ) d.pos
  have hr := readings_bound s ((d : ℕ) * (m : ℕ)) (Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero d.ne_zero m.ne_zero))
  unfold readings at hr
  have hdm : (1 : ℝ) ≤ ((d : ℕ) : ℝ) * ((m : ℕ) : ℝ) := by nlinarith
  have hdm1 : (1 : ℝ) ≤ ((((d : ℕ) * (m : ℕ) : ℕ)) : ℝ) ^ 2 := by push_cast; nlinarith
  have ht := tailC_norm_le w hdm1
  have hexp : Real.exp (-(π / 2) * ((((d : ℕ) * (m : ℕ) : ℕ)) : ℝ) ^ 2)
      ≤ Real.exp (-(π / 4) * ((d : ℕ) : ℝ) ^ 2) * Real.exp (-(π / 4) * ((m : ℕ) : ℝ) ^ 2) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    push_cast
    have := Real.pi_pos
    have hm2 : (1 : ℝ) ≤ ((m : ℕ) : ℝ) ^ 2 := by nlinarith
    have hd2 : (1 : ℝ) ≤ ((d : ℕ) : ℝ) ^ 2 := by nlinarith
    have h1 : ((d : ℕ) : ℝ) ^ 2 ≤ (((d : ℕ) : ℝ) * ((m : ℕ) : ℝ)) ^ 2 := by
      rw [mul_pow]; nlinarith [mul_nonneg (sq_nonneg ((d : ℕ) : ℝ)) (sub_nonneg.mpr hm2)]
    have h2 : ((m : ℕ) : ℝ) ^ 2 ≤ (((d : ℕ) : ℝ) * ((m : ℕ) : ℝ)) ^ 2 := by
      rw [mul_pow]; nlinarith [mul_nonneg (sq_nonneg ((m : ℕ) : ℝ)) (sub_nonneg.mpr hd2)]
    nlinarith
  push_cast at hr ht hexp ⊢
  have hpow : (((d : ℕ) : ℝ) * ((m : ℕ) : ℝ)) ^ k = ((d : ℕ) : ℝ) ^ k * ((m : ℕ) : ℝ) ^ k :=
    mul_pow _ _ _
  rw [hpow] at hr
  have e1 : 0 ≤ Real.exp (-(π / 4) * ((d : ℕ) : ℝ) ^ 2) := (Real.exp_pos _).le
  have e2 : 0 ≤ Real.exp (-(π / 4) * ((m : ℕ) : ℝ) ^ 2) := (Real.exp_pos _).le
  have hdk : 0 ≤ ((d : ℕ) : ℝ) ^ k := by positivity
  have hmk : 0 ≤ ((m : ℕ) : ℝ) ^ k := by positivity
  calc ‖f (d : ℕ)‖ * ‖(((d : ℕ) : ℂ) * ((m : ℕ) : ℂ)) ^ (-s)‖
        * ‖tailC 1 w ((((d : ℕ) : ℝ) * ((m : ℕ) : ℝ)) ^ 2)‖
      ≤ ((d : ℕ) : ℝ) * (((d : ℕ) : ℝ) ^ k * ((m : ℕ) : ℝ) ^ k)
        * (Real.exp (-(π / 4) * ((d : ℕ) : ℝ) ^ 2) * Real.exp (-(π / 4) * ((m : ℕ) : ℝ) ^ 2) * C) := by
        apply mul_le_mul (mul_le_mul hfd hr (norm_nonneg _) (by linarith))
          (ht.trans (mul_le_mul_of_nonneg_right hexp hC)) (norm_nonneg _) (by positivity)
    _ = ((d : ℕ) : ℝ) ^ (k + 1) * Real.exp (-(π / 4) * ((d : ℕ) : ℝ) ^ 2)
        * (((m : ℕ) : ℝ) ^ k * Real.exp (-(π / 4) * ((m : ℕ) : ℝ) ^ 2)) * C := by ring

/-- **F — the rearrangement, for any channel weights.** -/
theorem the_rearrangementW (f : ℕ → ℂ) (hf : ∀ d : ℕ, 1 ≤ d → ‖f d‖ ≤ d) (s w : ℂ) :
    ∑' n : ℕ+, (∑ x ∈ Nat.divisorsAntidiagonal (n : ℕ), f x.1) * (((n : ℕ) : ℂ)) ^ (-s)
        * tailC 1 w ((((n : ℕ)) : ℝ) ^ 2)
      = ∑' d : ℕ+, ∑' m : ℕ+, pairTermW f s w (d, m) := by
  rw [← (summable_pairsW f hf s w).of_norm.tsum_prod]
  rw [← _root_.sigmaAntidiagonalEquivProd.tsum_eq]
  have hsig : Summable (fun x : (Σ n : ℕ+, Nat.divisorsAntidiagonal n) =>
      pairTermW f s w (_root_.sigmaAntidiagonalEquivProd x)) :=
    (_root_.sigmaAntidiagonalEquivProd.summable_iff.mpr (summable_pairsW f hf s w).of_norm)
  rw [hsig.tsum_sigma' (fun n => (hasSum_fintype _).summable)]
  congr 1; funext n
  rw [tsum_fintype, Finset.univ_eq_attach]
  have hval : ∀ x ∈ (Nat.divisorsAntidiagonal n).attach,
      pairTermW f s w (_root_.sigmaAntidiagonalEquivProd ⟨n, x⟩)
        = f x.1.1 * (((n : ℕ) : ℂ)) ^ (-s) * tailC 1 w ((((n : ℕ)) : ℝ) ^ 2) := by
    intro x _
    have hx := (Nat.mem_divisorsAntidiagonal.mp x.2).1
    simp only [pairTermW, _root_.sigmaAntidiagonalEquivProd, _root_.divisorsAntidiagonalFactors,
      Equiv.coe_fn_mk, PNat.mk_coe]
    rw [hx]
  rw [Finset.sum_congr rfl hval, ← Finset.sum_mul, ← Finset.sum_mul,
    Finset.sum_attach (Nat.divisorsAntidiagonal n) (fun x => f x.1)]

/-- **F — each channel's pair terms are the stage average at the kernel dilated by `d²`.** -/
theorem channel_sumW (f : ℕ → ℂ) (s w : ℂ) (d : ℕ+) :
    ∑' m : ℕ+, pairTermW f s w (d, m)
      = f (d : ℕ) * (((d : ℕ) : ℂ)) ^ (-s) * ((((d : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ w
        * ∫ x in Set.Ioi (1 : ℝ), heatC (((d : ℕ) : ℝ) ^ 2) w x * stage s x := by
  have hd1 : 1 ≤ (d : ℕ) := d.pos
  have hpt : ∀ m : ℕ+, pairTermW f s w (d, m)
      = (f (d : ℕ) * (((d : ℕ) : ℂ)) ^ (-s) * ((((d : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ w)
        * (readings s (m : ℕ) * tailC (((d : ℕ) : ℝ) ^ 2) w ((((m : ℕ)) : ℝ) ^ 2)) := by
    intro m
    unfold pairTermW readings
    simp only
    rw [tail_rescales w hd1 (m : ℕ), Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring
  simp_rw [hpt]
  rw [tsum_mul_left]
  congr 1
  have h := weights_against_tails_average_the_stage (readings s) (readings_bound s) (d_sq_ge_one d) w
  have hM : (∑' m : ℕ+, readings s (m : ℕ) * tailC (((d : ℕ) : ℝ) ^ 2) w ((((m : ℕ)) : ℝ) ^ 2))
      = ∑' m : ℕ, readings s (m + 1) * tailC (((d : ℕ) : ℝ) ^ 2) w ((((m + 1 : ℕ)) : ℝ) ^ 2) :=
    tsum_pnat_eq_tsum_succ
      (f := fun m : ℕ => readings s m * tailC (((d : ℕ) : ℝ) ^ 2) w (((m : ℕ) : ℝ) ^ 2))
  rw [hM, h.tsum_eq]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  rw [stage_eq_wStage]

/-- The self-relation-free orientation, as complex channel weights. -/
noncomputable def muW (n : ℕ) : ℂ := ((μ n : ℤ) : ℂ)

theorem muW_bound : ∀ d : ℕ, 1 ≤ d → ‖muW d‖ ≤ d := fun d hd => by
  unfold muW
  rw [Complex.norm_intCast]
  have h1 : |((μ d : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

/-- **F — the whole's inverse is the bedrock**, on the divisor pairs: `∑_{d m = n} μ(d) = [n = 1]`. -/
theorem free_orientation_divisor_sum (n : ℕ) (hn : n ≠ 0) :
    ∑ x ∈ Nat.divisorsAntidiagonal n, muW x.1 = if n = 1 then 1 else 0 := by
  rw [Nat.sum_divisorsAntidiagonal (fun a _ => muW a)]
  have h : ∑ d ∈ n.divisors, (μ d : ℤ) = if n = 1 then 1 else 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
  unfold muW
  rw [← Int.cast_sum, h]
  split_ifs <;> simp

/-- **F — THE SELF-RELATION-FREE ORIENTATION, THROUGH THE HEAT, LANDS ON THE BEDROCK.** Composed with the
whole and read through the heat averages, the whole's inverse leaves exactly the bedrock's heat reading. -/
theorem the_free_orientation_through_the_heat_lands_on_the_bedrock (s w : ℂ) :
    tailC 1 w 1
      = ∑' d : ℕ+, muW (d : ℕ) * (((d : ℕ) : ℂ)) ^ (-s) * ((((d : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ w
          * ∫ x in Set.Ioi (1 : ℝ), heatC (((d : ℕ) : ℝ) ^ 2) w x * stage s x := by
  have hlhs : ∑' n : ℕ+, (∑ x ∈ Nat.divisorsAntidiagonal (n : ℕ), muW x.1) * (((n : ℕ) : ℂ)) ^ (-s)
      * tailC 1 w ((((n : ℕ)) : ℝ) ^ 2) = tailC 1 w 1 := by
    have : ∀ n : ℕ+, (∑ x ∈ Nat.divisorsAntidiagonal (n : ℕ), muW x.1) * (((n : ℕ) : ℂ)) ^ (-s)
        * tailC 1 w ((((n : ℕ)) : ℝ) ^ 2) = if n = 1 then tailC 1 w 1 else 0 := by
      intro n
      rw [free_orientation_divisor_sum (n : ℕ) n.ne_zero]
      by_cases h : n = 1
      · subst h; simp
      · have h' : (n : ℕ) ≠ 1 := fun e => h (PNat.coe_eq_one_iff.mp e)
        simp [h, h']
    simp_rw [this]
    exact tsum_ite_eq 1 _
  rw [← hlhs, the_rearrangementW muW muW_bound]
  congr 1; funext d
  exact channel_sumW muW s w d

/-- **F — at the source end each channel's reading is absorbed into its dilation.** -/
theorem the_bedrock_at_the_source_end (s : ℂ) :
    tailC 1 (s / 2) 1
      = ∑' d : ℕ+, muW (d : ℕ)
          * ∫ x in Set.Ioi (1 : ℝ), heatC (((d : ℕ) : ℝ) ^ 2) (s / 2) x * stage s x := by
  rw [the_free_orientation_through_the_heat_lands_on_the_bedrock s (s / 2)]
  congr 1; funext d
  have hd1 : 1 ≤ (d : ℕ) := d.pos
  have hd0 : (((d : ℕ) : ℂ)) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => by exact_mod_cast (Nat.pos_iff_ne_zero.mp hd1) (by exact_mod_cast h.1)
  rw [sq_cpow_half hd1, Complex.cpow_neg]
  field_simp

#print axioms the_cover_orientation_is_the_return_determinant
#print axioms the_cover_orientation_is_the_half_turn
#print axioms the_free_orientation_through_the_heat_lands_on_the_bedrock
#print axioms the_bedrock_at_the_source_end

/-! ## §3 — the exchange on the self-relation-free orientation's heat reading -/

/-- The self-relation-free orientation's heat reading at one end: `μ` against the stage averages at the
dilated kernels. -/
noncomputable def freeReading (s w : ℂ) : ℂ :=
  ∑' d : ℕ+, muW (d : ℕ) * ∫ x in Set.Ioi (1 : ℝ), heatC (((d : ℕ) : ℝ) ^ 2) w x * stage s x

/-- **F — at the sink end, the same.** -/
theorem the_bedrock_at_the_sink_end (s : ℂ) :
    tailC 1 ((1 - s) / 2) 1 = freeReading (1 - s) ((1 - s) / 2) :=
  the_bedrock_at_the_source_end (1 - s)

/-- **F — THE FREE READING FOLDS ONTO THE BEDROCK.** Read at both ends, the self-relation-free
orientation's heat reading is the bedrock's heat reading at both ends; both sides are carried to
themselves by the exchange `s ↦ 1 − s`. -/
theorem the_free_reading_folds_onto_the_bedrock (s : ℂ) :
    (tailC 1 (s / 2) 1 + tailC 1 ((1 - s) / 2) 1
        = freeReading s (s / 2) + freeReading (1 - s) ((1 - s) / 2)) ∧
    (freeReading (1 - s) ((1 - s) / 2) + freeReading (1 - (1 - s)) ((1 - (1 - s)) / 2)
        = freeReading s (s / 2) + freeReading (1 - s) ((1 - s) / 2)) := by
  refine ⟨?_, ?_⟩
  · rw [the_bedrock_at_the_source_end s, the_bedrock_at_the_sink_end s]; rfl
  · rw [sub_sub_cancel, add_comm]

/-- **F — the convergence is the heat kernel's, at every depth.** The pair terms are absolutely summable for
every `s` and `w`, from the channel weights' size alone (`‖μ(d)‖ ≤ d`) — no bound on any partial balance
enters. -/
theorem the_heat_supplies_the_convergence (s w : ℂ) :
    Summable (fun p : ℕ+ × ℕ+ => ‖pairTermW muW s w p‖) :=
  summable_pairsW muW muW_bound s w

#print axioms the_free_reading_folds_onto_the_bedrock
#print axioms the_heat_supplies_the_convergence

/-! ## §4 — the bedrock against any kernel, and at every dilation -/

theorem norm_muW_le_one (d : ℕ) : ‖muW d‖ ≤ 1 := by
  unfold muW; rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one

/-- **F — THE BEDROCK AGAINST ANY KERNEL.** For any kernel `K` on the covers, absolutely summable over the
composites, the self-relation-free orientation composed with the whole and read by `K` leaves exactly the
bedrock's reading `K 1`. -/
theorem the_bedrock_against_any_kernel (K : ℕ → ℂ)
    (hK : Summable (fun p : ℕ+ × ℕ+ => ‖K ((p.1 : ℕ) * (p.2 : ℕ))‖)) :
    ∑' d : ℕ+, muW (d : ℕ) * ∑' m : ℕ+, K ((d : ℕ) * (m : ℕ)) = K 1 := by
  set P : ℕ+ × ℕ+ → ℂ := fun p => muW (p.1 : ℕ) * K ((p.1 : ℕ) * (p.2 : ℕ)) with hPdef
  have hP : Summable (fun p => ‖P p‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hK
    simp only [hPdef, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_muW_le_one _)
  have h1 : ∑' d : ℕ+, muW (d : ℕ) * ∑' m : ℕ+, K ((d : ℕ) * (m : ℕ))
      = ∑' d : ℕ+, ∑' m : ℕ+, P (d, m) := by
    congr 1; funext d; rw [← tsum_mul_left]
  rw [h1, ← hP.of_norm.tsum_prod, ← _root_.sigmaAntidiagonalEquivProd.tsum_eq]
  have hsig : Summable (fun x : (Σ n : ℕ+, Nat.divisorsAntidiagonal n) =>
      P (_root_.sigmaAntidiagonalEquivProd x)) :=
    _root_.sigmaAntidiagonalEquivProd.summable_iff.mpr hP.of_norm
  rw [hsig.tsum_sigma' (fun n => (hasSum_fintype _).summable)]
  have hval : ∀ n : ℕ+, ∑' x : Nat.divisorsAntidiagonal (n : ℕ),
      P (_root_.sigmaAntidiagonalEquivProd ⟨n, x⟩) = if n = 1 then K 1 else 0 := by
    intro n
    rw [tsum_fintype, Finset.univ_eq_attach]
    have hx' : ∀ x ∈ (Nat.divisorsAntidiagonal n).attach,
        P (_root_.sigmaAntidiagonalEquivProd ⟨n, x⟩) = muW x.1.1 * K n := by
      intro x _
      have hx := (Nat.mem_divisorsAntidiagonal.mp x.2).1
      simp only [hPdef, _root_.sigmaAntidiagonalEquivProd, _root_.divisorsAntidiagonalFactors,
        Equiv.coe_fn_mk, PNat.mk_coe]
      rw [hx]
    rw [Finset.sum_congr rfl hx', ← Finset.sum_mul,
      Finset.sum_attach (Nat.divisorsAntidiagonal n) (fun x => muW x.1),
      free_orientation_divisor_sum (n : ℕ) n.ne_zero]
    by_cases h : n = 1
    · subst h; simp
    · have h' : (n : ℕ) ≠ 1 := fun e => h (PNat.coe_eq_one_iff.mp e)
      simp [h, h']
  rw [tsum_congr hval]
  exact tsum_ite_eq 1 _

/-- The heat reading of the cover `n` at dilation `c`: `∫_{t > 1} e^{−π c n² t} t^{w−1} dt`. -/
noncomputable def dilKernel (c : ℝ) (w : ℂ) (n : ℕ) : ℂ :=
  ∫ t in Set.Ioi (1 : ℝ), heatC (c * (n : ℝ) ^ 2) w t

theorem dilKernel_norm_le {c : ℝ} (hc : 0 < c) (w : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ‖dilKernel c w n‖ ≤ Real.exp (-(π * c / 2) * (n : ℝ) ^ 2)
      * ∫ t in Set.Ioi (1 : ℝ), Real.exp (-(π * c / 2) * t) * t ^ cW w := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hJ : IntegrableOn (fun t : ℝ => Real.exp (-(π * c / 2) * t) * t ^ cW w) (Set.Ioi 1) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := cW w) (p := 1) (b := π * c / 2)
      (by unfold cW; have := abs_nonneg w.re; linarith) le_rfl (by positivity)
    refine IntegrableOn.congr_fun (h.mono_set (Set.Ioi_subset_Ioi zero_le_one)) (fun t _ => ?_)
      measurableSet_Ioi
    simp only [Real.rpow_one]; ring
  unfold dilKernel
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hJ.const_mul _) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
  have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht1
  unfold heatC
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos ht0]
  have hexp : Real.exp (-π * (c * (n : ℝ) ^ 2) * t)
      ≤ Real.exp (-(π * c / 2) * (n : ℝ) ^ 2) * Real.exp (-(π * c / 2) * t) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hpc : 0 < π * c := mul_pos Real.pi_pos hc
    have h1 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * t := le_mul_of_one_le_right (by positivity) ht1
    have h2 : t ≤ (n : ℝ) ^ 2 * t := le_mul_of_one_le_left ht0.le hn1
    nlinarith
  have hpow : t ^ ((w - 1).re) ≤ t ^ cW w := by
    apply Real.rpow_le_rpow_of_exponent_le ht1
    unfold cW; simp; have := le_abs_self w.re; linarith
  calc Real.exp (-π * (c * (n : ℝ) ^ 2) * t) * t ^ ((w - 1).re)
      ≤ (Real.exp (-(π * c / 2) * (n : ℝ) ^ 2) * Real.exp (-(π * c / 2) * t)) * t ^ cW w :=
        mul_le_mul hexp hpow (by positivity) (by positivity)
    _ = _ := by ring

theorem summable_dilKernel_pairs {c : ℝ} (hc : 0 < c) (w : ℂ) :
    Summable (fun p : ℕ+ × ℕ+ => ‖dilKernel c w ((p.1 : ℕ) * (p.2 : ℕ))‖) := by
  set J := ∫ t in Set.Ioi (1 : ℝ), Real.exp (-(π * c / 2) * t) * t ^ cW w
  set r := Real.exp (-(π * c / 4))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by have := mul_pos Real.pi_pos hc; linarith)
  have hg : Summable (fun d : ℕ+ => r ^ (d : ℕ)) :=
    (summable_geometric_of_lt_one hr0 hr1).comp_injective PNat.coe_injective
  have hprod := hg.mul_of_nonneg hg (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) (hprod.mul_right J)
  obtain ⟨d, m⟩ := p
  have hdm : 1 ≤ (d : ℕ) * (m : ℕ) := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero d.ne_zero m.ne_zero)
  refine (dilKernel_norm_le hc w hdm).trans ?_
  have hJ0 : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt (lt_trans one_pos ht)) _)
  rw [mul_comm _ J, mul_comm _ J]
  refine mul_le_mul_of_nonneg_left ?_ hJ0
  have hd1 : (1 : ℝ) ≤ ((d : ℕ) : ℝ) := by exact_mod_cast d.pos
  have hm1 : (1 : ℝ) ≤ ((m : ℕ) : ℝ) := by exact_mod_cast m.pos
  rw [show r ^ (d : ℕ) * r ^ (m : ℕ) = Real.exp (-(π * c / 4) * (((d : ℕ) : ℝ) + ((m : ℕ) : ℝ))) by
    rw [mul_add, Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; ring_nf]
  apply Real.exp_le_exp.mpr
  have hpc : 0 < π * c := mul_pos Real.pi_pos hc
  push_cast
  have a1 : ((d : ℕ) : ℝ) ≤ ((d : ℕ) : ℝ) * ((m : ℕ) : ℝ) := le_mul_of_one_le_right (by linarith) hm1
  have a2 : ((m : ℕ) : ℝ) ≤ ((d : ℕ) : ℝ) * ((m : ℕ) : ℝ) := le_mul_of_one_le_left (by linarith) hd1
  have a0 : (1 : ℝ) ≤ ((d : ℕ) : ℝ) * ((m : ℕ) : ℝ) := by nlinarith
  have a3 : ((d : ℕ) : ℝ) * ((m : ℕ) : ℝ) ≤ (((d : ℕ) : ℝ) * ((m : ℕ) : ℝ)) ^ 2 := by nlinarith
  have hsq : ((d : ℕ) : ℝ) + ((m : ℕ) : ℝ) ≤ 2 * (((d : ℕ) : ℝ) * ((m : ℕ) : ℝ)) ^ 2 := by linarith
  nlinarith

/-- **F — THE BEDROCK AT EVERY DILATION.** At every dilation `c > 0` of the heat kernel, the
self-relation-free orientation composed with the whole leaves exactly the bedrock's heat reading. -/
theorem the_bedrock_at_every_dilation {c : ℝ} (hc : 0 < c) (w : ℂ) :
    ∑' d : ℕ+, muW (d : ℕ) * ∑' m : ℕ+, dilKernel c w ((d : ℕ) * (m : ℕ)) = dilKernel c w 1 :=
  the_bedrock_against_any_kernel (dilKernel c w) (summable_dilKernel_pairs hc w)

#print axioms the_bedrock_against_any_kernel
#print axioms the_bedrock_at_every_dilation

end RET.Convergence.TheFreeOrientationReadsTheBedrockThroughTheHeat
