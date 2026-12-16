/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheFoldAtAMovedJointNode — the fold of the whole's reading, moved from the joint node `x = 1` to any fold
  point `c > 0`: the source side cut at `c`, the sink side at its exchange image `1/c`, and the two ends'
  terms carried by the move

## The moved fold

For `c > 0` and `s ≠ 0, 1` (`the_fold_at_a_moved_joint_node`):

  > `Λ(s) = ∫_{x>c} ω(x) x^{s/2−1} dx + ∫_{x>1/c} ω(x) x^{(1−s)/2−1} dx + c^{(s−1)/2}/(s−1) − c^{s/2}/s`

At `c = 1` this is `TheFoldAtTheJointNode.the_fold_completed`. Moving the fold carries the strip between `c`
and `1` from the source side to the sink side through `x ↦ 1/x`; the exchange law on the sink half
(`omega_exchange`) turns what moved back into the source side plus two pure powers
(`the_moved_strip_is_two_powers`), whose integrals are the ends' terms at `c`.

## What it parametrizes

The source side cut at `c` and the sink side at `1/c` are the hyperbola split of the whole at the scale `c`:
the two cut points multiply to the joint node. `c = 1` is the split's symmetric point, the joint node itself.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheFoldAtTheJointNode
import RET.Convergence.TheFreeBalanceSplitsAtItsWeld

open Complex MeasureTheory Set

set_option linter.unusedVariables false

namespace RET.Convergence.TheFoldAtAMovedJointNode

open RET.Convergence.TheFoldAtTheJointNode (omega the_fold_completed sinkHalf_integrableOn)
open RET.Convergence.TheFreeBalanceSplitsAtItsWeld (omega_exchange)
open RET.Convergence.TheFoldPerCover (cpow_continuousOn)

theorem real_smul_eq (r : ℝ) (z : ℂ) : r • z = (r : ℂ) * z := by
  exact Complex.real_smul

theorem omega_continuousOn : ContinuousOn (fun x : ℝ => ((omega x : ℝ) : ℂ)) (Ioi 0) := by
  have h : ContinuousOn (fun x : ℝ => (((HurwitzZeta.evenKernel 0 x - 1) / 2 : ℝ) : ℂ)) (Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn
      (((HurwitzZeta.continuousOn_evenKernel 0).sub continuousOn_const).div_const 2)
  refine h.congr fun x hx => ?_
  simp only [omega, RET.Convergence.TheLoopsHeatTraceIsTheCompletedZeta.heatTrace_eq_evenKernel hx]

/-- The source-side reading at exponent `w`. -/
noncomputable def side (w : ℂ) (x : ℝ) : ℂ := ((omega x : ℝ) : ℂ) * (x : ℂ) ^ w

theorem side_continuousOn (w : ℂ) : ContinuousOn (side w) (Ioi 0) :=
  omega_continuousOn.mul (cpow_continuousOn w)

theorem side_integrableOn_Ioi_one (w : ℂ) : IntegrableOn (side w) (Ioi 1) := by
  have h := (sinkHalf_integrableOn (w + 1)).const_mul (1 / 2 : ℂ)
  refine MeasureTheory.IntegrableOn.congr_fun h (fun x _ => ?_) measurableSet_Ioi
  simp only [side, add_sub_cancel_right]; ring

theorem uIcc_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : uIcc a b ⊆ Ioi 0 := by
  intro x hx
  rcases hx with ⟨h1, _⟩
  exact lt_of_lt_of_le (lt_min ha hb) h1

theorem side_intervalIntegrable (w : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (side w) volume a b :=
  ((side_continuousOn w).mono (uIcc_pos ha hb)).intervalIntegrable

theorem cpow_intervalIntegrable (r : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ r) volume a b :=
  ((cpow_continuousOn r).mono (uIcc_pos ha hb)).intervalIntegrable

/-- **F — the moved strip is two powers.** Pointwise for `x > 0`: the source side at `x` plus the sink side
carried back through `x ↦ 1/x` is `x^{s/2−3/2}/2 − x^{s/2−1}/2`. -/
theorem the_moved_strip_is_two_powers {x : ℝ} (hx : 0 < x) (s : ℂ) :
    side (s / 2 - 1) x + (-(x ^ 2)⁻¹ : ℝ) • side ((1 - s) / 2 - 1) x⁻¹
      = (x : ℂ) ^ (s / 2 - 3 / 2) / 2 - (x : ℂ) ^ (s / 2 - 1) / 2 := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have harg : (x : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hx.le]; exact Real.pi_ne_zero.symm
  have hinv : ((x⁻¹ : ℝ) : ℂ) ^ ((1 - s) / 2 - 1) = (x : ℂ) ^ (-((1 - s) / 2 - 1)) := by
    rw [Complex.ofReal_inv, Complex.inv_cpow _ _ harg, Complex.cpow_neg]
  have hsq : (((x ^ 2)⁻¹ : ℝ) : ℂ) = (x : ℂ) ^ (-2 : ℂ) := by
    rw [Complex.cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; rfl
  have hpow : (x : ℂ) ^ (-2 : ℂ) * (x : ℂ) ^ (-((1 - s) / 2 - 1))
      = (x : ℂ) ^ (s / 2 - 1) * (x : ℂ) ^ (-(1 / 2) : ℂ) := by
    rw [← Complex.cpow_add _ _ hx0, ← Complex.cpow_add _ _ hx0]; ring_nf
  have h32 : (x : ℂ) ^ (s / 2 - 1) * (x : ℂ) ^ (-(1 / 2) : ℂ) = (x : ℂ) ^ (s / 2 - 3 / 2) := by
    rw [← Complex.cpow_add _ _ hx0]; ring_nf
  have he : (((x ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) = (x : ℂ) ^ (-(1 / 2) : ℂ) := by
    rw [Complex.ofReal_cpow hx.le]; push_cast; ring_nf
  have hexC : ((omega x : ℝ) : ℂ)
      = (x : ℂ) ^ (-(1 / 2) : ℂ) / 2 - 1 / 2 + (x : ℂ) ^ (-(1 / 2) : ℂ) * ((omega x⁻¹ : ℝ) : ℂ) := by
    have h := omega_exchange hx
    rw [show (1 / x) = x⁻¹ from one_div x] at h
    rw [← he, h]; push_cast; ring
  unfold side
  rw [real_smul_eq, hinv, Complex.ofReal_neg, hsq, ← h32, hexC]
  linear_combination (-(((omega x⁻¹ : ℝ) : ℂ))) * hpow

/-- **F — THE FOLD AT A MOVED JOINT NODE.** -/
theorem the_fold_at_a_moved_joint_node {c : ℝ} (hc : 0 < c) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    completedRiemannZeta s
      = (∫ x in Ioi c, side (s / 2 - 1) x) + (∫ x in Ioi (1 / c), side ((1 - s) / 2 - 1) x)
        + (c : ℂ) ^ ((s - 1) / 2) / (s - 1) - (c : ℂ) ^ (s / 2) / s := by
  set a := s / 2 - 1 with ha
  set b := (1 - s) / 2 - 1 with hb
  have hc1 : 0 < 1 / c := one_div_pos.mpr hc
  -- split both sides at the joint node
  have hA : (∫ x in Ioi c, side a x) = (∫ x in c..1, side a x) + ∫ x in Ioi 1, side a x :=
    (intervalIntegral.integral_interval_add_Ioi' (side_intervalIntegrable a hc one_pos)
      (side_integrableOn_Ioi_one a)).symm
  have hB : (∫ x in Ioi (1 / c), side b x) = (∫ x in (1 / c)..1, side b x) + ∫ x in Ioi 1, side b x :=
    (intervalIntegral.integral_interval_add_Ioi' (side_intervalIntegrable b hc1 one_pos)
      (side_integrableOn_Ioi_one b)).symm
  -- carry the sink strip back through x ↦ 1/x
  have hsub : (∫ x in c..1, (-(x ^ 2)⁻¹ : ℝ) • side b x⁻¹) = ∫ x in (1 / c)..1, side b x := by
    have h := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos (a := c) (b := 1)
      (f := fun x : ℝ => x⁻¹) (f' := fun x : ℝ => -(x ^ 2)⁻¹) (g := side b)
      ((continuousOn_inv₀).mono (fun x hx => (uIcc_pos hc one_pos hx).ne'))
      (fun x hx => hasDerivAt_inv (by
        have : 0 < x := lt_of_lt_of_le (lt_min hc one_pos) (le_of_lt hx.1); exact this.ne'))
      (fun x hx => by have := sq_nonneg x; simp only [Left.neg_nonpos_iff]; positivity)
    simp only [Function.comp_def, inv_one] at h
    rw [one_div]; exact h
  -- the moved strip is two powers
  have hstrip : (∫ x in c..1, side a x) + (∫ x in c..1, (-(x ^ 2)⁻¹ : ℝ) • side b x⁻¹)
      = (∫ x in c..1, (x : ℂ) ^ (s / 2 - 3 / 2)) / 2 - (∫ x in c..1, (x : ℂ) ^ a) / 2 := by
    have hcongr : (∫ x in c..1, (-(x ^ 2)⁻¹ : ℝ) • side b x⁻¹)
        = ∫ x in c..1, ((x : ℂ) ^ (s / 2 - 3 / 2) / 2 - (x : ℂ) ^ a / 2 - side a x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      have := the_moved_strip_is_two_powers (uIcc_pos hc one_pos hx) s
      simp only at this ⊢
      rw [← ha, ← hb] at this
      linear_combination this
    have e1 : (∫ x in c..1, (x : ℂ) ^ (s / 2 - 3 / 2) / 2)
        = (∫ x in c..1, (x : ℂ) ^ (s / 2 - 3 / 2)) / 2 := intervalIntegral.integral_div 2 _
    have e2 : (∫ x in c..1, (x : ℂ) ^ a / 2) = (∫ x in c..1, (x : ℂ) ^ a) / 2 :=
      intervalIntegral.integral_div 2 _
    rw [hcongr, intervalIntegral.integral_sub, intervalIntegral.integral_sub, e1, e2]
    · ring
    · exact (cpow_intervalIntegrable _ hc one_pos).div_const _
    · exact (cpow_intervalIntegrable _ hc one_pos).div_const _
    · exact ((cpow_intervalIntegrable _ hc one_pos).div_const _).sub
        ((cpow_intervalIntegrable _ hc one_pos).div_const _)
    · exact side_intervalIntegrable a hc one_pos
  -- the two powers integrate exactly
  have h0c : (0 : ℝ) ∉ uIcc c 1 := fun h => lt_irrefl 0 (Set.mem_Ioi.mp (uIcc_pos hc one_pos h))
  have hp1 : (∫ x in c..1, (x : ℂ) ^ (s / 2 - 3 / 2)) = (1 - (c : ℂ) ^ ((s - 1) / 2)) / ((s - 1) / 2) := by
    rw [integral_cpow (Or.inr ⟨fun h => hs1 (by linear_combination 2 * h), h0c⟩)]
    rw [show s / 2 - 3 / 2 + 1 = (s - 1) / 2 by ring]; simp
  have hp2 : (∫ x in c..1, (x : ℂ) ^ a) = (1 - (c : ℂ) ^ (s / 2)) / (s / 2) := by
    rw [integral_cpow (Or.inr ⟨fun h => hs0 (by rw [ha] at h; linear_combination 2 * h), h0c⟩)]
    rw [show a + 1 = s / 2 by rw [ha]; ring]; simp
  -- the fold at the joint node
  have hfold := the_fold_completed s
  rw [show (fun x : ℝ => ((omega x : ℝ) : ℂ) * ((x : ℂ) ^ (s / 2 - 1) + (x : ℂ) ^ ((1 - s) / 2 - 1)))
      = fun x => side a x + side b x by funext x; simp only [side, ha, hb]; ring,
    integral_add (side_integrableOn_Ioi_one a) (side_integrableOn_Ioi_one b)] at hfold
  rw [hA, hB, ← hsub, hfold]
  have key := hstrip
  rw [hp1, hp2] at key
  have d1 : (1 - (c : ℂ) ^ ((s - 1) / 2)) / ((s - 1) / 2) / 2 = (1 - (c : ℂ) ^ ((s - 1) / 2)) / (s - 1) := by
    field_simp
  have d2 : (1 - (c : ℂ) ^ (s / 2)) / (s / 2) / 2 = (1 - (c : ℂ) ^ (s / 2)) / s := by
    field_simp
  rw [d1, d2] at key
  have h1s : (1 : ℂ) / (1 - s) = -(1 / (s - 1)) := by
    rw [show (1 : ℂ) - s = -(s - 1) by ring, div_neg]
  rw [h1s]
  linear_combination (-1 : ℂ) * key

#print axioms the_moved_strip_is_two_powers
#print axioms the_fold_at_a_moved_joint_node

end RET.Convergence.TheFoldAtAMovedJointNode
