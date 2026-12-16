/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheFreeBalanceSplitsAtItsWeld — at every scale of the heat kernel, the self-relation-free orientation
  composed with the whole is the bedrock; split each channel's reading at its weld by the exchange law, and
  the free balance `M` appears at the weld's own scale, exactly

## §1 — the exchange on the sink half

`ω(x) = ∑_{m ≥ 1} e^{−π m² x}` (`TheFoldAtTheJointNode.omega`). The exchange law
(`TheLoopsHeatTraceIsTheCompletedZeta.the_exchange_law`) gives
`ω(x) = ½ x^{−½} − ½ + x^{−½} ω(1/x)` (`omega_exchange`).

## §2 — the bedrock at every scale, pointwise

`∑_{d ≥ 1} μ(d) ω(d² x) = e^{−π x}` for every `x > 0` (`the_bedrock_at_every_scale`): the whole's inverse
against the Gaussian kernel at scale `x`.

## §3 — the split

For any `D`, reading the channels `d ≤ D` through the exchange and keeping the channels `d > D`
(`the_split`):

  > `½ x^{−½} ∑_{d ≤ D} μ(d)/d − ½ M(D) + x^{−½} ∑_{d ≤ D} (μ(d)/d) ω(1/(d² x))
  >    + ∑_{d > D} μ(d) ω(d² x) = e^{−π x}`

At `D = ⌊x^{−½}⌋` the split is at the weld: every channel below has `d² x ≤ 1`, every channel above
`d² x > 1` (`the_split_is_at_the_weld`), so both remainders are read on the decaying side of their kernels.

## §4 — the weighted balance through the carry

Each ratio `D/n` is carried by the substrate's carry (`WeldIsCarryNotErasure`): `D = residue + n · carried`.
μ against the carried parts is the bedrock (`the_carried_parts_are_the_bedrock`), so
`D · ∑_{n ≤ D} μ(n)/n = 1 + ∑_{n ≤ D} μ(n) · residue(n, D)/n`
(`the_weighted_balance_is_the_bedrock_plus_the_residues`), and the weighted balance is bounded by the
bedrock at every scale: `|∑_{n ≤ D} μ(n)/n| ≤ 1` (`the_weighted_balance_is_bounded`).

## §5 — the free balance at its own weld

At `x = 1/D²` the weld is exactly `D`, and
`M(D) = 1 + ∑_{n ≤ D} μ(n) · residue(n, D)/n + 2C + 2T − 2e^{−π/D²}` (`the_free_balance_at_its_own_weld`):
the bedrock, the self-relation-free orientation read on the residues, and the two remainders localized at
the weld.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheFreeOrientationReadsTheBedrockThroughTheHeat
import RET.Convergence.TheFoldAtTheJointNode

open Real Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

set_option linter.unusedVariables false

namespace RET.Convergence.TheFreeBalanceSplitsAtItsWeld

open RET.Convergence.TheFoldAtTheJointNode (omega omega_hasSum)
open RET.Convergence.TheLoopsHeatTraceIsTheCompletedZeta (heatTrace the_exchange_law)

/-- The self-relation-free orientation, real-valued. -/
noncomputable def muR (n : ℕ) : ℝ := ((μ n : ℤ) : ℝ)

theorem abs_muR_le_one (n : ℕ) : |muR n| ≤ 1 := by unfold muR; exact_mod_cast abs_moebius_le_one

/-! ## §1 — the exchange on the sink half -/

/-- **F — the exchange on the sink half.** `ω(x) = ½ x^{−½} − ½ + x^{−½} ω(1/x)`. -/
theorem omega_exchange {x : ℝ} (hx : 0 < x) :
    omega x = x ^ (-(1 / 2 : ℝ)) / 2 - 1 / 2 + x ^ (-(1 / 2 : ℝ)) * omega (1 / x) := by
  have h := the_exchange_law (one_div_pos.mpr hx)
  rw [one_div_one_div] at h
  have hinv : (1 / x) ^ (1 / 2 : ℝ) = x ^ (-(1 / 2 : ℝ)) := by
    rw [one_div, Real.inv_rpow hx.le, Real.rpow_neg hx.le]
  rw [hinv] at h
  unfold omega
  have h2 := h
  rw [h2]; ring

/-! ## §2 — the bedrock at every scale, pointwise -/

/-- **F — the whole's inverse on the divisor pairs**, real-valued. -/
theorem muR_divisor_sum (n : ℕ) (hn : n ≠ 0) :
    ∑ x ∈ Nat.divisorsAntidiagonal n, muR x.1 = if n = 1 then 1 else 0 := by
  rw [Nat.sum_divisorsAntidiagonal (fun a _ => muR a)]
  have h : ∑ d ∈ n.divisors, (μ d : ℤ) = if n = 1 then 1 else 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
  unfold muR
  rw [← Int.cast_sum, h]
  split_ifs <;> simp

/-- **F — the bedrock against any real kernel summable over the composites.** -/
theorem the_bedrock_against_any_real_kernel (K : ℕ → ℝ)
    (hK : Summable (fun p : ℕ+ × ℕ+ => |K ((p.1 : ℕ) * (p.2 : ℕ))|)) :
    ∑' d : ℕ+, muR (d : ℕ) * ∑' m : ℕ+, K ((d : ℕ) * (m : ℕ)) = K 1 := by
  set P : ℕ+ × ℕ+ → ℝ := fun p => muR (p.1 : ℕ) * K ((p.1 : ℕ) * (p.2 : ℕ)) with hPdef
  have hP : Summable (fun p => ‖P p‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hK
    simp only [hPdef, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_muR_le_one _)
  have h1 : ∑' d : ℕ+, muR (d : ℕ) * ∑' m : ℕ+, K ((d : ℕ) * (m : ℕ))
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
        P (_root_.sigmaAntidiagonalEquivProd ⟨n, x⟩) = muR x.1.1 * K n := by
      intro x _
      have hx := (Nat.mem_divisorsAntidiagonal.mp x.2).1
      simp only [hPdef, _root_.sigmaAntidiagonalEquivProd, _root_.divisorsAntidiagonalFactors,
        Equiv.coe_fn_mk, PNat.mk_coe]
      rw [hx]
    rw [Finset.sum_congr rfl hx', ← Finset.sum_mul,
      Finset.sum_attach (Nat.divisorsAntidiagonal n) (fun x => muR x.1),
      muR_divisor_sum (n : ℕ) n.ne_zero]
    by_cases h : n = 1
    · subst h; simp
    · have h' : (n : ℕ) ≠ 1 := fun e => h (PNat.coe_eq_one_iff.mp e)
      simp [h, h']
  rw [tsum_congr hval]
  exact tsum_ite_eq 1 _

/-- The Gaussian kernel at scale `x`. -/
noncomputable def gauss (x : ℝ) (n : ℕ) : ℝ := Real.exp (-π * ((n : ℝ)) ^ 2 * x)

theorem summable_gauss_pairs {x : ℝ} (hx : 0 < x) :
    Summable (fun p : ℕ+ × ℕ+ => |gauss x ((p.1 : ℕ) * (p.2 : ℕ))|) := by
  set r := Real.exp (-(π * x / 2))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by have := mul_pos Real.pi_pos hx; linarith)
  have hg : Summable (fun d : ℕ+ => r ^ (d : ℕ)) :=
    (summable_geometric_of_lt_one hr0 hr1).comp_injective PNat.coe_injective
  have hprod := hg.mul_of_nonneg hg (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun p => ?_) hprod
  obtain ⟨d, m⟩ := p
  have hd1 : (1 : ℝ) ≤ ((d : ℕ) : ℝ) := by exact_mod_cast d.pos
  have hm1 : (1 : ℝ) ≤ ((m : ℕ) : ℝ) := by exact_mod_cast m.pos
  simp only [gauss, abs_of_pos (Real.exp_pos _)]
  rw [show r ^ (d : ℕ) * r ^ (m : ℕ) = Real.exp (-(π * x / 2) * (((d : ℕ) : ℝ) + ((m : ℕ) : ℝ))) by
    rw [mul_add, Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; ring_nf]
  apply Real.exp_le_exp.mpr
  have hpx : 0 < π * x := mul_pos Real.pi_pos hx
  have a1 : ((d : ℕ) : ℝ) ≤ ((d : ℕ) : ℝ) * ((m : ℕ) : ℝ) := le_mul_of_one_le_right (by linarith) hm1
  have a2 : ((m : ℕ) : ℝ) ≤ ((d : ℕ) : ℝ) * ((m : ℕ) : ℝ) := le_mul_of_one_le_left (by linarith) hd1
  have a0 : (1 : ℝ) ≤ ((d : ℕ) : ℝ) * ((m : ℕ) : ℝ) := by nlinarith
  have a3 : ((d : ℕ) : ℝ) * ((m : ℕ) : ℝ) ≤ (((d : ℕ) : ℝ) * ((m : ℕ) : ℝ)) ^ 2 := by nlinarith
  push_cast
  nlinarith

/-- Each channel's Gaussian reading over the covers is the sink half at the dilated scale. -/
theorem channel_is_omega {x : ℝ} (hx : 0 < x) (d : ℕ+) :
    ∑' m : ℕ+, gauss x ((d : ℕ) * (m : ℕ)) = omega (((d : ℕ) : ℝ) ^ 2 * x) := by
  have hd0 : (0 : ℝ) < ((d : ℕ) : ℝ) := by exact_mod_cast d.pos
  have hdx : 0 < ((d : ℕ) : ℝ) ^ 2 * x := by positivity
  rw [tsum_pnat_eq_tsum_succ (f := fun m : ℕ => gauss x ((d : ℕ) * m))]
  rw [← (omega_hasSum hdx).tsum_eq]
  congr 1; funext n
  simp only [gauss]
  congr 1; push_cast; ring

/-- **F — THE BEDROCK AT EVERY SCALE.** `∑_{d ≥ 1} μ(d) ω(d² x) = e^{−π x}` for every `x > 0`. -/
theorem the_bedrock_at_every_scale {x : ℝ} (hx : 0 < x) :
    ∑' d : ℕ+, muR (d : ℕ) * omega (((d : ℕ) : ℝ) ^ 2 * x) = Real.exp (-π * x) := by
  have h := the_bedrock_against_any_real_kernel (gauss x) (summable_gauss_pairs hx)
  simp_rw [channel_is_omega hx] at h
  rw [h]; simp [gauss]

/-! ## §3 — the split at the weld -/

theorem sum_range_succ_eq_Ioc (f : ℕ → ℝ) (D : ℕ) :
    ∑ k ∈ range D, f (k + 1) = ∑ d ∈ Ioc 0 D, f d := by
  induction D with
  | zero => simp
  | succ D ih => rw [sum_range_succ, ih, Finset.sum_Ioc_succ_top (Nat.zero_le D)]

theorem M_cast (D : ℕ) :
    ((RET.Convergence.TheDriftReturnsToTheWeld.M D : ℤ) : ℝ) = ∑ d ∈ Ioc 0 D, muR d := by
  unfold RET.Convergence.TheDriftReturnsToTheWeld.M muR; push_cast; rfl

theorem summable_channels {x : ℝ} (hx : 0 < x) :
    Summable (fun k : ℕ => muR (k + 1) * omega (((k + 1 : ℕ) : ℝ) ^ 2 * x)) := by
  have hfib : Summable (fun d : ℕ+ => ∑' m : ℕ+, |gauss x ((d : ℕ) * (m : ℕ))|) :=
    (summable_gauss_pairs hx).prod
  have hd : Summable (fun d : ℕ+ => |muR (d : ℕ) * omega (((d : ℕ) : ℝ) ^ 2 * x)|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun d => ?_) hfib
    rw [abs_mul, ← channel_is_omega hx d]
    have hnn : ∀ m : ℕ+, |gauss x ((d : ℕ) * (m : ℕ))| = gauss x ((d : ℕ) * (m : ℕ)) :=
      fun m => abs_of_pos (Real.exp_pos _)
    have hge : |∑' m : ℕ+, gauss x ((d : ℕ) * (m : ℕ))| = ∑' m : ℕ+, |gauss x ((d : ℕ) * (m : ℕ))| := by
      simp_rw [hnn]; exact abs_of_nonneg (tsum_nonneg fun m => (Real.exp_pos _).le)
    rw [hge]; exact mul_le_of_le_one_left (tsum_nonneg fun _ => abs_nonneg _) (abs_muR_le_one _)
  have := (summable_pnat_iff_summable_succ (f := fun d : ℕ => |muR d * omega ((d : ℝ) ^ 2 * x)|)).mp hd
  exact this.of_abs

/-- The reading of a channel `d ≥ 1` below the weld, through the exchange. -/
theorem channel_exchange {x : ℝ} (hx : 0 < x) {d : ℕ} (hd : 1 ≤ d) :
    omega ((d : ℝ) ^ 2 * x)
      = x ^ (-(1 / 2 : ℝ)) / 2 / d - 1 / 2 + x ^ (-(1 / 2 : ℝ)) / d * omega (1 / ((d : ℝ) ^ 2 * x)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdx : 0 < (d : ℝ) ^ 2 * x := by positivity
  rw [omega_exchange hdx]
  have hp : ((d : ℝ) ^ 2 * x) ^ (-(1 / 2 : ℝ)) = x ^ (-(1 / 2 : ℝ)) / d := by
    rw [Real.mul_rpow (by positivity) hx.le, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
    norm_num
    rw [Real.rpow_neg_one]; ring
  rw [hp]; ring

/-- **F — THE SPLIT.** For every scale `x > 0` and every `D`, reading the channels `d ≤ D` through the
exchange law and keeping the rest: the free balance `M(D)` appears exactly. -/
theorem the_split {x : ℝ} (hx : 0 < x) (D : ℕ) :
    x ^ (-(1 / 2 : ℝ)) / 2 * (∑ d ∈ Ioc 0 D, muR d / d)
      - ((RET.Convergence.TheDriftReturnsToTheWeld.M D : ℤ) : ℝ) / 2
      + x ^ (-(1 / 2 : ℝ)) * (∑ d ∈ Ioc 0 D, muR d / d * omega (1 / ((d : ℝ) ^ 2 * x)))
      + ∑' k : ℕ, muR (k + D + 1) * omega (((k + D + 1 : ℕ) : ℝ) ^ 2 * x)
      = Real.exp (-π * x) := by
  have hb := the_bedrock_at_every_scale hx
  rw [tsum_pnat_eq_tsum_succ (f := fun d : ℕ => muR d * omega ((d : ℝ) ^ 2 * x)),
    ← (summable_channels hx).sum_add_tsum_nat_add D] at hb
  rw [← hb, M_cast]
  have hhead : ∑ k ∈ range D, muR (k + 1) * omega (((k + 1 : ℕ) : ℝ) ^ 2 * x)
      = ∑ d ∈ Ioc 0 D, muR d * omega ((d : ℝ) ^ 2 * x) :=
    sum_range_succ_eq_Ioc (fun d => muR d * omega ((d : ℝ) ^ 2 * x)) D
  have hexch : ∑ d ∈ Ioc 0 D, muR d * omega ((d : ℝ) ^ 2 * x)
      = ∑ d ∈ Ioc 0 D, (x ^ (-(1 / 2 : ℝ)) / 2 * (muR d / d) - muR d / 2
          + x ^ (-(1 / 2 : ℝ)) * (muR d / d * omega (1 / ((d : ℝ) ^ 2 * x)))) := by
    refine sum_congr rfl fun d hd => ?_
    rw [channel_exchange hx (mem_Ioc.mp hd).1]; ring
  rw [hhead, hexch, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← sum_div]

/-- **F — at `D = ⌊x^{−½}⌋` the split is at the weld.** Every channel kept below has `d² x ≤ 1`, so its
exchanged remainder is read at `1/(d² x) ≥ 1`; every channel above has `d² x > 1`. -/
theorem the_split_is_at_the_weld {x : ℝ} (hx : 0 < x) :
    (∀ d : ℕ, 1 ≤ d → d ≤ ⌊x ^ (-(1 / 2 : ℝ))⌋₊ → (d : ℝ) ^ 2 * x ≤ 1) ∧
    (∀ d : ℕ, ⌊x ^ (-(1 / 2 : ℝ))⌋₊ < d → 1 < (d : ℝ) ^ 2 * x) := by
  have hy0 : 0 ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hx.le _
  have hsq : (x ^ (-(1 / 2 : ℝ))) ^ 2 * x = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
    rw [Real.rpow_neg_one]; field_simp
  refine ⟨fun d hd1 hdD => ?_, fun d hdD => ?_⟩
  · have h1 : (d : ℝ) ≤ x ^ (-(1 / 2 : ℝ)) := (Nat.le_floor_iff hy0).mp hdD
    have h2 : (d : ℝ) ^ 2 ≤ (x ^ (-(1 / 2 : ℝ))) ^ 2 := by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      nlinarith
    nlinarith
  · have h1 : x ^ (-(1 / 2 : ℝ)) < d := Nat.lt_of_floor_lt hdD
    have h2 : (x ^ (-(1 / 2 : ℝ))) ^ 2 < (d : ℝ) ^ 2 := by nlinarith
    nlinarith

#print axioms omega_exchange
#print axioms the_bedrock_at_every_scale
#print axioms the_split
#print axioms the_split_is_at_the_weld

/-! ## §4 — the weighted balance: the bedrock plus the self-relation-free orientation on the residues -/

open RET.Neuro.WeldIsCarryNotErasure (residue carried carry_conserves residue_nonneg residue_lt)

theorem carried_eq (D n : ℕ) (hn : 0 < n) : carried (n : ℝ) (D : ℝ) = ((D / n : ℕ) : ℤ) := by
  unfold carried
  rw [← Int.natCast_floor_eq_floor (by positivity), Nat.floor_div_eq_div]

/-- **F — μ against the carried parts is the bedrock.** Each ratio `D/n` carries `⌊D/n⌋`; the
self-relation-free orientation against the carried parts is exactly `1` (§9 of
`TheDriftReturnsToTheWeld`, read through the carry). -/
theorem the_carried_parts_are_the_bedrock {D : ℕ} (hD : 1 ≤ D) :
    ∑ n ∈ Ioc 0 D, muR n * (carried (n : ℝ) (D : ℝ) : ℝ) = 1 := by
  have h := RET.Convergence.TheDriftReturnsToTheWeld.the_free_orientation_against_the_covers_is_the_bedrock hD
  have h' : (((∑ n ∈ Ioc 0 D, (moebius n : ℤ) * ((D / n : ℕ) : ℤ) : ℤ)) : ℝ) = 1 := by
    rw [h]; simp
  push_cast at h'
  rw [← h']
  refine sum_congr rfl fun n hn => ?_
  rw [carried_eq D n (mem_Ioc.mp hn).1]
  unfold muR; push_cast; ring

/-- **F — THE WEIGHTED BALANCE IS THE BEDROCK PLUS THE RESIDUES.**
`D · ∑_{n ≤ D} μ(n)/n = 1 + ∑_{n ≤ D} μ(n) · residue(n, D)/n`: the carry keeps both parts of each ratio
`D/n`; the carried parts give the bedrock, and what remains is μ read on the residues. -/
theorem the_weighted_balance_is_the_bedrock_plus_the_residues {D : ℕ} (hD : 1 ≤ D) :
    (D : ℝ) * ∑ n ∈ Ioc 0 D, muR n / n
      = 1 + ∑ n ∈ Ioc 0 D, muR n * (residue (n : ℝ) (D : ℝ) / n) := by
  rw [← the_carried_parts_are_the_bedrock hD, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
  have hc := carry_conserves (n : ℝ) (D : ℝ)
  have hr : residue (n : ℝ) (D : ℝ) = D - n * (carried (n : ℝ) (D : ℝ) : ℝ) := by linarith
  rw [hr]
  field_simp
  ring

theorem residue_one (D : ℕ) : residue (1 : ℝ) (D : ℝ) = 0 := by
  unfold residue; simp

/-- **F — the weighted balance is bounded by the bedrock at every scale.** `|∑_{n ≤ D} μ(n)/n| ≤ 1`:
the residues are each below one, and the first is zero. -/
theorem the_weighted_balance_is_bounded {D : ℕ} (hD : 1 ≤ D) :
    |∑ n ∈ Ioc 0 D, muR n / n| ≤ 1 := by
  have hid := the_weighted_balance_is_the_bedrock_plus_the_residues hD
  have h1 : (1 : ℕ) ∈ Ioc 0 D := by simp; omega
  have hR : |∑ n ∈ Ioc 0 D, muR n * (residue (n : ℝ) (D : ℝ) / n)| ≤ (D : ℝ) - 1 := by
    rw [← Finset.add_sum_erase (Ioc 0 D) (fun n => muR n * (residue (n : ℝ) (D : ℝ) / n)) h1]
    simp only [Nat.cast_one, residue_one, zero_div, mul_zero, zero_add]
    calc |∑ n ∈ (Ioc 0 D).erase 1, muR n * (residue (n : ℝ) (D : ℝ) / n)|
        ≤ ∑ n ∈ (Ioc 0 D).erase 1, |muR n * (residue (n : ℝ) (D : ℝ) / n)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ (Ioc 0 D).erase 1, (1 : ℝ) := by
          refine sum_le_sum fun n hn => ?_
          have hn0 : (0 : ℝ) < n := by
            exact_mod_cast (mem_Ioc.mp (mem_of_mem_erase hn)).1
          have hr0 := residue_nonneg (m := (n : ℝ)) (d := (D : ℝ)) hn0
          have hr1 := residue_lt (m := (n : ℝ)) (d := (D : ℝ)) hn0
          have hq0 : 0 ≤ residue (n : ℝ) (D : ℝ) / n := div_nonneg hr0 hn0.le
          have hq1 : residue (n : ℝ) (D : ℝ) / n ≤ 1 := (div_lt_one hn0).mpr hr1 |>.le
          rw [abs_mul, abs_of_nonneg hq0]
          exact mul_le_one₀ (abs_muR_le_one n) hq0 hq1
      _ = (D : ℝ) - 1 := by
          rw [sum_const, card_erase_of_mem h1, Nat.card_Ioc, nsmul_eq_mul, mul_one,
            Nat.sub_zero, Nat.cast_sub hD, Nat.cast_one]
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  rw [abs_le] at hR ⊢
  obtain ⟨hR1, hR2⟩ := hR
  constructor <;> nlinarith

#print axioms the_carried_parts_are_the_bedrock
#print axioms the_weighted_balance_is_the_bedrock_plus_the_residues
#print axioms the_weighted_balance_is_bounded

/-! ## §5 — the free balance at its own weld -/

theorem weld_scale {D : ℕ} (hD : 1 ≤ D) : (1 / (D : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = D := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
    ← Real.sqrt_eq_rpow, Real.sqrt_sq hD0.le]

/-- **F — THE FREE BALANCE AT ITS OWN WELD.** At the scale `x = 1/D²`, whose weld is exactly `D`:
`M(D) = 1 + ∑_{n ≤ D} μ(n)·residue(n, D)/n + 2C + 2T − 2e^{−π/D²}`, where
`C = D ∑_{d ≤ D} (μ(d)/d) ω(D²/d²)` reads the channels below the weld through the exchange, and
`T = ∑_{d > D} μ(d) ω(d²/D²)` the channels above it. The free balance is the bedrock, the
self-relation-free orientation on the residues, and the two remainders localized at the weld. -/
theorem the_free_balance_at_its_own_weld {D : ℕ} (hD : 1 ≤ D) :
    ((RET.Convergence.TheDriftReturnsToTheWeld.M D : ℤ) : ℝ)
      = 1 + ∑ n ∈ Ioc 0 D, muR n * (residue (n : ℝ) (D : ℝ) / n)
        + 2 * ((D : ℝ) * ∑ d ∈ Ioc 0 D, muR d / d * omega (1 / ((d : ℝ) ^ 2 * (1 / (D : ℝ) ^ 2))))
        + 2 * ∑' k : ℕ, muR (k + D + 1) * omega (((k + D + 1 : ℕ) : ℝ) ^ 2 * (1 / (D : ℝ) ^ 2))
        - 2 * Real.exp (-π * (1 / (D : ℝ) ^ 2)) := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hs := the_split (x := 1 / (D : ℝ) ^ 2) (by positivity) D
  rw [weld_scale hD] at hs
  have hw := the_weighted_balance_is_the_bedrock_plus_the_residues hD
  linear_combination (-2) * hs + hw

#print axioms the_free_balance_at_its_own_weld

/-! ## §6 — the remainders by parts: the free balance averaged across its weld -/

/-- **Summation by parts on the covers.** With `A n = ∑_{d ≤ n} a(d)`:
`∑_{d ≤ N} a(d) b(d) = A(N) b(N) − ∑_{d ≤ N} A(d−1) (b(d) − b(d−1))`. -/
theorem by_parts (a b : ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Ioc 0 N, a d * b d
      = (∑ d ∈ Ioc 0 N, a d) * b N
        - ∑ d ∈ Ioc 0 N, (∑ j ∈ Ioc 0 (d - 1), a j) * (b d - b (d - 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le N), sum_Ioc_succ_top (Nat.zero_le N),
      sum_Ioc_succ_top (Nat.zero_le N), ih, Nat.add_sub_cancel]
    ring

/-- Summation by parts over the covers above `D`. -/
theorem by_parts_above (a b : ℕ → ℝ) (D n : ℕ) :
    ∑ d ∈ Ioc D (D + n), a d * b d
      = (∑ d ∈ Ioc 0 (D + n), a d) * b (D + n) - (∑ d ∈ Ioc 0 D, a d) * b D
        - ∑ d ∈ Ioc D (D + n), (∑ j ∈ Ioc 0 (d - 1), a j) * (b d - b (d - 1)) := by
  have h1 := by_parts a b (D + n)
  have h2 := by_parts a b D
  have hs : ∀ f : ℕ → ℝ, ∑ d ∈ Ioc 0 (D + n), f d = ∑ d ∈ Ioc 0 D, f d + ∑ d ∈ Ioc D (D + n), f d :=
    fun f => (sum_Ioc_consecutive f (Nat.zero_le D) (Nat.le_add_right D n)).symm
  rw [hs (fun d => a d * b d), hs (fun d => (∑ j ∈ Ioc 0 (d - 1), a j) * (b d - b (d - 1)))] at h1
  linarith

theorem sum_range_shift (g : ℕ → ℝ) (D n : ℕ) :
    ∑ k ∈ range n, g (k + D + 1) = ∑ d ∈ Ioc D (D + n), g d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, show D + (n + 1) = D + n + 1 by ring,
      sum_Ioc_succ_top (Nat.le_add_right D n)]
    congr 2; ring

theorem abs_M_le (N : ℕ) : |((RET.Convergence.TheDriftReturnsToTheWeld.M N : ℤ) : ℝ)| ≤ N := by
  rw [M_cast]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ d ∈ Ioc 0 N, |muR d| ≤ ∑ d ∈ Ioc 0 N, (1 : ℝ) := sum_le_sum fun d _ => abs_muR_le_one d
    _ = N := by simp

theorem omega_le {y : ℝ} (hy : 0 < y) :
    omega y ≤ Real.exp (-π * y) / (1 - Real.exp (-π * y)) := by
  set r := Real.exp (-π * y)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by have := mul_pos Real.pi_pos hy; linarith)
  have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
  have hle := hasSum_le (fun n : ℕ => ?_) (omega_hasSum hy) hg
  · rw [div_eq_mul_inv]; exact hle
  · rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hpy : 0 < π * y := mul_pos Real.pi_pos hy
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have h : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h hpy.le
    nlinarith

theorem omega_le_of_one_le {y : ℝ} (hy : 1 ≤ y) :
    omega y ≤ Real.exp (-π * y) / (1 - Real.exp (-π)) := by
  have hy0 : 0 < y := lt_of_lt_of_le one_pos hy
  refine (omega_le hy0).trans ?_
  have h1 : Real.exp (-π * y) ≤ Real.exp (-π) := Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have h2 : 0 < 1 - Real.exp (-π) := by
    have : Real.exp (-π) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
    linarith
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le h2 (by linarith)

/-- The kernel below the weld: `b(d) = (D/d) ω(D²/d²)`. -/
noncomputable def below (D : ℕ) (d : ℕ) : ℝ :=
  (D : ℝ) / d * omega (1 / ((d : ℝ) ^ 2 * (1 / (D : ℝ) ^ 2)))

/-- The kernel above the weld: `w(d) = ω(d²/D²)`. -/
noncomputable def above (D : ℕ) (d : ℕ) : ℝ := omega ((d : ℝ) ^ 2 * (1 / (D : ℝ) ^ 2))

theorem below_at_weld {D : ℕ} (hD : 1 ≤ D) : below D D = omega 1 := by
  have hD0 : (D : ℝ) ≠ 0 := by have : (0 : ℝ) < D := by exact_mod_cast hD
                               exact this.ne'
  unfold below; field_simp

theorem above_at_weld {D : ℕ} (hD : 1 ≤ D) : above D D = omega 1 := by
  have hD0 : (D : ℝ) ≠ 0 := by have : (0 : ℝ) < D := by exact_mod_cast hD
                               exact this.ne'
  unfold above; field_simp

/-- **F — the boundary term above the weld vanishes in the limit.** -/
theorem above_boundary_vanishes {D : ℕ} (hD : 1 ≤ D) :
    Filter.Tendsto (fun n : ℕ =>
      ((RET.Convergence.TheDriftReturnsToTheWeld.M (D + n) : ℤ) : ℝ) * above D (D + n))
      Filter.atTop (nhds 0) := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  set r := Real.exp (-π / (D : ℝ) ^ 2)
  set K := 1 / (1 - Real.exp (-π))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) (by positivity))
  have hK : 0 < 1 - Real.exp (-π) := by
    have : Real.exp (-π) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
    linarith
  have hlim : Filter.Tendsto (fun n : ℕ => K * (((D + n : ℕ) : ℝ) * r ^ (D + n))) Filter.atTop (nhds 0) := by
    have := (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).comp (Filter.tendsto_add_atTop_nat D)
    have h2 := this.const_mul K
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp, add_comm n D]
  refine squeeze_zero_norm (fun n => ?_) hlim
  set N := D + n
  have hN : (D : ℝ) ≤ N := by simp [N]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := le_trans (by exact_mod_cast hD) hN
  have hy : 1 ≤ (N : ℝ) ^ 2 * (1 / (D : ℝ) ^ 2) := by
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]; nlinarith
  have hw0 : 0 ≤ above D N := (RET.Convergence.TheFoldAtTheJointNode.omega_pos (by linarith)).le
  have hNN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hpD : 0 < π / (D : ℝ) ^ 2 := by have := Real.pi_pos; positivity
  have hw : above D N ≤ K * r ^ N := by
    unfold above
    refine (omega_le_of_one_le hy).trans ?_
    have he : Real.exp (-π * ((N : ℝ) ^ 2 * (1 / (D : ℝ) ^ 2))) ≤ r ^ N := by
      rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
      have key : π / (D : ℝ) ^ 2 * N ≤ π / (D : ℝ) ^ 2 * (N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hNN hpD.le
      have e1 : -π * ((N : ℝ) ^ 2 * (1 / (D : ℝ) ^ 2)) = -(π / (D : ℝ) ^ 2 * (N : ℝ) ^ 2) := by ring
      have e2 : (N : ℝ) * (-π / (D : ℝ) ^ 2) = -(π / (D : ℝ) ^ 2 * N) := by ring
      rw [e1, e2]; linarith
    refine (div_le_div_of_nonneg_right he hK.le).trans_eq ?_
    simp only [K]; ring
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
  calc |((RET.Convergence.TheDriftReturnsToTheWeld.M N : ℤ) : ℝ)| * above D N
      ≤ (N : ℝ) * (K * r ^ N) := mul_le_mul (abs_M_le N) hw hw0 (Nat.cast_nonneg _)
    _ = K * ((N : ℝ) * r ^ N) := by ring

/-- **F — THE FREE BALANCE AVERAGED ACROSS ITS WELD.** At its own weld `D`, the free balance is the bedrock,
μ on the residues, and the free balance itself averaged on both sides of the weld through the kernels'
differences; the two boundary terms at the weld meet at `ω(1)` and cancel:
`M(D) = 1 + ∑_{n ≤ D} μ(n)·residue(n,D)/n − 2∑_{d ≤ D} M(d−1)(b(d) − b(d−1)) − 2L − 2e^{−π/D²}`,
`L = lim_N ∑_{D < d ≤ N} M(d−1)(w(d) − w(d−1))`. -/
theorem the_free_balance_averaged_across_its_weld {D : ℕ} (hD : 1 ≤ D) :
    ∃ L : ℝ,
      Filter.Tendsto (fun n : ℕ => ∑ d ∈ Ioc D (D + n),
          ((RET.Convergence.TheDriftReturnsToTheWeld.M (d - 1) : ℤ) : ℝ) * (above D d - above D (d - 1)))
        Filter.atTop (nhds L) ∧
      ((RET.Convergence.TheDriftReturnsToTheWeld.M D : ℤ) : ℝ)
        = 1 + ∑ n ∈ Ioc 0 D, muR n * (residue (n : ℝ) (D : ℝ) / n)
          - 2 * ∑ d ∈ Ioc 0 D,
              ((RET.Convergence.TheDriftReturnsToTheWeld.M (d - 1) : ℤ) : ℝ) * (below D d - below D (d - 1))
          - 2 * L - 2 * Real.exp (-π * (1 / (D : ℝ) ^ 2)) := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hx : (0 : ℝ) < 1 / (D : ℝ) ^ 2 := by positivity
  set T := ∑' k : ℕ, muR (k + D + 1) * omega (((k + D + 1 : ℕ) : ℝ) ^ 2 * (1 / (D : ℝ) ^ 2)) with hTdef
  -- the remainder below the weld, by parts
  have hC : (D : ℝ) * ∑ d ∈ Ioc 0 D, muR d / d * omega (1 / ((d : ℝ) ^ 2 * (1 / (D : ℝ) ^ 2)))
      = ((RET.Convergence.TheDriftReturnsToTheWeld.M D : ℤ) : ℝ) * omega 1
        - ∑ d ∈ Ioc 0 D,
            ((RET.Convergence.TheDriftReturnsToTheWeld.M (d - 1) : ℤ) : ℝ) * (below D d - below D (d - 1)) := by
    have h := by_parts muR (below D) D
    rw [← M_cast, below_at_weld hD] at h
    simp_rw [← M_cast] at h
    rw [← h, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    unfold below; ring
  -- the remainder above the weld, by parts, in the limit
  have hsum : Summable (fun k : ℕ => muR (k + D + 1) * omega (((k + D + 1 : ℕ) : ℝ) ^ 2 * (1 / (D : ℝ) ^ 2))) := by
    have := (summable_nat_add_iff D).mpr (summable_channels hx)
    refine this.congr fun k => ?_
    simp only [show k + D + 1 = k + D + 1 from rfl]
  have hT : Filter.Tendsto (fun n : ℕ => ∑ d ∈ Ioc D (D + n), muR d * above D d) Filter.atTop (nhds T) := by
    have := hsum.hasSum.tendsto_sum_nat
    refine this.congr fun n => ?_
    rw [← sum_range_shift (fun d => muR d * above D d) D n]
    rfl
  have hparts : ∀ n : ℕ, ∑ d ∈ Ioc D (D + n),
      ((RET.Convergence.TheDriftReturnsToTheWeld.M (d - 1) : ℤ) : ℝ) * (above D d - above D (d - 1))
      = ((RET.Convergence.TheDriftReturnsToTheWeld.M (D + n) : ℤ) : ℝ) * above D (D + n)
        - ((RET.Convergence.TheDriftReturnsToTheWeld.M D : ℤ) : ℝ) * omega 1
        - ∑ d ∈ Ioc D (D + n), muR d * above D d := by
    intro n
    have h := by_parts_above muR (above D) D n
    rw [above_at_weld hD] at h
    simp_rw [← M_cast] at h
    linarith
  refine ⟨0 - ((RET.Convergence.TheDriftReturnsToTheWeld.M D : ℤ) : ℝ) * omega 1 - T, ?_, ?_⟩
  · simp_rw [hparts]
    exact ((above_boundary_vanishes hD).sub tendsto_const_nhds).sub hT
  · have h5 := the_free_balance_at_its_own_weld hD
    rw [hC, ← hTdef] at h5
    linear_combination h5

#print axioms by_parts
#print axioms above_boundary_vanishes
#print axioms the_free_balance_averaged_across_its_weld

end RET.Convergence.TheFreeBalanceSplitsAtItsWeld
