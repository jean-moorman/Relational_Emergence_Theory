/-
Copyright (c) 2026 RET program. GPL-3.0.

# EIsTheScaleOfUnitDepth — the Briggs depth of every positive scale, its law, and `e` as the one scale
  of depth one: the bedrock's least step, doubled without end

## §1 — the depth of a positive scale

For `x > 0` the forward roots `root x k` halve its depth (`root x (k+1) = √(root x k)`). The **outer stage**
`2ᵏ·(root x k − 1)` falls (`outer_succ_le`), the **inner stage** `2ᵏ·(1 − (root x k)⁻¹)` rises
(`inner_le_succ`), and every inner stage lies below every outer one. The **depth** of `x` is the
infimum of the outer stages (`depth`); the outer stages tend to it (`tendsto_outer`), and every inner
stage bounds it from below (`inner_le_depth`). At the first stage, `1 − x⁻¹ ≤ depth x ≤ x − 1`
(`depth_bracket`). The roots tend to the bedrock `1` (`root_tendsto_one`).

The forward roots of `x` are its forward-branch square roots
(`TheHalvingTowersReadTheHalfTurnAndTheRung.fsqrt`), so the depth is the Briggs logarithm:
`HasBriggsLog x (depth x)` (`briggs_reads_every_positive_scale`).

## §2 — the depth law

The roots of a product are the products of the roots (`root_mul`), so **depth adds over products**:
`depth (x * y) = depth x + depth y` (`depth_mul`), `depth 1 = 0` (`depth_one`),
`depth (x ^ n) = n · depth x` (`depth_pow`). Depth is strictly increasing (`depth_strictMono`) and hence
injective.

## §3 — e

The bedrock's least step at depth `k` is `1 + 2⁻ᵏ`; doubled `k` times it is `(1 + 2⁻ᵏ)^(2ᵏ)`
(`doubled k`). These rise (`doubled_le_succ`) and stay at most `4` (`doubled_le_four`), and their depths
lie in `[1/(1 + 2⁻ᵏ), 1]` (`depth_doubled_bracket`). **`eNative := ⨆ₖ doubled k`** has depth exactly one
(`depth_eNative`), it is the only positive scale that does (`depth_eq_one_iff`), and
`HasBriggsLog eNative 1` (`briggs_reads_e_as_one`).

## §4 — the digits

At stage twenty-one, rational chains of roots give `depth 2.71828 < 1 < depth 2.71829`, hence
`2.71828 < eNative < 2.71829` (`eNative_digits`); every step is a `norm_num` check on rationals.

## §5 — the full return

`depth (φ²) = rungDepth` (`depth_phi_sq_is_the_rung_depth`): the rung tower's depth is the depth of the full
return's multiplier, and `depth φ = rungDepth / 2`.

## §6 — the convergent shadows

`depth x = Real.log x` for `x > 0` (`depth_eq_log`) and `eNative = Real.exp 1` (`eNative_eq_exp_one`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheHalvingTowersReadTheHalfTurnAndTheRung
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.EIsTheScaleOfUnitDepth

open Filter Topology
open RET.Convergence.TheHalvingTowersReadTheHalfTurnAndTheRung
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter (phi systole)

/-! ## §1 — the depth of a positive scale -/

/-- The **forward roots** of a scale: `x`, `√x`, `√√x`, … -/
noncomputable def root (x : ℝ) : ℕ → ℝ
  | 0 => x
  | k + 1 => Real.sqrt (root x k)

theorem root_zero (x : ℝ) : root x 0 = x := rfl

theorem root_succ (x : ℝ) (k : ℕ) : root x (k + 1) = Real.sqrt (root x k) := rfl

theorem root_pos {x : ℝ} (hx : 0 < x) (k : ℕ) : 0 < root x k := by
  induction k with
  | zero => exact hx
  | succ k ih => exact Real.sqrt_pos.mpr ih

theorem root_succ_sq {x : ℝ} (hx : 0 < x) (k : ℕ) : root x (k + 1) ^ 2 = root x k :=
  Real.sq_sqrt (root_pos hx k).le

/-- The **outer stage**: `2ᵏ·(root x k − 1)`. -/
noncomputable def outer (x : ℝ) (k : ℕ) : ℝ := 2 ^ k * (root x k - 1)

/-- The **inner stage**: `2ᵏ·(1 − (root x k)⁻¹)`. -/
noncomputable def inner (x : ℝ) (k : ℕ) : ℝ := 2 ^ k * (1 - (root x k)⁻¹)

/-- **F — the outer stages fall.** -/
theorem outer_succ_le {x : ℝ} (hx : 0 < x) (k : ℕ) : outer x (k + 1) ≤ outer x k := by
  unfold outer
  rw [← root_succ_sq hx k]
  have hp : (0 : ℝ) ≤ 2 ^ k := by positivity
  have h : 2 * (root x (k + 1) - 1) ≤ root x (k + 1) ^ 2 - 1 := by
    nlinarith [sq_nonneg (root x (k + 1) - 1)]
  calc 2 ^ (k + 1) * (root x (k + 1) - 1) = 2 ^ k * (2 * (root x (k + 1) - 1)) := by ring
    _ ≤ 2 ^ k * (root x (k + 1) ^ 2 - 1) := mul_le_mul_of_nonneg_left h hp

/-- **F — the inner stages rise.** -/
theorem inner_le_succ {x : ℝ} (hx : 0 < x) (k : ℕ) : inner x k ≤ inner x (k + 1) := by
  unfold inner
  rw [← root_succ_sq hx k, ← inv_pow]
  have hp : (0 : ℝ) ≤ 2 ^ k := by positivity
  set w := (root x (k + 1))⁻¹
  have h : 1 - w ^ 2 ≤ 2 * (1 - w) := by nlinarith [sq_nonneg (w - 1)]
  calc 2 ^ k * (1 - w ^ 2) ≤ 2 ^ k * (2 * (1 - w)) := mul_le_mul_of_nonneg_left h hp
    _ = 2 ^ (k + 1) * (1 - w) := by ring

/-- **F — each inner stage lies below the outer stage.** -/
theorem inner_le_outer {x : ℝ} (hx : 0 < x) (k : ℕ) : inner x k ≤ outer x k := by
  unfold inner outer
  have hu := root_pos hx k
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h : root x k - 1 - (1 - (root x k)⁻¹) = (root x k - 1) ^ 2 / root x k := by
    field_simp
    try ring
  have : 0 ≤ (root x k - 1) ^ 2 / root x k := div_nonneg (sq_nonneg _) hu.le
  linarith

theorem outer_anti {x : ℝ} (hx : 0 < x) : Antitone (outer x) :=
  antitone_nat_of_succ_le (outer_succ_le hx)

theorem inner_mono {x : ℝ} (hx : 0 < x) : Monotone (inner x) :=
  monotone_nat_of_le_succ (inner_le_succ hx)

theorem outer_bdd {x : ℝ} (hx : 0 < x) : BddBelow (Set.range (outer x)) :=
  ⟨inner x 0, by
    rintro _ ⟨k, rfl⟩
    exact (inner_mono hx (Nat.zero_le k)).trans (inner_le_outer hx k)⟩

/-- The **depth** of a scale: the infimum of its outer stages. -/
noncomputable def depth (x : ℝ) : ℝ := ⨅ k, outer x k

/-- **F — the outer stages tend to the depth.** -/
theorem tendsto_outer {x : ℝ} (hx : 0 < x) : Tendsto (outer x) atTop (𝓝 (depth x)) :=
  tendsto_atTop_ciInf (outer_anti hx) (outer_bdd hx)

theorem depth_le_outer {x : ℝ} (hx : 0 < x) (k : ℕ) : depth x ≤ outer x k :=
  ciInf_le (outer_bdd hx) k

/-- **F — every inner stage bounds the depth from below.** -/
theorem inner_le_depth {x : ℝ} (hx : 0 < x) (k : ℕ) : inner x k ≤ depth x := by
  apply le_ciInf
  intro j
  calc inner x k ≤ inner x (j + k) := inner_mono hx (by omega)
    _ ≤ outer x (j + k) := inner_le_outer hx (j + k)
    _ ≤ outer x j := outer_anti hx (by omega)

/-- **F — at the first stage: `1 − x⁻¹ ≤ depth x ≤ x − 1`.** -/
theorem depth_bracket {x : ℝ} (hx : 0 < x) : 1 - x⁻¹ ≤ depth x ∧ depth x ≤ x - 1 := by
  have h1 := inner_le_depth hx 0
  have h2 := depth_le_outer hx 0
  simp only [inner, outer, pow_zero, one_mul, root_zero] at h1 h2
  exact ⟨h1, h2⟩

theorem half_pow_tendsto' : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem root_eq {x : ℝ} (k : ℕ) : root x k = 1 + outer x k * (1 / 2) ^ k := by
  unfold outer
  rw [mul_comm, ← mul_assoc, ← mul_pow]
  norm_num

/-- **F — the roots tend to the bedrock `1`.** -/
theorem root_tendsto_one {x : ℝ} (hx : 0 < x) : Tendsto (root x) atTop (𝓝 1) := by
  have h := tendsto_const_nhds (x := (1 : ℝ)) |>.add ((tendsto_outer hx).mul half_pow_tendsto')
  rw [mul_zero, add_zero] at h
  exact h.congr fun k => (root_eq k).symm

/-- **F — the forward roots of a positive scale are its forward-branch square roots.** -/
theorem fsqrt_iterate_ofReal {x : ℝ} (hx : 0 < x) (k : ℕ) :
    fsqrt^[k] (x : ℂ) = ((root x k : ℝ) : ℂ) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, fsqrt_ofReal (root_pos hx k).le]; rfl

/-- **F — THE BRIGGS LOGARITHM READS EVERY POSITIVE SCALE AT ITS DEPTH.** -/
theorem briggs_reads_every_positive_scale {x : ℝ} (hx : 0 < x) :
    HasBriggsLog (x : ℂ) ((depth x : ℝ) : ℂ) := by
  unfold HasBriggsLog
  refine (ofReal_tendsto (tendsto_outer hx)).congr fun k => ?_
  unfold briggsStage outer
  rw [fsqrt_iterate_ofReal hx, two_pow_complex]
  push_cast
  ring

/-! ## §2 — the depth law -/

/-- **F — the roots of a product are the products of the roots.** -/
theorem root_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (k : ℕ) :
    root (x * y) k = root x k * root y k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [root_succ, root_succ, root_succ, ih, Real.sqrt_mul (root_pos hx k).le]

/-- **F — DEPTH ADDS OVER PRODUCTS.** -/
theorem depth_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : depth (x * y) = depth x + depth y := by
  have h := ((tendsto_outer hx).mul (root_tendsto_one hy)).add (tendsto_outer hy)
  rw [mul_one] at h
  refine tendsto_nhds_unique (tendsto_outer (mul_pos hx hy)) (h.congr fun k => ?_)
  unfold outer
  rw [root_mul hx hy]
  ring

theorem depth_one : depth 1 = 0 := by
  have h : ∀ k, outer 1 k = 0 := by
    intro k
    unfold outer
    have : root 1 k = 1 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [root_succ, ih, Real.sqrt_one]
    rw [this]; ring
  unfold depth
  simp only [h, ciInf_const]

theorem depth_pow {x : ℝ} (hx : 0 < x) (n : ℕ) : depth (x ^ n) = n * depth x := by
  induction n with
  | zero => simp [depth_one]
  | succ n ih =>
      rw [pow_succ, depth_mul (pow_pos hx n) hx, ih]
      push_cast; ring

/-- **F — depth is strictly increasing.** -/
theorem depth_strictMono {x y : ℝ} (hx : 0 < x) (hxy : x < y) : depth x < depth y := by
  have hy : 0 < y := hx.trans hxy
  have hq : 0 < y / x := div_pos hy hx
  have hsplit : depth y = depth x + depth (y / x) := by
    rw [← depth_mul hx hq]; congr 1; field_simp
  have hb := (depth_bracket hq).1
  have hpos : 0 < 1 - (y / x)⁻¹ := by
    rw [inv_div, sub_pos, div_lt_one hy]; exact hxy
  linarith

theorem depth_le_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : depth x ≤ depth y ↔ x ≤ y := by
  constructor
  · intro h; by_contra hc; push Not at hc; exact absurd h (not_le.mpr (depth_strictMono hy hc))
  · intro h
    rcases h.lt_or_eq with h | h
    · exact (depth_strictMono hx h).le
    · rw [h]

theorem depth_injective {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : depth x = depth y) : x = y :=
  le_antisymm ((depth_le_iff hx hy).mp h.le) ((depth_le_iff hy hx).mp h.ge)

/-! ## §3 — e -/

/-- The **bedrock's least step at depth `k`, doubled `k` times**: `(1 + 2⁻ᵏ)^(2ᵏ)`. -/
noncomputable def doubled (k : ℕ) : ℝ := (1 + (1 / 2 : ℝ) ^ k) ^ (2 ^ k)

theorem doubled_pos (k : ℕ) : 0 < doubled k := by unfold doubled; positivity

/-- **F — the doubled steps rise.** -/
theorem doubled_le_succ (k : ℕ) : doubled k ≤ doubled (k + 1) := by
  unfold doubled
  set h := (1 / 2 : ℝ) ^ k
  have hh : 0 ≤ h := by positivity
  rw [show (1 / 2 : ℝ) ^ (k + 1) = h / 2 by rw [pow_succ]; ring, pow_succ' 2 k, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg h]) _

theorem doubled_mono : Monotone doubled := monotone_nat_of_le_succ doubled_le_succ

/-- **F — the depth of the doubled step lies in `[1/(1 + 2⁻ᵏ), 1]`.** -/
theorem depth_doubled_bracket (k : ℕ) :
    1 / (1 + (1 / 2 : ℝ) ^ k) ≤ depth (doubled k) ∧ depth (doubled k) ≤ 1 := by
  set h := (1 / 2 : ℝ) ^ k with hh_def
  have hh : 0 < h := by positivity
  have h1 : 0 < 1 + h := by linarith
  have hd : depth (doubled k) = (2 ^ k : ℕ) * depth (1 + h) := by
    unfold doubled; rw [depth_pow h1]
  obtain ⟨b1, b2⟩ := depth_bracket h1
  have h2k : ((2 ^ k : ℕ) : ℝ) * h = 1 := by
    rw [hh_def]; push_cast; rw [← mul_pow]; norm_num
  have h2kpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  rw [hd]
  constructor
  · have : 1 - (1 + h)⁻¹ = h / (1 + h) := by field_simp; ring
    rw [this] at b1
    calc 1 / (1 + h) = ((2 ^ k : ℕ) : ℝ) * (h / (1 + h)) := by
          rw [mul_div_assoc', h2k]
      _ ≤ ((2 ^ k : ℕ) : ℝ) * depth (1 + h) := mul_le_mul_of_nonneg_left b1 h2kpos.le
  · calc ((2 ^ k : ℕ) : ℝ) * depth (1 + h) ≤ ((2 ^ k : ℕ) : ℝ) * h :=
          mul_le_mul_of_nonneg_left (by linarith) h2kpos.le
      _ = 1 := h2k

theorem depth_four_ge_one : 1 ≤ depth 4 := by
  have h := inner_le_depth (x := 4) (by norm_num) 1
  have : inner 4 1 = 1 := by
    unfold inner
    rw [root_succ, root_zero, sqrt_four]; norm_num
  linarith

/-- **F — the doubled steps stay at most `4`.** -/
theorem doubled_le_four (k : ℕ) : doubled k ≤ 4 :=
  (depth_le_iff (doubled_pos k) (by norm_num)).mp
    ((depth_doubled_bracket k).2.trans depth_four_ge_one)

theorem doubled_bdd : BddAbove (Set.range doubled) :=
  ⟨4, by rintro _ ⟨k, rfl⟩; exact doubled_le_four k⟩

/-- **`e`, natively**: the supremum of the doubled steps. -/
noncomputable def eNative : ℝ := ⨆ k, doubled k

theorem tendsto_doubled : Tendsto doubled atTop (𝓝 eNative) :=
  tendsto_atTop_ciSup doubled_mono doubled_bdd

theorem doubled_le_eNative (k : ℕ) : doubled k ≤ eNative := le_ciSup doubled_bdd k

theorem eNative_pos : 0 < eNative := lt_of_lt_of_le (doubled_pos 0) (doubled_le_eNative 0)

/-- **F — THE DEPTH OF `e` IS ONE.** -/
theorem depth_eNative : depth eNative = 1 := by
  apply le_antisymm
  · -- depth e = depth (doubled k) + depth (e / doubled k) ≤ 1 + (e / doubled k − 1)
    have hlim : Tendsto (fun k => 1 + (eNative / doubled k - 1)) atTop
        (𝓝 (1 + (eNative / eNative - 1))) :=
      tendsto_const_nhds.add ((tendsto_const_nhds.div tendsto_doubled eNative_pos.ne').sub
        tendsto_const_nhds)
    rw [div_self eNative_pos.ne', sub_self, add_zero] at hlim
    refine ge_of_tendsto hlim (Eventually.of_forall fun k => ?_)
    have hq : 0 < eNative / doubled k := div_pos eNative_pos (doubled_pos k)
    have hsplit : depth eNative = depth (doubled k) + depth (eNative / doubled k) := by
      rw [← depth_mul (doubled_pos k) hq]; congr 1; field_simp [(doubled_pos k).ne']
    rw [hsplit]
    linarith [(depth_doubled_bracket k).2, (depth_bracket hq).2]
  · have hlim : Tendsto (fun k : ℕ => 1 / (1 + (1 / 2 : ℝ) ^ k)) atTop (𝓝 (1 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add half_pow_tendsto') (by norm_num)
    rw [add_zero, div_one] at hlim
    refine le_of_tendsto hlim (Eventually.of_forall fun k => ?_)
    exact (depth_doubled_bracket k).1.trans
      ((depth_le_iff (doubled_pos k) eNative_pos).mpr (doubled_le_eNative k))

/-- **F — `e` IS THE ONLY POSITIVE SCALE OF DEPTH ONE.** -/
theorem depth_eq_one_iff {x : ℝ} (hx : 0 < x) : depth x = 1 ↔ x = eNative := by
  constructor
  · intro h; exact depth_injective hx eNative_pos (h.trans depth_eNative.symm)
  · rintro rfl; exact depth_eNative

/-- **F — the Briggs logarithm reads `e` as one.** -/
theorem briggs_reads_e_as_one : HasBriggsLog (eNative : ℂ) 1 := by
  have h := briggs_reads_every_positive_scale eNative_pos
  rwa [depth_eNative, Complex.ofReal_one] at h

/-! ## §4 — the digits -/

/-- **F — an upper bound on a root gives one on the next, by squaring.** -/
theorem root_le_of {x : ℝ} {k : ℕ} {a b : ℝ} (ha : root x k ≤ a) (hb : 0 ≤ b) (h : a ≤ b ^ 2) :
    root x (k + 1) ≤ b := by
  rw [root_succ]
  calc Real.sqrt (root x k) ≤ Real.sqrt (b ^ 2) := Real.sqrt_le_sqrt (ha.trans h)
    _ = b := Real.sqrt_sq hb

/-- **F — a lower bound on a root gives one on the next, by squaring.** -/
theorem le_root_of {x : ℝ} {k : ℕ} {a b : ℝ} (ha : a ≤ root x k) (hb : 0 ≤ b) (h : b ^ 2 ≤ a) :
    b ≤ root x (k + 1) := by
  rw [root_succ]
  exact Real.le_sqrt_of_sq_le (h.trans ha)

/-- **F — THE DIGITS OF `e`: `2.71828 < eNative < 2.71829`.** -/
theorem eNative_digits : (2.71828 : ℝ) < eNative ∧ eNative < 2.71829 := by
  have u0 : root 2.71828 0 ≤ (2.71828 : ℝ) := le_of_eq rfl
  have u1 : root 2.71828 1 ≤ (1.6487207161917994169132563333642660678411 : ℝ) :=
    root_le_of (k := 0) u0 (by norm_num) (by norm_num)
  have u2 : root 2.71828 2 ≤ (1.2840252007619630114473877547536816665466 : ℝ) :=
    root_le_of (k := 1) u1 (by norm_num) (by norm_num)
  have u3 : root 2.71828 3 ≤ (1.1331483577899069661817612905611826657693 : ℝ) :=
    root_le_of (k := 2) u2 (by norm_num) (by norm_num)
  have u4 : root 2.71828 4 ≤ (1.0644944141656671775425191084404685838715 : ℝ) :=
    root_le_of (k := 3) u3 (by norm_num) (by norm_num)
  have u5 : root 2.71828 5 ≤ (1.0317433858114464198304861514497400896522 : ℝ) :=
    root_le_of (k := 4) u4 (by norm_num) (by norm_num)
  have u6 : root 2.71828 6 ≤ (1.0157476979109755382495392062703846919091 : ℝ) :=
    root_le_of (k := 5) u5 (by norm_num) (by norm_num)
  have u7 : root 2.71828 7 ≤ (1.0078430919101323771545298326232358699176 : ℝ) :=
    root_le_of (k := 6) u6 (by norm_num) (by norm_num)
  have u8 : root 2.71828 8 ≤ (1.0039138867005139585567053439932448437549 : ℝ) :=
    root_le_of (k := 7) u7 (by norm_num) (by norm_num)
  have u9 : root 2.71828 9 ≤ (1.0019550322746594991307292039881196022547 : ℝ) :=
    root_le_of (k := 8) u8 (by norm_num) (by norm_num)
  have u10 : root 2.71828 10 ≤ (1.0009770388348873105886832454023361720293 : ℝ) :=
    root_le_of (k := 9) u9 (by norm_num) (by norm_num)
  have u11 : root 2.71828 11 ≤ (1.0004884001500903511555736837590184720791 : ℝ) :=
    root_le_of (k := 10) u10 (by norm_num) (by norm_num)
  have u12 : root 2.71828 12 ≤ (1.0002441702654859018498907720091828356470 : ℝ) :=
    root_le_of (k := 11) u11 (by norm_num) (by norm_num)
  have u13 : root 2.71828 13 ≤ (1.0001220776812628196716488153986712481515 : ℝ) :=
    root_le_of (k := 12) u12 (by norm_num) (by norm_num)
  have u14 : root 2.71828 14 ≤ (1.0000610369778750757745795985483887287974 : ℝ) :=
    root_le_of (k := 13) u13 (by norm_num) (by norm_num)
  have u15 : root 2.71828 15 ≤ (1.0000305180232626659569795483586245482916 : ℝ) :=
    root_le_of (k := 14) u14 (by norm_num) (by norm_num)
  have u16 : root 2.71828 16 ≤ (1.0000152588952143913966014415527233041457 : ℝ) :=
    root_le_of (k := 15) u15 (by norm_num) (by norm_num)
  have u17 : root 2.71828 17 ≤ (1.0000076294185031823499501161884074514851 : ℝ) :=
    root_le_of (k := 16) u16 (by norm_num) (by norm_num)
  have u18 : root 2.71828 18 ≤ (1.0000038147019756155935923016891636495587 : ℝ) :=
    root_le_of (k := 17) u17 (by norm_num) (by norm_num)
  have u19 : root 2.71828 19 ≤ (1.0000019073491688173709019930223839763978 : ℝ) :=
    root_le_of (k := 18) u18 (by norm_num) (by norm_num)
  have u20 : root 2.71828 20 ≤ (1.0000009536741296615126581746823659737653 : ℝ) :=
    root_le_of (k := 19) u19 (by norm_num) (by norm_num)
  have u21 : root 2.71828 21 ≤ (1.0000004768369511440173409263509341676905 : ℝ) :=
    root_le_of (k := 20) u20 (by norm_num) (by norm_num)
  have hlow : depth 2.71828 < 1 := by
    have h := depth_le_outer (x := 2.71828) (by norm_num) 21
    have hb : outer 2.71828 21 ≤ 2 ^ 21 * ((1.0000004768369511440173409263509341676905 : ℝ) - 1) := by
      unfold outer
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hn : (2 : ℝ) ^ 21 * ((1.0000004768369511440173409263509341676905 : ℝ) - 1) < 1 := by norm_num
    linarith
  have l0 : (2.71829 : ℝ) ≤ root 2.71829 0 := le_of_eq rfl
  have l1 : (1.6487237488433288168081862634579169699713 : ℝ) ≤ root 2.71829 1 :=
    le_root_of (k := 0) l0 (by norm_num) (by norm_num)
  have l2 : (1.2840263816773114949534029091968880020379 : ℝ) ≤ root 2.71829 2 :=
    le_root_of (k := 1) l1 (by norm_num) (by norm_num)
  have l3 : (1.1331488788668995964896891504502297766103 : ℝ) ≤ root 2.71829 3 :=
    le_root_of (k := 2) l2 (by norm_num) (by norm_num)
  have l4 : (1.0644946589189161340278338386333028896359 : ℝ) ≤ root 2.71829 4 :=
    le_root_of (k := 3) l3 (by norm_num) (by norm_num)
  have l5 : (1.0317435044229336625166485931873414937445 : ℝ) ≤ root 2.71829 5 :=
    le_root_of (k := 4) l4 (by norm_num) (by norm_num)
  have l6 : (1.0157477562972677630155062189766227387504 : ℝ) ≤ root 2.71829 6 :=
    le_root_of (k := 5) l5 (by norm_num) (by norm_num)
  have l7 : (1.0078431208760953600834042202009341682555 : ℝ) ≤ root 2.71829 7 :=
    le_root_of (k := 6) l6 (by norm_num) (by norm_num)
  have l8 : (1.0039139011270315904646822871441379754726 : ℝ) ≤ root 2.71829 8 :=
    le_root_of (k := 7) l7 (by norm_num) (by norm_num)
  have l9 : (1.0019550394738436518009040527377005251686 : ℝ) ≤ root 2.71829 9 :=
    le_root_of (k := 8) l8 (by norm_num) (by norm_num)
  have l10 : (1.0009770424309658720500267327139459569100 : ℝ) ≤ root 2.71829 10 :=
    le_root_of (k := 9) l9 (by norm_num) (by norm_num)
  have l11 : (1.0004884019472518963029640248994673986263 : ℝ) ≤ root 2.71829 11 :=
    le_root_of (k := 10) l10 (by norm_num) (by norm_num)
  have l12 : (1.0002441711638473208738739454958149363151 : ℝ) ≤ root 2.71829 12 :=
    le_root_of (k := 11) l11 (by norm_num) (by norm_num)
  have l13 : (1.0001220781303887008366156337316425514662 : ℝ) ≤ root 2.71829 13 :=
    le_root_of (k := 12) l12 (by norm_num) (by norm_num)
  have l14 : (1.0000610372024243105251784908004813429883 : ℝ) ≤ root 2.71829 14 :=
    le_root_of (k := 13) l13 (by norm_num) (by norm_num)
  have l15 : (1.0000305181355338570311556553910785759151 : ℝ) ≤ root 2.71829 15 :=
    le_root_of (k := 14) l14 (by norm_num) (by norm_num)
  have l16 : (1.0000152589513491303780139360234017636582 : ℝ) ≤ root 2.71829 16 :=
    le_root_of (k := 15) l15 (by norm_num) (by norm_num)
  have l17 : (1.0000076294465703377041880895021497727401 : ℝ) ≤ root 2.71829 17 :=
    le_root_of (k := 16) l16 (by norm_num) (by norm_num)
  have l18 : (1.0000038147160091397369005441190114315656 : ℝ) ≤ root 2.71829 18 :=
    le_root_of (k := 17) l17 (by norm_num) (by norm_num)
  have l19 : (1.0000019073561855660591417185418128520509 : ℝ) ≤ root 2.71829 19 :=
    le_root_of (k := 18) l18 (by norm_num) (by norm_num)
  have l20 : (1.0000009536776380325109292248027136025222 : ℝ) ≤ root 2.71829 20 :=
    le_root_of (k := 19) l19 (by norm_num) (by norm_num)
  have l21 : (1.0000004768387053286800148465361639829068 : ℝ) ≤ root 2.71829 21 :=
    le_root_of (k := 20) l20 (by norm_num) (by norm_num)
  have hhigh : 1 < depth 2.71829 := by
    have h := inner_le_depth (x := 2.71829) (by norm_num) 21
    have hpos : (0 : ℝ) < 1.0000004768387053286800148465361639829068 := by norm_num
    have hb : 2 ^ 21 * (1 - (1.0000004768387053286800148465361639829068 : ℝ)⁻¹) ≤ inner 2.71829 21 := by
      unfold inner
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : (root 2.71829 21)⁻¹ ≤ (1.0000004768387053286800148465361639829068 : ℝ)⁻¹ := inv_anti₀ hpos l21
      linarith
    have hn : (1 : ℝ) < 2 ^ 21 * (1 - (1.0000004768387053286800148465361639829068 : ℝ)⁻¹) := by norm_num
    linarith
  constructor
  · by_contra hc
    push Not at hc
    have := (depth_le_iff eNative_pos (by norm_num)).mpr hc
    rw [depth_eNative] at this
    linarith
  · by_contra hc
    push Not at hc
    have := (depth_le_iff (by norm_num) eNative_pos).mpr hc
    rw [depth_eNative] at this
    linarith

/-! ## §5 — the full return -/

theorem root_phi_sq (k : ℕ) : root (phi ^ 2) k = rungRoot k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [root_succ, ih]; rfl

/-- **F — the depth of the full return's multiplier is the rung depth**, and `depth φ` is half of it. -/
theorem depth_phi_sq_is_the_rung_depth :
    depth (phi ^ 2) = rungDepth ∧ depth phi = rungDepth / 2 := by
  have h1 : depth (phi ^ 2) = rungDepth := by
    refine tendsto_nhds_unique (tendsto_outer (pow_pos phi_pos 2)) (tendsto_rungStage.congr fun k => ?_)
    unfold rungStage outer
    rw [root_phi_sq]
  refine ⟨h1, ?_⟩
  have h2 := depth_pow phi_pos 2
  rw [h1] at h2
  push_cast at h2
  linarith

/-! ## §6 — the convergent shadows -/

theorem root_eq_exp {x : ℝ} (hx : 0 < x) (k : ℕ) : root x k = Real.exp (Real.log x / 2 ^ k) := by
  induction k with
  | zero => rw [pow_zero, div_one, Real.exp_log hx]; rfl
  | succ k ih =>
      rw [root_succ, ih,
        show Real.log x / 2 ^ k = Real.log x / 2 ^ (k + 1) + Real.log x / 2 ^ (k + 1) by
          rw [pow_succ]; field_simp; ring,
        Real.exp_add]
      exact Real.sqrt_mul_self (Real.exp_pos _).le

/-- **F (shadow) — the depth is `Real.log`.** -/
theorem depth_eq_log {x : ℝ} (hx : 0 < x) : depth x = Real.log x := by
  set L := Real.log x
  have hy : Tendsto (fun k : ℕ => L / 2 ^ k) atTop (𝓝 0) := by
    have := half_pow_tendsto'.const_mul L
    rw [mul_zero] at this
    exact this.congr fun k => by rw [one_div_pow]; ring
  have hup : Tendsto (fun k : ℕ => L * Real.exp (L / 2 ^ k)) atTop (𝓝 L) := by
    have := ((Real.continuous_exp.tendsto 0).comp hy).const_mul L
    simpa using this
  have hsq : Tendsto (outer x) atTop (𝓝 L) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun k => ?_) (fun k => ?_)
    · show L ≤ outer x k
      unfold outer
      rw [root_eq_exp hx]
      have h2 : (0 : ℝ) < 2 ^ k := by positivity
      have hs : L = 2 ^ k * (L / 2 ^ k) := by field_simp
      have he := Real.add_one_le_exp (L / 2 ^ k)
      calc L = 2 ^ k * (L / 2 ^ k) := hs
        _ ≤ 2 ^ k * (Real.exp (L / 2 ^ k) - 1) := mul_le_mul_of_nonneg_left (by linarith) h2.le
    · show outer x k ≤ L * Real.exp (L / 2 ^ k)
      unfold outer
      rw [root_eq_exp hx]
      have h2 : (0 : ℝ) < 2 ^ k := by positivity
      have hs : L = 2 ^ k * (L / 2 ^ k) := by field_simp
      set y := L / 2 ^ k
      have h1 := Real.add_one_le_exp (-y)
      have hex := Real.exp_pos y
      have hprod : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
      have hbound : Real.exp y - 1 ≤ y * Real.exp y := by
        nlinarith [mul_le_mul_of_nonneg_right h1 hex.le]
      calc 2 ^ k * (Real.exp y - 1) ≤ 2 ^ k * (y * Real.exp y) :=
            mul_le_mul_of_nonneg_left hbound h2.le
        _ = (2 ^ k * y) * Real.exp y := by ring
        _ = L * Real.exp y := by rw [← hs]
  exact tendsto_nhds_unique (tendsto_outer hx) hsq

/-- **F (shadow) — `eNative = Real.exp 1`.** -/
theorem eNative_eq_exp_one : eNative = Real.exp 1 := by
  have h : depth (Real.exp 1) = 1 := by rw [depth_eq_log (Real.exp_pos 1), Real.log_exp]
  exact ((depth_eq_one_iff (Real.exp_pos 1)).mp h).symm

/-! ## §7 — capstone -/

/-- **F (capstone) — `e` is the scale of unit depth.**
(i) Every positive scale has a depth, squeezed between its falling outer stages and rising inner stages,
and the Briggs logarithm reads it there.
(ii) Depth adds over products and is strictly increasing.
(iii) The bedrock's least step, doubled, rises to `eNative`, whose depth is one; no other positive scale
has depth one; the Briggs logarithm reads it as one; `2.71828 < eNative < 2.71829`.
(iv) `depth (φ²) = rungDepth`.
(v) Shadows: `depth = Real.log`, `eNative = Real.exp 1`. -/
theorem e_is_the_scale_of_unit_depth :
    (∀ x : ℝ, 0 < x → HasBriggsLog (x : ℂ) ((depth x : ℝ) : ℂ)) ∧
    (∀ x y : ℝ, 0 < x → 0 < y → depth (x * y) = depth x + depth y) ∧
    (∀ x y : ℝ, 0 < x → x < y → depth x < depth y) ∧
    depth eNative = 1 ∧ (∀ x : ℝ, 0 < x → (depth x = 1 ↔ x = eNative)) ∧
    HasBriggsLog (eNative : ℂ) 1 ∧
    ((2.71828 : ℝ) < eNative ∧ eNative < 2.71829) ∧
    depth (phi ^ 2) = rungDepth ∧
    (∀ x : ℝ, 0 < x → depth x = Real.log x) ∧ eNative = Real.exp 1 :=
  ⟨fun _ hx => briggs_reads_every_positive_scale hx, fun _ _ hx hy => depth_mul hx hy,
   fun _ _ hx hxy => depth_strictMono hx hxy, depth_eNative, fun _ hx => depth_eq_one_iff hx,
   briggs_reads_e_as_one, eNative_digits, depth_phi_sq_is_the_rung_depth.1,
   fun _ hx => depth_eq_log hx, eNative_eq_exp_one⟩

/-! ## Axiom footprint -/

#print axioms briggs_reads_every_positive_scale
#print axioms depth_mul
#print axioms depth_strictMono
#print axioms depth_eNative
#print axioms depth_eq_one_iff
#print axioms eNative_digits
#print axioms depth_phi_sq_is_the_rung_depth
#print axioms depth_eq_log
#print axioms eNative_eq_exp_one
#print axioms e_is_the_scale_of_unit_depth

end RET.Convergence.EIsTheScaleOfUnitDepth
