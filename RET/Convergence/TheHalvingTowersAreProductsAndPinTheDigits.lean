/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheHalvingTowersAreProductsAndPinTheDigits — the turning depth, the rung depth and the pitch close as
  infinite products of the halving towers' own traces, and finite stages of the towers pin their digits

Companion to `TheHalvingTowersReadTheHalfTurnAndTheRung`, whose towers `tₖ` (from `−2`) and `rₖ` (from `3`)
under `a ↦ √(2 + a)`, chords, bounds and depths are used unchanged.

## §1 — the closed forms

Each chord is the next chord times half the trace two stages on: `turnChord n = turnChord (n+1)·t_{n+2}/2`
and `rungChord n = rungChord (n+1)·r_{n+2}/2` (`turnChord_eq_next`, `rungChord_eq_next`). With
`turnChord 0 = 2` and `rungChord 0 = 1` the partial products are exact at every stage:

* `(∏_{j<n} t_{j+2}/2) · turnChord n = 2` (`turnProduct_mul_turnChord`), so
  **`∏_{j≥0} t_{j+2}/2 = 2 / turnDepth`** (`the_turning_product`) — `(√2/2)·(√(2+√2)/2)·⋯`;
* `(∏_{j<n} r_{j+2}/2) · rungChord n = 1` (`rungProduct_mul_rungChord`), so
  **`∏_{j≥0} r_{j+2}/2 = 1 / rungDepth`** (`the_rung_product`) — `(√(2+√5)/2)·⋯`;
* hence **`4 · ∏_{j≥0} r_{j+2}/t_{j+2} = nativePitch`** (`the_pitch_product`): the pitch is four times the
  product of the ratios of the rung tower's traces to the turning tower's, stage by stage.

## §2 — interval steps

A rational lower (upper) bound on a trace gives one on the next trace by squaring alone
(`turnTrace_ge_of`, `turnTrace_le_of`, `rungTrace_ge_of`, `rungTrace_le_of`); bounds on the traces give bounds
on the depths through the chords and the outer/inner bounds (`turnDepth_ge_of`, `turnDepth_le_of`,
`rungDepth_ge_of`, `rungDepth_le_of`).

## §3 — the digits, from the towers at stage twelve

Every step is a `norm_num` check on rationals.

* `3.1415925 < turnDepth < 3.1415927` (`turnDepth_digits`);
* `0.9624236 < rungDepth < 0.9624237` (`rungDepth_digits`);
* `6.528502 < nativePitch < 6.528503` (`nativePitch_digits`).

## §4 — the convergent shadows

Through `turnDepth_eq_pi`, `rungDepth_eq_systole` and `nativePitch_eq_pitch`: Viète's product
`∏ t_{j+2}/2 → 2/π` (`viete_product`), `∏ r_{j+2}/2 → 1/systole`, `4·∏ r_{j+2}/t_{j+2} → pitch`, and
`3.1415925 < π < 3.1415927`, `0.4812118 < log φ < 0.4812119` (`pi_and_log_phi_from_the_towers`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheHalvingTowersReadTheHalfTurnAndTheRung
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheHalvingTowersAreProductsAndPinTheDigits

open Filter Topology
open RET.Convergence.TheHalvingTowersReadTheHalfTurnAndTheRung
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter (phi systole)

/-! ## §1 — the closed forms -/

/-- `√(2 − tₙ) = √(2 − t_{n+1}) · t_{n+2}`, at every stage. -/
theorem sqrt_turn_split_all (n : ℕ) :
    Real.sqrt (2 - turnTrace n) = Real.sqrt (2 - turnTrace (n + 1)) * turnTrace (n + 2) := by
  have husq := turnTrace_succ_sq n
  have hu2 := (turnTrace_bounds (n + 1)).2
  rw [turnTrace_succ (n + 1)]
  unfold halve
  rw [← Real.sqrt_mul (by linarith)]
  congr 1
  nlinarith [husq]

/-- **F — each turning chord is the next chord times half the trace two stages on.** -/
theorem turnChord_eq_next (n : ℕ) : turnChord n = turnChord (n + 1) * turnTrace (n + 2) / 2 := by
  unfold turnChord
  rw [sqrt_turn_split_all n, pow_succ]
  ring

/-- **F — each rung chord is the next chord times half the trace two stages on.** -/
theorem rungChord_eq_next (n : ℕ) : rungChord n = rungChord (n + 1) * rungTrace (n + 2) / 2 := by
  unfold rungChord
  rw [sqrt_rung_split n, pow_succ]
  ring

theorem turnChord_zero : turnChord 0 = 2 := by
  show (2 : ℝ) ^ 0 * Real.sqrt (2 - (-2)) = 2
  rw [pow_zero, one_mul, show (2 : ℝ) - -2 = 4 by norm_num]
  exact sqrt_four

theorem two_le_turnChord (n : ℕ) : 2 ≤ turnChord n :=
  turnChord_zero ▸ turnChord_mono (Nat.zero_le n)

theorem rungChord_pos (n : ℕ) : 0 < rungChord n :=
  lt_of_lt_of_le rungDepth_pos (rungDepth_le_rungChord n)

/-- The **turning product**: `∏_{j<n} t_{j+2}/2`. -/
noncomputable def turnProduct (n : ℕ) : ℝ := ∏ j ∈ Finset.range n, turnTrace (j + 2) / 2

/-- The **rung product**: `∏_{j<n} r_{j+2}/2`. -/
noncomputable def rungProduct (n : ℕ) : ℝ := ∏ j ∈ Finset.range n, rungTrace (j + 2) / 2

/-- **F — the turning product times the turning chord is `2`, exactly, at every stage.** -/
theorem turnProduct_mul_turnChord (n : ℕ) : turnProduct n * turnChord n = 2 := by
  induction n with
  | zero => simp [turnProduct, turnChord_zero]
  | succ n ih =>
      unfold turnProduct at ih ⊢
      rw [Finset.prod_range_succ]
      rw [turnChord_eq_next n] at ih
      linear_combination ih

/-- **F — the rung product times the rung chord is `1`, exactly, at every stage.** -/
theorem rungProduct_mul_rungChord (n : ℕ) : rungProduct n * rungChord n = 1 := by
  induction n with
  | zero => simp [rungProduct, rungChord_zero]
  | succ n ih =>
      unfold rungProduct at ih ⊢
      rw [Finset.prod_range_succ]
      rw [rungChord_eq_next n] at ih
      linear_combination ih

/-- **F — THE TURNING PRODUCT: `∏_{j≥0} t_{j+2}/2 = 2 / turnDepth`.** -/
theorem the_turning_product : Tendsto turnProduct atTop (𝓝 (2 / turnDepth)) := by
  have h := (tendsto_const_nhds (x := (2 : ℝ))).div tendsto_turnChord turnDepth_pos.ne'
  refine h.congr fun n => ?_
  show 2 / turnChord n = turnProduct n
  have hp : 0 < turnChord n := by linarith [two_le_turnChord n]
  rw [div_eq_iff hp.ne']
  linarith [turnProduct_mul_turnChord n]

/-- **F — THE RUNG PRODUCT: `∏_{j≥0} r_{j+2}/2 = 1 / rungDepth`.** -/
theorem the_rung_product : Tendsto rungProduct atTop (𝓝 (1 / rungDepth)) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div tendsto_rungChord rungDepth_pos.ne'
  refine h.congr fun n => ?_
  show 1 / rungChord n = rungProduct n
  rw [div_eq_iff (rungChord_pos n).ne']
  linarith [rungProduct_mul_rungChord n]

theorem pitch_product_eq (n : ℕ) :
    4 * ∏ j ∈ Finset.range n, rungTrace (j + 2) / turnTrace (j + 2) =
      4 * rungProduct n / turnProduct n := by
  unfold rungProduct turnProduct
  rw [mul_div_assoc, ← Finset.prod_div_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  have : turnTrace (j + 2) ≠ 0 := by linarith [one_le_turnTrace j]
  field_simp

/-- **F — THE PITCH PRODUCT: `4 · ∏_{j≥0} r_{j+2}/t_{j+2} = nativePitch`.** -/
theorem the_pitch_product :
    Tendsto (fun n => 4 * ∏ j ∈ Finset.range n, rungTrace (j + 2) / turnTrace (j + 2)) atTop
      (𝓝 nativePitch) := by
  have hT : (2 : ℝ) / turnDepth ≠ 0 := div_ne_zero two_ne_zero turnDepth_pos.ne'
  have h := ((tendsto_const_nhds (x := (4 : ℝ))).mul the_rung_product).div the_turning_product hT
  have hlim : 4 * (1 / rungDepth) / (2 / turnDepth) = nativePitch := by
    unfold nativePitch
    field_simp [turnDepth_pos.ne', rungDepth_pos.ne']
    ring
  rw [hlim] at h
  exact h.congr fun n => (pitch_product_eq n).symm

/-! ## §2 — interval steps -/

/-- **F — a lower bound on a turning trace gives one on the next, by squaring.** -/
theorem turnTrace_ge_of {k : ℕ} {a b : ℝ} (ha : a ≤ turnTrace k) (hb : 0 ≤ b) (h : b ^ 2 ≤ 2 + a) :
    b ≤ turnTrace (k + 1) := by
  rw [turnTrace_succ]; unfold halve
  exact (Real.le_sqrt hb (by linarith [(turnTrace_bounds k).1])).mpr (by linarith)

/-- **F — an upper bound on a turning trace gives one on the next, by squaring.** -/
theorem turnTrace_le_of {k : ℕ} {a b : ℝ} (ha : turnTrace k ≤ a) (hb : 0 ≤ b) (h : 2 + a ≤ b ^ 2) :
    turnTrace (k + 1) ≤ b := by
  rw [turnTrace_succ]; unfold halve
  calc Real.sqrt (2 + turnTrace k) ≤ Real.sqrt (b ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = b := Real.sqrt_sq hb

/-- **F — a lower bound on a rung trace gives one on the next, by squaring.** -/
theorem rungTrace_ge_of {k : ℕ} {a b : ℝ} (ha : a ≤ rungTrace k) (hb : 0 ≤ b) (h : b ^ 2 ≤ 2 + a) :
    b ≤ rungTrace (k + 1) := by
  rw [rungTrace_succ]; unfold halve
  exact (Real.le_sqrt hb (by linarith [(rungTrace_bounds k).1])).mpr (by linarith)

/-- **F — an upper bound on a rung trace gives one on the next, by squaring.** -/
theorem rungTrace_le_of {k : ℕ} {a b : ℝ} (ha : rungTrace k ≤ a) (hb : 0 ≤ b) (h : 2 + a ≤ b ^ 2) :
    rungTrace (k + 1) ≤ b := by
  rw [rungTrace_succ]; unfold halve
  calc Real.sqrt (2 + rungTrace k) ≤ Real.sqrt (b ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = b := Real.sqrt_sq hb

/-- **F — a lower bound on the turning depth from an upper bound on one trace.** -/
theorem turnDepth_ge_of {k : ℕ} {B c : ℝ} (hB : turnTrace k ≤ B) (hc : 0 ≤ c) (h : c ^ 2 ≤ 2 - B) :
    2 ^ k * c ≤ turnDepth := by
  refine le_trans ?_ (turnChord_le_turnDepth k)
  unfold turnChord
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (Real.le_sqrt hc (by linarith [(turnTrace_bounds k).2])).mpr (by linarith)

/-- **F — an upper bound on the turning depth from lower bounds on two traces.** -/
theorem turnDepth_le_of {k : ℕ} {A E d : ℝ} (hA : A ≤ turnTrace (k + 1)) (hE : E ≤ turnTrace (k + 2))
    (hE0 : 0 < E) (hd : 0 ≤ d) (h : 2 - A ≤ d ^ 2) : turnDepth ≤ 2 ^ (k + 2) * d / E := by
  refine (turnDepth_le_turnOuter k).trans ?_
  unfold turnOuter turnChord
  have hs : Real.sqrt (2 - turnTrace (k + 1)) ≤ d := by
    calc Real.sqrt (2 - turnTrace (k + 1)) ≤ Real.sqrt (d ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = d := Real.sqrt_sq hd
  have ht : 0 < turnTrace (k + 2) := by linarith
  have hp : (0 : ℝ) ≤ 2 ^ (k + 1) := by positivity
  rw [div_le_div_iff₀ ht hE0]
  calc 2 * (2 ^ (k + 1) * Real.sqrt (2 - turnTrace (k + 1))) * E
      ≤ 2 * (2 ^ (k + 1) * d) * turnTrace (k + 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hp) (by norm_num)) hE
          hE0.le (mul_nonneg (by norm_num) (mul_nonneg hp hd))
    _ = 2 ^ (k + 2) * d * turnTrace (k + 2) := by ring

/-- **F — an upper bound on the rung depth from an upper bound on one trace.** -/
theorem rungDepth_le_of {k : ℕ} {U d : ℝ} (hU : rungTrace k ≤ U) (hd : 0 ≤ d) (h : U - 2 ≤ d ^ 2) :
    rungDepth ≤ 2 ^ k * d := by
  refine (rungDepth_le_rungChord k).trans ?_
  unfold rungChord
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc Real.sqrt (rungTrace k - 2) ≤ Real.sqrt (d ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = d := Real.sqrt_sq hd

/-- **F — a lower bound on the rung depth from bounds on two traces.** -/
theorem rungDepth_ge_of {k : ℕ} {L U c : ℝ} (hL : L ≤ rungTrace k) (hU : rungTrace (k + 1) ≤ U)
    (hc : 0 ≤ c) (h : c ^ 2 ≤ L - 2) : 2 * (2 ^ k * c) / U ≤ rungDepth := by
  refine le_trans ?_ (rungInner_le_rungDepth k)
  unfold rungInner rungChord
  have hr := (rungTrace_bounds (k + 1)).1
  have hs : c ≤ Real.sqrt (rungTrace k - 2) :=
    (Real.le_sqrt hc (by linarith [(rungTrace_bounds k).1])).mpr (by linarith)
  have hp : (0 : ℝ) ≤ 2 ^ k := by positivity
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hp) (by norm_num)) hU
    (by linarith) (by positivity)

/-! ## §3 — the digits, from the towers at stage twelve -/

/-- **F — the turning depth at stage twelve**, as exact rationals. -/
theorem turnDepth_stage_twelve :
    (2 : ℝ) ^ 12 * 0.000766990375142791178144923056 ≤ turnDepth ∧ turnDepth ≤ (2 : ℝ) ^ 14 * 0.000383495194621406614879820136 / 1.999999963232858587616693830805 := by
  have l1 : (0 : ℝ) ≤ turnTrace 1 := turnTrace_one.ge
  have u1 : turnTrace 1 ≤ (0 : ℝ) := turnTrace_one.le
  have l2 : (1.414213562373095048801688724209 : ℝ) ≤ turnTrace 2 :=
    turnTrace_ge_of (k := 1) l1 (by norm_num) (by norm_num)
  have l3 : (1.847759065022573512256366378793 : ℝ) ≤ turnTrace 3 :=
    turnTrace_ge_of (k := 2) l2 (by norm_num) (by norm_num)
  have l4 : (1.961570560806460898252364472268 : ℝ) ≤ turnTrace 4 :=
    turnTrace_ge_of (k := 3) l3 (by norm_num) (by norm_num)
  have l5 : (1.990369453344393772489673906218 : ℝ) ≤ turnTrace 5 :=
    turnTrace_ge_of (k := 4) l4 (by norm_num) (by norm_num)
  have l6 : (1.997590912410344785429543209517 : ℝ) ≤ turnTrace 6 :=
    turnTrace_ge_of (k := 5) l5 (by norm_num) (by norm_num)
  have l7 : (1.999397637392408440231531299332 : ℝ) ≤ turnTrace 7 :=
    turnTrace_ge_of (k := 6) l6 (by norm_num) (by norm_num)
  have l8 : (1.999849403678289081843292982392 : ℝ) ≤ turnTrace 8 :=
    turnTrace_ge_of (k := 7) l7 (by norm_num) (by norm_num)
  have l9 : (1.999962350565202285313980875456 : ℝ) ≤ turnTrace 9 :=
    turnTrace_ge_of (k := 8) l8 (by norm_num) (by norm_num)
  have l10 : (1.999990587619152343023160251399 : ℝ) ≤ turnTrace 10 :=
    turnTrace_ge_of (k := 9) l9 (by norm_num) (by norm_num)
  have l11 : (1.999997646903403819858051420342 : ℝ) ≤ turnTrace 11 :=
    turnTrace_ge_of (k := 10) l10 (by norm_num) (by norm_num)
  have l12 : (1.999999411725764438320456435477 : ℝ) ≤ turnTrace 12 :=
    turnTrace_ge_of (k := 11) l11 (by norm_num) (by norm_num)
  have l13 : (1.999999852931435702289462961414 : ℝ) ≤ turnTrace 13 :=
    turnTrace_ge_of (k := 12) l12 (by norm_num) (by norm_num)
  have l14 : (1.999999963232858587616693830805 : ℝ) ≤ turnTrace 14 :=
    turnTrace_ge_of (k := 13) l13 (by norm_num) (by norm_num)
  have u2 : turnTrace 2 ≤ (1.414213562373095048801688724210 : ℝ) :=
    turnTrace_le_of (k := 1) u1 (by norm_num) (by norm_num)
  have u3 : turnTrace 3 ≤ (1.847759065022573512256366378794 : ℝ) :=
    turnTrace_le_of (k := 2) u2 (by norm_num) (by norm_num)
  have u4 : turnTrace 4 ≤ (1.961570560806460898252364472269 : ℝ) :=
    turnTrace_le_of (k := 3) u3 (by norm_num) (by norm_num)
  have u5 : turnTrace 5 ≤ (1.990369453344393772489673906220 : ℝ) :=
    turnTrace_le_of (k := 4) u4 (by norm_num) (by norm_num)
  have u6 : turnTrace 6 ≤ (1.997590912410344785429543209519 : ℝ) :=
    turnTrace_le_of (k := 5) u5 (by norm_num) (by norm_num)
  have u7 : turnTrace 7 ≤ (1.999397637392408440231531299333 : ℝ) :=
    turnTrace_le_of (k := 6) u6 (by norm_num) (by norm_num)
  have u8 : turnTrace 8 ≤ (1.999849403678289081843292982393 : ℝ) :=
    turnTrace_le_of (k := 7) u7 (by norm_num) (by norm_num)
  have u9 : turnTrace 9 ≤ (1.999962350565202285313980875458 : ℝ) :=
    turnTrace_le_of (k := 8) u8 (by norm_num) (by norm_num)
  have u10 : turnTrace 10 ≤ (1.999990587619152343023160251401 : ℝ) :=
    turnTrace_le_of (k := 9) u9 (by norm_num) (by norm_num)
  have u11 : turnTrace 11 ≤ (1.999997646903403819858051420344 : ℝ) :=
    turnTrace_le_of (k := 10) u10 (by norm_num) (by norm_num)
  have u12 : turnTrace 12 ≤ (1.999999411725764438320456435478 : ℝ) :=
    turnTrace_le_of (k := 11) u11 (by norm_num) (by norm_num)
  exact ⟨turnDepth_ge_of (k := 12) (c := 0.000766990375142791178144923056) u12 (by norm_num) (by norm_num),
    turnDepth_le_of (k := 12) (d := 0.000383495194621406614879820136) l13 l14 (by norm_num) (by norm_num) (by norm_num)⟩

/-- **F — THE TURNING DEPTH TO SEVEN PLACES: `3.1415925 < turnDepth < 3.1415927`.** -/
theorem turnDepth_digits : (3.1415925 : ℝ) < turnDepth ∧ turnDepth < 3.1415927 := by
  obtain ⟨h1, h2⟩ := turnDepth_stage_twelve
  exact ⟨lt_of_lt_of_le (by norm_num) h1, lt_of_le_of_lt h2 (by norm_num)⟩

/-- **F — the rung depth at stage twelve**, as exact rationals. -/
theorem rungDepth_stage_twelve :
    2 * ((2 : ℝ) ^ 12 * 0.000234966711995399525449898272) / 2.000000013802338888856117109960 ≤ rungDepth ∧ rungDepth ≤ (2 : ℝ) ^ 12 * 0.000234966711995399525449902529 := by
  have l0 : (3 : ℝ) ≤ rungTrace 0 := le_of_eq rfl
  have u0 : rungTrace 0 ≤ (3 : ℝ) := le_of_eq rfl
  have l1 : (2.236067977499789696409173668731 : ℝ) ≤ rungTrace 1 :=
    rungTrace_ge_of (k := 0) l0 (by norm_num) (by norm_num)
  have l2 : (2.058171027271492250321981047580 : ℝ) ≤ rungTrace 2 :=
    rungTrace_ge_of (k := 1) l1 (by norm_num) (by norm_num)
  have l3 : (2.014490264873844519498352066327 : ℝ) ≤ rungTrace 3 :=
    rungTrace_ge_of (k := 2) l2 (by norm_num) (by norm_num)
  have l4 : (2.003619291400899972752765654564 : ℝ) ≤ rungTrace 4 :=
    rungTrace_ge_of (k := 3) l3 (by norm_num) (by norm_num)
  have l5 : (2.000904618266672893620572178211 : ℝ) ≤ rungTrace 5 :=
    rungTrace_ge_of (k := 4) l4 (by norm_num) (by norm_num)
  have l6 : (2.000226141781641872365072785431 : ℝ) ≤ rungTrace 6 :=
    rungTrace_ge_of (k := 5) l5 (by norm_num) (by norm_num)
  have l7 : (2.000056534646368908076895395423 : ℝ) ≤ rungTrace 7 :=
    rungTrace_ge_of (k := 6) l6 (by norm_num) (by norm_num)
  have l8 : (2.000014133611652482433427043226 : ℝ) ≤ rungTrace 8 :=
    rungTrace_ge_of (k := 7) l7 (by norm_num) (by norm_num)
  have l9 : (2.000003533399791892086021001605 : ℝ) ≤ rungTrace 9 :=
    rungTrace_ge_of (k := 8) l8 (by norm_num) (by norm_num)
  have l10 : (2.000000883349752896325019750783 : ℝ) ≤ rungTrace 10 :=
    rungTrace_ge_of (k := 9) l9 (by norm_num) (by norm_num)
  have l11 : (2.000000220837426031789070851218 : ℝ) ≤ rungTrace 11 :=
    rungTrace_ge_of (k := 10) l10 (by norm_num) (by norm_num)
  have l12 : (2.000000055209355745929027242667 : ℝ) ≤ rungTrace 12 :=
    rungTrace_ge_of (k := 11) l11 (by norm_num) (by norm_num)
  have u1 : rungTrace 1 ≤ (2.236067977499789696409173668732 : ℝ) :=
    rungTrace_le_of (k := 0) u0 (by norm_num) (by norm_num)
  have u2 : rungTrace 2 ≤ (2.058171027271492250321981047581 : ℝ) :=
    rungTrace_le_of (k := 1) u1 (by norm_num) (by norm_num)
  have u3 : rungTrace 3 ≤ (2.014490264873844519498352066328 : ℝ) :=
    rungTrace_le_of (k := 2) u2 (by norm_num) (by norm_num)
  have u4 : rungTrace 4 ≤ (2.003619291400899972752765654565 : ℝ) :=
    rungTrace_le_of (k := 3) u3 (by norm_num) (by norm_num)
  have u5 : rungTrace 5 ≤ (2.000904618266672893620572178212 : ℝ) :=
    rungTrace_le_of (k := 4) u4 (by norm_num) (by norm_num)
  have u6 : rungTrace 6 ≤ (2.000226141781641872365072785433 : ℝ) :=
    rungTrace_le_of (k := 5) u5 (by norm_num) (by norm_num)
  have u7 : rungTrace 7 ≤ (2.000056534646368908076895395424 : ℝ) :=
    rungTrace_le_of (k := 6) u6 (by norm_num) (by norm_num)
  have u8 : rungTrace 8 ≤ (2.000014133611652482433427043228 : ℝ) :=
    rungTrace_le_of (k := 7) u7 (by norm_num) (by norm_num)
  have u9 : rungTrace 9 ≤ (2.000003533399791892086021001607 : ℝ) :=
    rungTrace_le_of (k := 8) u8 (by norm_num) (by norm_num)
  have u10 : rungTrace 10 ≤ (2.000000883349752896325019750784 : ℝ) :=
    rungTrace_le_of (k := 9) u9 (by norm_num) (by norm_num)
  have u11 : rungTrace 11 ≤ (2.000000220837426031789070851219 : ℝ) :=
    rungTrace_le_of (k := 10) u10 (by norm_num) (by norm_num)
  have u12 : rungTrace 12 ≤ (2.000000055209355745929027242669 : ℝ) :=
    rungTrace_le_of (k := 11) u11 (by norm_num) (by norm_num)
  have u13 : rungTrace 13 ≤ (2.000000013802338888856117109960 : ℝ) :=
    rungTrace_le_of (k := 12) u12 (by norm_num) (by norm_num)
  exact ⟨rungDepth_ge_of (k := 12) (c := 0.000234966711995399525449898272) l12 u13 (by norm_num) (by norm_num),
    rungDepth_le_of (k := 12) (d := 0.000234966711995399525449902529) u12 (by norm_num) (by norm_num)⟩

/-- **F — THE RUNG DEPTH TO SEVEN PLACES: `0.9624236 < rungDepth < 0.9624237`.** -/
theorem rungDepth_digits : (0.9624236 : ℝ) < rungDepth ∧ rungDepth < 0.9624237 := by
  obtain ⟨h1, h2⟩ := rungDepth_stage_twelve
  exact ⟨lt_of_lt_of_le (by norm_num) h1, lt_of_le_of_lt h2 (by norm_num)⟩

/-- **F — THE PITCH TO SIX PLACES: `6.528502 < nativePitch < 6.528503`.** -/
theorem nativePitch_digits : (6.528502 : ℝ) < nativePitch ∧ nativePitch < 6.528503 := by
  obtain ⟨t1, t2⟩ := turnDepth_stage_twelve
  obtain ⟨r1, r2⟩ := rungDepth_stage_twelve
  have hR := rungDepth_pos
  unfold nativePitch
  constructor
  · rw [lt_div_iff₀ hR]; norm_num at t1 t2 r1 r2 ⊢; linarith
  · rw [div_lt_iff₀ hR]; norm_num at t1 t2 r1 r2 ⊢; linarith

/-! ## §4 — the convergent shadows -/

/-- **F (shadow) — Viète's product: `∏_{j≥0} t_{j+2}/2 → 2/π`.** -/
theorem viete_product : Tendsto turnProduct atTop (𝓝 (2 / Real.pi)) := by
  have h := the_turning_product
  rwa [turnDepth_eq_pi] at h

/-- **F (shadow) — `∏_{j≥0} r_{j+2}/2 → 1/systole`.** -/
theorem rung_product_systole : Tendsto rungProduct atTop (𝓝 (1 / systole)) := by
  have h := the_rung_product
  rwa [rungDepth_eq_systole] at h

/-- **F (shadow) — `4 · ∏_{j≥0} r_{j+2}/t_{j+2} → pitch`.** -/
theorem pitch_product_shadow :
    Tendsto (fun n => 4 * ∏ j ∈ Finset.range n, rungTrace (j + 2) / turnTrace (j + 2)) atTop
      (𝓝 RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct.pitch) := by
  have h := the_pitch_product
  rwa [nativePitch_eq_pitch] at h

/-- **F (shadow) — `3.1415925 < π < 3.1415927` and `0.4812118 < log φ < 0.4812119`, from the towers.** -/
theorem pi_and_log_phi_from_the_towers :
    ((3.1415925 : ℝ) < Real.pi ∧ Real.pi < 3.1415927) ∧
    ((0.4812118 : ℝ) < Real.log phi ∧ Real.log phi < 0.4812119) := by
  refine ⟨turnDepth_eq_pi ▸ turnDepth_digits, ?_⟩
  have h := rungDepth_digits
  rw [rungDepth_eq_systole] at h
  unfold systole at h
  obtain ⟨h1, h2⟩ := h
  constructor <;> linarith

/-! ## §5 — capstone -/

/-- **F (capstone) — the halving towers are products and pin the digits.**
(i) `∏ t_{j+2}/2 → 2/turnDepth`, `∏ r_{j+2}/2 → 1/rungDepth`, `4·∏ r_{j+2}/t_{j+2} → nativePitch`, each
partial product exact at its stage.
(ii) At stage twelve: `3.1415925 < turnDepth < 3.1415927`, `0.9624236 < rungDepth < 0.9624237`,
`6.528502 < nativePitch < 6.528503`. -/
theorem the_halving_towers_are_products_and_pin_the_digits :
    (∀ n, turnProduct n * turnChord n = 2) ∧ (∀ n, rungProduct n * rungChord n = 1) ∧
    Tendsto turnProduct atTop (𝓝 (2 / turnDepth)) ∧
    Tendsto rungProduct atTop (𝓝 (1 / rungDepth)) ∧
    Tendsto (fun n => 4 * ∏ j ∈ Finset.range n, rungTrace (j + 2) / turnTrace (j + 2)) atTop
      (𝓝 nativePitch) ∧
    ((3.1415925 : ℝ) < turnDepth ∧ turnDepth < 3.1415927) ∧
    ((0.9624236 : ℝ) < rungDepth ∧ rungDepth < 0.9624237) ∧
    ((6.528502 : ℝ) < nativePitch ∧ nativePitch < 6.528503) :=
  ⟨turnProduct_mul_turnChord, rungProduct_mul_rungChord, the_turning_product, the_rung_product,
   the_pitch_product, turnDepth_digits, rungDepth_digits, nativePitch_digits⟩

/-! ## Axiom footprint -/

#print axioms the_turning_product
#print axioms the_rung_product
#print axioms the_pitch_product
#print axioms turnDepth_stage_twelve
#print axioms rungDepth_stage_twelve
#print axioms nativePitch_digits
#print axioms viete_product
#print axioms pi_and_log_phi_from_the_towers
#print axioms the_halving_towers_are_products_and_pin_the_digits

end RET.Convergence.TheHalvingTowersAreProductsAndPinTheDigits
