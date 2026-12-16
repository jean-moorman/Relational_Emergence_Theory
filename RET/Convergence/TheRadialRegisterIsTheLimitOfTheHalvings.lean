/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheRadialRegisterIsTheLimitOfTheHalvings — the radial continuum is the limit-only content of the
  halving tower, and the radial reading is forced by the passage's direction with no continuity
  premise

## §1 — the mediator of each halving is the midpoint's scale

The mediator of a pair of scales is the fixed point of the pair's exchange
(`MutualForcingNoSelfMediation.pairExchange_fixed_iff`), the square root of their product. For scales
at depths `a` and `b` it is the scale at the midpoint depth (`the_mediator_is_the_midpoint`). So each
halving's mediator sits at a dyadic depth, and the isometric pair's first mediator `√φ` sits at `¼`
(`MutualForcingNoSelfMediation.isometric_mediator_is_quarter_systole`), off the rationals.

## §2 — the radial continuum is the limit-only content of the halving tower

The **halving reading** at stage `n` of a depth `x` is `⌊x · 2ⁿ⌋`: which of the `2ⁿ` sub-legs per rung
the depth lies in.

  * **no stage determines a depth** (`no_stage_determines`): at every stage two distinct depths read
    alike;
  * **the whole tower determines it** (`the_whole_tower_determines`): two depths reading alike at
    every stage are equal;
  * **dyadic content is pinned at a finite stage** (`dyadic_content_is_pinned`);
  * **content pinned at no stage exists** (`limit_only_content_exists`): `⅓` is read at every stage
    and equals no stage's reading.

These are the limit-only scope of `TrinaryScopeFormalization` on the halving tower: the spectral
pole's precision scope.

## §3 — the radial reading is forced by the passage's direction

A **radial reading** is a positive reading of depth that carries composition of advances to products,
reads a deeper depth no smaller (the passage's direction), and reads one rung as a leg's generator
stretch (`TheLegRestsOnlyAtTheOrigin.IsALegsGeneratorStretch`). It reads one rung as `φ²`
(`RadialReading.one_rung`) and is `scaleAddress` (`the_radial_reading_is_forced`). Its logarithm is
additive and monotone, so bounded on `[−1, 1]`, hence continuous
(`AddMonoidHom.continuous_of_isBounded_nhds_zero`) and linear. This replaces the continuity field of
`BridgeCompositionIsProduct.RegularReading`.

The generator clause is load-bearing: `x ↦ scaleAddress (2x)` is a positive, multiplicative reading
that carries the direction, and its reading of one rung is no leg's generator stretch
(`the_rung_value_is_load_bearing`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.MutualForcingNoSelfMediation
import RET.Convergence.TheEndsExchangeIsForcedOnTheDyadicRuler
import RET.Convergence.TheLegRestsOnlyAtTheOrigin
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheRadialRegisterIsTheLimitOfTheHalvings

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi systole scaleAddress scaleAddress_pos group_law systole_pos)
open RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection (scaleAddress_one)

/-! ## §1 — the mediator of each halving is the midpoint's scale -/

/-- **F — THE MEDIATOR IS THE MIDPOINT'S SCALE.** -/
theorem the_mediator_is_the_midpoint (a b : ℝ) :
    Real.sqrt (scaleAddress a * scaleAddress b) = scaleAddress ((a + b) / 2) := by
  rw [← group_law]
  have h : scaleAddress (a + b) = scaleAddress ((a + b) / 2) * scaleAddress ((a + b) / 2) := by
    rw [← group_law]; ring_nf
  rw [h, Real.sqrt_mul_self (scaleAddress_pos _).le]

/-- **F — and it is the fixed point of the pair's exchange.** -/
theorem the_mediator_is_the_exchange_fixed_point (a b : ℝ) :
    RET.Convergence.MutualForcingNoSelfMediation.pairExchange (scaleAddress a * scaleAddress b)
      (scaleAddress ((a + b) / 2)) = scaleAddress ((a + b) / 2) := by
  rw [RET.Convergence.MutualForcingNoSelfMediation.pairExchange_fixed_iff (scaleAddress_pos _).ne',
    ← the_mediator_is_the_midpoint, Real.sq_sqrt (mul_pos (scaleAddress_pos a) (scaleAddress_pos b)).le]

/-! ## §2 — the radial continuum is the limit-only content of the halving tower -/

/-- The **halving reading** at stage `n`. -/
noncomputable def halvingReading (n : ℕ) (x : ℝ) : ℤ := ⌊x * 2 ^ n⌋

/-- **F — no stage determines a depth.** -/
theorem no_stage_determines (n : ℕ) :
    ∃ x y : ℝ, x ≠ y ∧ halvingReading n x = halvingReading n y := by
  refine ⟨0, 1 / 2 ^ (n + 1), ?_, ?_⟩
  · have : (0 : ℝ) < 1 / 2 ^ (n + 1) := by positivity
    exact this.ne
  · unfold halvingReading
    rw [zero_mul, Int.floor_zero, eq_comm, Int.floor_eq_iff]
    have h2 : (1 : ℝ) / 2 ^ (n + 1) * 2 ^ n = 1 / 2 := by
      rw [pow_succ]; field_simp
    rw [h2]; constructor <;> norm_num

/-- **F — THE WHOLE TOWER DETERMINES A DEPTH.** -/
theorem the_whole_tower_determines (x y : ℝ) (h : ∀ n, halvingReading n x = halvingReading n y) :
    x = y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  all_goals
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / |x - y|) (by norm_num : (1 : ℝ) < 2)
    have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hgap : 1 < |x - y| * 2 ^ n := by
      rw [div_lt_iff₀ hpos] at hn; linarith
    have hn' := h n
    unfold halvingReading at hn'
    have h1 := Int.floor_le (x * 2 ^ n)
    have h2 := Int.lt_floor_add_one (x * 2 ^ n)
    have h3 := Int.floor_le (y * 2 ^ n)
    have h4 := Int.lt_floor_add_one (y * 2 ^ n)
    rw [hn'] at h1 h2
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
  · rw [abs_of_neg (by linarith)] at hgap
    nlinarith
  · rw [abs_of_pos (by linarith)] at hgap
    nlinarith

/-- **F — dyadic content is pinned at a finite stage.** -/
theorem dyadic_content_is_pinned (m : ℤ) (n : ℕ) :
    ((halvingReading n ((m : ℝ) / 2 ^ n) : ℤ) : ℝ) / 2 ^ n = (m : ℝ) / 2 ^ n := by
  unfold halvingReading
  have h : (m : ℝ) / 2 ^ n * 2 ^ n = (m : ℝ) := by field_simp
  rw [h, Int.floor_intCast]

/-- **F — CONTENT PINNED AT NO STAGE EXISTS.** `⅓` is determined by the tower and equals no stage's
reading. -/
theorem limit_only_content_exists :
    ∀ n : ℕ, ((halvingReading n (1 / 3) : ℤ) : ℝ) / 2 ^ n ≠ 1 / 3 := by
  intro n h
  have hnd := (RET.Convergence.TheEndsExchangeIsForcedOnTheDyadicRuler.one_end_alone_does_not_force).2.2.2.2
  exact hnd ⟨halvingReading n (1 / 3), n, h.symm⟩

/-! ## §3 — the radial reading is forced by the passage's direction -/

open RET.Convergence.TheLegRestsOnlyAtTheOrigin (IsALegsGeneratorStretch isALegsGeneratorStretch_iff)

/-- A **radial reading**: positive, carrying composition of advances to products, reading a deeper
depth no smaller, and reading one rung as a leg's generator stretch. -/
structure RadialReading (R : ℝ → ℝ) : Prop where
  positive : ∀ s, 0 < R s
  compose : ∀ s t, R (s + t) = R s * R t
  carries_the_direction : Monotone R
  reads_the_generator : IsALegsGeneratorStretch (R 1)

/-- **F — A RADIAL READING READS ONE RUNG AS `φ²`.** -/
theorem RadialReading.one_rung {R : ℝ → ℝ} (h : RadialReading R) : R 1 = phi ^ 2 := by
  have h0 : R 0 = 1 := by
    have h00 : R 0 = R 0 * R 0 := by rw [← h.compose, add_zero]
    have hp := h.positive 0
    nlinarith
  have h1 : 1 ≤ R 1 := by
    have := h.carries_the_direction (zero_le_one : (0 : ℝ) ≤ 1); rwa [h0] at this
  exact (isALegsGeneratorStretch_iff h1).mp h.reads_the_generator

/-- The logarithm of a radial reading, as an additive map. -/
noncomputable def logHom {R : ℝ → ℝ} (h : RadialReading R) : ℝ →+ ℝ where
  toFun s := Real.log (R s)
  map_zero' := by
    have h0 : R 0 = R 0 * R 0 := by rw [← h.compose, add_zero]
    have h1 : R 0 = 1 := by
      have hp := h.positive 0
      field_simp at h0
      nlinarith
    rw [h1, Real.log_one]
  map_add' s t := by
    show Real.log (R (s + t)) = Real.log (R s) + Real.log (R t)
    rw [h.compose, Real.log_mul (h.positive s).ne' (h.positive t).ne']

theorem logHom_apply {R : ℝ → ℝ} (h : RadialReading R) (s : ℝ) :
    logHom h s = Real.log (R s) := rfl

/-- **F — the logarithm is monotone, hence bounded on `[−1, 1]`, hence continuous.** -/
theorem logHom_continuous {R : ℝ → ℝ} (h : RadialReading R) : Continuous (logHom h) := by
  have hs : Set.Icc (-1 : ℝ) 1 ∈ nhds (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hmono : Monotone (logHom h) := fun a b hab => by
    rw [logHom_apply, logHom_apply]
    exact Real.log_le_log (h.positive a) (h.carries_the_direction hab)
  have hb : Bornology.IsBounded ((logHom h) '' Set.Icc (-1 : ℝ) 1) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨max |logHom h (-1)| |logHom h 1|, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
    have hlo := hmono hx.1
    have hhi := hmono hx.2
    constructor
    · have := neg_abs_le (logHom h (-1))
      have := le_max_left |logHom h (-1)| |logHom h 1|
      linarith
    · have := le_abs_self (logHom h 1)
      have := le_max_right |logHom h (-1)| |logHom h 1|
      linarith
  exact (logHom h).continuous_of_isBounded_nhds_zero hs hb

/-- **F — THE RADIAL READING IS FORCED: it is `scaleAddress`.** -/
theorem the_radial_reading_is_forced {R : ℝ → ℝ} (h : RadialReading R) (s : ℝ) :
    R s = scaleAddress s := by
  have hlin := map_real_smul (logHom h) (logHom_continuous h) s 1
  simp only [smul_eq_mul, mul_one] at hlin
  rw [logHom_apply, logHom_apply, h.one_rung] at hlin
  have hsys : Real.log (phi ^ 2) = systole := by
    unfold systole; rw [Real.log_pow]; push_cast; ring
  rw [hsys] at hlin
  have := Real.exp_log (h.positive s)
  rw [hlin] at this
  unfold scaleAddress
  rw [← this, mul_comm]

/-- **F — and `scaleAddress` is one.** -/
theorem scaleAddress_is_a_radial_reading : RadialReading scaleAddress where
  positive := scaleAddress_pos
  compose := group_law
  carries_the_direction := fun a b hab => by
    unfold scaleAddress
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab systole_pos.le)
  reads_the_generator := by
    rw [scaleAddress_one]
    exact (isALegsGeneratorStretch_iff (by nlinarith [RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.one_lt_phi])).mpr rfl

/-- **F — the generator clause is load-bearing.** `x ↦ scaleAddress (2x)` is positive,
multiplicative and monotone, and its reading of one rung is no leg's generator stretch. -/
theorem the_rung_value_is_load_bearing :
    (∀ s, 0 < scaleAddress (2 * s)) ∧
    (∀ s t, scaleAddress (2 * (s + t)) = scaleAddress (2 * s) * scaleAddress (2 * t)) ∧
    Monotone (fun s => scaleAddress (2 * s)) ∧
    ¬ IsALegsGeneratorStretch (scaleAddress (2 * 1)) := by
  refine ⟨fun s => scaleAddress_pos _, fun s t => by rw [mul_add, group_law], ?_, ?_⟩
  · intro a b hab
    simp only
    unfold scaleAddress
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) systole_pos.le)
  · rw [show (2 : ℝ) * 1 = 1 + 1 by norm_num, group_law, scaleAddress_one]
    have hp : (1 : ℝ) < phi :=
      RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.one_lt_phi
    have hp2 : (1 : ℝ) < phi ^ 2 := by nlinarith
    have hge : (1 : ℝ) ≤ phi ^ 2 * phi ^ 2 := by nlinarith
    rw [isALegsGeneratorStretch_iff hge, RET.Convergence.TheLegRestsOnlyAtTheOrigin.phi_eq]
    intro h
    have h2 : phi ^ 2 * (phi ^ 2 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3 <;> nlinarith

/-! ## §4 — capstone -/

/-- **F (capstone) — the radial register is the limit of the halvings.**

(i) The mediator of two scales is the scale at the midpoint depth, the fixed point of their
exchange.
(ii) No halving stage determines a depth; the whole tower does; dyadic content is pinned at a finite
stage; and content pinned at no stage exists.
(iii) A positive multiplicative reading that carries the passage's direction and reads one rung as a
leg's generator stretch is `scaleAddress`, and `scaleAddress` is one. -/
theorem the_radial_register_is_the_limit_of_the_halvings :
    (∀ a b : ℝ, Real.sqrt (scaleAddress a * scaleAddress b) = scaleAddress ((a + b) / 2)) ∧
    (∀ n : ℕ, ∃ x y : ℝ, x ≠ y ∧ halvingReading n x = halvingReading n y) ∧
    (∀ x y : ℝ, (∀ n, halvingReading n x = halvingReading n y) → x = y) ∧
    (∀ (m : ℤ) (n : ℕ), ((halvingReading n ((m : ℝ) / 2 ^ n) : ℤ) : ℝ) / 2 ^ n = (m : ℝ) / 2 ^ n) ∧
    (∀ n : ℕ, ((halvingReading n (1 / 3) : ℤ) : ℝ) / 2 ^ n ≠ 1 / 3) ∧
    (∀ R : ℝ → ℝ, RadialReading R → ∀ s, R s = scaleAddress s) ∧
    RadialReading scaleAddress :=
  ⟨the_mediator_is_the_midpoint, no_stage_determines, the_whole_tower_determines,
   dyadic_content_is_pinned, limit_only_content_exists,
   fun _ h s => the_radial_reading_is_forced h s, scaleAddress_is_a_radial_reading⟩

/-! ## Axiom footprint -/

#print axioms the_mediator_is_the_midpoint
#print axioms the_mediator_is_the_exchange_fixed_point
#print axioms no_stage_determines
#print axioms the_whole_tower_determines
#print axioms dyadic_content_is_pinned
#print axioms limit_only_content_exists
#print axioms logHom_continuous
#print axioms RadialReading.one_rung
#print axioms the_radial_reading_is_forced
#print axioms scaleAddress_is_a_radial_reading
#print axioms the_rung_value_is_load_bearing
#print axioms the_radial_register_is_the_limit_of_the_halvings

end RET.Convergence.TheRadialRegisterIsTheLimitOfTheHalvings
