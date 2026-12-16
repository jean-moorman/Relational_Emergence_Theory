/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheCircleForcesTheWindingReading — the discrete↔spectral exchange on the cover reads through the
  phase circle's own character; on a winding's readings it inverts the rate and its square is direction
  reversal; so a reading the exchange carries to itself sits at the exchange's weld, and a directed ruler
  reading whose unit-scale log is minus the square of a directed first-order reading, carried to itself
  by the exchange, is `e^{−π y² x}`, with no continuity hypothesis and no register hypothesis

## §1 — the exchange reads through the circle

The exchange `𝓕` of a reading on the cover is the integral of the reading against the cover's
character. That character is the phase circle's own fundamental character, `𝐞 θ = fourier 1 θ`
(`the_exchange_reads_by_the_circles_character`, from `PhaseCircleUniversalCover.loop_holonomy`), so
`𝓕 f w = ∫ fourier 1 (−v w) · f v` (`the_exchange_is_read_by_the_circle`).

## §2 — on a winding's readings the exchange is a quarter-turn with weld the unit rate

`gauss b y = e^{−π b y²}` is a reading at rate `b`. The exchange carries it to `b^{−½}` times the
reading at rate `b⁻¹` (`the_exchange_inverts_the_rate`): it acts on the rates as the pair exchange with
product `1` (`the_rate_exchange_is_the_pair_exchange`). Applied twice it is direction reversal,
`𝓕 (𝓕 (gauss b)) t = gauss b (−t)` (`the_exchange_twice_is_direction_reversal`), and at rate `2` it moves
the reading (`the_exchange_is_not_the_identity`). It carries a reading to itself exactly at the unit rate
(`the_weld_of_the_exchange`).

## §3 — the passage's direction forces linearity

An additive self-map of the line that is monotone or antitone is linear
(`directed_additive_is_linear`): bounded on `[−1, 1]` by its direction, hence continuous, hence
`ℝ`-linear. Only the direction is used, not which one.

## §4 — the forcing

`RulerReading μ R` collects: a first-order reading `μ` of the cover, additive and directed, that reads a
winding (`μ 1 ≠ 0`); a reading `R x y` of the cover point `y` at scale `x`, positive, composing along the
ruler, and directed in scale; and the energy as the bridge composed with itself,
`log R 1 y = −(μ y)²`. `WindingReading` adds that the exchange carries the unit-scale reading to itself.

  > **`the_winding_reading_is_forced`** — then `(μ 1)² = π` and `R x y = e^{−π y² x}` for all `x, y`.

The bridge-squared clause holds for the forward line of every winding views reading — a family of bridge
readings of the contents' closures (a content followed by its reversal), composing along the ruler and
carried to itself at unit scale by the exchange — and every winding reading is such a forward line
(`TheEnergyIsTheSelfCompositionOfTheViewsContent.the_forward_line_of_a_winding_views_reading_is_a_winding_reading`,
`every_winding_reading_is_a_forward_line`; cited by name, since that module imports this one).

The shipped register-independence premise follows (`the_shipped_premise_is_a_consequence`), the deck sum
of the forced reading is `TheLoopsHeatTraceIsTheCompletedZeta.heatTrace`
(`the_deck_sum_is_the_heat_trace`), and its exchange law follows (`the_exchange_law_follows`). A
winding reading exists (`a_winding_reading_exists`), and the exchange clause is load-bearing: the reading
at rate `2` meets every other clause (`the_exchange_clause_is_load_bearing`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheWindingEnergyIsTheBridgeSquared
import RET.Convergence.PhaseCircleUniversalCover
import Mathlib

namespace RET.Convergence.TheCircleForcesTheWindingReading

open Real Complex MeasureTheory FourierTransform
open RET.Convergence.RotationFlowEigenvalue (PhaseCircle)
open RET.Convergence.TheLoopsHeatTraceIsTheCompletedZeta (heatTrace heatTrace_eq_int_sum the_exchange_law)
open RET.Convergence.TheWindingEnergyIsTheBridgeSquared
  (EnergyIsRegisterIndependent registerIndependent_iff_pi)

/-! ## §1 — the exchange reads through the circle -/

/-- **F — the cover's character is the phase circle's fundamental character.** -/
theorem the_exchange_reads_by_the_circles_character (θ : ℝ) :
    ((Real.fourierChar θ : Circle) : ℂ) = fourier 1 (θ : PhaseCircle) := by
  rw [Real.fourierChar_apply, RET.Convergence.PhaseCircleUniversalCover.loop_holonomy]
  congr 1
  push_cast
  ring

/-- **F — the exchange is the reading integrated against the circle's character.** -/
theorem the_exchange_is_read_by_the_circle (f : ℝ → ℂ) (w : ℝ) :
    𝓕 f w = ∫ v : ℝ, fourier 1 (((-(v * w)) : ℝ) : PhaseCircle) * f v := by
  rw [Real.fourier_real_eq]
  congr 1
  funext v
  rw [Circle.smul_def, the_exchange_reads_by_the_circles_character, smul_eq_mul]

/-! ## §2 — on a winding's readings the exchange is a quarter-turn with weld the unit rate -/

/-- The reading of the cover at rate `b`. -/
noncomputable def gauss (b : ℝ) (y : ℝ) : ℂ := ((Real.exp (-π * b * y ^ 2) : ℝ) : ℂ)

theorem gauss_eq (b : ℝ) : gauss b = fun y : ℝ => cexp (-π * (b : ℂ) * (y : ℂ) ^ 2) := by
  funext y
  unfold gauss
  rw [Complex.ofReal_exp]
  push_cast
  ring_nf

theorem half_cpow_eq {b : ℝ} (hb : 0 < b) :
    1 / (b : ℂ) ^ (1 / 2 : ℂ) = ((b ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  have h : (b : ℂ) ^ (1 / 2 : ℂ) = ((b ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hb.le]; push_cast; ring_nf
  rw [h, Real.rpow_neg hb.le]
  push_cast
  ring

/-- **F — THE EXCHANGE INVERTS THE RATE.** -/
theorem the_exchange_inverts_the_rate {b : ℝ} (hb : 0 < b) :
    𝓕 (gauss b) = fun t => ((b ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * gauss b⁻¹ t := by
  rw [gauss_eq, fourier_gaussian_pi (by simpa using hb)]
  funext t
  rw [half_cpow_eq hb, gauss_eq]
  congr 2
  push_cast
  field_simp

/-- **F — on the rates it is the pair exchange with product `1`.** -/
theorem the_rate_exchange_is_the_pair_exchange (b : ℝ) :
    RET.Convergence.MutualForcingNoSelfMediation.pairExchange 1 b = b⁻¹ := by
  unfold RET.Convergence.MutualForcingNoSelfMediation.pairExchange
  rw [one_div]

theorem fourier_const_mul (c : ℂ) (f : ℝ → ℂ) (w : ℝ) :
    𝓕 (fun t => c * f t) w = c * 𝓕 f w := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq]
  simp_rw [Circle.smul_def, smul_eq_mul]
  have hc := MeasureTheory.integral_const_mul (μ := volume) c
    (fun v : ℝ => ((𝐞 (-(v * w)) : Circle) : ℂ) * f v)
  refine Eq.trans ?_ hc
  congr 1
  funext v
  ring

/-- **F — APPLIED TWICE, THE EXCHANGE IS DIRECTION REVERSAL.** -/
theorem the_exchange_twice_is_direction_reversal {b : ℝ} (hb : 0 < b) (t : ℝ) :
    𝓕 (𝓕 (gauss b)) t = gauss b (-t) := by
  rw [the_exchange_inverts_the_rate hb, fourier_const_mul,
    the_exchange_inverts_the_rate (inv_pos.mpr hb), inv_inv]
  have hc : ((b ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((b⁻¹ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, Real.inv_rpow hb.le, ← Real.rpow_neg hb.le, ← Real.rpow_add hb]
    norm_num
  rw [← mul_assoc, hc, one_mul]
  unfold gauss
  congr 3
  ring

theorem rpow_neg_half_eq_one_iff {b : ℝ} (hb : 0 < b) : b ^ (-(1 / 2 : ℝ)) = 1 ↔ b = 1 := by
  constructor
  · intro h
    rw [Real.rpow_def_of_pos hb] at h
    have h0 : Real.log b * (-(1 / 2 : ℝ)) = 0 := by
      have := Real.exp_eq_one_iff (Real.log b * (-(1 / 2 : ℝ)))
      exact this.mp h
    have hl : Real.log b = 0 := by linarith
    exact Real.eq_one_of_pos_of_log_eq_zero hb hl
  · rintro rfl; simp

/-- **F — THE EXCHANGE CARRIES A READING TO ITSELF EXACTLY AT THE UNIT RATE**, the pair exchange's
weld. -/
theorem the_weld_of_the_exchange {b : ℝ} (hb : 0 < b) : 𝓕 (gauss b) = gauss b ↔ b = 1 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    rw [the_exchange_inverts_the_rate hb] at h0
    unfold gauss at h0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero,
      Complex.ofReal_one, mul_one] at h0
    exact (rpow_neg_half_eq_one_iff hb).mp (by exact_mod_cast h0)
  · rintro rfl
    rw [the_exchange_inverts_the_rate one_pos]
    funext t
    simp

/-- **F — and it moves the reading at rate `2`**: the exchange is not the identity. -/
theorem the_exchange_is_not_the_identity : 𝓕 (gauss 2) ≠ gauss 2 := by
  intro h
  have := (the_weld_of_the_exchange (by norm_num : (0 : ℝ) < 2)).mp h
  norm_num at this

/-! ## §3 — the passage's direction forces linearity -/

/-- **F — A DIRECTED ADDITIVE MAP OF THE LINE IS LINEAR.** -/
theorem directed_additive_is_linear (f : ℝ →+ ℝ) (h : Monotone f ∨ Antitone f) (x : ℝ) :
    f x = x * f 1 := by
  have hs : Set.Icc (-1 : ℝ) 1 ∈ nhds (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hb : Bornology.IsBounded (f '' Set.Icc (-1 : ℝ) 1) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨max |f (-1)| |f 1|, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
    have a1 := neg_abs_le (f (-1))
    have a2 := le_abs_self (f (-1))
    have a3 := neg_abs_le (f 1)
    have a4 := le_abs_self (f 1)
    have m1 := le_max_left |f (-1)| |f 1|
    have m2 := le_max_right |f (-1)| |f 1|
    rcases h with hm | hm
    · have := hm hy.1; have := hm hy.2
      constructor <;> linarith
    · have := hm hy.1; have := hm hy.2
      constructor <;> linarith
  have hc : Continuous f := f.continuous_of_isBounded_nhds_zero hs hb
  have hlin := map_real_smul f hc x 1
  simpa [smul_eq_mul, mul_one] using hlin

/-! ## §4 — the forcing -/

/-- **A reading of the cover along the ruler**: a first-order reading `μ` of the cover, additive and
directed, reading a winding; and the reading `R x y` of the cover point `y` at scale `x`, positive,
composing along the ruler, directed in scale, whose unit-scale log is minus the square of `μ`. The last
clause is a theorem for the forward line of every winding views reading
(`TheEnergyIsTheSelfCompositionOfTheViewsContent.the_forward_line_of_a_winding_views_reading_is_a_winding_reading`).
-/
structure RulerReading (μ : ℝ →+ ℝ) (R : ℝ → ℝ → ℝ) : Prop where
  first_order_direction : Monotone μ ∨ Antitone μ
  a_winding_is_read : μ 1 ≠ 0
  positive : ∀ x y, 0 < R x y
  along_the_ruler : ∀ x x' y, R (x + x') y = R x y * R x' y
  ruler_direction : ∀ y, Monotone (fun x => R x y) ∨ Antitone (fun x => R x y)
  energy_is_the_bridge_squared : ∀ y, Real.log (R 1 y) = -(μ y) ^ 2

/-- **A winding reading**: a ruler reading whose unit-scale reading the exchange carries to itself. -/
structure WindingReading (μ : ℝ →+ ℝ) (R : ℝ → ℝ → ℝ) : Prop extends RulerReading μ R where
  the_exchange_carries_it_to_itself :
    𝓕 (fun y => ((R 1 y : ℝ) : ℂ)) = fun y => ((R 1 y : ℝ) : ℂ)

section
variable {μ : ℝ →+ ℝ} {R : ℝ → ℝ → ℝ}

theorem bedrock_reads_one (h : RulerReading μ R) (y : ℝ) : R 0 y = 1 := by
  have h0 : R 0 y = R 0 y * R 0 y := by rw [← h.along_the_ruler, add_zero]
  have hp := h.positive 0 y
  field_simp at h0
  linarith

/-- The log of the reading along the ruler, as an additive map. -/
noncomputable def logHom (h : RulerReading μ R) (y : ℝ) : ℝ →+ ℝ where
  toFun x := Real.log (R x y)
  map_zero' := by simp only [bedrock_reads_one h y, Real.log_one]
  map_add' x x' := by
    show Real.log (R (x + x') y) = Real.log (R x y) + Real.log (R x' y)
    rw [h.along_the_ruler, Real.log_mul (h.positive x y).ne' (h.positive x' y).ne']

theorem logHom_directed (h : RulerReading μ R) (y : ℝ) :
    Monotone (logHom h y) ∨ Antitone (logHom h y) := by
  rcases h.ruler_direction y with hm | hm
  · exact Or.inl fun a b hab => Real.log_le_log (h.positive a y) (hm hab)
  · exact Or.inr fun a b hab => Real.log_le_log (h.positive b y) (hm hab)

/-- **F — the reading along the ruler is exponential in scale, at the energy.** -/
theorem the_reading_form (h : RulerReading μ R) (x y : ℝ) :
    R x y = Real.exp (-(μ 1) ^ 2 * y ^ 2 * x) := by
  have hl := directed_additive_is_linear (logHom h y) (logHom_directed h y) x
  have hμ := directed_additive_is_linear μ h.first_order_direction y
  have e1 : logHom h y x = Real.log (R x y) := rfl
  have e2 : logHom h y 1 = Real.log (R 1 y) := rfl
  rw [e1, e2, h.energy_is_the_bridge_squared, hμ] at hl
  rw [← Real.exp_log (h.positive x y), hl]
  congr 1
  ring

theorem energy_pos (h : RulerReading μ R) : 0 < (μ 1) ^ 2 := by
  have := h.a_winding_is_read
  positivity

/-- **F — the unit-scale reading is the reading at rate `(μ 1)²/π`.** -/
theorem unit_scale_is_gauss (h : RulerReading μ R) :
    (fun y => ((R 1 y : ℝ) : ℂ)) = gauss ((μ 1) ^ 2 / π) := by
  funext y
  unfold gauss
  rw [the_reading_form h]
  congr 2
  field_simp

/-- **F — THE ENERGY IS π.** The exchange carries the unit-scale reading to itself only at the unit
rate, so the energy is `π`. -/
theorem the_energy_is_pi (h : WindingReading μ R) : (μ 1) ^ 2 = π := by
  have hE := h.the_exchange_carries_it_to_itself
  rw [unit_scale_is_gauss h.toRulerReading] at hE
  have hb : 0 < (μ 1) ^ 2 / π := div_pos (energy_pos h.toRulerReading) Real.pi_pos
  have h1 := (the_weld_of_the_exchange hb).mp hE
  field_simp at h1
  linarith

/-- **F — THE WINDING READING IS FORCED.** `R x y = e^{−π y² x}`, with no continuity hypothesis and no
register-independence hypothesis. -/
theorem the_winding_reading_is_forced (h : WindingReading μ R) :
    (μ 1) ^ 2 = π ∧ ∀ x y : ℝ, R x y = Real.exp (-π * y ^ 2 * x) := by
  refine ⟨the_energy_is_pi h, fun x y => ?_⟩
  rw [the_reading_form h.toRulerReading, the_energy_is_pi h]

/-- **F — THE SHIPPED REGISTER-INDEPENDENCE PREMISE IS A CONSEQUENCE.** -/
theorem the_shipped_premise_is_a_consequence (h : WindingReading μ R) :
    EnergyIsRegisterIndependent ((μ 1) ^ 2) :=
  (registerIndependent_iff_pi (energy_pos h.toRulerReading)).mpr (the_energy_is_pi h)

/-- **F — the deck sum of the forced reading is the return loop's deck sum `heatTrace`.** -/
theorem the_deck_sum_is_the_heat_trace (h : WindingReading μ R) (x : ℝ) :
    ∑' n : ℤ, R x n = heatTrace x := by
  rw [heatTrace_eq_int_sum]
  congr 1
  funext n
  rw [(the_winding_reading_is_forced h).2]

/-- **F — and its exchange law follows.** -/
theorem the_exchange_law_follows (h : WindingReading μ R) {x : ℝ} (hx : 0 < x) :
    ∑' n : ℤ, R (1 / x) n = x ^ (1 / 2 : ℝ) * ∑' n : ℤ, R x n := by
  rw [the_deck_sum_is_the_heat_trace h, the_deck_sum_is_the_heat_trace h]
  exact the_exchange_law hx

end

/-! ### a winding reading exists, and the exchange clause is load-bearing -/

/-- The first-order reading at energy `e`. -/
noncomputable def firstOrder (e : ℝ) : ℝ →+ ℝ := AddMonoidHom.mulLeft (Real.sqrt e)

/-- The reading at energy `e`. -/
noncomputable def readingAt (e : ℝ) (x y : ℝ) : ℝ := Real.exp (-e * y ^ 2 * x)

theorem readingAt_is_a_ruler_reading {e : ℝ} (he : 0 < e) :
    RulerReading (firstOrder e) (readingAt e) where
  first_order_direction := Or.inl fun a b hab =>
    mul_le_mul_of_nonneg_left hab (Real.sqrt_nonneg e)
  a_winding_is_read := by
    show Real.sqrt e * 1 ≠ 0
    rw [mul_one]; exact (Real.sqrt_pos.mpr he).ne'
  positive := fun x y => Real.exp_pos _
  along_the_ruler := fun x x' y => by
    unfold readingAt; rw [← Real.exp_add]; congr 1; ring
  ruler_direction := fun y => Or.inr fun a b hab => by
    unfold readingAt
    apply Real.exp_le_exp.mpr
    have : 0 ≤ e * y ^ 2 := by positivity
    nlinarith
  energy_is_the_bridge_squared := fun y => by
    unfold readingAt
    rw [Real.log_exp]
    show -e * y ^ 2 * 1 = -(Real.sqrt e * y) ^ 2
    rw [mul_pow, Real.sq_sqrt he.le]
    ring

theorem readingAt_unit_scale (e : ℝ) :
    (fun y => ((readingAt e 1 y : ℝ) : ℂ)) = gauss (e / π) := by
  funext y
  unfold readingAt gauss
  congr 2
  field_simp

/-- **F — A WINDING READING EXISTS**: the reading at energy `π`. -/
theorem a_winding_reading_exists : WindingReading (firstOrder π) (readingAt π) where
  toRulerReading := readingAt_is_a_ruler_reading Real.pi_pos
  the_exchange_carries_it_to_itself := by
    rw [readingAt_unit_scale, div_self Real.pi_ne_zero]
    exact (the_weld_of_the_exchange one_pos).mpr rfl

/-- **F — THE EXCHANGE CLAUSE IS LOAD-BEARING.** The reading at energy `2π` meets every other clause,
and the exchange does not carry it to itself. -/
theorem the_exchange_clause_is_load_bearing :
    RulerReading (firstOrder (2 * π)) (readingAt (2 * π)) ∧
    𝓕 (fun y => ((readingAt (2 * π) 1 y : ℝ) : ℂ)) ≠ fun y => ((readingAt (2 * π) 1 y : ℝ) : ℂ) := by
  refine ⟨readingAt_is_a_ruler_reading (by positivity), ?_⟩
  rw [readingAt_unit_scale, show 2 * π / π = 2 by field_simp]
  exact the_exchange_is_not_the_identity

/-! ## §5 — capstone -/

/-- **F (capstone) — the circle forces the winding reading.**

(i) The exchange on the cover is the reading integrated against the phase circle's own character.
(ii) On a winding's readings it inverts the rate, its square is direction reversal, it is not the
identity, and it carries a reading to itself exactly at the unit rate.
(iii) A directed additive map of the line is linear.
(iv) A winding reading — directed first-order reading, positive directed reading composing along the
ruler, unit-scale log minus the first-order reading squared, carried to itself by the exchange — is
`e^{−π y² x}` with energy `π`;
the shipped register-independence premise and the deck sum's exchange law follow; one exists; and the
exchange clause is load-bearing. -/
theorem the_circle_forces_the_winding_reading :
    (∀ θ : ℝ, ((Real.fourierChar θ : Circle) : ℂ) = fourier 1 (θ : PhaseCircle)) ∧
    (∀ b : ℝ, 0 < b → 𝓕 (gauss b) = fun t => ((b ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * gauss b⁻¹ t) ∧
    (∀ b : ℝ, 0 < b → ∀ t, 𝓕 (𝓕 (gauss b)) t = gauss b (-t)) ∧
    (∀ b : ℝ, 0 < b → (𝓕 (gauss b) = gauss b ↔ b = 1)) ∧
    𝓕 (gauss 2) ≠ gauss 2 ∧
    (∀ f : ℝ →+ ℝ, Monotone f ∨ Antitone f → ∀ x, f x = x * f 1) ∧
    (∀ (μ : ℝ →+ ℝ) (R : ℝ → ℝ → ℝ), WindingReading μ R →
      (μ 1) ^ 2 = π ∧ (∀ x y : ℝ, R x y = Real.exp (-π * y ^ 2 * x)) ∧
      EnergyIsRegisterIndependent ((μ 1) ^ 2) ∧ (∀ x : ℝ, ∑' n : ℤ, R x n = heatTrace x)) ∧
    WindingReading (firstOrder π) (readingAt π) ∧
    (RulerReading (firstOrder (2 * π)) (readingAt (2 * π)) ∧
      𝓕 (fun y => ((readingAt (2 * π) 1 y : ℝ) : ℂ)) ≠
        fun y => ((readingAt (2 * π) 1 y : ℝ) : ℂ)) :=
  ⟨the_exchange_reads_by_the_circles_character,
   fun _ hb => the_exchange_inverts_the_rate hb,
   fun _ hb t => the_exchange_twice_is_direction_reversal hb t,
   fun _ hb => the_weld_of_the_exchange hb,
   the_exchange_is_not_the_identity,
   directed_additive_is_linear,
   fun _ _ h => ⟨the_energy_is_pi h, (the_winding_reading_is_forced h).2,
     the_shipped_premise_is_a_consequence h, the_deck_sum_is_the_heat_trace h⟩,
   a_winding_reading_exists,
   the_exchange_clause_is_load_bearing⟩

/-! ## Axiom footprint -/

#print axioms the_exchange_reads_by_the_circles_character
#print axioms the_exchange_is_read_by_the_circle
#print axioms the_exchange_inverts_the_rate
#print axioms the_exchange_twice_is_direction_reversal
#print axioms the_weld_of_the_exchange
#print axioms the_exchange_is_not_the_identity
#print axioms directed_additive_is_linear
#print axioms the_reading_form
#print axioms the_energy_is_pi
#print axioms the_winding_reading_is_forced
#print axioms the_shipped_premise_is_a_consequence
#print axioms the_deck_sum_is_the_heat_trace
#print axioms the_exchange_law_follows
#print axioms a_winding_reading_exists
#print axioms the_exchange_clause_is_load_bearing
#print axioms the_circle_forces_the_winding_reading

end RET.Convergence.TheCircleForcesTheWindingReading
