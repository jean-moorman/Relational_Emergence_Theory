/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheWindingEnergyIsTheBridgeSquared — the reading of the winding `n` at scale `x` is forced to be
  `e^{−π n² x}`: the square from the bridge composing with itself, the exponential from the ruler, and
  `π` from the energy being read alike in the discrete and spectral registers

## The first-order reading is linear

The deck is the return loop's degree group `ℤ` (`GPNStrongIntegerBase`). A first-order reading of it
adds when windings compose, `μ : ℤ →+ ℝ`, so it is determined by one winding: `μ n = n · μ 1`
(`first_order_reading_is_linear`).

## The energy is the bridge composed with itself

The energy of a winding is its first-order reading composed with itself, `λ n = (μ n)²` — the bridge's
self-composition `Q² = H` (`BridgeOperatorRealization.concrete_Q_squared_eq_H`). Then `λ n = λ 1 · n²`
(`the_energy_is_quadratic`), and under the cover `frob k`, which multiplies every winding by `k`, the
energy scales by `k²` (`the_energy_scales_by_the_doubled_cover`) — the degree of the doubled cover
`frob k ∘ frob k = frob (k·k)` (`the_doubled_cover`).

## The ruler forces the exponential

A reading that composes along the ruler — reading at scale `x`, then at `y`, is reading at `x + y` — and is
positive and continuous in scale is `R x = e^{x · log R 1}` (`ScaleBridgeFormForced.oneParamGroup_continuous_pos_is_exp`).
With its rate the winding's energy, `R x n = e^{−λ n · x}` (`the_ruler_forces_the_exponential`).

## The exchange law holds exactly at `π`

The deck sum at rate `c`, `Θ c x = ∑_{n ∈ ℤ} e^{−c n² x}`, is carried to itself by the exchange of the
ends with the geometric-mean weight, `Θ c (1/x) = x^{½} Θ c x` for all `x > 0`, **exactly when `c = π`**
(`the_exchange_forces_pi`). The discrete↔spectral duality (Poisson) turns `Θ c (1/x)` into
`(π x / c)^{½} Θ (π²/c) x`; as `x → ∞` every deck sum tends to its bedrock winding, `1`
(`deckSum_tendsto_one`), so the exchange law leaves `(π/c)^{½} = 1`.

## The exchange acts on the rates as a pair exchange, with weld `π`

The ends' exchange `f ↦ x^{−½} · f (1/x)` carries the sink end's bedrock term to the source end's
(`endsExchange_of_the_sink_end`). On a deck sum it is Poisson duality: it carries the deck sum at rate
`c` to `(π/c)^{½}` times the deck sum at rate `π²/c` (`endsExchange_deckSum`). A deck sum is determined
by its rate (`deckSum_rate_injective`, from `deckSum_strictAnti`), so the rate the spectral register reads
is `π²/c` and nothing else (`spectralRate_iff`): the exchange acts on the rates as
`MutualForcingNoSelfMediation.pairExchange (π²)` (`the_spectral_rate_is_the_pair_exchange`), whose weld
on the positive rates is exactly `π` (`the_weld_of_the_rate_exchange`).

## The energy is read alike in both registers

`EnergyIsRegisterIndependent c` — the spectral register reads the deck sum at the rate the discrete
register reads it. It holds exactly at `c = π` (`registerIndependent_iff_pi`), and it is equivalent to
the exchange law `Θ(1/x) = x^{½} Θ(x)` (`registerIndependent_iff_exchange_law`), which is therefore
derived rather than assumed (`the_exchange_law_from_register_independence`).

## Capstone

With a non-trivial first-order reading, energy its square, a ruler reading, and the energy read alike in
both registers, the reading of winding `n` at scale `x` is `e^{−π n² x}` (`the_winding_reading_is_forced`),
and the deck sum is `TheLoopsHeatTraceIsTheCompletedZeta.heatTrace` (`the_deck_sum_is_the_heat_trace`).

The capstone's register-independence hypothesis `hri` and its continuity hypothesis `hcont` are
discharged in `TheCircleForcesTheWindingReading` (cited by name, since it imports this module): there the
exchange reads the cover through the phase circle's own character, a reading the exchange carries to
itself has energy `π` (`the_energy_is_pi`), the passage's direction replaces continuity
(`directed_additive_is_linear`), and `the_winding_reading_is_forced` holds with neither hypothesis;
`the_shipped_premise_is_a_consequence` recovers `EnergyIsRegisterIndependent` as a theorem.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheLoopsHeatTraceIsTheCompletedZeta
import RET.Convergence.ScaleBridgeFormForced
import RET.Convergence.RHAdelicFrobeniusIndexing
import RET.Convergence.MutualForcingNoSelfMediation
import Mathlib

namespace RET.Convergence.TheWindingEnergyIsTheBridgeSquared

open Real Filter Topology HurwitzZeta Set
open RET.Convergence.MutualForcingNoSelfMediation (pairExchange pairExchange_fixed_iff)
open RET.Convergence.TheLoopsHeatTraceIsTheCompletedZeta
  (heatTrace heatTrace_eq_int_sum heatTrace_eq_evenKernel the_exchange_law)
open RET.Convergence.RHAdelicFrobeniusIndexing (frob frob_comp)

/-! ## §1 — the first-order reading is linear -/

/-- **F — a first-order reading of the deck is determined by one winding.** -/
theorem first_order_reading_is_linear (μ : ℤ →+ ℝ) (n : ℤ) : μ n = (n : ℝ) * μ 1 := by
  have h : (n : ℤ) = n • (1 : ℤ) := by rw [smul_eq_mul, mul_one]
  rw [h, map_zsmul, zsmul_eq_mul, smul_eq_mul, mul_one]

/-! ## §2 — the energy is the bridge composed with itself -/

/-- The **energy** of a winding: its first-order reading composed with itself. -/
def energy (μ : ℤ →+ ℝ) (n : ℤ) : ℝ := (μ n) ^ 2

/-- **F — the energy is quadratic in the winding.** -/
theorem the_energy_is_quadratic (μ : ℤ →+ ℝ) (n : ℤ) : energy μ n = energy μ 1 * (n : ℝ) ^ 2 := by
  unfold energy
  rw [first_order_reading_is_linear μ n]
  ring

/-- **F — the doubled cover.** `frob k ∘ frob k = frob (k·k)`: the cover composed with itself has degree
`k²`. -/
theorem the_doubled_cover (k : ℕ) : (frob k).comp (frob k) = frob (k * k) := frob_comp k k

/-- **F — the energy scales by the doubled cover's degree.** The cover `frob k` multiplies every winding
by `k`, and the energy by `k · k`. -/
theorem the_energy_scales_by_the_doubled_cover (μ : ℤ →+ ℝ) (k : ℕ) (n : ℤ) :
    energy μ ((k : ℤ) * n) = ((k * k : ℕ) : ℝ) * energy μ n := by
  rw [the_energy_is_quadratic μ ((k : ℤ) * n), the_energy_is_quadratic μ n]
  push_cast
  ring

/-! ## §3 — the ruler forces the exponential -/

/-- **F — a reading that composes along the ruler, positive and continuous in scale, is exponential,
at the rate of the winding's energy.** -/
theorem the_ruler_forces_the_exponential (μ : ℤ →+ ℝ) (R : ℝ → ℤ → ℝ)
    (hpos : ∀ x n, 0 < R x n) (hgrp : ∀ x y n, R (x + y) n = R x n * R y n)
    (hcont : ∀ n, Continuous (fun x => R x n)) (hrate : ∀ n, Real.log (R 1 n) = -energy μ n)
    (x : ℝ) (n : ℤ) : R x n = Real.exp (-(energy μ n) * x) := by
  have h := RET.Convergence.ScaleBridgeFormForced.oneParamGroup_continuous_pos_is_exp
    (fun x => R x n) (fun s => hpos s n) (fun s t => hgrp s t n) (hcont n) x
  rw [h, hrate n]

/-! ## §4 — the exchange law holds exactly at π -/

/-- The **deck sum** at rate `c`: every winding read at scale `x`. -/
noncomputable def deckSum (c x : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-c * (n : ℝ) ^ 2 * x)

theorem deckSum_eq_heatTrace {c : ℝ} (x : ℝ) : deckSum c x = heatTrace (c * x / π) := by
  rw [heatTrace_eq_int_sum]
  unfold deckSum
  congr 1; funext n
  congr 1
  field_simp

/-- **F — every deck sum tends to its bedrock winding, `1`, as the scale grows.** -/
theorem deckSum_tendsto_one {c : ℝ} (hc : 0 < c) : Tendsto (deckSum c) atTop (𝓝 1) := by
  obtain ⟨p, hp, hO⟩ := isBigO_atTop_evenKernel_sub (0 : UnitAddCircle)
  simp only [if_true] at hO
  have hlim0 : Tendsto (fun x => evenKernel 0 x - 1) atTop (𝓝 0) := by
    refine hO.trans_tendsto ?_
    have : Tendsto (fun x : ℝ => -p * x) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hp) tendsto_id
    exact Real.tendsto_exp_atBot.comp this
  have hk : Tendsto (fun x => evenKernel 0 x) atTop (𝓝 1) := by
    have := hlim0.add_const 1
    simpa using this
  have hscale : Tendsto (fun x : ℝ => c * x / π) atTop atTop := by
    have : Tendsto (fun x : ℝ => (c / π) * x) atTop atTop :=
      tendsto_id.const_mul_atTop (div_pos hc Real.pi_pos)
    exact this.congr fun x => by ring
  have hcomp := hk.comp hscale
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply]
  rw [deckSum_eq_heatTrace, heatTrace_eq_evenKernel (by positivity)]

/-- The discrete↔spectral duality (Poisson) on the deck sum. -/
theorem deckSum_inv {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    deckSum c (1 / x) = (π * x / c) ^ (1 / 2 : ℝ) * deckSum (π ^ 2 / c) x := by
  have ha : 0 < c / (π * x) := div_pos hc (mul_pos Real.pi_pos hx)
  have hp := Real.tsum_exp_neg_mul_int_sq ha
  unfold deckSum
  have e1 : (fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2 * (1 / x)))
      = fun n : ℤ => Real.exp (-π * (c / (π * x)) * (n : ℝ) ^ 2) := by
    funext n; congr 1; field_simp
  have e2 : (fun n : ℤ => Real.exp (-π / (c / (π * x)) * (n : ℝ) ^ 2))
      = fun n : ℤ => Real.exp (-(π ^ 2 / c) * (n : ℝ) ^ 2 * x) := by
    funext n; congr 1; field_simp
  rw [e1, hp, e2, one_div, ← Real.inv_rpow ha.le, inv_div]

/-- **F — THE EXCHANGE LAW HOLDS EXACTLY AT `π`.** The deck sum at rate `c > 0` satisfies the exchange
law with the geometric-mean weight exactly when `c = π`. -/
theorem the_exchange_forces_pi {c : ℝ} (hc : 0 < c) :
    (∀ x : ℝ, 0 < x → deckSum c (1 / x) = x ^ (1 / 2 : ℝ) * deckSum c x) ↔ c = π := by
  constructor
  · intro hex
    have hc2 : 0 < π ^ 2 / c := by positivity
    have heq : ∀ᶠ x in atTop, (π / c) ^ (1 / 2 : ℝ) * deckSum (π ^ 2 / c) x = deckSum c x := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      have h := hex x hx
      rw [deckSum_inv hc hx, show π * x / c = (π / c) * x by ring,
        Real.mul_rpow (by positivity) hx.le] at h
      have hxp : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx _
      have : x ^ (1 / 2 : ℝ) * ((π / c) ^ (1 / 2 : ℝ) * deckSum (π ^ 2 / c) x)
          = x ^ (1 / 2 : ℝ) * deckSum c x := by rw [← h]; ring
      exact mul_left_cancel₀ hxp.ne' this
    have hL : Tendsto (fun x => (π / c) ^ (1 / 2 : ℝ) * deckSum (π ^ 2 / c) x) atTop
        (𝓝 ((π / c) ^ (1 / 2 : ℝ) * 1)) := (deckSum_tendsto_one hc2).const_mul _
    have hR := deckSum_tendsto_one hc
    have hlim := tendsto_nhds_unique (hL.congr' heq) hR
    rw [mul_one] at hlim
    have hsq : π / c = 1 := by
      have h2 := congrArg (fun t => t ^ (2 : ℝ)) hlim
      simp only at h2
      rw [← Real.rpow_mul (by positivity), Real.one_rpow] at h2
      norm_num at h2
      exact h2
    field_simp at hsq
    linarith
  · rintro rfl x hx
    rw [deckSum_eq_heatTrace, deckSum_eq_heatTrace,
      show π * (1 / x) / π = 1 / x by field_simp, show π * x / π = x by field_simp]
    exact the_exchange_law hx

/-! ## §5 — the ends' exchange, and what it does to a deck sum -/

/-- The **ends' exchange** on a function of scale: `f ↦ x^{−½} · f (1/x)`. -/
noncomputable def endsExchange (f : ℝ → ℝ) (x : ℝ) : ℝ := x ^ (-(1 / 2 : ℝ)) * f (1 / x)

/-- **F — it carries the sink end's term to the source end's.** The bedrock term `1` on `x > 1` is
carried to `x^{−½}` on `0 < x < 1`. -/
theorem endsExchange_of_the_sink_end {x : ℝ} (hx : 0 < x) :
    endsExchange ((Ioi (1 : ℝ)).indicator (fun _ => 1)) x
      = (Ioo (0 : ℝ) 1).indicator (fun y => y ^ (-(1 / 2 : ℝ))) x := by
  unfold endsExchange
  by_cases h : x < 1
  · have h1 : 1 / x ∈ Ioi (1 : ℝ) := by
      show 1 < 1 / x; rw [lt_div_iff₀ hx]; linarith
    rw [indicator_of_mem h1, indicator_of_mem (show x ∈ Ioo (0 : ℝ) 1 from ⟨hx, h⟩), mul_one]
  · have h1 : 1 / x ∉ Ioi (1 : ℝ) := by
      show ¬ 1 < 1 / x; rw [lt_div_iff₀ hx]; linarith
    rw [indicator_of_notMem h1, indicator_of_notMem (show x ∉ Ioo (0 : ℝ) 1 from fun hm => h hm.2),
      mul_zero]

/-- **F — the exchange carries the deck sum at rate `c` to the deck sum at rate `π²/c`**, scaled by
`(π/c)^{½}`. Poisson duality (`deckSum_inv`), with the exchange's weight. -/
theorem endsExchange_deckSum {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    endsExchange (deckSum c) x = (π / c) ^ (1 / 2 : ℝ) * deckSum (π ^ 2 / c) x := by
  unfold endsExchange
  rw [deckSum_inv hc hx, show π * x / c = (π / c) * x by ring,
    Real.mul_rpow (by positivity) hx.le]
  have h : x ^ (-(1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hx]; norm_num
  linear_combination ((π / c) ^ (1 / 2 : ℝ) * deckSum (π ^ 2 / c) x) * h

/-! ## §6 — a deck sum is determined by its rate -/

theorem deckSum_summable {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    Summable (fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2 * x)) := by
  have h := (hasSum_int_evenKernel 0 (show 0 < c * x / π by positivity)).summable
  refine h.congr (fun n => ?_)
  simp only [add_zero]
  congr 1
  field_simp

/-- **F — a larger rate gives a strictly smaller deck sum.** -/
theorem deckSum_strictAnti {c₁ c₂ x : ℝ} (h1 : 0 < c₁) (h12 : c₁ < c₂) (hx : 0 < x) :
    deckSum c₂ x < deckSum c₁ x := by
  unfold deckSum
  refine Summable.tsum_lt_tsum (i := (1 : ℤ)) (fun n => ?_) ?_
    (deckSum_summable (h1.trans h12) hx) (deckSum_summable h1 hx)
  · apply Real.exp_le_exp.mpr
    have : 0 ≤ (n : ℝ) ^ 2 * x := by positivity
    nlinarith
  · apply Real.exp_lt_exp.mpr
    push_cast
    nlinarith

/-- **F — two deck sums agreeing at every scale have the same rate.** -/
theorem deckSum_rate_injective {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (h : ∀ x : ℝ, 0 < x → deckSum c x = deckSum c' x) : c = c' := by
  rcases lt_trichotomy c c' with hlt | heq | hgt
  · exact absurd (h 1 one_pos) (ne_of_gt (deckSum_strictAnti hc hlt one_pos))
  · exact heq
  · exact absurd (h 1 one_pos) (ne_of_lt (deckSum_strictAnti hc' hgt one_pos))

/-! ## §7 — the rate the spectral register reads, and the pair exchange -/

/-- The **spectral rate**: `c'` is the rate at which the spectral register reads the deck sum at
rate `c` when the exchange carries it to a multiple of the deck sum at rate `c'`. -/
def SpectralRate (c c' : ℝ) : Prop :=
  ∃ K : ℝ, ∀ x : ℝ, 0 < x → endsExchange (deckSum c) x = K * deckSum c' x

/-- **F — THE SPECTRAL RATE OF `c` IS `π²/c`, and only that.** -/
theorem spectralRate_iff {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') :
    SpectralRate c c' ↔ c' = π ^ 2 / c := by
  constructor
  · rintro ⟨K, hK⟩
    have hd : 0 < π ^ 2 / c := by positivity
    have heq : ∀ᶠ x in atTop,
        K * deckSum c' x = (π / c) ^ (1 / 2 : ℝ) * deckSum (π ^ 2 / c) x := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← hK x hx, endsExchange_deckSum hc hx]
    have hL : Tendsto (fun x => K * deckSum c' x) atTop (𝓝 (K * 1)) :=
      (deckSum_tendsto_one hc').const_mul K
    have hR : Tendsto (fun x => (π / c) ^ (1 / 2 : ℝ) * deckSum (π ^ 2 / c) x) atTop
        (𝓝 ((π / c) ^ (1 / 2 : ℝ) * 1)) := (deckSum_tendsto_one hd).const_mul _
    have hKv : K * 1 = (π / c) ^ (1 / 2 : ℝ) * 1 := tendsto_nhds_unique (hL.congr' heq) hR
    rw [mul_one, mul_one] at hKv
    have hpos : 0 < (π / c) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    apply deckSum_rate_injective hc' hd
    intro x hx
    have := hK x hx
    rw [endsExchange_deckSum hc hx, hKv] at this
    exact (mul_left_cancel₀ hpos.ne' this).symm
  · rintro rfl
    exact ⟨(π / c) ^ (1 / 2 : ℝ), fun x hx => endsExchange_deckSum hc hx⟩

/-- **F — THE EXCHANGE ACTS ON THE RATES AS THE PAIR EXCHANGE WITH PRODUCT `π²`.** -/
theorem the_spectral_rate_is_the_pair_exchange {c : ℝ} (hc : 0 < c) :
    SpectralRate c (pairExchange (π ^ 2) c) := by
  have hp : pairExchange (π ^ 2) c = π ^ 2 / c := rfl
  rw [hp, spectralRate_iff hc (by positivity)]

/-- **F — THE WELD OF THE RATE EXCHANGE IS `π`.** On positive rates, the pair exchange fixes
exactly `c = π`, the mediator of the pair `{c, π²/c}`. -/
theorem the_weld_of_the_rate_exchange {c : ℝ} (hc : 0 < c) :
    pairExchange (π ^ 2) c = c ↔ c = π := by
  rw [pairExchange_fixed_iff hc.ne']
  constructor
  · intro h; exact (pow_left_inj₀ hc.le pi_pos.le two_ne_zero).mp h
  · rintro rfl; rfl

/-! ## §8 — the bridge's energy is read alike in both registers -/

/-- The **energy is register-independent** at rate `c`: the spectral register reads the deck sum at
the same rate as the discrete register. -/
def EnergyIsRegisterIndependent (c : ℝ) : Prop := SpectralRate c c

/-- **F — REGISTER-INDEPENDENCE FORCES `π`.** The energy's rate is read alike in both registers
exactly at the weld of the rate exchange. -/
theorem registerIndependent_iff_pi {c : ℝ} (hc : 0 < c) : EnergyIsRegisterIndependent c ↔ c = π := by
  unfold EnergyIsRegisterIndependent
  rw [spectralRate_iff hc hc, ← the_weld_of_the_rate_exchange hc]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- **F — THE EXCHANGE LAW, DERIVED.** Register-independence of the energy gives the deck sum's
exchange law. -/
theorem the_exchange_law_from_register_independence {c : ℝ} (hc : 0 < c)
    (h : EnergyIsRegisterIndependent c) :
    ∀ x : ℝ, 0 < x → deckSum c (1 / x) = x ^ (1 / 2 : ℝ) * deckSum c x :=
  (the_exchange_forces_pi hc).mpr ((registerIndependent_iff_pi hc).mp h)

/-- **F — and the two are equivalent**: the exchange law says no more and no less than that the
energy is read alike in both registers. -/
theorem registerIndependent_iff_exchange_law {c : ℝ} (hc : 0 < c) :
    EnergyIsRegisterIndependent c ↔
      ∀ x : ℝ, 0 < x → deckSum c (1 / x) = x ^ (1 / 2 : ℝ) * deckSum c x := by
  rw [registerIndependent_iff_pi hc, the_exchange_forces_pi hc]

/-! ## §9 — capstone -/

/-- **F — THE WINDING READING IS FORCED.** A non-trivial first-order reading of the deck, energy its
self-composition, a reading composing along the ruler, and the energy read alike in the discrete and
spectral registers force the reading of winding `n` at scale `x` to be `e^{−π n² x}`. The exchange law
is not a hypothesis: it follows (`the_exchange_law_from_register_independence`). The form with neither
`hri` nor `hcont` is `TheCircleForcesTheWindingReading.the_winding_reading_is_forced`. -/
theorem the_winding_reading_is_forced (μ : ℤ →+ ℝ) (hμ : μ 1 ≠ 0) (R : ℝ → ℤ → ℝ)
    (hpos : ∀ x n, 0 < R x n) (hgrp : ∀ x y n, R (x + y) n = R x n * R y n)
    (hcont : ∀ n, Continuous (fun x => R x n)) (hrate : ∀ n, Real.log (R 1 n) = -energy μ n)
    (hri : EnergyIsRegisterIndependent (energy μ 1)) :
    energy μ 1 = π ∧ ∀ x : ℝ, ∀ n : ℤ, R x n = Real.exp (-π * (n : ℝ) ^ 2 * x) := by
  have hR : ∀ x n, R x n = Real.exp (-(energy μ 1) * (n : ℝ) ^ 2 * x) := by
    intro x n
    rw [the_ruler_forces_the_exponential μ R hpos hgrp hcont hrate x n,
      the_energy_is_quadratic μ n]
    ring_nf
  have hc : 0 < energy μ 1 := by unfold energy; positivity
  have hpi : energy μ 1 = π := (registerIndependent_iff_pi hc).mp hri
  refine ⟨hpi, fun x n => ?_⟩
  rw [hR x n, hpi]

/-- **F — and the deck sum at rate `π` is `heatTrace`.** -/
theorem the_deck_sum_is_the_heat_trace (x : ℝ) : deckSum π x = heatTrace x := by
  rw [deckSum_eq_heatTrace]
  congr 1
  field_simp

/-! ## Axiom footprint -/

#print axioms first_order_reading_is_linear
#print axioms the_energy_is_quadratic
#print axioms the_doubled_cover
#print axioms the_energy_scales_by_the_doubled_cover
#print axioms the_ruler_forces_the_exponential
#print axioms deckSum_tendsto_one
#print axioms deckSum_inv
#print axioms the_exchange_forces_pi
#print axioms endsExchange_of_the_sink_end
#print axioms endsExchange_deckSum
#print axioms deckSum_strictAnti
#print axioms deckSum_rate_injective
#print axioms spectralRate_iff
#print axioms the_spectral_rate_is_the_pair_exchange
#print axioms the_weld_of_the_rate_exchange
#print axioms registerIndependent_iff_pi
#print axioms the_exchange_law_from_register_independence
#print axioms registerIndependent_iff_exchange_law
#print axioms the_winding_reading_is_forced
#print axioms the_deck_sum_is_the_heat_trace

end RET.Convergence.TheWindingEnergyIsTheBridgeSquared
