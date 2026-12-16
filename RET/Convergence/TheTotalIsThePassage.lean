/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheTotalIsThePassage — the total's reading is one leg's reading at `w` plus the same leg's reading
  at the exchanged exponent `½ − w`; a node is where the second is the inverse of the first; and a
  reading vanishes exactly where it has no radial reading, an isometric factor never vanishing

## §1 — the total is the passage

`legReading w := ∫_{x>1} ω(x) x^{w−1} dx − 1/(2w)`: the sink half's weight `ω` read at the exponent `w`,
together with half the sink end's forced reading `−1/w`. The total's reading at `s` is

  > `spectralPoleReading s = legReading (s/2) + legReading (½ − s/2)` (`the_total_is_the_passage`)

off `s = 0, 1`, from `TheFoldAtTheJointNode.the_fold_completed`. The second exponent is the first's image
under the poles' exchange `σ ↦ ½ − σ` (`TheSpectralPoleReadingIsUnique.the_poles_exchange`).

A node of the total is exactly where the second leg's reading is the inverse of the first's
(`node_iff_the_legs_are_inverse`).

## §2 — a vanishing reading has no radial reading

A nonzero value is its radial reading `exp r` times a factor of modulus one, with `r = log ‖z‖`
(`polar_split`), and `r` is determined by the value (`the_radial_reading_is_unique`). A factor of modulus
one never vanishes (`isometric_factor_ne_zero`), and neither does any value with a radial reading
(`radially_read_ne_zero`). So a value is zero exactly when it has no radial reading
(`zero_iff_no_radial_reading`).

A channel's reading of the closure coordinate has radial reading `ℓ · Re z` and isometric factor
`exp(i ℓ Im z)` (`channel_reading_split`). A node of the total has no radial reading
(`a_node_has_no_radial_reading`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheSpectralPoleReadingIsUnique
import RET.Convergence.TheChannelsReadOneCoordinate
import Mathlib

namespace RET.Convergence.TheTotalIsThePassage

open Complex MeasureTheory Set
open RET.Convergence.TheFoldAtTheJointNode (omega sinkHalf_integrableOn the_fold_completed)
open RET.Convergence.TheSpectralPoleReadingIsUnique
  (spectralPoleReading spectralPoleReading_eq_completedRiemannZeta)
open RET.Convergence.TheChannelsReadOneCoordinate (channelRead)

/-! ## §1 — the total is the passage -/

/-- **One leg's reading at the exponent `w`.** -/
noncomputable def legReading (w : ℂ) : ℂ :=
  (∫ x in Ioi (1 : ℝ), (omega x : ℂ) * (x : ℂ) ^ (w - 1)) - 1 / (2 * w)

theorem leg_integrableOn (w : ℂ) :
    IntegrableOn (fun x : ℝ => (omega x : ℂ) * (x : ℂ) ^ (w - 1)) (Ioi 1) := by
  have h : IntegrableOn (fun x : ℝ => (1 / 2 : ℂ) * ((x : ℂ) ^ (w - 1) * (2 * (omega x : ℂ))))
      (Ioi 1) := Integrable.const_mul (sinkHalf_integrableOn w) (1 / 2 : ℂ)
  refine IntegrableOn.congr_fun h (fun x _ => ?_) measurableSet_Ioi
  ring

/-- **F — THE TOTAL IS THE PASSAGE.** Off `s = 0, 1`, the total's reading at `s` is one leg's reading at
`s/2` plus the same leg's reading at the exchanged exponent `½ − s/2`. -/
theorem the_total_is_the_passage {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    spectralPoleReading s = legReading (s / 2) + legReading (1 / 2 - s / 2) := by
  rw [spectralPoleReading_eq_completedRiemannZeta hs0 hs1, the_fold_completed]
  have he : (1 - s) / 2 - 1 = (1 / 2 - s / 2) - 1 := by ring
  simp_rw [he]
  have hsplit : (∫ x in Ioi (1 : ℝ), (omega x : ℂ) *
      ((x : ℂ) ^ (s / 2 - 1) + (x : ℂ) ^ ((1 / 2 - s / 2) - 1)))
      = (∫ x in Ioi (1 : ℝ), (omega x : ℂ) * (x : ℂ) ^ (s / 2 - 1)) +
        ∫ x in Ioi (1 : ℝ), (omega x : ℂ) * (x : ℂ) ^ ((1 / 2 - s / 2) - 1) := by
    rw [← integral_add (leg_integrableOn _) (leg_integrableOn _)]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    ring
  rw [hsplit]
  unfold legReading
  have h1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have h2 : (2 : ℂ) * (1 / 2 - s / 2) = 1 - s := by ring
  have h3 : (2 : ℂ) * (s / 2) = s := by ring
  rw [h2, h3]
  ring

/-- **F — A NODE IS WHERE THE SECOND LEG'S READING IS THE INVERSE OF THE FIRST'S.** -/
theorem node_iff_the_legs_are_inverse {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    spectralPoleReading s = 0 ↔ legReading (1 / 2 - s / 2) = - legReading (s / 2) := by
  rw [the_total_is_the_passage hs0 hs1]
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

/-- **F — the two exponents are exchanged by the poles' exchange**, which fixes exactly `¼`. -/
theorem the_exponents_are_exchanged (w : ℂ) :
    1 / 2 - (1 / 2 - w) = w ∧ (1 / 2 - w = w ↔ w = 1 / 4) := by
  refine ⟨by ring, ⟨fun h => by linear_combination -h / 2, fun h => by rw [h]; norm_num⟩⟩

/-! ## §2 — a vanishing reading has no radial reading -/

/-- **F — a nonzero value is its radial reading times a factor of modulus one**, the radial reading being
`log ‖z‖`. -/
theorem polar_split {z : ℂ} (hz : z ≠ 0) :
    ‖z / (‖z‖ : ℂ)‖ = 1 ∧ z = ((Real.exp (Real.log ‖z‖) : ℝ) : ℂ) * (z / (‖z‖ : ℂ)) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn, div_self hn.ne']
  · rw [Real.exp_log hn]
    field_simp

/-- **F — a factor of modulus one never vanishes.** -/
theorem isometric_factor_ne_zero {u : ℂ} (hu : ‖u‖ = 1) : u ≠ 0 := by
  intro h; rw [h, norm_zero] at hu; exact zero_ne_one hu

/-- **F — a value with a radial reading never vanishes.** -/
theorem radially_read_ne_zero (r : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
    ((Real.exp r : ℝ) : ℂ) * u ≠ 0 :=
  mul_ne_zero (by exact_mod_cast (Real.exp_pos r).ne') (isometric_factor_ne_zero hu)

/-- **F — the radial reading is determined by the value**: it is `log ‖z‖`. -/
theorem the_radial_reading_is_unique {z : ℂ} {r : ℝ} {u : ℂ} (hu : ‖u‖ = 1)
    (h : z = ((Real.exp r : ℝ) : ℂ) * u) : r = Real.log ‖z‖ := by
  rw [h, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos r), Real.log_exp]

/-- **F — A VALUE IS ZERO EXACTLY WHEN IT HAS NO RADIAL READING.** -/
theorem zero_iff_no_radial_reading (z : ℂ) :
    z = 0 ↔ ¬ ∃ r : ℝ, ∃ u : ℂ, ‖u‖ = 1 ∧ z = ((Real.exp r : ℝ) : ℂ) * u := by
  constructor
  · rintro rfl ⟨r, u, hu, h⟩
    exact radially_read_ne_zero r hu h.symm
  · intro h
    by_contra hz
    exact h ⟨Real.log ‖z‖, z / (‖z‖ : ℂ), (polar_split hz).1, (polar_split hz).2⟩

/-- **F — a channel's reading splits into its radial reading `ℓ · Re z` and an isometric factor.** -/
theorem channel_reading_split (ℓ : ℝ) (z : ℂ) :
    ‖Complex.exp (((ℓ * z.im : ℝ) : ℂ) * I)‖ = 1 ∧
    channelRead ℓ z = ((Real.exp (ℓ * z.re) : ℝ) : ℂ) * Complex.exp (((ℓ * z.im : ℝ) : ℂ) * I) := by
  refine ⟨Complex.norm_exp_ofReal_mul_I _, ?_⟩
  unfold channelRead
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp

/-- **F — a channel's reading always has a radial reading**, so it never vanishes. -/
theorem every_channel_reading_has_a_radial_reading (ℓ : ℝ) (z : ℂ) :
    ∃ r : ℝ, ∃ u : ℂ, ‖u‖ = 1 ∧ channelRead ℓ z = ((Real.exp r : ℝ) : ℂ) * u :=
  ⟨ℓ * z.re, _, (channel_reading_split ℓ z).1, (channel_reading_split ℓ z).2⟩

/-- **F — A NODE OF THE TOTAL HAS NO RADIAL READING.** -/
theorem a_node_has_no_radial_reading {s : ℂ} (h : spectralPoleReading s = 0) :
    ¬ ∃ r : ℝ, ∃ u : ℂ, ‖u‖ = 1 ∧ spectralPoleReading s = ((Real.exp r : ℝ) : ℂ) * u :=
  (zero_iff_no_radial_reading _).mp h

/-! ## §3 — capstone -/

/-- **F (capstone) — the total is the passage, and its nodes are where it has no radial reading.**

(i) Off `s = 0, 1` the total's reading is one leg's reading at `s/2` plus the same leg's reading at the
exchanged exponent `½ − s/2`; a node is where the second is the inverse of the first.
(ii) A nonzero value is its radial reading `log ‖z‖` times a factor of modulus one, and the radial reading is
determined; a factor of modulus one never vanishes; so a value is zero exactly when it has no radial
reading.
(iii) Every channel's reading has a radial reading, `ℓ · Re z`; a node of the total has none. -/
theorem the_total_is_the_passage_capstone :
    (∀ s : ℂ, s ≠ 0 → s ≠ 1 →
      spectralPoleReading s = legReading (s / 2) + legReading (1 / 2 - s / 2) ∧
      (spectralPoleReading s = 0 ↔ legReading (1 / 2 - s / 2) = - legReading (s / 2))) ∧
    (∀ z : ℂ, z = 0 ↔ ¬ ∃ r : ℝ, ∃ u : ℂ, ‖u‖ = 1 ∧ z = ((Real.exp r : ℝ) : ℂ) * u) ∧
    (∀ (z : ℂ) (r : ℝ) (u : ℂ), ‖u‖ = 1 → z = ((Real.exp r : ℝ) : ℂ) * u → r = Real.log ‖z‖) ∧
    (∀ (ℓ : ℝ) (z : ℂ), ∃ r : ℝ, ∃ u : ℂ, ‖u‖ = 1 ∧
      channelRead ℓ z = ((Real.exp r : ℝ) : ℂ) * u) ∧
    (∀ s : ℂ, spectralPoleReading s = 0 →
      ¬ ∃ r : ℝ, ∃ u : ℂ, ‖u‖ = 1 ∧ spectralPoleReading s = ((Real.exp r : ℝ) : ℂ) * u) :=
  ⟨fun _ h0 h1 => ⟨the_total_is_the_passage h0 h1, node_iff_the_legs_are_inverse h0 h1⟩,
   zero_iff_no_radial_reading,
   fun _ _ _ hu h => the_radial_reading_is_unique hu h,
   every_channel_reading_has_a_radial_reading,
   fun _ h => a_node_has_no_radial_reading h⟩

/-! ## Axiom footprint -/

#print axioms leg_integrableOn
#print axioms the_total_is_the_passage
#print axioms node_iff_the_legs_are_inverse
#print axioms the_exponents_are_exchanged
#print axioms polar_split
#print axioms isometric_factor_ne_zero
#print axioms radially_read_ne_zero
#print axioms the_radial_reading_is_unique
#print axioms zero_iff_no_radial_reading
#print axioms channel_reading_split
#print axioms every_channel_reading_has_a_radial_reading
#print axioms a_node_has_no_radial_reading
#print axioms the_total_is_the_passage_capstone

end RET.Convergence.TheTotalIsThePassage
