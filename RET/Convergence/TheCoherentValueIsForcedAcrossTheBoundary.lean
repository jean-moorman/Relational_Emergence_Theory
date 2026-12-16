/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheCoherentValueIsForcedAcrossTheBoundary — a directed bridge reading whose value at `n` is the factor
  by which `n` crossings scale native depth has unit `rungDepth`, the depth one winding of the line
  carries, and reads every exponent `w` as `rungDepth ^ w`; a bridge reading of pairs whose crossing part
  is such a reading reads `(a, w)` as its within value at `a` times `rungDepth ^ w`, every positive within
  value occurring; no bridge reading agrees with the coupling flow, so no within part is the flow; and
  the crossing raises a value in `(0, 1)` while the depth factor lowers it

## §1 — crossings scale depth

`n` crossings scale native depth by `rungDepth ^ n`: `depth (F^[n] x) = rungDepth ^ n · depth x`
(`crossings_scale_depth`, from `TheClosuresRadialExtentCrossesThroughTheMediator.F_iterate` and
`TheDepthReadsAReadingAsCoordinateTimesRate.depth_rpow`). One crossing scales the depth of `eNative`
to `rungDepth`, and one winding of the line carries `rungDepth`
(`one_crossing_is_one_winding`, with `TheLineIsMeasuredByTheRungsDepth.lineDepth_shift`).

## §2 — the crossing reading

`CrossingReading R`: `R` is a directed bridge reading of the exponent coordinate whose value at each
natural `n` is the factor by which `n` crossings scale depth. Its unit is `rungDepth`
(`the_crossing_unit_is_the_rung_depth`), and it reads every exponent `w` as `rungDepth ^ w`
(`a_crossing_reading_is_the_power`, from `TheDepthReadsAReadingAsCoordinateTimesRate.the_depth_of_a_reading`).
The power reading of `rungDepth` is one (`powReading_is_a_crossing_reading`).

## §3 — a reading of pairs

A bridge reading of pairs reads `(a, b)` as its reading of `(a, 0)` times its reading of `(0, b)`
(`a_pair_reads_as_the_product`); its restrictions to the two coordinates are bridge readings
(`withinPart`, `crossingPart`). If the crossing part reads the crossings, `Q (a, w) = Q (a, 0) · rungDepth ^ w`
for every `a` and `w` (`the_within_value_times_the_rung_power`), and every positive value at every nonzero
`a₀` is the within value of such a reading (`every_within_value_is_carried`).

## §4 — the flow and the crossing

No bridge reading agrees with `couplingFlow` on the positive scales: a reading carries `2` to the square of
its value at `1`, while the flow at `2` exceeds the flow at `1`, which exceeds its own square
(`the_flow_is_no_reading`); so no within part is the flow (`no_within_part_is_the_flow`). For a value
`x ∈ (0, 1)` and `n ≥ 1`, `F^[n] x = x ^ rungDepth ^ n` exceeds `x`, while `x · rungDepth ^ n` is less
than `x` (`the_crossed_value_is_not_the_scaled_value`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheClosuresRadialExtentCrossesThroughTheMediator
import RET.Convergence.TheLineIsMeasuredByTheRungsDepth
import RET.Convergence.TheCrossingRescalesTheFlowAndFixesOnlyItsEnd

namespace RET.Convergence.TheCoherentValueIsForcedAcrossTheBoundary

open RET.Convergence.TheClosuresRadialExtentCrossesThroughTheMediator (F F_iterate F_eNative depth_F)
open RET.Convergence.TheDepthReadsAReadingAsCoordinateTimesRate
  (depth_rpow powReading powReading_directed the_depth_of_a_reading reading_pos)
open RET.Convergence.TheHalvingTowersReadTheHalfTurnAndTheRung (rungDepth rungDepth_pos)
open RET.Convergence.TheCrossingRescalesTheFlowAndFixesOnlyItsEnd (rungDepth_lt_one)
open RET.Convergence.EIsTheScaleOfUnitDepth
  (depth depth_eNative depth_injective eNative eNative_pos depth_phi_sq_is_the_rung_depth)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (Reading)
open RET.Foundations.GroundedRoutes.Correspondences.UnisonScaleFlow
  (couplingFlow couplingFlow_pos couplingFlow_lt_one)
open RET.Foundations.GroundedRoutes.Correspondences.CouplingRunning (couplingFlow_strictMonoOn)
open RET.Convergence.TheClosedTowerIsTheLine (Line)
open RET.Convergence.NoClosureOfTheTowerIsTheLast (shift)
open RET.Convergence.TheLineIsMeasuredByTheRungsDepth (lineDepth lineDepth_shift)

/-! ## §1 — crossings scale depth -/

/-- **F — `n` crossings scale native depth by `rungDepth ^ n`.** -/
theorem crossings_scale_depth (n : ℕ) {x : ℝ} (hx : 0 < x) :
    depth (F^[n] x) = rungDepth ^ n * depth x := by
  rw [F_iterate hx, depth_rpow hx]

/-- **F — one crossing scales the depth of `eNative` to `rungDepth`, the depth one winding of the line
carries.** -/
theorem one_crossing_is_one_winding (x : Line) :
    depth (F eNative) = rungDepth ∧ lineDepth (shift x) - lineDepth x = rungDepth := by
  refine ⟨?_, by rw [lineDepth_shift]; ring⟩
  rw [F_eNative, depth_phi_sq_is_the_rung_depth.1]

/-! ## §2 — the crossing reading -/

/-- A **crossing reading**: a directed bridge reading of the exponent coordinate whose value at each
natural `n` is the factor by which `n` crossings scale native depth. -/
structure CrossingReading (R : Reading ℝ ℝ) : Prop where
  directed : Monotone R.read ∨ Antitone R.read
  reads_the_crossings : ∀ (n : ℕ) (x : ℝ), 0 < x → depth (F^[n] x) = R.read n * depth x

/-- **F — THE CROSSING UNIT IS THE RUNG'S DEPTH.** -/
theorem the_crossing_unit_is_the_rung_depth {R : Reading ℝ ℝ} (hR : CrossingReading R) :
    R.read 1 = rungDepth := by
  have h := hR.reads_the_crossings 1 eNative eNative_pos
  rw [crossings_scale_depth 1 eNative_pos, depth_eNative] at h
  simpa using h.symm

/-- **F — A CROSSING READING READS EVERY EXPONENT AS THE POWER OF THE RUNG'S DEPTH.** -/
theorem a_crossing_reading_is_the_power {R : Reading ℝ ℝ} (hR : CrossingReading R) (w : ℝ) :
    R.read w = rungDepth ^ w := by
  apply depth_injective (reading_pos R w) (Real.rpow_pos_of_pos rungDepth_pos w)
  rw [the_depth_of_a_reading R hR.directed w, the_crossing_unit_is_the_rung_depth hR,
    depth_rpow rungDepth_pos]

/-- **F — the power reading of `rungDepth` is a crossing reading.** -/
theorem powReading_is_a_crossing_reading : CrossingReading (powReading rungDepth_pos) where
  directed := powReading_directed rungDepth_pos
  reads_the_crossings n x hx := by
    rw [crossings_scale_depth n hx]
    show rungDepth ^ n * depth x = rungDepth ^ (n : ℝ) * depth x
    rw [Real.rpow_natCast]

/-! ## §3 — a reading of pairs -/

/-- **F — a bridge reading of pairs is the product of its two parts.** -/
theorem a_pair_reads_as_the_product (Q : Reading (ℝ × ℝ) ℝ) (a b : ℝ) :
    Q.read (a, b) = Q.read (a, 0) * Q.read (0, b) := by
  rw [← Q.compose]
  congr 1
  ext <;> simp

/-- The **within part** of a bridge reading of pairs: its restriction to the first coordinate. -/
def withinPart (Q : Reading (ℝ × ℝ) ℝ) : Reading ℝ ℝ where
  read a := Q.read (a, 0)
  identity := by simpa using Q.identity
  compose a a' := by
    rw [← Q.compose]
    congr 1
    ext <;> simp

/-- The **crossing part** of a bridge reading of pairs: its restriction to the second coordinate. -/
def crossingPart (Q : Reading (ℝ × ℝ) ℝ) : Reading ℝ ℝ where
  read b := Q.read (0, b)
  identity := by simpa using Q.identity
  compose b b' := by
    rw [← Q.compose]
    congr 1
    ext <;> simp

/-- **F — A READING OF PAIRS IS ITS WITHIN VALUE TIMES THE RUNG POWER.** A bridge reading of pairs whose
crossing part reads the crossings reads `(a, w)` as its reading of `(a, 0)` times `rungDepth ^ w`. -/
theorem the_within_value_times_the_rung_power {Q : Reading (ℝ × ℝ) ℝ}
    (hQ : CrossingReading (crossingPart Q)) (a w : ℝ) :
    Q.read (a, w) = Q.read (a, 0) * rungDepth ^ w := by
  rw [a_pair_reads_as_the_product]
  exact congrArg (Q.read (a, 0) * ·) (a_crossing_reading_is_the_power hQ w)

/-- **F — EVERY WITHIN VALUE IS CARRIED.** For every positive value `c` and every nonzero within advance
`a₀` there is a bridge reading of pairs whose crossing part reads the crossings and whose within value at
`a₀` is `c`. -/
theorem every_within_value_is_carried {c : ℝ} (hc : 0 < c) {a₀ : ℝ} (ha : a₀ ≠ 0) :
    ∃ Q : Reading (ℝ × ℝ) ℝ, Q.read (a₀, 0) = c ∧ CrossingReading (crossingPart Q) := by
  let Q : Reading (ℝ × ℝ) ℝ :=
    { read := fun z => c ^ (z.1 / a₀) * rungDepth ^ z.2
      identity := by simp
      compose := fun z z' => by
        simp only [Prod.fst_add, Prod.snd_add, add_div, Real.rpow_add hc,
          Real.rpow_add rungDepth_pos]
        ring }
  refine ⟨Q, ?_, ?_⟩
  · show c ^ (a₀ / a₀) * rungDepth ^ (0 : ℝ) = c
    rw [div_self ha, Real.rpow_one, Real.rpow_zero, mul_one]
  · exact
    { directed := Or.inr fun a b hab => by
        show c ^ ((0 : ℝ) / a₀) * rungDepth ^ b ≤ c ^ ((0 : ℝ) / a₀) * rungDepth ^ a
        simp only [zero_div, Real.rpow_zero, one_mul]
        exact Real.rpow_le_rpow_of_exponent_ge rungDepth_pos rungDepth_lt_one.le hab
      reads_the_crossings := fun n x hx => by
        show depth (F^[n] x) = c ^ ((0 : ℝ) / a₀) * rungDepth ^ (n : ℝ) * depth x
        rw [zero_div, Real.rpow_zero, one_mul, Real.rpow_natCast, crossings_scale_depth n hx] }

/-! ## §4 — the flow and the crossing -/

/-- **F — THE FLOW IS NO READING.** No bridge reading of the line agrees with the coupling flow on the
positive scales: a reading carries `2` to the square of its value at `1`, while the flow at `2` exceeds
the flow at `1`, which exceeds its own square. -/
theorem the_flow_is_no_reading :
    ¬ ∃ R : Reading ℝ ℝ, ∀ s : ℝ, 0 < s → R.read s = couplingFlow s := by
  rintro ⟨R, hR⟩
  have h2 : R.read 2 = R.read 1 * R.read 1 := by
    rw [← R.compose]; norm_num
  rw [hR 2 two_pos, hR 1 one_pos] at h2
  have hlt : couplingFlow 1 < couplingFlow 2 :=
    couplingFlow_strictMonoOn (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr two_pos) one_lt_two
  have h0 := couplingFlow_pos (s := 1) one_pos
  have h1 := couplingFlow_lt_one (s := 1) one_pos
  nlinarith

/-- **F — NO WITHIN PART OF A READING OF PAIRS IS THE FLOW.** -/
theorem no_within_part_is_the_flow :
    ¬ ∃ Q : Reading (ℝ × ℝ) ℝ, ∀ s : ℝ, 0 < s → Q.read (s, 0) = couplingFlow s :=
  fun ⟨Q, hQ⟩ => the_flow_is_no_reading ⟨withinPart Q, hQ⟩

/-- **F — THE CROSSED VALUE IS NOT THE SCALED VALUE.** For `x ∈ (0, 1)` and `n ≥ 1`, the crossing carries
`x` to `x ^ rungDepth ^ n`, which exceeds `x`, while `x · rungDepth ^ n` is less than `x`. -/
theorem the_crossed_value_is_not_the_scaled_value {x : ℝ} (hx : 0 < x) (hx1 : x < 1) {n : ℕ}
    (hn : 1 ≤ n) : x * rungDepth ^ n < x ∧ x < F^[n] x := by
  have hr0 : 0 < rungDepth ^ n := pow_pos rungDepth_pos n
  have hr1 : rungDepth ^ n < 1 := pow_lt_one₀ rungDepth_pos.le rungDepth_lt_one (by omega)
  refine ⟨by nlinarith, ?_⟩
  rw [F_iterate hx]
  calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
    _ < x ^ (rungDepth ^ n) := Real.rpow_lt_rpow_of_exponent_gt hx hx1 (by exact_mod_cast hr1)

/-! ## §5 — capstone -/

/-- **F (capstone) — the crossing reading is the rung power, and a reading of pairs carries its within
value untouched.**
(i) `n` crossings scale native depth by `rungDepth ^ n`; one crossing scales the depth of `eNative` to
`rungDepth`, the depth one winding of the line carries.
(ii) A crossing reading has unit `rungDepth` and reads every `w` as `rungDepth ^ w`; one exists.
(iii) A bridge reading of pairs whose crossing part reads the crossings reads `(a, w)` as its within value
at `a` times `rungDepth ^ w`; every positive within value at every nonzero `a₀` occurs.
(iv) No bridge reading agrees with the coupling flow on the positive scales, so no within part is the
flow.
(v) On a value in `(0, 1)`, `n ≥ 1` crossings give more than the value, and the depth factor times the
value gives less. -/
theorem the_crossing_reading_is_the_rung_power :
    (∀ (n : ℕ) (x : ℝ), 0 < x → depth (F^[n] x) = rungDepth ^ n * depth x) ∧
    (∀ x : Line, depth (F eNative) = rungDepth ∧ lineDepth (shift x) - lineDepth x = rungDepth) ∧
    (∀ R : Reading ℝ ℝ, CrossingReading R → R.read 1 = rungDepth ∧ ∀ w, R.read w = rungDepth ^ w) ∧
    CrossingReading (powReading rungDepth_pos) ∧
    (∀ Q : Reading (ℝ × ℝ) ℝ, CrossingReading (crossingPart Q) →
      ∀ a w : ℝ, Q.read (a, w) = Q.read (a, 0) * rungDepth ^ w) ∧
    (∀ c a₀ : ℝ, 0 < c → a₀ ≠ 0 →
      ∃ Q : Reading (ℝ × ℝ) ℝ, Q.read (a₀, 0) = c ∧ CrossingReading (crossingPart Q)) ∧
    (¬ ∃ R : Reading ℝ ℝ, ∀ s : ℝ, 0 < s → R.read s = couplingFlow s) ∧
    (¬ ∃ Q : Reading (ℝ × ℝ) ℝ, ∀ s : ℝ, 0 < s → Q.read (s, 0) = couplingFlow s) ∧
    (∀ (x : ℝ) (n : ℕ), 0 < x → x < 1 → 1 ≤ n → x * rungDepth ^ n < x ∧ x < F^[n] x) :=
  ⟨fun n _ hx => crossings_scale_depth n hx, one_crossing_is_one_winding,
   fun _ hR => ⟨the_crossing_unit_is_the_rung_depth hR, a_crossing_reading_is_the_power hR⟩,
   powReading_is_a_crossing_reading,
   fun _ hQ a w => the_within_value_times_the_rung_power hQ a w,
   fun _ _ hc ha => every_within_value_is_carried hc ha,
   the_flow_is_no_reading, no_within_part_is_the_flow,
   fun _ _ hx hx1 hn => the_crossed_value_is_not_the_scaled_value hx hx1 hn⟩

/-! ## Axiom footprint -/

#print axioms crossings_scale_depth
#print axioms the_crossing_unit_is_the_rung_depth
#print axioms a_crossing_reading_is_the_power
#print axioms a_pair_reads_as_the_product
#print axioms the_within_value_times_the_rung_power
#print axioms every_within_value_is_carried
#print axioms the_flow_is_no_reading
#print axioms no_within_part_is_the_flow
#print axioms the_crossed_value_is_not_the_scaled_value
#print axioms the_crossing_reading_is_the_rung_power

end RET.Convergence.TheCoherentValueIsForcedAcrossTheBoundary
