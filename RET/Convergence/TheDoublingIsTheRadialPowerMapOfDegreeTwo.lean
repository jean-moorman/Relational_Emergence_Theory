/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheDoublingIsTheRadialPowerMapOfDegreeTwo — the reading of `k` composed advances is the `k`-th power
  of one advance's reading; a closing traversal has at least two legs and two legs close, so the
  power relating a leg to its passage is `2`; consecutive levels of the halving tower are related by
  squaring, as are the carry's consecutive depths; squaring doubles the depth, and a power of a squared
  scale is the doubled power, the exponent being forced to double; the exponent cell's ends are the
  character's real part halved, `¼` where the cell closes at the weld `½`

## §1 — the degree is the legs' count

The reading of `k` composed advances is the `k`-th power of one advance's reading,
`scaleAddress (k · s) = scaleAddress s ^ k` (`the_reading_of_k_advances`, from the group law). A
traversal of the legs closes only at even length, so a closing traversal has at least two legs, and two
legs close (`TheLegsForceTheDoubling.minimal_closing_traversal`, `two_legs_close`); two legs are one
rung (`two_legs_are_one_rung`). So the power relating a leg's reading to its passage's is `2`:
`scaleAddress (½) ^ 2 = scaleAddress 1` (`the_degree_is_the_legs_count`).

## §2 — consecutive levels

On the halving tower the reading at depth `d` is the square of the reading at `d / 2`
(`TheHalfReturnIsTheSquareRootOfTheFullReturn.the_square_root_halves_the_depth`), and the doubled
reading is the square of the reading, `scaleAddress (2 s) = scaleAddress s ^ 2` (`the_doubled_reading`).
On the carry, two steps at depth `k + 1` read at depth `k` are one step there
(`TheCarryAndTheGluingAreForced.next_doubling`).

## §3 — the depth law and the exponent law

Squaring doubles the depth, `depth (x ^ 2) = 2 · depth x` (`EIsTheScaleOfUnitDepth.depth_pow`). For
`x > 0` and real `w`, `(x ^ 2) ^ (−w) = x ^ (−2w)` (`the_squared_scale_reads_at_the_doubled_power`), and
if `(x ^ 2) ^ (−w) = x ^ (−s)` for every `x > 0` then `s = 2w` (`the_exponent_is_forced_to_double`,
through the native depth: `TheDepthReadsAReadingAsCoordinateTimesRate.depth_rpow` at `x = 2`).

## §4 — the cell

The exponent cell's forward end is the character's real part halved, `fwdEnd s = Re s / 2`
(`TheForcedReadingIsACellOnTheExponentRuler.fwdEnd_eq`); the cell closes exactly at `Re s = ½`, and
there its ends are `¼` (`the_closed_cell_is_the_weld_halved`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheLegsForceTheDoubling
import RET.Convergence.TheHalfReturnIsTheSquareRootOfTheFullReturn
import RET.Convergence.TheCarryAndTheGluingAreForced
import RET.Convergence.TheDepthReadsAReadingAsCoordinateTimesRate
import RET.Convergence.TheForcedReadingIsACellOnTheExponentRuler

namespace RET.Convergence.TheDoublingIsTheRadialPowerMapOfDegreeTwo

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (scaleAddress group_law)
open RET.Convergence.EIsTheScaleOfUnitDepth (depth depth_pow depth_one depth_strictMono)
open RET.Convergence.TheDepthReadsAReadingAsCoordinateTimesRate (depth_rpow)
open RET.Convergence.TheLegsForceTheDoubling
  (legSwap minimal_closing_traversal two_legs_close two_legs_are_one_rung)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)
open RET.Convergence.TheForcedReadingIsACellOnTheExponentRuler
  (fwdEnd retEnd fwdEnd_eq retEnd_eq CellCloses the_cell_closes_iff)

/-! ## §1 — the degree is the legs' count -/

/-- **F — the reading of `k` composed advances is the `k`-th power of one advance's reading.** -/
theorem the_reading_of_k_advances (k : ℕ) (s : ℝ) :
    scaleAddress (k * s) = scaleAddress s ^ k := by
  induction k with
  | zero => simp [scaleAddress]
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, group_law, ih, pow_succ]

/-- **F — THE DEGREE IS THE LEGS' COUNT.** A closing traversal has at least two legs, two legs close,
and the reading of the two legs is the square of one leg's: the passage's reading is the leg's squared. -/
theorem the_degree_is_the_legs_count :
    (∀ (k : ℕ), 0 < k → ∀ l : Leg, legSwap^[k] l = l → 2 ≤ k) ∧
    (∀ l : Leg, legSwap^[2] l = l) ∧
    scaleAddress (1 / 2) ^ 2 = scaleAddress 1 := by
  refine ⟨minimal_closing_traversal, two_legs_close, ?_⟩
  rw [← the_reading_of_k_advances]
  norm_num

/-! ## §2 — consecutive levels -/

/-- **F — on the halving tower the reading at depth `d` is the square of the reading at `d / 2`.** -/
theorem consecutive_levels (d : ℝ) : scaleAddress (d / 2) ^ 2 = scaleAddress d :=
  RET.Convergence.TheHalfReturnIsTheSquareRootOfTheFullReturn.the_square_root_halves_the_depth d

/-- **F — the doubled reading is the reading squared.** -/
theorem the_doubled_reading (s : ℝ) : scaleAddress (2 * s) = scaleAddress s ^ 2 := by
  exact_mod_cast the_reading_of_k_advances 2 s

/-- **F (re-exported) — on the carry, two steps one depth down are one step.** -/
theorem the_carry_doubles {k : ℕ} (x : RET.Convergence.TheCarryAndTheGluingAreForced.Stage (k + 1)) :
    RET.Convergence.TheCarryAndTheGluingAreForced.trunc
        (RET.Convergence.TheCarryAndTheGluingAreForced.next
          (RET.Convergence.TheCarryAndTheGluingAreForced.next x)) =
      RET.Convergence.TheCarryAndTheGluingAreForced.next
        (RET.Convergence.TheCarryAndTheGluingAreForced.trunc x) :=
  RET.Convergence.TheCarryAndTheGluingAreForced.next_doubling x

/-! ## §3 — the depth law and the exponent law -/

/-- **F — squaring doubles the depth.** -/
theorem squaring_doubles_the_depth {x : ℝ} (hx : 0 < x) : depth (x ^ 2) = 2 * depth x := by
  have h := depth_pow hx 2
  push_cast at h
  exact h

/-- **F — a power of a squared scale is the doubled power.** -/
theorem the_squared_scale_reads_at_the_doubled_power {x : ℝ} (hx : 0 < x) (w : ℝ) :
    (x ^ 2) ^ (-w) = x ^ (-(2 * w)) := by
  rw [show (x ^ 2 : ℝ) = x ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hx.le]
  ring_nf

/-- **F — THE EXPONENT IS FORCED TO DOUBLE.** If every squared scale read at `w` is the scale read
at `s`, then `s = 2w`; and conversely. -/
theorem the_exponent_is_forced_to_double (w s : ℝ) :
    (∀ x : ℝ, 0 < x → (x ^ 2) ^ (-w) = x ^ (-s)) ↔ s = 2 * w := by
  constructor
  · intro h
    have h2 := h 2 two_pos
    rw [the_squared_scale_reads_at_the_doubled_power two_pos] at h2
    have hd := congrArg depth h2
    rw [depth_rpow two_pos, depth_rpow two_pos] at hd
    have hpos : 0 < depth 2 := by
      have := depth_strictMono one_pos (by norm_num : (1 : ℝ) < 2)
      rwa [depth_one] at this
    have := mul_right_cancel₀ hpos.ne' hd
    linarith
  · rintro rfl x hx
    exact the_squared_scale_reads_at_the_doubled_power hx w

/-! ## §4 — the cell -/

/-- **F — the cell's ends are the character's real part halved and its complement; the cell closes
exactly at `Re s = ½`, and there its ends are `¼`.** -/
theorem the_closed_cell_is_the_weld_halved (s : ℂ) :
    fwdEnd s = s.re / 2 ∧ retEnd s = 1 / 2 - s.re / 2 ∧
    (CellCloses s ↔ s.re = 1 / 2) ∧
    (CellCloses s → fwdEnd s = 1 / 4 ∧ retEnd s = 1 / 4) := by
  refine ⟨fwdEnd_eq s, retEnd_eq s, (the_cell_closes_iff s).2.2, fun hc => ?_⟩
  have hre : s.re = 1 / 2 := ((the_cell_closes_iff s).2.2).mp hc
  rw [fwdEnd_eq, retEnd_eq, hre]
  constructor <;> norm_num

/-! ## §5 — capstone -/

/-- **F (capstone) — the doubling is the radial power map of degree two.**
(i) The reading of `k` composed advances is the `k`-th power of one advance's reading.
(ii) A closing traversal has at least two legs, two legs close, and the passage's reading is the leg's
squared.
(iii) Consecutive levels of the halving tower, and the doubled reading, are related by squaring.
(iv) Squaring doubles the depth; a power of a squared scale is the doubled power, and the exponent is
forced to double.
(v) The cell's forward end is the character's real part halved; at the weld the ends are `¼`. -/
theorem the_doubling_is_the_radial_power_map_of_degree_two :
    (∀ (k : ℕ) (s : ℝ), scaleAddress (k * s) = scaleAddress s ^ k) ∧
    ((∀ (k : ℕ), 0 < k → ∀ l : Leg, legSwap^[k] l = l → 2 ≤ k) ∧
      (∀ l : Leg, legSwap^[2] l = l) ∧ scaleAddress (1 / 2) ^ 2 = scaleAddress 1) ∧
    (∀ d : ℝ, scaleAddress (d / 2) ^ 2 = scaleAddress d) ∧
    (∀ s : ℝ, scaleAddress (2 * s) = scaleAddress s ^ 2) ∧
    (∀ x : ℝ, 0 < x → depth (x ^ 2) = 2 * depth x) ∧
    (∀ w s : ℝ, (∀ x : ℝ, 0 < x → (x ^ 2) ^ (-w) = x ^ (-s)) ↔ s = 2 * w) ∧
    (∀ s : ℂ, fwdEnd s = s.re / 2 ∧ (CellCloses s → fwdEnd s = 1 / 4 ∧ retEnd s = 1 / 4)) :=
  ⟨the_reading_of_k_advances, the_degree_is_the_legs_count, consecutive_levels,
   the_doubled_reading, fun _ hx => squaring_doubles_the_depth hx, the_exponent_is_forced_to_double,
   fun s => ⟨(the_closed_cell_is_the_weld_halved s).1,
     (the_closed_cell_is_the_weld_halved s).2.2.2⟩⟩

/-! ## Axiom footprint -/

#print axioms the_reading_of_k_advances
#print axioms the_degree_is_the_legs_count
#print axioms the_doubled_reading
#print axioms the_carry_doubles
#print axioms squaring_doubles_the_depth
#print axioms the_squared_scale_reads_at_the_doubled_power
#print axioms the_exponent_is_forced_to_double
#print axioms the_closed_cell_is_the_weld_halved
#print axioms the_doubling_is_the_radial_power_map_of_degree_two

end RET.Convergence.TheDoublingIsTheRadialPowerMapOfDegreeTwo
