/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheLineIsMeasuredByTheRungsDepth — a stream's cell ratios rise to a value in `[0, 1]` that lies within
  `1/2ⁿ` of its depth-`n` cell; carry partners have one value, so the closed rung is measured, bedrock
  `0` and sink end `1`; placed at its rung count and read by the native depth, a point of the line has
  depth `(rung + value) · rungDepth`; the sink end of rung `n` and the bedrock of rung `n + 1` read
  `(n + 1) · rungDepth`, the shift adds `rungDepth`, and the `j`-th winding adds `j · rungDepth`

## §1 — the value of a stream

`cellRatio a n := cellIndex a n / 2ⁿ` rises with `n` (`cellRatio_mono`), and for every `m`,
`cellRatio a m ≤ (cellIndex a n + 1) / 2ⁿ` (`cellRatio_le_upper`). The value `value a := ⨆ₙ cellRatio a n`
lies in `[cellRatio a n, (cellIndex a n + 1) / 2ⁿ]` at every depth (`value_mem`). The bedrock has value `0`
and the sink end value `1` (`value_bedrock`, `value_sink`).

## §2 — the closed rung is measured

Carry partners have cells at most one apart at every depth
(`TheCarryClosesTheDoublingTower.same_iff_cells_near`), hence one value (`value_eq_of_same`); so the value
is a reading of the closed rung (`pointValue`).

## §3 — the line is measured

`lineDepth` reads a point of the line placed at rung `n` with stream `a` as `(n + value a) · rungDepth`;
joined positions read alike (`TheClosedTowerIsTheLine.indistinct_iff_joined`). It is the native depth
of the radial ruler at `n + value a` (`lineDepth_is_the_radial_depth`, from
`TheDepthReadsAReadingAsCoordinateTimesRate.the_depth_of_the_radial_ruler`). The bedrock of rung `n` reads
`n · rungDepth` and its sink end `(n + 1) · rungDepth` (`lineDepth_bedrock`, `lineDepth_sink`). In normal
form `lineDepth x = ((NF x).1 + pointValue (NF x).2) · rungDepth` (`lineDepth_NF`); the shift adds
`rungDepth` (`lineDepth_shift`) and its `j`-th power adds `j · rungDepth` (`lineDepth_winding`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheLineModuloItsShiftIsTheLoop
import RET.Convergence.TheDepthReadsAReadingAsCoordinateTimesRate

namespace RET.Convergence.TheLineIsMeasuredByTheRungsDepth

open RET.Convergence.TheCarryAndTheGluingAreForced
open RET.Convergence.TheCarryClosesTheDoublingTower
open RET.Convergence.TheClosedTowerIsTheLine
open RET.Convergence.NoClosureOfTheTowerIsTheLast
open RET.Convergence.TheLineModuloItsShiftIsTheLoop
open RET.Convergence.TheHalvingTowersReadTheHalfTurnAndTheRung (rungDepth)
open RET.Convergence.EIsTheScaleOfUnitDepth (depth)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter (scaleAddress)

/-! ## §1 — the value of a stream -/

/-- The depth-`n` cell of a stream, as a fraction of the rung. -/
noncomputable def cellRatio (a : Bits) (n : ℕ) : ℝ := (cellIndex a n : ℝ) / 2 ^ n

theorem cellRatio_le_succ (a : Bits) (n : ℕ) : cellRatio a n ≤ cellRatio a (n + 1) := by
  unfold cellRatio
  rw [cellIndex_succ, pow_succ]
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_le_div_iff₀ h2 (by positivity)]
  push_cast
  have : (0 : ℝ) ≤ ((a n).toNat : ℝ) := by positivity
  nlinarith

theorem cellRatio_mono (a : Bits) : Monotone (cellRatio a) := monotone_nat_of_le_succ (cellRatio_le_succ a)

theorem cellIndex_add_le (a : Bits) (n j : ℕ) :
    cellIndex a (n + j) + 1 ≤ (cellIndex a n + 1) * 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [show n + (j + 1) = (n + j) + 1 by ring, cellIndex_succ, pow_succ]
      have := toNat_le_one (a (n + j))
      nlinarith

theorem cellRatio_le_upper (a : Bits) (n m : ℕ) :
    cellRatio a m ≤ ((cellIndex a n : ℝ) + 1) / 2 ^ n := by
  rcases le_total m n with h | h
  · refine (cellRatio_mono a h).trans ?_
    unfold cellRatio
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have hc := cellIndex_add_le a n j
    unfold cellRatio
    rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add]
    have hc' : (cellIndex a (n + j) : ℝ) + 1 ≤ ((cellIndex a n : ℝ) + 1) * 2 ^ j := by
      exact_mod_cast hc
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    nlinarith

theorem cellRatio_bdd (a : Bits) : BddAbove (Set.range (cellRatio a)) :=
  ⟨((cellIndex a 0 : ℝ) + 1) / 2 ^ 0, by rintro _ ⟨m, rfl⟩; exact cellRatio_le_upper a 0 m⟩

/-- The **value** of a stream: the supremum of its cell ratios. -/
noncomputable def value (a : Bits) : ℝ := ⨆ n, cellRatio a n

/-- **F — the value lies within the depth-`n` cell, at every depth.** -/
theorem value_mem (a : Bits) (n : ℕ) :
    cellRatio a n ≤ value a ∧ value a ≤ ((cellIndex a n : ℝ) + 1) / 2 ^ n :=
  ⟨le_ciSup (cellRatio_bdd a) n, ciSup_le fun m => cellRatio_le_upper a n m⟩

theorem le_of_le_add_pow {x y : ℝ} (c : ℝ) (h : ∀ n : ℕ, x ≤ y + c / 2 ^ n) (hc : 0 ≤ c) : x ≤ y := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < x - y := by linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < (x - y) / (c + 1) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have h1 := h n
  have h2 : c / 2 ^ n ≤ (c + 1) * (1 / 2) ^ n := by
    rw [one_div_pow, ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h3 : (c + 1) * (1 / 2 : ℝ) ^ n < x - y := by
    rw [lt_div_iff₀ (by positivity)] at hn; linarith
  linarith

/-- **F — the bedrock has value `0`.** -/
theorem value_bedrock : value bedrockBits = 0 := by
  apply le_antisymm
  · refine le_of_le_add_pow 1 (fun n => ?_) zero_le_one
    have := (value_mem bedrockBits n).2
    rw [cellIndex_bedrock] at this
    simpa using this
  · have := (value_mem bedrockBits 0).1
    simpa [cellRatio, cellIndex_bedrock] using this

/-- **F — the sink end has value `1`.** -/
theorem value_sink : value sinkBits = 1 := by
  apply le_antisymm
  · have := (value_mem sinkBits 0).2
    simpa [cellIndex] using this
  · refine le_of_le_add_pow 1 (fun n => ?_) zero_le_one
    have h := (value_mem sinkBits n).1
    have hc : (cellIndex sinkBits n : ℝ) + 1 = 2 ^ n := by exact_mod_cast cellIndex_sink n
    unfold cellRatio at h
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    have : (cellIndex sinkBits n : ℝ) / 2 ^ n = 1 - 1 / 2 ^ n := by
      field_simp; linarith
    linarith

/-! ## §2 — the closed rung is measured -/

/-- **F — CARRY PARTNERS HAVE ONE VALUE.** -/
theorem value_eq_of_same {a b : Bits} (h : Same a b) : value a = value b := by
  have hn := (same_iff_cells_near a b).mp h
  have key : ∀ x y : Bits, (∀ k, (cellIndex x k : ℤ) - cellIndex y k ≤ 1) → value x ≤ value y := by
    intro x y hxy
    refine le_of_le_add_pow 2 (fun n => ?_) (by norm_num)
    have h1 := (value_mem x n).2
    have h2 := (value_mem y n).1
    have h3 : (cellIndex x n : ℝ) ≤ cellIndex y n + 1 := by exact_mod_cast (by have := hxy n; omega)
    unfold cellRatio at h2
    have h4 : ((cellIndex x n : ℝ) + 1) / 2 ^ n ≤ (cellIndex y n : ℝ) / 2 ^ n + 2 / 2 ^ n := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  exact le_antisymm (key a b fun k => (hn k).1) (key b a fun k => (hn k).2)

/-- The **value of a point of the closed rung**. -/
noncomputable def pointValue : Point → ℝ :=
  Quotient.lift value fun a b h => value_eq_of_same ((rungIndistinct_iff_same a b).mp h)

theorem pointValue_pt (a : Bits) : pointValue (pt a) = value a := rfl

theorem pointValue_bot : pointValue botP = 0 := value_bedrock

theorem pointValue_top : pointValue topP = 1 := value_sink

/-! ## §3 — the line is measured -/

/-- The **depth of a point of the line**: its rung count plus its value, in rungs of `rungDepth`. -/
noncomputable def lineDepth : Line → ℝ :=
  Quotient.lift (fun x : ℤ × Bits => ((x.1 : ℝ) + value x.2) * rungDepth) fun x y h => by
    rcases (indistinct_iff_joined x y).mp h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · simp only [h1, value_eq_of_same h2]
    · simp only [h1, h2, h3, value_sink, value_bedrock]; push_cast; ring
    · simp only [h1, h2, h3, value_sink, value_bedrock]; push_cast; ring

theorem lineDepth_lpt (x : ℤ × Bits) : lineDepth (lpt x) = ((x.1 : ℝ) + value x.2) * rungDepth := rfl

/-- **F — the line's depth is the native depth of the radial ruler.** -/
theorem lineDepth_is_the_radial_depth (x : ℤ × Bits) :
    lineDepth (lpt x) = depth (scaleAddress ((x.1 : ℝ) + value x.2)) := by
  rw [lineDepth_lpt,
    RET.Convergence.TheDepthReadsAReadingAsCoordinateTimesRate.the_depth_of_the_radial_ruler]

/-- **F — the bedrock of rung `n` reads `n · rungDepth`.** -/
theorem lineDepth_bedrock (n : ℤ) : lineDepth (lpt (n, bedrockBits)) = n * rungDepth := by
  rw [lineDepth_lpt]; simp [value_bedrock]

/-- **F — the sink end of rung `n` reads `(n + 1) · rungDepth`, one rung's depth past its bedrock.** -/
theorem lineDepth_sink (n : ℤ) : lineDepth (lpt (n, sinkBits)) = (n + 1) * rungDepth := by
  rw [lineDepth_lpt]; simp [value_sink]

/-- **F — in normal form the depth is the rung count plus the point's value.** -/
theorem lineDepth_NF (x : Line) : lineDepth x = (((NF x).1 : ℝ) + pointValue (NF x).2.1) * rungDepth := by
  induction x using Quotient.inductionOn with
  | h y =>
      obtain ⟨n, a⟩ := y
      show lineDepth (lpt (n, a)) = (((NF (lpt (n, a))).1 : ℝ) + pointValue (NF (lpt (n, a))).2.1) * rungDepth
      rw [NF_lpt]
      unfold TheClosedTowerIsTheLine.normalize
      by_cases ht : pt a = topP
      · have hs : Same a sinkBits := (pt_eq_iff a sinkBits).mp ht
        rw [ht, glue_of_top, lineDepth_lpt]
        simp only [pointValue_bot, value_eq_of_same hs, value_sink]
        push_cast; ring
      · rw [glue_of_ne ht, lineDepth_lpt, pointValue_pt]

/-- **F — THE SHIFT ADDS ONE RUNG'S DEPTH.** -/
theorem lineDepth_shift (x : Line) : lineDepth (shift x) = lineDepth x + rungDepth := by
  rw [lineDepth_NF, lineDepth_NF, NF_shift]
  push_cast; ring

/-- **F — THE `j`-TH WINDING ADDS `j · rungDepth`.** -/
theorem lineDepth_winding (j : ℤ) (x : Line) :
    lineDepth ((shiftEquiv ^ j) x) = lineDepth x + j * rungDepth := by
  rw [lineDepth_NF, lineDepth_NF, NF_shift_zpow]
  push_cast; ring

/-! ## §4 — capstone -/

/-- **F (capstone) — the line is measured by the rung's depth.**
(i) A stream's value lies within its depth-`n` cell at every depth; the bedrock has value `0` and the
sink end `1`; carry partners have one value.
(ii) A point of the line placed at rung `n` with stream `a` has depth `(n + value a) · rungDepth`, the
native depth of the radial ruler at `n + value a`.
(iii) The bedrock of rung `n` reads `n · rungDepth`, its sink end `(n + 1) · rungDepth`; the shift adds
`rungDepth`, and its `j`-th power adds `j · rungDepth`. -/
theorem the_line_is_measured_by_the_rungs_depth :
    (∀ (a : Bits) (n : ℕ), cellRatio a n ≤ value a ∧ value a ≤ ((cellIndex a n : ℝ) + 1) / 2 ^ n) ∧
    value bedrockBits = 0 ∧ value sinkBits = 1 ∧
    (∀ a b : Bits, Same a b → value a = value b) ∧
    (∀ x : ℤ × Bits, lineDepth (lpt x) = depth (scaleAddress ((x.1 : ℝ) + value x.2))) ∧
    (∀ n : ℤ, lineDepth (lpt (n, bedrockBits)) = n * rungDepth ∧
      lineDepth (lpt (n, sinkBits)) = (n + 1) * rungDepth) ∧
    (∀ x : Line, lineDepth (shift x) = lineDepth x + rungDepth) ∧
    (∀ (j : ℤ) (x : Line), lineDepth ((shiftEquiv ^ j) x) = lineDepth x + j * rungDepth) :=
  ⟨value_mem, value_bedrock, value_sink, fun _ _ h => value_eq_of_same h,
   lineDepth_is_the_radial_depth, fun n => ⟨lineDepth_bedrock n, lineDepth_sink n⟩,
   lineDepth_shift, lineDepth_winding⟩

/-! ## Axiom footprint -/

#print axioms value_mem
#print axioms value_eq_of_same
#print axioms value_sink
#print axioms lineDepth_is_the_radial_depth
#print axioms lineDepth_shift
#print axioms lineDepth_winding
#print axioms the_line_is_measured_by_the_rungs_depth

end RET.Convergence.TheLineIsMeasuredByTheRungsDepth
