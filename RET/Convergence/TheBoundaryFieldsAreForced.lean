/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheBoundaryFieldsAreForced — a directed bridge reading whose unit is the depth of one crossing of the
  unit-depth bedrock reads every number of crossings; a map of pairs that reads every finite composite
  of advances as the product of their readings is a bridge reading; so a coherent map of pairs whose
  crossing part's unit is one crossing reads `(a, w)` as its within value at `a` times `rungDepth ^ w`

## §1 — the unit is one crossing

`UnitIsOneCrossing R`: `R` is a directed bridge reading of the exponent coordinate and its unit is the
depth to which some presentation change carries the unit-depth bedrock `eNative` to a leg's generator
stretch (`TheBedrockAndTheReturnPresentOneClosure.IsPresentationChange`). That stretch is `φ²` or `(φ²)⁻¹`
(`stretch_iff_pair`), of depth `±rungDepth`; a reading's unit is positive, so `R 1 = rungDepth`
(`unit_is_the_rung_depth`), `R n = rungDepth ^ n` for every natural `n` (`reads_natural_multiples`), and
`R` reads the crossings (`unit_is_one_crossing_reads_the_crossings`): it is a
`TheCoherentValueIsForcedAcrossTheBoundary.CrossingReading`.

## §2 — coherence is a bridge reading

`Coherent Q`: `Q` reads every finite composite of pairs as the product of the readings. Then `Q 0 = 1`
and `Q (z + w) = Q z · Q w` (`coherent_identity`, `coherent_compose`), so `Q` is a bridge reading
(`coherentReading`); conversely every bridge reading of pairs is coherent
(`BridgeCompositionIsProduct.read_sum`, `bridge_readings_are_coherent`).

## §3 — the within value and the crossing

If `Q` is coherent and its crossing part's unit is one crossing, then `Q (a, w) = Q (a, 0) · rungDepth ^ w`
for every `a` and `w` (`coherent_map_within_value_times_the_rung_power`, from
`TheCoherentValueIsForcedAcrossTheBoundary.the_within_value_times_the_rung_power`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheCoherentValueIsForcedAcrossTheBoundary
import RET.Convergence.TheBedrockAndTheReturnPresentOneClosure

namespace RET.Convergence.TheBoundaryFieldsAreForced

open RET.Convergence.TheCoherentValueIsForcedAcrossTheBoundary
  (CrossingReading crossingPart the_within_value_times_the_rung_power crossings_scale_depth)
open RET.Convergence.TheBedrockAndTheReturnPresentOneClosure (IsPresentationChange)
open RET.Convergence.TheHalvingTowersReadTheHalfTurnAndTheRung (rungDepth)
open RET.Convergence.EIsTheScaleOfUnitDepth (depth eNative depth_phi_sq_is_the_rung_depth)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (Reading read_sum)

/-! ## §1 — the unit is one crossing -/

/-- A reading whose **unit is one crossing**: directed, with unit the depth to which some presentation
change carries the unit-depth bedrock `eNative` to a leg's generator stretch. -/
structure UnitIsOneCrossing (R : Reading ℝ ℝ) : Prop where
  directed : Monotone R.read ∨ Antitone R.read
  one_crossing : ∃ G : ℝ → ℝ, IsPresentationChange G ∧ R.read 1 = depth (G eNative)

/-- **F — its unit is the rung's depth.** -/
theorem unit_is_the_rung_depth {R : Reading ℝ ℝ} (hR : UnitIsOneCrossing R) : R.read 1 = rungDepth := by
  obtain ⟨G, hG, h⟩ := hR.one_crossing
  have hpos := RET.Convergence.TheDepthReadsAReadingAsCoordinateTimesRate.reading_pos R 1
  have hr : depth (RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi ^ 2) = rungDepth :=
    depth_phi_sq_is_the_rung_depth.1
  rcases RET.Convergence.TheBedrockAndTheReturnPresentOneClosure.stretch_iff_pair.mp hG.carries_the_closure with hc | hc
  · rw [h, hc, hr]
  · have hp2 : (0 : ℝ) < RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi ^ 2 := by
      have := RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.one_lt_phi; positivity
    rw [h, hc, RET.Convergence.TheDepthReadsAReadingAsCoordinateTimesRate.depth_inv hp2, hr] at hpos
    linarith [RET.Convergence.TheHalvingTowersReadTheHalfTurnAndTheRung.rungDepth_pos]

/-- **F — a bridge reading reads natural multiples of the unit as powers.** -/
theorem reads_natural_multiples (R : Reading ℝ ℝ) (n : ℕ) : R.read n = R.read 1 ^ n := by
  induction n with
  | zero => simpa using R.identity
  | succ n ih => rw [Nat.cast_succ, R.compose, ih, pow_succ]

/-- **F — A READING WHOSE UNIT IS ONE CROSSING READS THE CROSSINGS.** -/
theorem unit_is_one_crossing_reads_the_crossings {R : Reading ℝ ℝ} (hR : UnitIsOneCrossing R) :
    CrossingReading R where
  directed := hR.directed
  reads_the_crossings n x hx := by
    rw [crossings_scale_depth n hx, reads_natural_multiples, unit_is_the_rung_depth hR]

/-! ## §2 — coherence is a bridge reading -/

/-- A map of pairs is **coherent** when it reads every finite composite of advances as the product of
their readings. -/
def Coherent (Q : ℝ × ℝ → ℝ) : Prop :=
  ∀ (ι : Type) (s : Finset ι) (d : ι → ℝ × ℝ), Q (∑ k ∈ s, d k) = ∏ k ∈ s, Q (d k)

/-- **F — a coherent map reads the empty composite as the unit.** -/
theorem coherent_identity {Q : ℝ × ℝ → ℝ} (h : Coherent Q) : Q 0 = 1 := by
  simpa using h PEmpty ∅ PEmpty.elim

/-- **F — a coherent map reads a composite of two as the product.** -/
theorem coherent_compose {Q : ℝ × ℝ → ℝ} (h : Coherent Q) (z w : ℝ × ℝ) : Q (z + w) = Q z * Q w := by
  have := h Bool Finset.univ (fun b => if b then z else w)
  simpa [Fintype.sum_bool, Fintype.prod_bool] using this

/-- A coherent map, as a bridge reading. -/
def coherentReading {Q : ℝ × ℝ → ℝ} (h : Coherent Q) : Reading (ℝ × ℝ) ℝ :=
  ⟨Q, coherent_identity h, coherent_compose h⟩

/-- **F — and every bridge reading of pairs is coherent.** -/
theorem bridge_readings_are_coherent (Q : Reading (ℝ × ℝ) ℝ) : Coherent Q.read :=
  fun _ s d => read_sum Q s d

/-! ## §3 — the within value and the crossing -/

/-- **F — A COHERENT MAP WHOSE CROSSING UNIT IS ONE CROSSING READS `(a, w)` AS ITS WITHIN VALUE TIMES
`rungDepth ^ w`.** -/
theorem coherent_map_within_value_times_the_rung_power {Q : ℝ × ℝ → ℝ} (h : Coherent Q)
    (hu : UnitIsOneCrossing (crossingPart (coherentReading h))) (a w : ℝ) :
    Q (a, w) = Q (a, 0) * rungDepth ^ w :=
  the_within_value_times_the_rung_power (Q := coherentReading h)
    (unit_is_one_crossing_reads_the_crossings hu) a w

/-! ## §4 — capstone -/

/-- **F (capstone) — the boundary fields are forced.** A directed bridge reading whose unit is one
crossing has unit `rungDepth` and reads the crossings; coherence of a map of pairs is the same as being
a bridge reading; and a coherent map whose crossing unit is one crossing reads `(a, w)` as its within
value at `a` times `rungDepth ^ w`. -/
theorem the_boundary_fields_are_forced :
    (∀ R : Reading ℝ ℝ, UnitIsOneCrossing R → R.read 1 = rungDepth ∧ CrossingReading R) ∧
    (∀ Q : ℝ × ℝ → ℝ, Coherent Q → Q 0 = 1 ∧ ∀ z w, Q (z + w) = Q z * Q w) ∧
    (∀ Q : Reading (ℝ × ℝ) ℝ, Coherent Q.read) ∧
    (∀ (Q : ℝ × ℝ → ℝ) (h : Coherent Q),
      UnitIsOneCrossing (crossingPart (coherentReading h)) →
      ∀ a w : ℝ, Q (a, w) = Q (a, 0) * rungDepth ^ w) :=
  ⟨fun _ hR => ⟨unit_is_the_rung_depth hR, unit_is_one_crossing_reads_the_crossings hR⟩,
   fun _ h => ⟨coherent_identity h, coherent_compose h⟩, bridge_readings_are_coherent,
   fun _ h hu a w => coherent_map_within_value_times_the_rung_power h hu a w⟩

/-! ## Axiom footprint -/

#print axioms unit_is_the_rung_depth
#print axioms unit_is_one_crossing_reads_the_crossings
#print axioms coherent_compose
#print axioms coherent_map_within_value_times_the_rung_power
#print axioms the_boundary_fields_are_forced

end RET.Convergence.TheBoundaryFieldsAreForced
