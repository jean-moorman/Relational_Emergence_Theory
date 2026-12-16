/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheThreeLivesWithinTheRung — within a rung and across rungs are the two outputs of one carry: the
  residue places the four cells on the rung (the whole rung, two half-spans and the weld, so three
  non-reinforcing positions), and the carried count steps one rung per completed passage, the rung's
  sink end being the next rung's bedrock

## Within the rung: the four cells on the ruler

A cell is a relating given by its two end values (`TheTrinaryIsTheMinimalBinaryAtTheTwoEnds`). On the
depth ruler of one rung, an end at Nothing reads the arrow's end — the in-end the source's degree `0`,
the out-end the sink's degree `1` (`MinimalityIsTheArrowsTwoEnds.source_degree`, `sink_degree`) — and
an end within reads the carrier's depth `p`. So each cell spans an interval (`span`).

Reversing a cell exchanges its ends (`rev`), and on the ruler the ends' exchange is `σ ↦ 1 − σ`
(`TheLegsForceTheDoubling.ruler_ends_are_the_arrows_ends`). The two agree at every cell **exactly when
`p = ½`** (`reversal_is_the_ends_exchange_iff_half`). At `p = ½`:

* the ambient cell spans the whole rung `[0, 1]`, and it is the union of the two legs' spans
  (`the_ambient_is_the_whole_rung`);
* the forward leg spans `[0, ½]` and the return leg `[½, 1]`, exchanged by the ends' exchange;
* the bridge cell spans the single point `½`, which is the exchange's fixed locus
  (`the_bridge_composes_at_the_weld`), and it is exactly where the two legs meet (`the_legs_meet_at_the_weld`).

The non-reinforcing cells are the three other than the ambient (`2² − 1`, `positions_card`): two
half-spans and one point. The return's collapse lands at that point (`the_return_lands_on_the_weld`).

## Across rungs: the carried count

A depth `d` splits as `residue 1 d + carried 1 d` with `0 ≤ residue 1 d < 1`
(`the_two_outputs_of_the_rung_carry`): the residue is the position within the rung and the carried
count is the rung. Shifting the depth by whole rungs leaves the position unchanged and moves the rung
count by the same integer (`position_is_the_same_at_every_rung`), so the four cells and their three
non-reinforcing positions are the same at every rung. Every completed passage carries exactly one rung
(`completion_carries_and_rebases`), and the sink end of rung `n` is the source end of rung `n + 1`
(`the_sink_end_is_the_next_bedrock`). On the scale ruler the reading factors as the within-rung reading
times the rung's (`scale_is_position_times_rung`), with rung `n` reading `(φ²)^n` and the rung's ends
and weld reading `1`, `φ`, `φ²`.

## The two counts

The non-reinforcing positions within a rung number `3` (`2² − 1`); the carry steps one rung per
completed passage. At doubling depth `k` the non-reinforcing addresses number `2^k − 1`
(`TrinaryIsTheDepthTwoBitAddress.nonnull_address_count`), so `1, 3, 7`, and `3² ≠ 2³ − 1`
(`powers_of_three_are_not_the_position_counts`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheLegsForceTheDoubling
import RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
import RET.Convergence.SpectralGPNStrongInstantiation
import RET.Convergence.TrinaryIsTheDepthTwoBitAddress
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheThreeLivesWithinTheRung

open RET.Philosophy.PriorityFromInitiality (Source Sink)
open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
  (Cell rev ambientCell sourceCell sinkCell bridgeCell positions_card)
open RET.Convergence.RHConverterFixedPointAssembly (feScale)
open RET.Convergence.SpectralGPNStrongInstantiation (sourceSink_iff_half)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi scaleAddress group_law)
open RET.Neuro.WeldIsCarryNotErasure (residue carried)

/-! ## §1 — the ruler readings of an end -/

/-- **F — the source end of the arrow reads `0` on the ruler.** -/
theorem source_end : ((Fintype.card Source.{0} : ℕ) : ℝ) = 0 := by
  rw [RET.Philosophy.MinimalityIsTheArrowsTwoEnds.source_degree]; norm_num

/-- **F — the sink end reads `1`.** -/
theorem sink_end : ((Fintype.card Sink.{0} : ℕ) : ℝ) = 1 := by
  rw [RET.Philosophy.MinimalityIsTheArrowsTwoEnds.sink_degree]; norm_num

/-- The ruler reading of an **in-end**: at Nothing it is the source's degree; within, the carrier's
depth `p`. -/
noncomputable def inRead (p : ℝ) : Bool → ℝ
  | false => ((Fintype.card Source.{0} : ℕ) : ℝ)
  | true => p

/-- The ruler reading of an **out-end**: at Nothing it is the sink's degree; within, `p`. -/
noncomputable def outRead (p : ℝ) : Bool → ℝ
  | false => ((Fintype.card Sink.{0} : ℕ) : ℝ)
  | true => p

@[simp] theorem inRead_false (p : ℝ) : inRead p false = 0 := source_end
@[simp] theorem inRead_true (p : ℝ) : inRead p true = p := rfl
@[simp] theorem outRead_false (p : ℝ) : outRead p false = 1 := sink_end
@[simp] theorem outRead_true (p : ℝ) : outRead p true = p := rfl

/-- The **span** of a cell on the rung's ruler: from its in-end's reading to its out-end's. -/
def span (p : ℝ) (c : Cell) : Set ℝ := Set.Icc (inRead p c.1) (outRead p c.2)

/-! ## §2 — the reversal is the ends' exchange exactly at `½` -/

/-- **F — the ends' exchange carries an interval to its mirror.** -/
theorem feScale_image_Icc (a b : ℝ) : feScale '' Set.Icc a b = Set.Icc (1 - b) (1 - a) := by
  ext y
  simp only [Set.mem_image, Set.mem_Icc, feScale]
  constructor
  · rintro ⟨x, ⟨h0, h1⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    exact ⟨1 - y, ⟨by linarith, by linarith⟩, by ring⟩

/-- **F — REVERSING A CELL IS THE ENDS' EXCHANGE ON THE RULER EXACTLY WHEN THE CARRIER SITS AT `½`.**
For a carrier at depth `p ≥ 0`, the span of every reversed cell is the exchange's image of its span
if and only if `p = ½`. At the forward leg this is `TheLegsForceTheDoubling.exchange_carries_iff_half`;
at `½` the other three cells follow. -/
theorem reversal_is_the_ends_exchange_iff_half (p : ℝ) (hp : 0 ≤ p) :
    (∀ c : Cell, span p (rev c) = feScale '' span p c) ↔ p = 1 / 2 := by
  constructor
  · intro h
    have hs := h sourceCell
    have hfwd : span p sourceCell = RET.Convergence.TheLegsForceTheDoubling.forwardSpan p := by
      simp [span, sourceCell, RET.Convergence.TheLegsForceTheDoubling.forwardSpan]
    have hret : span p (rev sourceCell) = RET.Convergence.TheLegsForceTheDoubling.returnSpan p := by
      simp [span, rev, sourceCell, RET.Convergence.TheLegsForceTheDoubling.returnSpan]
    rw [hfwd, hret] at hs
    exact (RET.Convergence.TheLegsForceTheDoubling.exchange_carries_iff_half p hp).mp hs.symm
  · rintro rfl ⟨a, b⟩
    cases a <;> cases b <;>
      simp only [span, rev, Prod.swap, inRead_false, inRead_true, outRead_false, outRead_true,
        feScale_image_Icc] <;> norm_num

/-! ## §3 — the four cells at `½` -/

/-- **F — the ambient cell spans the whole rung.** -/
theorem ambient_span : span (1 / 2) ambientCell = Set.Icc 0 1 := by
  simp [span, ambientCell, RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.closureAt]

/-- **F — the forward leg spans the first half.** -/
theorem source_span : span (1 / 2) sourceCell = Set.Icc 0 (1 / 2) := by
  simp [span, sourceCell]

/-- **F — the return leg spans the second half.** -/
theorem sink_span : span (1 / 2) sinkCell = Set.Icc (1 / 2) 1 := by
  simp [span, sinkCell]

/-- **F — the bridge cell spans the single point `½`.** -/
theorem bridge_span : span (1 / 2) bridgeCell = {1 / 2} := by
  simp [span, bridgeCell, RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.closureAt]

/-- **F — THE AMBIENT IS THE WHOLE RUNG**: the union of the two legs' spans. -/
theorem the_ambient_is_the_whole_rung :
    span (1 / 2) ambientCell = span (1 / 2) sourceCell ∪ span (1 / 2) sinkCell := by
  rw [ambient_span, source_span, sink_span, Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]

/-- **F — THE BRIDGE COMPOSES AT THE WELD**: its span is the fixed locus of the ends' exchange. -/
theorem the_bridge_composes_at_the_weld : span (1 / 2) bridgeCell = {σ : ℝ | feScale σ = σ} := by
  rw [bridge_span]
  ext σ
  simp only [Set.mem_singleton_iff, Set.mem_setOf_eq]
  exact (sourceSink_iff_half σ).symm

/-- **F — the two legs meet exactly at the weld.** -/
theorem the_legs_meet_at_the_weld :
    span (1 / 2) sourceCell ∩ span (1 / 2) sinkCell = span (1 / 2) bridgeCell := by
  rw [source_span, sink_span, bridge_span, Set.Icc_inter_Icc]
  norm_num

/-- **F — the ends' exchange swaps the legs and fixes the bridge's point.** -/
theorem the_exchange_swaps_the_legs_and_fixes_the_weld :
    feScale '' span (1 / 2) sourceCell = span (1 / 2) sinkCell ∧
    feScale '' span (1 / 2) sinkCell = span (1 / 2) sourceCell ∧
    feScale (1 / 2) = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [source_span, sink_span, feScale_image_Icc]; norm_num
  · rw [source_span, sink_span, feScale_image_Icc]; norm_num
  · unfold feScale; norm_num

/-- **F (re-exported) — the non-reinforcing cells are three**: the cells other than the ambient. -/
theorem three_non_reinforcing_cells :
    Fintype.card {c : Cell // c ≠ ambientCell} = 2 ^ 2 - 1 := positions_card

/-- **F — the return's collapse lands on the weld**, the bridge's point. -/
theorem the_return_lands_on_the_weld (s : ℂ) : (gccCollapse s).re ∈ span (1 / 2) bridgeCell := by
  rw [bridge_span]
  exact RET.Convergence.GCCSpectralCollapse.gccCollapse_re s

/-- **F — the rung's ends and weld on the scale ruler read `1`, `φ` and `φ²`.** -/
theorem the_rung_reads_one_phi_phiSq :
    scaleAddress 0 = 1 ∧ scaleAddress (1 / 2) = phi ∧ scaleAddress 1 = phi ^ 2 := by
  refine ⟨RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection.scaleAddress_zero',
    RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection.scaleAddress_half, ?_⟩
  have h := (RET.Convergence.TheLegsForceTheDoubling.two_legs_are_one_rung).2.2
  rwa [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at h

/-! ## §4 — across rungs: the carried count -/

/-- **F — THE TWO OUTPUTS OF THE RUNG CARRY.** A depth is its position within the rung plus its rung
count, with the position in `[0, 1)`. -/
theorem the_two_outputs_of_the_rung_carry (d : ℝ) :
    residue 1 d + (carried 1 d : ℝ) = d ∧ 0 ≤ residue 1 d ∧ residue 1 d < 1 := by
  refine ⟨?_, RET.Neuro.WeldIsCarryNotErasure.residue_nonneg one_pos,
    RET.Neuro.WeldIsCarryNotErasure.residue_lt one_pos⟩
  have h := RET.Neuro.WeldIsCarryNotErasure.carry_conserves 1 d
  linarith

/-- **F — the position is the same at every rung.** Shifting the depth by `n` whole rungs leaves the
within-rung position unchanged and moves the rung count by `n`. -/
theorem position_is_the_same_at_every_rung (d : ℝ) (n : ℤ) :
    residue 1 (d + n) = residue 1 d ∧ carried 1 (d + n) = carried 1 d + n := by
  constructor
  · unfold RET.Neuro.WeldIsCarryNotErasure.residue
    simp only [div_one, one_mul, Int.floor_add_intCast]
    push_cast
    ring
  · unfold RET.Neuro.WeldIsCarryNotErasure.carried
    simp only [div_one, Int.floor_add_intCast]

/-- **F (re-exported) — every completed passage carries one rung and rebases.** -/
theorem completion_carries_and_rebases (d : ℝ) :
    carried 1 (d + 1) = carried 1 d + 1 ∧ residue 1 (d + 1) = residue 1 d :=
  ⟨(RET.Convergence.TheLegsForceTheDoubling.completion_carries_and_rebases d).1,
   (RET.Convergence.TheLegsForceTheDoubling.completion_carries_and_rebases d).2.1⟩

/-- **F — THE SINK END OF A RUNG IS THE NEXT RUNG'S BEDROCK.** The depth `n + 1`, the sink end of
rung `n`'s ambient span, has within-rung position `0` — the source end — and rung count `n + 1`, and
its within-rung scale reading is `1`. -/
theorem the_sink_end_is_the_next_bedrock (n : ℤ) :
    residue 1 ((n : ℝ) + 1) = inRead (1 / 2) false ∧
    carried 1 ((n : ℝ) + 1) = n + 1 ∧
    scaleAddress (residue 1 ((n : ℝ) + 1)) = 1 := by
  have hr : residue 1 ((n : ℝ) + 1) = 0 := by
    have h := (position_is_the_same_at_every_rung 0 (n + 1)).1
    push_cast at h
    rw [show (0 : ℝ) + ((n : ℝ) + 1) = (n : ℝ) + 1 by ring] at h
    rw [h]
    unfold RET.Neuro.WeldIsCarryNotErasure.residue
    simp
  have hc : carried 1 ((n : ℝ) + 1) = n + 1 := by
    have h := (position_is_the_same_at_every_rung 0 (n + 1)).2
    push_cast at h
    rw [show (0 : ℝ) + ((n : ℝ) + 1) = (n : ℝ) + 1 by ring] at h
    rw [h]
    unfold RET.Neuro.WeldIsCarryNotErasure.carried
    simp
  refine ⟨by rw [hr, inRead_false], hc, ?_⟩
  rw [hr]
  exact RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection.scaleAddress_zero'

/-- **F — THE SCALE READING IS POSITION TIMES RUNG.** -/
theorem scale_is_position_times_rung (d : ℝ) :
    scaleAddress d = scaleAddress (residue 1 d) * scaleAddress (carried 1 d) := by
  rw [← group_law, (the_two_outputs_of_the_rung_carry d).1]

/-- **F (re-exported) — rung `n` reads `(φ²)^n`.** -/
theorem rung_reads (n : ℕ) : scaleAddress n = (phi ^ 2) ^ n :=
  RET.Convergence.TheLegsForceTheDoubling.rung_n n

/-! ## §5 — the two counts -/

/-- **F — position counts at doubling depth `k` are `2^k − 1`, so `1, 3, 7`; and `3²` is not among
them.** -/
theorem powers_of_three_are_not_the_position_counts :
    (∀ k : ℕ, (Finset.univ.filter (fun f : Fin k → Bool => f ≠ (fun _ => false))).card
      = RET.Convergence.HopfStemFromDoublingDepth.hopfStem k) ∧
    (RET.Convergence.HopfStemFromDoublingDepth.hopfStem 2 = 3 ∧
      RET.Convergence.HopfStemFromDoublingDepth.hopfStem 3 = 7) ∧
    (3 : ℕ) ^ 2 ≠ RET.Convergence.HopfStemFromDoublingDepth.hopfStem 3 := by
  refine ⟨RET.Convergence.TrinaryIsTheDepthTwoBitAddress.nonnull_address_count,
    ⟨RET.Convergence.TrinaryIsTheDepthTwoBitAddress.the_position_cascade.2.1,
     RET.Convergence.TrinaryIsTheDepthTwoBitAddress.the_position_cascade.2.2⟩, ?_⟩
  rw [RET.Convergence.TrinaryIsTheDepthTwoBitAddress.the_position_cascade.2.2]
  decide

/-! ## §6 — capstone -/

/-- **F (capstone) — the three lives within the rung.**

(i) Cell reversal is the ruler's ends' exchange exactly when the carrier sits at `½`.
(ii) There the ambient cell is the whole rung, the union of the two legs' half-spans; the legs are
swapped by the exchange and meet exactly at the bridge's point, which is the exchange's fixed locus;
and the return's collapse lands there. The non-reinforcing cells number `2² − 1`.
(iii) A depth is its within-rung position plus its rung count; the position is the same at every
rung; each completed passage carries one rung; the sink end of a rung is the next rung's bedrock; and
the scale reading is position times rung, with rung `n` reading `(φ²)^n`.
(iv) Position counts at doubling depth `k` are `2^k − 1`, and `3²` is not one of them. -/
theorem the_three_lives_within_the_rung :
    (∀ p : ℝ, 0 ≤ p → ((∀ c : Cell, span p (rev c) = feScale '' span p c) ↔ p = 1 / 2)) ∧
    (span (1 / 2) ambientCell = span (1 / 2) sourceCell ∪ span (1 / 2) sinkCell) ∧
    (span (1 / 2) sourceCell ∩ span (1 / 2) sinkCell = span (1 / 2) bridgeCell) ∧
    (span (1 / 2) bridgeCell = {σ : ℝ | feScale σ = σ}) ∧
    (∀ s : ℂ, (gccCollapse s).re ∈ span (1 / 2) bridgeCell) ∧
    (Fintype.card {c : Cell // c ≠ ambientCell} = 2 ^ 2 - 1) ∧
    (∀ d : ℝ, residue 1 d + (carried 1 d : ℝ) = d ∧ 0 ≤ residue 1 d ∧ residue 1 d < 1) ∧
    (∀ (d : ℝ) (n : ℤ), residue 1 (d + n) = residue 1 d ∧ carried 1 (d + n) = carried 1 d + n) ∧
    (∀ n : ℤ, residue 1 ((n : ℝ) + 1) = inRead (1 / 2) false ∧
      carried 1 ((n : ℝ) + 1) = n + 1) ∧
    (∀ d : ℝ, scaleAddress d = scaleAddress (residue 1 d) * scaleAddress (carried 1 d)) ∧
    (∀ n : ℕ, scaleAddress n = (phi ^ 2) ^ n) ∧
    ((3 : ℕ) ^ 2 ≠ RET.Convergence.HopfStemFromDoublingDepth.hopfStem 3) :=
  ⟨reversal_is_the_ends_exchange_iff_half,
   the_ambient_is_the_whole_rung,
   the_legs_meet_at_the_weld,
   the_bridge_composes_at_the_weld,
   the_return_lands_on_the_weld,
   three_non_reinforcing_cells,
   the_two_outputs_of_the_rung_carry,
   position_is_the_same_at_every_rung,
   fun n => ⟨(the_sink_end_is_the_next_bedrock n).1, (the_sink_end_is_the_next_bedrock n).2.1⟩,
   scale_is_position_times_rung,
   rung_reads,
   powers_of_three_are_not_the_position_counts.2.2⟩

/-! ## Axiom footprint -/

#print axioms reversal_is_the_ends_exchange_iff_half
#print axioms the_ambient_is_the_whole_rung
#print axioms the_bridge_composes_at_the_weld
#print axioms the_legs_meet_at_the_weld
#print axioms the_exchange_swaps_the_legs_and_fixes_the_weld
#print axioms the_return_lands_on_the_weld
#print axioms the_rung_reads_one_phi_phiSq
#print axioms the_two_outputs_of_the_rung_carry
#print axioms position_is_the_same_at_every_rung
#print axioms the_sink_end_is_the_next_bedrock
#print axioms scale_is_position_times_rung
#print axioms powers_of_three_are_not_the_position_counts
#print axioms the_three_lives_within_the_rung

end RET.Convergence.TheThreeLivesWithinTheRung
