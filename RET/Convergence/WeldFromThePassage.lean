/-
Copyright (c) 2026 RET program. GPL-3.0.

# WeldFromThePassage — the weld theorem from the passage, with no hypothesis and with no
  statement about ζ: everything the
  passage deposits at Nothing's sink has its source and sink roles reconciled, on the ruler and on the
  circle; every distinction on it is the passage count's; and each passage closes where its return
  undoes its forward advance, in four presentations of one depth

The carrier is `TheSinksDistinctionsAreTheGenerators.SinkContent`: what the return of each passage,
iterated from the bedrock, deposits, read from its own rung. Nothing about it is supplied by a hypothesis
or by a structure's field.

## §1 — every content at the sink is reconciled, on both registers

Every content at the sink has its within-rung coordinate fixed by the ends' exchange, so by
`SpectralGPNStrongInstantiation.sourceSink_iff_half` that coordinate is `½`; and its phase is fixed by the
circle's reversal, the ends' exchange descended to the circle, without being the bedrock's image
(`every_content_at_the_sink_is_reconciled`).

## §2 — capstone

`the_weld_from_the_passage` takes no premise. It states: every content at the sink is reconciled on the
ruler (fixed by the ends' exchange, at `½`) and on the circle (fixed by the reversal, at the half-turn);
each passage's deposit lands at the depth ruler's, the cells', the scale ruler's and the circle's locus;
GPN-strong at the source; the content is exactly the passage count, inhabited and carrying distinctions,
and every distinguishing structure on it agrees with exactly one on the passage count; over every
passage, on one depth, the phase returns to its value, the depth advances one whole turn unseen by the
circle, the carried count advances by `1` and the scale reading is multiplied by `φ²`; the phase is the
within-rung residue read on the circle, and the ends' exchange descends to the circle's reversal; the two
registers close at the same points; and the carry erases nothing.

No domain term occurs in any statement. 0-sorry, no `native_decide`.

RH is open: nothing here mentions ζ, and the step from ζ's zeros to the weld is equivalent to RH
(`RETContentBridges.convergence_iff_RH`) and unproved.
-/

import RET.Convergence.TheSinksDistinctionsAreTheGenerators
import RET.Convergence.WeldTheorem
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.WeldFromThePassage

open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped
  (DistinguishingStructure Privation Predication GPNStrong_typed)
open RET.Convergence.RotationFlowEigenvalue (PhaseCircle)
open RET.Convergence.PhaseCircleDoubleCoverSqrt (half)
open RET.Convergence.RHConverterFixedPointAssembly (feScale)
open RET.Convergence.SpectralGPNStrongInstantiation (sourceSink_iff_half)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi scaleAddress)
open RET.Neuro.WeldIsCarryNotErasure (residue carried)
open RET.Convergence.ThePassageCountIsTheReturnCount (depth)
open RET.Convergence.TheLandingsAreThePassageCount
  (phase phase_is_the_residue_on_the_circle the_exchange_descends_to_the_circle
   the_circles_reversal_fixes)
open RET.Convergence.TheReturnUndoesTheForwardAdvance
  (one_passage_four_presentations the_registers_close_together nothing_is_erased)
open RET.Convergence.TheSinksDistinctionsAreTheGenerators
  (SinkContent ofPassages ofPassages_injective ofPassages_surjective the_sink_is_inhabited
   the_sink_carries_distinctions every_distinction_at_the_sink_is_the_generators
   every_deposit_is_fixed_by_the_exchange the_deposit_lands_at_each_presentations_locus)
open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds (bridgeCell)
open RET.Convergence.TheThreeLivesWithinTheRung (span)

/-! ## §1 — every content at the sink is reconciled, on both registers -/

/-- **F — EVERY CONTENT AT THE SINK IS RECONCILED, ON BOTH REGISTERS.** Its within-rung coordinate is
fixed by the ends' exchange, hence is `½`; its phase is fixed by the circle's reversal and is not the
bedrock's image. -/
theorem every_content_at_the_sink_is_reconciled (x : SinkContent) :
    (feScale x.pos = x.pos ∧ x.pos = 1 / 2) ∧ (-x.ph = x.ph ∧ x.ph ≠ 0) := by
  obtain ⟨hfix, -, hph⟩ := every_deposit_is_fixed_by_the_exchange x
  refine ⟨⟨hfix, (sourceSink_iff_half x.pos).mp hfix⟩, ?_, ?_⟩
  · exact (the_circles_reversal_fixes x.ph).mpr (Or.inr hph)
  · rw [hph]; exact RET.Convergence.PhaseCircleDoubleCoverSqrt.half_ne_zero

/-! ## §2 — capstone -/

/-- **F (capstone) — THE WELD THEOREM FROM THE PASSAGE, WITH NO HYPOTHESIS AND WITH NO STATEMENT ABOUT ζ.**

(i) Every content the passage deposits at Nothing's sink is reconciled on the ruler — fixed by the ends'
exchange, at `½` — and on the circle — fixed by the reversal, and not the bedrock's image.
(ii) Each passage's deposit lands at the depth ruler's locus `½`, the cells' within closure, the scale
ruler's `φ`, and the circle's half-turn.
(iii) GPN-strong at the source: under Privation and Predication a carrier bears no distinguishing
structure.
(iv) The content at the sink is exactly the passage count: inhabited, carrying distinctions, and every
distinguishing structure on it agrees with exactly one on the passage count.
(v) Over every passage, on one depth: the phase returns to its value, the depth advances one whole turn
unseen by the circle, the carried count advances by `1`, and the scale reading is multiplied by `φ²`.
(vi) The phase is the within-rung residue read on the circle, and the ends' exchange descends to the
circle's reversal, which fixes exactly `0` and the half-turn.
(vii) Along the traversal the two registers close at the same points.
(viii) The carry erases nothing. -/
theorem the_weld_from_the_passage :
    (∀ x : SinkContent, (feScale x.pos = x.pos ∧ x.pos = 1 / 2) ∧ (-x.ph = x.ph ∧ x.ph ≠ 0)) ∧
    (∀ n : ℕ,
      (residue 1 (depth (2 * n + 1)) = 1 / 2 ∧
        feScale (residue 1 (depth (2 * n + 1))) = residue 1 (depth (2 * n + 1))) ∧
      span (1 / 2) bridgeCell = {residue 1 (depth (2 * n + 1))} ∧
      scaleAddress (residue 1 (depth (2 * n + 1))) = phi ∧
      (phase (2 * n + 1) = half ∧ -phase (2 * n + 1) = phase (2 * n + 1) ∧ phase (2 * n + 1) ≠ 0)) ∧
    (∀ (β : Type), Privation β → Predication β → ¬ Nonempty (DistinguishingStructure β)) ∧
    (Function.Bijective ofPassages ∧ Nonempty SinkContent ∧
      Nonempty (DistinguishingStructure SinkContent) ∧
      ∀ ds : DistinguishingStructure SinkContent,
        ∃! dc : DistinguishingStructure ℕ, ∀ n : ℕ, ds.predicate (ofPassages n) ↔ dc.predicate n) ∧
    (∀ n : ℕ, phase (2 * (n + 1)) = phase (2 * n) ∧
      (depth (2 * (n + 1)) = depth (2 * n) + 1 ∧
        ((depth (2 * (n + 1)) : ℝ) : PhaseCircle) = ((depth (2 * n) : ℝ) : PhaseCircle)) ∧
      carried 1 (depth (2 * (n + 1))) = carried 1 (depth (2 * n)) + 1 ∧
      scaleAddress (depth (2 * (n + 1))) = scaleAddress (depth (2 * n)) * phi ^ 2) ∧
    ((∀ k : ℕ, phase k = ((residue 1 (depth k) : ℝ) : PhaseCircle)) ∧
      (∀ σ : ℝ, ((feScale σ : ℝ) : PhaseCircle) = -((σ : ℝ) : PhaseCircle)) ∧
      (∀ z : PhaseCircle, -z = z ↔ z = 0 ∨ z = half)) ∧
    (∀ k : ℕ, phase k = 0 ↔ residue 1 (depth k) = 0) ∧
    (∀ k : ℕ, residue 1 (depth k) + (carried 1 (depth k) : ℝ) = depth k) :=
  ⟨every_content_at_the_sink_is_reconciled,
   the_deposit_lands_at_each_presentations_locus,
   fun β priv pred => GPNStrong_typed β priv pred,
   ⟨⟨ofPassages_injective, ofPassages_surjective⟩, the_sink_is_inhabited,
     the_sink_carries_distinctions, every_distinction_at_the_sink_is_the_generators⟩,
   one_passage_four_presentations,
   ⟨phase_is_the_residue_on_the_circle, the_exchange_descends_to_the_circle,
     the_circles_reversal_fixes⟩,
   the_registers_close_together,
   fun k => (nothing_is_erased k).1⟩

/-! ## Axiom footprint -/

#print axioms every_content_at_the_sink_is_reconciled
#print axioms the_weld_from_the_passage

end RET.Convergence.WeldFromThePassage
