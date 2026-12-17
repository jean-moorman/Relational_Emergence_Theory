/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheTotalsZeroIsTheClosure — zero is the closed return's degree and its cell is a closure; a closure
  located within the rung is the bridge cell, spanning the weld; a single leg does not close; and the
  return at a node, depositing into the inhabited ambient with nothing destroyed, identifies only what
  was already one — so the node is fixed by the ends' exchange

## §1 — zero is the closure's degree

A relating's degree counts `+1` for an out-end within and `−1` for an in-end within
(`TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.cellDegree`). A cell has degree `0` exactly when reversal
fixes it (`rev_fixed_iff_degree_zero`), and the cells reversal fixes are the two closures, Nothing's
arrow and the within closure (`rev_fixes_the_two_closures`). Both closures carry the degree the return
loop's closure carries (`zero_is_the_closures_degree`). The two legs carry `±1` and are not closures
(`a_leg_does_not_close`), and a traversal of the legs closes only at even length
(`TheLegsForceTheDoubling.traversal_closes_iff_even`).

## §2 — a closure located within the rung is the bridge cell, spanning the weld

A closure with an end within the rung is the within closure (`the_closure_within_is_the_bridge_cell`).
On the rung's ruler, cell reversal is the ends' exchange exactly at `½`
(`TheThreeLivesWithinTheRung.reversal_is_the_ends_exchange_iff_half`), the bridge cell spans `{½}`, and the
two legs meet exactly there (`the_closure_within_spans_the_weld`).

## §3 — the return at a content, and the inhabited ambient as its sink

A content's **presentations** are itself and its ends-exchange partner (`Pres`). The return's face
identifies them (`the_return_identifies_the_presentations`, from `gccCollapse_invariant`). The ambient is
the arrow's inhabited sink, a subsingleton (`the_ambient_is_inhabited_and_undifferentiated`), and the
return leg into it is the unique map (`TheTwoLegsAreTheMinimalBinary.return_leg_is_automatic`).

`ReturnsIntoTheAmbient s` says the return at `s` destroys nothing with the ambient as its only sink: the
presentation is recovered from the return's value together with the return leg into the ambient.

  > **`returning_into_the_ambient_fixes_the_content`** — then `zUnifier s = s`, so `Re s = ½`, the
  > content self-relates and the return's face fixes it.

Conversely a content on the weld returns into the ambient (`on_the_weld_the_return_destroys_nothing`),
and off the weld every sink of the return carries a distinguishing structure
(`off_the_weld_the_return_needs_a_distinguishing_sink`).

## §4 — the total's nodes

`totalNode s`: off the arrow's ends, the spectral pole's reading of the covers' trace vanishes at `s`. If
the return at every node returns into the ambient (`TheReturnAtTheNodesReturnsIntoTheAmbient`), every node
is fixed by the ends' exchange, is on the weld, self-relates, and its exponent `s/2` is a pure winding
times the exchange-neutral weight (`the_nodes_are_closures`). The statement and its conclusion are
equivalent (`returning_into_the_ambient_iff_the_weld`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheThreeLivesWithinTheRung
import RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
import RET.Convergence.ReturnFaceIsTheSymmetrization
import RET.Convergence.TheSpectralPoleReadingIsUnique
import RET.Convergence.TheSpectralPoleReadsOnTheWeld
import RET.Neuro.PlasticRegisterIsForced
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheTotalsZeroIsTheClosure

open Complex
open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
  (Cell rev cellDegree ambientCell sourceCell sinkCell bridgeCell closureAt rev_fixed_iff_degree_zero
   rev_fixes_the_two_closures)
open RET.Convergence.TheThreeLivesWithinTheRung (span bridge_span the_legs_meet_at_the_weld)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier zUnifier_fixed_locus)
open RET.Convergence.ReturnFaceIsTheSymmetrization (gccCollapse_invariant Weld)
open RET.Convergence.WeldTheorem (SelfRelates selfRelates_iff_onWeld)
open RET.Philosophy.PriorityFromInitiality (Sink terminalMap sinkPoint sink_subsingleton)
open RET.Neuro.PlasticRegisterIsForced
  (sink_subsingleton_forces_injective lossy_sink_carries_a_distinguishing_structure)
open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped (DistinguishingStructure)

/-! ## §1 — zero is the closure's degree -/

/-- **F — a cell has degree zero exactly when it is one of the two closures.** -/
theorem zero_is_the_closures_degree (c : Cell) :
    cellDegree c = 0 ↔ (c = ambientCell ∨ c = bridgeCell) := by
  rw [← rev_fixed_iff_degree_zero, rev_fixes_the_two_closures]

/-- **F — a leg does not close**: the forward leg has degree `1`, the return leg `−1`, and reversal
moves both. -/
theorem a_leg_does_not_close :
    cellDegree sourceCell = 1 ∧ cellDegree sinkCell = -1 ∧
    rev sourceCell ≠ sourceCell ∧ rev sinkCell ≠ sinkCell := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- **F (re-exported) — a traversal of the legs closes only at even length.** -/
theorem traversal_closes_only_at_even (k : ℕ) (l : RET.Philosophy.TheTwoLegsAreTheMinimalBinary.Leg) :
    RET.Convergence.TheLegsForceTheDoubling.legSwap^[k] l = l ↔ Even k :=
  RET.Convergence.TheLegsForceTheDoubling.traversal_closes_iff_even k l

/-! ## §2 — a closure located within the rung is the bridge cell, spanning the weld -/

/-- **F — A CLOSURE WITH AN END WITHIN THE RUNG IS THE WITHIN CLOSURE.** -/
theorem the_closure_within_is_the_bridge_cell (c : Cell) (hc : cellDegree c = 0)
    (hw : c.1 = true ∨ c.2 = true) : c = bridgeCell := by
  rcases (zero_is_the_closures_degree c).mp hc with h | h
  · subst h; simp [ambientCell, closureAt] at hw
  · exact h

/-- **F — and it spans exactly the weld, where the two legs meet.** -/
theorem the_closure_within_spans_the_weld :
    span (1 / 2) bridgeCell = {1 / 2} ∧
    span (1 / 2) sourceCell ∩ span (1 / 2) sinkCell = span (1 / 2) bridgeCell :=
  ⟨bridge_span, the_legs_meet_at_the_weld⟩

/-- **F (re-exported) — cell reversal is the ends' exchange exactly at `½`.** -/
theorem reversal_is_the_exchange_at_the_weld (p : ℝ) (hp : 0 ≤ p) :
    (∀ c : Cell, span p (rev c) =
      RET.Convergence.RHConverterFixedPointAssembly.feScale '' span p c) ↔ p = 1 / 2 :=
  RET.Convergence.TheThreeLivesWithinTheRung.reversal_is_the_ends_exchange_iff_half p hp

/-! ## §3 — the return at a content, and the inhabited ambient as its sink -/

/-- A content's **presentations**: itself and its ends-exchange partner. -/
def Pres (s : ℂ) : Type := {z : ℂ // z = s ∨ z = zUnifier s}

/-- The presentation `s` itself. -/
def here (s : ℂ) : Pres s := ⟨s, Or.inl rfl⟩

/-- The partner presentation. -/
def partner (s : ℂ) : Pres s := ⟨zUnifier s, Or.inr rfl⟩

/-- The **return at a content**: its face, read on the content's presentations. -/
noncomputable def returnAt (s : ℂ) (z : Pres s) : ℂ := gccCollapse z.1

/-- **F — the return identifies the two presentations.** -/
theorem the_return_identifies_the_presentations (s : ℂ) :
    returnAt s (partner s) = returnAt s (here s) :=
  gccCollapse_invariant s

/-- **F — the ambient is the arrow's inhabited sink, and it bears no distinction.** -/
theorem the_ambient_is_inhabited_and_undifferentiated :
    Nonempty Sink.{0} ∧ Subsingleton Sink.{0} ∧ ¬ Nonempty (DistinguishingStructure Sink.{0}) :=
  ⟨⟨sinkPoint⟩, sink_subsingleton,
   RET.Philosophy.Q3SelfRelation.Q3_no_DistinguishingStructure_under_undetermined⟩

/-- **The return at `s` returns into the ambient**: with the return leg into the arrow's sink as its
only sink, the presentation is recovered from the return's value — nothing is destroyed. -/
def ReturnsIntoTheAmbient (s : ℂ) : Prop :=
  ∃ r : ℂ → Sink.{0} → Pres s, ∀ z : Pres s, r (returnAt s z) (terminalMap (Pres s) z) = z

/-- The return's sink at the ambient, as a `PlasticRegisterIsForced.Sink`. -/
noncomputable def ambientSink {s : ℂ} (h : ReturnsIntoTheAmbient s) :
    RET.Neuro.PlasticRegisterIsForced.Sink (returnAt s) where
  Carrier := Sink.{0}
  send := terminalMap (Pres s)
  recover := h.choose
  recovers := h.choose_spec

/-- **F — RETURNING INTO THE AMBIENT FIXES THE CONTENT.** The ambient bears no distinction, so a return
that destroys nothing with it as sink is injective on the presentations; the two presentations are
identified, hence equal. -/
theorem returning_into_the_ambient_fixes_the_content {s : ℂ} (h : ReturnsIntoTheAmbient s) :
    zUnifier s = s := by
  have hinj := sink_subsingleton_forces_injective (ambientSink h) (by
    show Subsingleton Sink.{0}; infer_instance)
  have := hinj (the_return_identifies_the_presentations s)
  exact congrArg Subtype.val this

/-- **F — so the content is on the weld, self-relates, and the return's face fixes it.** -/
theorem returning_into_the_ambient_is_the_weld {s : ℂ} (h : ReturnsIntoTheAmbient s) :
    s.re = 1 / 2 ∧ SelfRelates s ∧ gccCollapse s = s := by
  have hre := (zUnifier_fixed_locus s).mp (returning_into_the_ambient_fixes_the_content h)
  refine ⟨hre, (selfRelates_iff_onWeld s).mpr hre, ?_⟩
  apply Complex.ext <;> simp [gccCollapse, hre]

/-- **F — on the weld the return destroys nothing into the ambient.** -/
theorem on_the_weld_the_return_destroys_nothing {s : ℂ} (h : s.re = 1 / 2) :
    ReturnsIntoTheAmbient s := by
  have hz : zUnifier s = s := (zUnifier_fixed_locus s).mpr h
  refine ⟨fun _ _ => here s, fun z => ?_⟩
  apply Subtype.ext
  show s = z.1
  rcases z.2 with h1 | h1
  · exact h1.symm
  · rw [h1, hz]

/-- **F — OFF THE WELD EVERY SINK OF THE RETURN CARRIES A DISTINGUISHING STRUCTURE.** The return
identifies two distinct presentations, so whatever recovers them must distinguish. -/
theorem off_the_weld_the_return_needs_a_distinguishing_sink {s : ℂ} (h : s.re ≠ 1 / 2)
    (E : RET.Neuro.PlasticRegisterIsForced.Sink (returnAt s)) :
    Nonempty (DistinguishingStructure E.Carrier) := by
  apply lossy_sink_carries_a_distinguishing_structure
  intro hinj
  have := congrArg Subtype.val (hinj (the_return_identifies_the_presentations s))
  exact h ((zUnifier_fixed_locus s).mp this)

/-- **F — returning into the ambient is exactly the weld.** -/
theorem returning_into_the_ambient_iff_the_weld (s : ℂ) :
    ReturnsIntoTheAmbient s ↔ s.re = 1 / 2 :=
  ⟨fun h => (returning_into_the_ambient_is_the_weld h).1, on_the_weld_the_return_destroys_nothing⟩

/-! ## §4 — the total's nodes -/

/-- A **node of the total**: off the arrow's ends, the spectral pole's reading of the covers' trace
vanishes there. -/
def totalNode (s : ℂ) : Prop :=
  s ≠ 0 ∧ s ≠ 1 ∧ RET.Convergence.TheSpectralPoleReadingIsUnique.spectralPoleReading s = 0

/-- **The return at every node of the total returns into the ambient.** -/
def TheReturnAtTheNodesReturnsIntoTheAmbient : Prop := ∀ s, totalNode s → ReturnsIntoTheAmbient s

/-- **F — THE NODES ARE CLOSURES.** If the return at every node returns into the ambient, every node is
fixed by the ends' exchange, on the weld, self-relating, fixed by the return's face, and its exponent
`s/2` is a pure winding times the exchange-neutral weight. -/
theorem the_nodes_are_closures (h : TheReturnAtTheNodesReturnsIntoTheAmbient) {s : ℂ}
    (hs : totalNode s) :
    zUnifier s = s ∧ s.re = 1 / 2 ∧ SelfRelates s ∧ gccCollapse s = s ∧
    ∃ t : ℝ, s / 2 = 1 / 4 + (t : ℂ) * I := by
  have hr := h s hs
  obtain ⟨hre, hsr, hfix⟩ := returning_into_the_ambient_is_the_weld hr
  exact ⟨returning_into_the_ambient_fixes_the_content hr, hre, hsr, hfix,
    (RET.Convergence.TheSpectralPoleReadsOnTheWeld.the_native_readings_are_the_weld s).mpr hre⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — the total's zero is the closure.**

(i) A cell has degree zero exactly when it is a closure; the legs carry `±1` and do not close, and a
traversal of the legs closes only at even length.
(ii) A closure with an end within the rung is the within closure; it spans the weld, where the legs
meet, and cell reversal is the ends' exchange exactly there.
(iii) The return identifies a content's two presentations; the ambient is the arrow's inhabited sink
and bears no distinction; a return into it that destroys nothing fixes the content, so it is on the
weld; off the weld every sink of the return carries a distinguishing structure.
(iv) If the return at every node of the total returns into the ambient, the nodes are closures: fixed
by the ends' exchange, on the weld, self-relating, with native exponents. -/
theorem the_totals_zero_is_the_closure :
    (∀ c : Cell, cellDegree c = 0 ↔ (c = ambientCell ∨ c = bridgeCell)) ∧
    (rev sourceCell ≠ sourceCell ∧ rev sinkCell ≠ sinkCell) ∧
    (∀ c : Cell, cellDegree c = 0 → (c.1 = true ∨ c.2 = true) → c = bridgeCell) ∧
    (span (1 / 2) bridgeCell = {1 / 2} ∧
      span (1 / 2) sourceCell ∩ span (1 / 2) sinkCell = span (1 / 2) bridgeCell) ∧
    (∀ s : ℂ, returnAt s (partner s) = returnAt s (here s)) ∧
    (Subsingleton Sink.{0} ∧ ¬ Nonempty (DistinguishingStructure Sink.{0})) ∧
    (∀ s : ℂ, ReturnsIntoTheAmbient s → zUnifier s = s ∧ s.re = 1 / 2) ∧
    (∀ s : ℂ, s.re ≠ 1 / 2 → ∀ E : RET.Neuro.PlasticRegisterIsForced.Sink (returnAt s),
      Nonempty (DistinguishingStructure E.Carrier)) ∧
    (TheReturnAtTheNodesReturnsIntoTheAmbient →
      ∀ s, totalNode s → s.re = 1 / 2 ∧ SelfRelates s) :=
  ⟨zero_is_the_closures_degree,
   ⟨a_leg_does_not_close.2.2.1, a_leg_does_not_close.2.2.2⟩,
   the_closure_within_is_the_bridge_cell,
   the_closure_within_spans_the_weld,
   the_return_identifies_the_presentations,
   ⟨the_ambient_is_inhabited_and_undifferentiated.2.1,
    the_ambient_is_inhabited_and_undifferentiated.2.2⟩,
   fun s h => ⟨returning_into_the_ambient_fixes_the_content h,
     (returning_into_the_ambient_is_the_weld h).1⟩,
   fun s h E => off_the_weld_the_return_needs_a_distinguishing_sink h E,
   fun h s hs => ⟨(the_nodes_are_closures h hs).2.1, (the_nodes_are_closures h hs).2.2.1⟩⟩

/-! ## Axiom footprint -/

#print axioms zero_is_the_closures_degree
#print axioms a_leg_does_not_close
#print axioms the_closure_within_is_the_bridge_cell
#print axioms the_closure_within_spans_the_weld
#print axioms the_return_identifies_the_presentations
#print axioms the_ambient_is_inhabited_and_undifferentiated
#print axioms returning_into_the_ambient_fixes_the_content
#print axioms returning_into_the_ambient_is_the_weld
#print axioms on_the_weld_the_return_destroys_nothing
#print axioms off_the_weld_the_return_needs_a_distinguishing_sink
#print axioms returning_into_the_ambient_iff_the_weld
#print axioms the_nodes_are_closures
#print axioms the_totals_zero_is_the_closure

end RET.Convergence.TheTotalsZeroIsTheClosure
