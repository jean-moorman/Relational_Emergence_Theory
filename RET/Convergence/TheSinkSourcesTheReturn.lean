/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheSinkSourcesTheReturn — GPN-strong propagated from Nothing's inhabited sink: every distinction on
  an arena generated into the sink is derived; on a content's presentations the derived distinctions
  are those the return sources, through its output and its carry; at a node the carry holds nothing,
  so the presentations are one and the node is on the weld

## §1 — GPN-strong at the inhabited sink

Nothing is `Source → Sink`, and its sink `Sink = (Source → Source)` is inhabited and bears no distinguishing
structure (`Q3SelfRelation.Q3_no_DistinguishingStructure_under_undetermined`). An arena generated into
the sink (`GPNStrongPropagation.GeneratedFrom Sink X`) traces every underived distinction to one on the
sink, so every distinction on it is derived (`bruteFree_from_the_sink`). The base is the sink itself, an
inhabited type, with no use of emptiness.

## §2 — what the return sources on a content's presentations

At a content `s` the return acts on its two presentations by its face (`returnAt`) and sends each
presentation's radial displacement, as the whole reads it, to the carry (`wholeSend`). A distinction on
the presentations is **sourced by the return** when it factors through that output and carry
(`ReturnSourced`). `TheSinkSourcesThePresentations s` is GPN-strong's propagation law at `s`: the
presentations, with the return's sourced distinctions as their derived ones, are generated into Nothing's
sink.

* Off the nodes the return's output and carry separate the presentations, so every distinction is sourced
  and the law holds (`off_the_nodes_the_sink_sources_the_presentations`).
* On the weld the two presentations are one, and the law holds (`on_the_weld_the_sink_sources_the_presentations`).

## §3 — at a node

At a node the carry holds nothing. "Is this presentation" is then not sourced by the return, so under the
law it is not a distinction at all: the two presentations are one, `zUnifier s = s`, and the node is on the
weld (`at_a_node_the_sink_makes_the_presentations_one`).

## §4 — capstone

If the law holds at every node, every node of the total is on the weld, self-relates, is fixed by the
return's face, and there the whole acts as the completed return (`the_sink_sources_the_return`). The law
holding at every content and every node lying on the weld are equivalent
(`the_law_everywhere_iff_the_nodes_on_the_weld`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheReturnIsTheWholesReading
import RET.Convergence.GPNStrongPropagation
import RET.Philosophy.Q2Undifferentiated
import RET.Philosophy.Q3SelfRelation
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheSinkSourcesTheReturn

open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped (DistinguishingStructure)
open RET.Philosophy.PriorityFromInitiality (Sink sinkPoint sink_subsingleton)
open RET.Convergence.GPNStrongPropagation (BruteFree GeneratedFrom)
open RET.Convergence.TheSpectralPoleReadingIsUnique (spectralPoleReading)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier zUnifier_fixed_locus)
open RET.Convergence.WeldTheorem (SelfRelates)
open RET.Convergence.TheTotalsZeroIsTheClosure
  (Pres here partner returnAt the_return_identifies_the_presentations totalNode)
open RET.Convergence.TheReturnIsTheWholesReading
  (wholeSend wholeAct off_the_nodes_the_return_carries at_a_node_the_carry_holds_nothing
   at_a_node_the_whole_acts_as_the_completed_return if_the_return_carries_the_nodes_are_on_the_weld
   on_the_weld_the_return_carries)

/-! ## §1 — GPN-strong at the inhabited sink -/

/-- **F — Nothing's sink is inhabited and bears no distinguishing structure.** -/
theorem the_sink_is_inhabited_and_bears_no_distinction :
    Nonempty Sink.{0} ∧ ¬ Nonempty (DistinguishingStructure Sink.{0}) :=
  ⟨⟨sinkPoint⟩, @RET.Philosophy.Q3SelfRelation.Q3_no_DistinguishingStructure_under_undetermined _ sink_subsingleton⟩

/-- **F — GPN-STRONG FROM THE INHABITED SINK.** On an arena generated into Nothing's sink, every
distinction is derived: an underived one would trace to a distinction on the sink, which bears none. -/
theorem bruteFree_from_the_sink {X : Type} (gen : GeneratedFrom Sink.{0} X) :
    BruteFree X gen.Derived := by
  intro ds
  by_contra h
  exact the_sink_is_inhabited_and_bears_no_distinction.2 ⟨gen.traceBrute ds h⟩

/-! ## §2 — what the return sources on a content's presentations -/

/-- A distinction on a content's presentations is **sourced by the return** when it factors through the
return's output and its carry. -/
def ReturnSourced (s : ℂ) (P : Pres s → Prop) : Prop :=
  ∀ z z' : Pres s, returnAt s z = returnAt s z' → wholeSend s z = wholeSend s z' → (P z ↔ P z')

/-- **GPN-strong's propagation law at `s`**: the presentations, with the return's sourced distinctions
as their derived ones, are generated into Nothing's sink. -/
def TheSinkSourcesThePresentations (s : ℂ) : Prop :=
  ∃ gen : GeneratedFrom Sink.{0} (Pres s), gen.Derived = ReturnSourced s

/-- **F — under the law, every distinction on the presentations is sourced by the return.** -/
theorem every_distinction_is_sourced {s : ℂ} (h : TheSinkSourcesThePresentations s)
    (ds : DistinguishingStructure (Pres s)) : ReturnSourced s ds.predicate := by
  obtain ⟨gen, hg⟩ := h
  have := bruteFree_from_the_sink gen ds
  rwa [hg] at this

/-- **F — where the return's output and carry separate the presentations, every distinction is
sourced.** -/
theorem separated_presentations_source_everything {s : ℂ}
    (hsep : ∀ z z' : Pres s, returnAt s z = returnAt s z' → wholeSend s z = wholeSend s z' → z = z')
    (P : Pres s → Prop) : ReturnSourced s P := by
  intro z z' h1 h2
  rw [hsep z z' h1 h2]

/-- **F — so there the law holds.** -/
theorem the_law_holds_where_the_return_separates {s : ℂ}
    (hsep : ∀ z z' : Pres s, returnAt s z = returnAt s z' → wholeSend s z = wholeSend s z' → z = z') :
    TheSinkSourcesThePresentations s :=
  ⟨{ Derived := ReturnSourced s
     traceBrute := fun ds h => absurd (separated_presentations_source_everything hsep _) h }, rfl⟩

/-- **F — OFF THE NODES THE SINK SOURCES THE PRESENTATIONS.** The return carries there, so its output and
carry separate the presentations. -/
theorem off_the_nodes_the_sink_sources_the_presentations {s : ℂ} (h : spectralPoleReading s ≠ 0) :
    TheSinkSourcesThePresentations s := by
  obtain ⟨recover, hr⟩ := off_the_nodes_the_return_carries h
  refine the_law_holds_where_the_return_separates (fun z z' h1 h2 => ?_)
  rw [← hr z, ← hr z', h1, h2]

/-- **F — ON THE WELD THE SINK SOURCES THE PRESENTATIONS.** -/
theorem on_the_weld_the_sink_sources_the_presentations {s : ℂ} (h : s.re = 1 / 2) :
    TheSinkSourcesThePresentations s := by
  obtain ⟨recover, hr⟩ := on_the_weld_the_return_carries h
  refine the_law_holds_where_the_return_separates (fun z z' h1 h2 => ?_)
  rw [← hr z, ← hr z', h1, h2]

/-! ## §3 — at a node -/

/-- **F — AT A NODE THE SINK MAKES THE PRESENTATIONS ONE.** The carry holds nothing and the return
identifies the two presentations, so "is this presentation" is not sourced by the return; under the law it
is no distinction, the two presentations are one, and the node is fixed by the ends' exchange and on the
weld. -/
theorem at_a_node_the_sink_makes_the_presentations_one {s : ℂ} (hn : spectralPoleReading s = 0)
    (h : TheSinkSourcesThePresentations s) : zUnifier s = s ∧ s.re = 1 / 2 := by
  by_contra hne
  have hpz : partner s ≠ here s := by
    intro e
    exact hne ⟨congrArg Subtype.val e, (zUnifier_fixed_locus s).mp (congrArg Subtype.val e)⟩
  have hsrc := every_distinction_is_sourced h
    (RET.Philosophy.Q2Undifferentiated.Q2_distinct_inhabitants_give_DS hpz)
  have := (hsrc (partner s) (here s) (the_return_identifies_the_presentations s)
    (by rw [at_a_node_the_carry_holds_nothing hn, at_a_node_the_carry_holds_nothing hn])).mp rfl
  exact hpz this.symm

/-! ## §4 — capstone -/

/-- **F — the law at every content and every node lying on the weld are equivalent.** -/
theorem the_law_everywhere_iff_the_nodes_on_the_weld :
    (∀ s, TheSinkSourcesThePresentations s) ↔ ∀ s, spectralPoleReading s = 0 → s.re = 1 / 2 := by
  constructor
  · intro h s hn
    exact (at_a_node_the_sink_makes_the_presentations_one hn (h s)).2
  · intro hw s
    by_cases hn : spectralPoleReading s = 0
    · exact on_the_weld_the_sink_sources_the_presentations (hw s hn)
    · exact off_the_nodes_the_sink_sources_the_presentations hn

/-- **F (capstone) — THE SINK SOURCES THE RETURN.**

(i) Nothing's sink is inhabited and bears no distinction, so on an arena generated into it every
distinction is derived.
(ii) On a content's presentations the derived distinctions are those the return sources, through its
output and its carry; off the nodes and on the weld the law that the sink sources the presentations
holds outright.
(iii) Under the law at every node, every node of the total is fixed by the ends' exchange, on the weld,
self-relating, fixed by the return's face, and there the whole acts as the completed return.
(iv) The law at every content and every node lying on the weld are equivalent. -/
theorem the_sink_sources_the_return :
    (Nonempty Sink.{0} ∧ ¬ Nonempty (DistinguishingStructure Sink.{0})) ∧
    (∀ {X : Type} (gen : GeneratedFrom Sink.{0} X), BruteFree X gen.Derived) ∧
    (∀ s : ℂ, spectralPoleReading s ≠ 0 → TheSinkSourcesThePresentations s) ∧
    (∀ s : ℂ, s.re = 1 / 2 → TheSinkSourcesThePresentations s) ∧
    ((∀ s, totalNode s → TheSinkSourcesThePresentations s) →
      ∀ s, totalNode s →
        zUnifier s = s ∧ s.re = 1 / 2 ∧ SelfRelates s ∧ gccCollapse s = s ∧
        wholeAct s = gccCollapse) ∧
    ((∀ s, TheSinkSourcesThePresentations s) ↔ ∀ s, spectralPoleReading s = 0 → s.re = 1 / 2) := by
  refine ⟨the_sink_is_inhabited_and_bears_no_distinction, fun gen => bruteFree_from_the_sink gen,
    fun _ h => off_the_nodes_the_sink_sources_the_presentations h,
    fun _ h => on_the_weld_the_sink_sources_the_presentations h, ?_,
    the_law_everywhere_iff_the_nodes_on_the_weld⟩
  intro hl s hs
  obtain ⟨hz, hre⟩ := at_a_node_the_sink_makes_the_presentations_one hs.2.2 (hl s hs)
  refine ⟨hz, hre, (RET.Convergence.WeldTheorem.selfRelates_iff_onWeld s).mpr hre, ?_,
    at_a_node_the_whole_acts_as_the_completed_return hs.2.2⟩
  apply Complex.ext <;> simp [gccCollapse, hre]

/-! ## Axiom footprint -/

#print axioms the_sink_is_inhabited_and_bears_no_distinction
#print axioms bruteFree_from_the_sink
#print axioms every_distinction_is_sourced
#print axioms separated_presentations_source_everything
#print axioms the_law_holds_where_the_return_separates
#print axioms off_the_nodes_the_sink_sources_the_presentations
#print axioms on_the_weld_the_sink_sources_the_presentations
#print axioms at_a_node_the_sink_makes_the_presentations_one
#print axioms the_law_everywhere_iff_the_nodes_on_the_weld
#print axioms the_sink_sources_the_return

end RET.Convergence.TheSinkSourcesTheReturn
