/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheMirrorOfTheFirstStepAtTheReturnPole — the first forcing step read at the return pole: a content's
  landing loci, differentiated, carry a distinguishing structure; every such structure is the bit the
  exchange swaps; the return face identifies the loci in its image, on the weld, and carries none of
  their distinctions; and the loci themselves are one exactly when the content is the face's own deposit

## §0 — the first step and its mirror

`CanonicalCouplingOrder`'s first step: the bedrock's loci are differentiated
(`irc_loci_are_differentiated`), Nothing bears no distinguishing structure
(`nothing_bears_no_such_structure`), and the collapse is idempotent (`the_collapse_is_idempotent`). The
reversal swaps the two poles (`reversal_swaps_the_poles`), so this module states the same three pieces at
the integration pole, where the return lands in the sink, which bears no distinguishing structure
(`the_end_of_the_chain_bears_no_structure`).

## §1 — over any carrier with an exchange `σ` and a return face `C`

The **landing loci** of `x` are `x` and its partner `σ x` (`Loci`).

* Differentiated loci carry a distinguishing structure (`differentiated_loci_carry_a_distinction`), and
  the loci bear none exactly when `σ x = x` (`the_loci_bear_no_distinction_iff`).
* Every distinguishing structure on the loci holds at exactly one of the two presentations
  (`every_distinction_on_the_loci_is_the_exchanges_bit`).
* The return face sends both loci to one point, which `σ` fixes and the face fixes
  (`the_return_face_identifies_the_loci`), and no distinguishing structure on the loci is read through
  the return face (`the_return_carries_no_distinction_of_the_loci`).
* The loci are one exactly when the face fixes `x`, exactly when `x` is in the face's image
  (`the_loci_are_one_iff_a_deposit`).

## §2 — on the closure coordinate

With the exchange `zUnifier`, a return face with no privileged point is `gccCollapse`
(`TheReturnIsRealizedOnTheCover.the_return_face_is_unique_on_the_cover`). The collapse identifies
every content's loci at depth `½`, at every content; at `¼` the loci are distinct and the collapse
identifies them all the same (`the_identification_is_at_every_content`).

## §3 — at the total's nodes

A node's partner is a node (`the_partner_of_a_node_is_a_node`). At every node, with nothing assumed about
its position, both loci are nodes, the collapse identifies them on the weld, differentiated loci carry a
distinguishing structure which is the exchange's bit and which the collapse does not carry, and the loci
are one exactly when the node is the collapse's deposit (`the_mirror_step_at_a_node`). Every node is the
collapse's deposit exactly when every node's loci bear no distinguishing structure, exactly when every
node has depth `½` (`every_node_is_a_deposit_iff`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.CanonicalCouplingOrder
import RET.Convergence.TheTotalsNodesAreTheReturnsDeposits
import RET.Convergence.TheTotalsZeroIsTheClosure
import RET.Convergence.TheNodesFormTheKleinOrbits
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheMirrorOfTheFirstStepAtTheReturnPole

open Complex
open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped (DistinguishingStructure)
open RET.Philosophy.PriorityFromInitiality (Sink)
open RET.Convergence.ReturnFaceIsTheSymmetrization
  (IsReturnFace Weld returnFace_maps_into_weld gccCollapse_is_the_returnFace)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier zUnifier_fixed_locus)
open RET.Convergence.GenerativeLinearityForcing (NoPrivilegedPoint)
open RET.Convergence.TheTotalsZeroIsTheClosure (totalNode)
open RET.Convergence.TheSpectralPoleReadingIsUnique (spectralPoleReading spectralPoleReading_one_sub)

/-! ## §1 — over any carrier with an exchange and a return face -/

section General

variable {X : Type*}

/-- The **landing loci** of `x` under the exchange `σ`: `x` and its partner. -/
def Loci (σ : X → X) (x : X) : Type _ := {z : X // z = x ∨ z = σ x}

/-- The locus `x` itself. -/
def Loci.here (σ : X → X) (x : X) : Loci σ x := ⟨x, Or.inl rfl⟩

/-- The partner locus `σ x`. -/
def Loci.partner (σ : X → X) (x : X) : Loci σ x := ⟨σ x, Or.inr rfl⟩

theorem Loci.cases {σ : X → X} {x : X} (z : Loci σ x) :
    z = Loci.here σ x ∨ z = Loci.partner σ x := by
  rcases z.2 with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

/-- **F — differentiated landing loci carry a distinguishing structure.** -/
theorem differentiated_loci_carry_a_distinction {σ : X → X} {x : X} (h : σ x ≠ x) :
    Nonempty (DistinguishingStructure (Loci σ x)) :=
  ⟨RET.Philosophy.Q2Undifferentiated.Q2_distinct_inhabitants_give_DS
    (x := Loci.here σ x) (y := Loci.partner σ x)
    (fun e => h (congrArg Subtype.val e).symm)⟩

/-- **F — the loci are one exactly when the exchange fixes `x`.** -/
theorem the_loci_are_one_iff {σ : X → X} {x : X} : Subsingleton (Loci σ x) ↔ σ x = x := by
  constructor
  · intro hs
    exact congrArg Subtype.val (Subsingleton.elim (Loci.partner σ x) (Loci.here σ x))
  · intro h
    constructor
    intro a b
    rcases Loci.cases a with rfl | rfl <;> rcases Loci.cases b with rfl | rfl <;>
      apply Subtype.ext <;> simp [Loci.here, Loci.partner, h]

/-- **F — the loci bear no distinguishing structure exactly when the exchange fixes `x`.** -/
theorem the_loci_bear_no_distinction_iff {σ : X → X} {x : X} :
    ¬ Nonempty (DistinguishingStructure (Loci σ x)) ↔ σ x = x := by
  constructor
  · intro hn
    by_contra h
    exact hn (differentiated_loci_carry_a_distinction h)
  · intro h
    haveI : Subsingleton (Loci σ x) := the_loci_are_one_iff.mpr h
    exact RET.Philosophy.Q3SelfRelation.Q3_no_DistinguishingStructure_under_undetermined

/-- **F — EVERY DISTINCTION ON THE LOCI IS THE EXCHANGE'S BIT.** A distinguishing structure on the loci
holds at exactly one of the two presentations. -/
theorem every_distinction_on_the_loci_is_the_exchanges_bit {σ : X → X} {x : X}
    (ds : DistinguishingStructure (Loci σ x)) :
    ds.predicate (Loci.here σ x) ↔ ¬ ds.predicate (Loci.partner σ x) := by
  obtain ⟨y, hy⟩ := ds.yes_witness
  obtain ⟨n, hn⟩ := ds.no_witness
  constructor
  · intro hh hp
    rcases Loci.cases n with e | e <;> rw [e] at hn
    · exact hn hh
    · exact hn hp
  · intro hp
    rcases Loci.cases y with e | e <;> rw [e] at hy
    · exact hy
    · exact absurd hy hp

/-- **F — THE RETURN FACE IDENTIFIES THE LOCI**, sending both to one point, which the exchange fixes and
the face fixes. -/
theorem the_return_face_identifies_the_loci {σ C : X → X} (hC : IsReturnFace σ C) (x : X) :
    (∀ z : Loci σ x, C z.1 = C x) ∧ σ (C x) = C x ∧ C (C x) = C x := by
  refine ⟨fun z => ?_, returnFace_maps_into_weld hC x, hC.idempotent x⟩
  rcases z.2 with h | h
  · rw [h]
  · rw [h]; exact hC.invariant x

/-- **F — THE RETURN CARRIES NO DISTINCTION OF THE LOCI.** No distinguishing structure on the loci is a
predicate read through the return face. -/
theorem the_return_carries_no_distinction_of_the_loci {σ C : X → X} (hC : IsReturnFace σ C)
    (x : X) (ds : DistinguishingStructure (Loci σ x)) (P : X → Prop) :
    ¬ ∀ z : Loci σ x, ds.predicate z ↔ P (C z.1) := by
  intro h
  obtain ⟨y, hy⟩ := ds.yes_witness
  obtain ⟨n, hn⟩ := ds.no_witness
  have hid := (the_return_face_identifies_the_loci hC x).1
  have hPy : P (C x) := by rw [← hid y]; exact (h y).mp hy
  exact hn ((h n).mpr (by rw [hid n]; exact hPy))

/-- **F — THE LOCI ARE ONE EXACTLY WHEN `x` IS THE FACE'S DEPOSIT.** The exchange fixes `x` exactly when
the face fixes it, exactly when `x` is in the face's image. -/
theorem the_loci_are_one_iff_a_deposit {σ C : X → X} (hC : IsReturnFace σ C) (x : X) :
    (σ x = x ↔ C x = x) ∧ (C x = x ↔ ∃ y, C y = x) :=
  ⟨(hC.weld x).symm, ⟨fun h => ⟨x, h⟩, fun ⟨y, hy⟩ => by rw [← hy]; exact hC.idempotent y⟩⟩

end General

/-! ## §2 — on the closure coordinate -/

/-- **F — THE IDENTIFICATION IS AT EVERY CONTENT.** The return face of `zUnifier` with no privileged
point is the collapse; at every content it identifies the loci at depth `½`; at `¼` the loci are
distinct and the collapse identifies them. -/
theorem the_identification_is_at_every_content :
    (∀ C : ℂ → ℂ, IsReturnFace zUnifier C → NoPrivilegedPoint C → C = gccCollapse) ∧
    (∀ s : ℂ, (∀ z : Loci zUnifier s, gccCollapse z.1 = gccCollapse s) ∧
      (gccCollapse s).re = 1 / 2) ∧
    (zUnifier (1 / 4 : ℂ) ≠ 1 / 4 ∧ gccCollapse (zUnifier (1 / 4 : ℂ)) = gccCollapse (1 / 4)) := by
  refine ⟨RET.Convergence.TheReturnIsRealizedOnTheCover.the_return_face_is_unique_on_the_cover,
    fun s => ⟨(the_return_face_identifies_the_loci gccCollapse_is_the_returnFace s).1, rfl⟩, ?_, ?_⟩
  · intro h
    have := (zUnifier_fixed_locus _).mp h
    norm_num at this
  · exact gccCollapse_is_the_returnFace.invariant _

/-! ## §3 — at the total's nodes -/

/-- **F — the partner of a node is a node.** -/
theorem the_partner_of_a_node_is_a_node {s : ℂ} (hs : totalNode s) : totalNode (zUnifier s) := by
  obtain ⟨h0, h1, hz⟩ := hs
  have hc0 : (starRingEnd ℂ) s ≠ 0 := by rwa [map_ne_zero]
  have hc1 : (starRingEnd ℂ) s ≠ 1 := by
    intro h; apply h1; have := congrArg (starRingEnd ℂ) h; simpa using this
  refine ⟨?_, ?_, ?_⟩
  · intro h; apply hc1; unfold zUnifier at h; linear_combination -h
  · intro h; apply hc0; unfold zUnifier at h; linear_combination -h
  · show spectralPoleReading (1 - (starRingEnd ℂ) s) = 0
    rw [spectralPoleReading_one_sub hc0 hc1,
      RET.Convergence.TheNodesFormTheKleinOrbits.spectralPoleReading_conj h0 h1, hz, map_zero]

/-- **F — THE MIRROR STEP AT A NODE**, with nothing assumed about the node's position: both loci are
nodes, and the collapse identifies them on the weld; differentiated loci carry a distinguishing
structure; every such structure is the exchange's bit and is not read through the collapse; and the loci
are one exactly when the node is the collapse's deposit. -/
theorem the_mirror_step_at_a_node {s : ℂ} (hs : totalNode s) :
    (∀ z : Loci zUnifier s, totalNode z.1 ∧ gccCollapse z.1 = gccCollapse s) ∧
    (gccCollapse s).re = 1 / 2 ∧
    (zUnifier s ≠ s → Nonempty (DistinguishingStructure (Loci zUnifier s))) ∧
    (∀ ds : DistinguishingStructure (Loci zUnifier s),
      (ds.predicate (Loci.here zUnifier s) ↔ ¬ ds.predicate (Loci.partner zUnifier s)) ∧
      ∀ P : ℂ → Prop, ¬ ∀ z : Loci zUnifier s, ds.predicate z ↔ P (gccCollapse z.1)) ∧
    (zUnifier s = s ↔ gccCollapse s = s) ∧ (gccCollapse s = s ↔ ∃ y, gccCollapse y = s) := by
  have hid := the_return_face_identifies_the_loci gccCollapse_is_the_returnFace s
  refine ⟨fun z => ⟨?_, hid.1 z⟩, rfl, differentiated_loci_carry_a_distinction,
    fun ds => ⟨every_distinction_on_the_loci_is_the_exchanges_bit ds,
      the_return_carries_no_distinction_of_the_loci gccCollapse_is_the_returnFace s ds⟩,
    (the_loci_are_one_iff_a_deposit gccCollapse_is_the_returnFace s).1,
    (the_loci_are_one_iff_a_deposit gccCollapse_is_the_returnFace s).2⟩
  rcases z.2 with h | h
  · rw [h]; exact hs
  · rw [h]; exact the_partner_of_a_node_is_a_node hs

/-- **F — every node is the collapse's deposit exactly when every node's loci bear no distinguishing
structure, exactly when every node has depth `½`.** -/
theorem every_node_is_a_deposit_iff :
    ((∀ s, totalNode s → ∃ y, gccCollapse y = s) ↔
      ∀ s, totalNode s → ¬ Nonempty (DistinguishingStructure (Loci zUnifier s))) ∧
    ((∀ s, totalNode s → ¬ Nonempty (DistinguishingStructure (Loci zUnifier s))) ↔
      ∀ s, totalNode s → s.re = 1 / 2) := by
  have key : ∀ s : ℂ, (∃ y, gccCollapse y = s) ↔
      ¬ Nonempty (DistinguishingStructure (Loci zUnifier s)) := fun s => by
    rw [the_loci_bear_no_distinction_iff,
      (the_loci_are_one_iff_a_deposit gccCollapse_is_the_returnFace s).1,
      (the_loci_are_one_iff_a_deposit gccCollapse_is_the_returnFace s).2]
  refine ⟨forall_congr' fun s => imp_congr_right fun _ => key s,
    forall_congr' fun s => imp_congr_right fun _ => ?_⟩
  rw [the_loci_bear_no_distinction_iff, zUnifier_fixed_locus]

/-! ## §4 — capstone -/

/-- **F (capstone) — the first step, and its mirror at the return pole.**

(i) The first step: the bedrock's loci are differentiated, Nothing bears no distinguishing structure,
and the collapse is idempotent; the reversal swaps the two poles; the sink, where the return lands,
bears no distinguishing structure.
(ii) Over any carrier with an exchange and a return face: differentiated landing loci carry a
distinguishing structure; every such structure is the bit the exchange swaps; the face identifies the
loci in one point it fixes, on the weld, and no distinguishing structure on the loci is read through it;
the loci are one exactly when `x` is the face's deposit.
(iii) On the closure coordinate the face is the collapse, and it identifies the loci at every content,
including `¼`, whose loci are distinct.
(iv) At every node of the total, with its position unassumed: both loci are nodes, identified on the
weld; the loci are one exactly when the node is the collapse's deposit; and every node is a deposit
exactly when every node's loci bear no distinguishing structure, exactly when every node has depth `½`. -/
theorem the_mirror_of_the_first_step_at_the_return_pole :
    (RET.Neuro.IndividuationTypesAreSeven.viewsOf
        RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.EdgeLabel.IRC_A ≠
      RET.Neuro.IndividuationTypesAreSeven.viewsOf
        RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.EdgeLabel.IRC_D) ∧
    (¬ Nonempty (DistinguishingStructure RET.Philosophy.PriorityFromInitiality.Nothing.{0})) ∧
    (∀ q : RET.Convergence.GPNStrongFullCouplingLaws.GenF Empty,
      RET.Convergence.GPNStrongFullCouplingLaws.gccF (RET.Convergence.GPNStrongFullCouplingLaws.gccF q) =
        RET.Convergence.GPNStrongFullCouplingLaws.gccF q) ∧
    (RET.Neuro.DualScopeIsTheRegisterExchange.dualScope
        (CanonicalCouplingOrder.scopeAtPosition CanonicalCouplingOrder.Position.irc) =
      CanonicalCouplingOrder.scopeAtPosition CanonicalCouplingOrder.Position.integration) ∧
    (¬ Nonempty (DistinguishingStructure Sink.{0})) ∧
    (∀ {Y : Type} (σ C : Y → Y), IsReturnFace σ C → ∀ y : Y,
      (σ y ≠ y → Nonempty (DistinguishingStructure (Loci σ y))) ∧
      (∀ ds : DistinguishingStructure (Loci σ y),
        (ds.predicate (Loci.here σ y) ↔ ¬ ds.predicate (Loci.partner σ y)) ∧
        ∀ P : Y → Prop, ¬ ∀ z : Loci σ y, ds.predicate z ↔ P (C z.1)) ∧
      (∀ z : Loci σ y, C z.1 = C y) ∧ σ (C y) = C y ∧
      (σ y = y ↔ ∃ w, C w = y)) ∧
    (∀ s : ℂ, ∀ z : Loci zUnifier s, gccCollapse z.1 = gccCollapse s) ∧
    (zUnifier (1 / 4 : ℂ) ≠ 1 / 4) ∧
    (∀ s, totalNode s → (∀ z : Loci zUnifier s, totalNode z.1) ∧
      (zUnifier s = s ↔ ∃ y, gccCollapse y = s)) ∧
    ((∀ s, totalNode s → ∃ y, gccCollapse y = s) ↔ ∀ s, totalNode s → s.re = 1 / 2) := by
  refine ⟨CanonicalCouplingOrder.irc_loci_are_differentiated,
    CanonicalCouplingOrder.nothing_bears_no_such_structure,
    CanonicalCouplingOrder.the_collapse_is_idempotent,
    CanonicalCouplingOrder.reversal_swaps_the_poles.1,
    CanonicalCouplingOrder.the_end_of_the_chain_bears_no_structure,
    fun σ C hC y => ⟨differentiated_loci_carry_a_distinction,
      fun ds => ⟨every_distinction_on_the_loci_is_the_exchanges_bit ds,
        the_return_carries_no_distinction_of_the_loci hC y ds⟩,
      (the_return_face_identifies_the_loci hC y).1, (the_return_face_identifies_the_loci hC y).2.1,
      (the_loci_are_one_iff_a_deposit hC y).1.trans (the_loci_are_one_iff_a_deposit hC y).2⟩,
    fun s => (the_identification_is_at_every_content.2.1 s).1,
    the_identification_is_at_every_content.2.2.1,
    fun s hs => ⟨fun z => ((the_mirror_step_at_a_node hs).1 z).1,
      (the_mirror_step_at_a_node hs).2.2.2.2.1.trans (the_mirror_step_at_a_node hs).2.2.2.2.2⟩,
    every_node_is_a_deposit_iff.1.trans every_node_is_a_deposit_iff.2⟩

/-! ## Axiom footprint -/

#print axioms differentiated_loci_carry_a_distinction
#print axioms the_loci_are_one_iff
#print axioms the_loci_bear_no_distinction_iff
#print axioms every_distinction_on_the_loci_is_the_exchanges_bit
#print axioms the_return_face_identifies_the_loci
#print axioms the_return_carries_no_distinction_of_the_loci
#print axioms the_loci_are_one_iff_a_deposit
#print axioms the_identification_is_at_every_content
#print axioms the_partner_of_a_node_is_a_node
#print axioms the_mirror_step_at_a_node
#print axioms every_node_is_a_deposit_iff
#print axioms the_mirror_of_the_first_step_at_the_return_pole

end RET.Convergence.TheMirrorOfTheFirstStepAtTheReturnPole
