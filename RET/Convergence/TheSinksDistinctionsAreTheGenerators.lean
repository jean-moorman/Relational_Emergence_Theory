/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheSinksDistinctionsAreTheGenerators — GPN-strong at Nothing's inhabited end: the content at the sink
  is what the passage, iterated from the bedrock, deposits; it is exactly the passage count, and every
  distinction on it is the generator's

`Q1ImpossibilityOfAbsenceTyped.GPNStrong_typed` is GPN-strong at the arrow's source: under Privation
and Predication the carrier is empty, so it bears no distinguishing structure. This module is
GPN-strong at the arrow's sink, which is inhabited.

## §1 — the forward collapse and the carry carry no count; the return carries one

For any count on the coupling quotient on which the collapse acts by a translation and which the
section conserves, the translation is `0` and the collapse after the section leaves the count where it
was (`the_forward_collapse_and_the_carry_carry_no_count`). `returnCount` is defined as the number of
returns a cascade term has taken; it descends to the quotient, the collapse and the section conserve
it, and the integration adds one (`the_return_carries_the_count`).

## §2 — the content at the sink, from the iteration

The return of passage `n` starts after `2n + 1` legs of the traversal from the bedrock. Read from its own
rung, what it deposits is the carried part and the residue of the depth there, with the phase there
(`sinkPoint`). That point is `(n, ½, half)` (`sinkPoint_eq`). `SinkContent` is the set of these points.

## §3 — the content at the sink is the passage count

`ofPassages` is a bijection `ℕ → SinkContent`, so `countsEquiv : ℕ ≃ SinkContent`. The sink is inhabited
and carries distinguishing structures.

## §4 — GPN-strong at the sink

Every distinguishing structure on the sink's content agrees with exactly one distinguishing structure on
the passage count (`every_distinction_at_the_sink_is_the_generators`), through
`sinkLiteralIdentity : DistinguishingStructure SinkContent ≃ DistinguishingStructure ℕ`.

## §5 — the weld's presentations, the position, and the two views of one landing

The weld is the meeting of the binary registers, and each presentation of it has its own fixed locus.
What the return of passage `n` deposits lands at each (`the_deposit_lands_at_each_presentations_locus`):
on the depth ruler at `½`, the locus the ends' exchange fixes; on the cells at the within closure, which
spans exactly that locus; on the scale ruler at `φ`; on the phase circle at the half-turn, the point other
than the bedrock that the circle's reversal fixes. That phase is the deposit's residue `½` read on the
circle, as the landing's `0` is the residue `0` read there (`the_deposits_phase_is_its_residue`). Every content at the sink is fixed by the ends'
exchange (`every_deposit_is_fixed_by_the_exchange`), so no distinguishing structure is invariant under
the within-rung position (`the_position_sources_no_distinction`). Read from its own rung the return of
passage `n` deposits at `(n, ½, half)`; read from the next passage it lands at `(n + 1, 0, 0)`
(`the_two_views_of_one_landing`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheReturnUndoesTheForwardAdvance
import RET.Convergence.GPNStrongFullCouplingLaws
import RET.Philosophy.Q1ImpossibilityOfAbsenceTyped
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheSinksDistinctionsAreTheGenerators

open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped
  (DistinguishingStructure Privation Predication GPNStrong_typed)
open RET.Convergence.GPNStrongSevenCouplingGeneration (Gen)
open RET.Convergence.GPNStrongFullCouplingLaws
  (FullCouplingRel GenF GenF.mk gccF granularF integrationF gccF_idem)
open RET.Convergence.RotationFlowEigenvalue (PhaseCircle)
open RET.Convergence.PhaseCircleDoubleCoverSqrt (half half_add_half half_ne_zero)
open RET.Convergence.RHConverterFixedPointAssembly (feScale)
open RET.Neuro.WeldIsCarryNotErasure (residue carried)
open RET.Convergence.ThePassageCountIsTheReturnCount (depth the_carry_after_the_forward_leg)
open RET.Convergence.TheLandingsAreThePassageCount
  (phase the_isometric_register_preserves_every_passage landingPoint landingPoint_eq transportEquiv
   ds_ext)
open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds (bridgeCell)
open RET.Convergence.TheThreeLivesWithinTheRung (span bridge_span)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter (phi scaleAddress)

/-! ## §1 — the forward collapse and the carry carry no count; the return carries one -/

/-- **F — THE FORWARD COLLAPSE AND THE CARRY CARRY NO COUNT.** If the collapse acts on a count by a
translation `a` and the section conserves it, the collapse's idempotence forces `a = 0`, and the
collapse after the section leaves the count where it was. -/
theorem the_forward_collapse_and_the_carry_carry_no_count {α : Type} {G : Type*} [AddCommGroup G]
    (κ : GenF α → G) (a : G)
    (hgcc : ∀ q, κ (gccF q) = κ q + a) (hsec : ∀ q, κ (granularF q) = κ q) :
    a = 0 ∧ ∀ q, κ (gccF (granularF q)) = κ q := by
  have ha : a = 0 := by
    have h := hgcc (gccF (GenF.mk (Gen.irc : Gen α)))
    rw [gccF_idem] at h
    calc a = (κ (gccF (GenF.mk (Gen.irc : Gen α))) + a) - κ (gccF (GenF.mk (Gen.irc : Gen α))) := by
            abel
      _ = κ (gccF (GenF.mk (Gen.irc : Gen α))) - κ (gccF (GenF.mk (Gen.irc : Gen α))) := by
            rw [← h]
      _ = 0 := sub_self _
  refine ⟨ha, fun q => ?_⟩
  rw [hgcc, hsec, ha, add_zero]

/-- The **number of returns** a cascade term has taken (a definition): one per `integration`
constructor, none for any other. -/
def returnCount {α : Type} : Gen α → ℤ
  | .irc => 0
  | .raw _ => 0
  | .gcc x => returnCount x
  | .internal x => returnCount x
  | .crossView x => returnCount x
  | .phase x => returnCount x
  | .granular x => returnCount x
  | .integration x => returnCount x + 1

/-- **F — the number of returns respects every clause of the coupling relation.** -/
theorem returnCount_respects {α : Type} {a b : Gen α} (h : FullCouplingRel a b) :
    returnCount a = returnCount b := by
  induction h <;> simp_all [returnCount]

/-- **F — THE RETURN CARRIES THE COUNT.** On the coupling quotient the number of returns is a count
that the collapse and the section conserve, that the integration advances by one, and that is `0` at
the bedrock. -/
theorem the_return_carries_the_count {α : Type} :
    ∃ κ : GenF α → ℤ, (∀ q, κ (gccF q) = κ q) ∧ (∀ q, κ (granularF q) = κ q) ∧
      (∀ q, κ (integrationF q) = κ q + 1) ∧ κ (GenF.mk Gen.irc) = 0 := by
  refine ⟨Quot.lift returnCount (fun _ _ h => returnCount_respects h), ?_, ?_, ?_, rfl⟩ <;>
    intro q <;> induction q using Quot.inductionOn <;> rfl

/-! ## §2 — the content at the sink, from the iteration -/

/-- **What the return of passage `n` deposits, read from its own rung**: the carried part and the
residue of the depth at which it starts, with the phase there. -/
noncomputable def sinkPoint (n : ℕ) : ℤ × ℝ × PhaseCircle :=
  (carried 1 (depth (2 * n + 1)), residue 1 (depth (2 * n + 1)), phase (2 * n + 1))

/-- **F — it is `(n, ½, half)`.** -/
theorem sinkPoint_eq (n : ℕ) : sinkPoint n = ((n : ℤ), 1 / 2, half) := by
  unfold sinkPoint
  rw [(the_carry_after_the_forward_leg n).2.1, (the_carry_after_the_forward_leg n).1,
    (the_isometric_register_preserves_every_passage n).2]

/-- **The content at the sink**: what the returns deposit, over every passage. -/
def SinkContent : Type := {p : ℤ × ℝ × PhaseCircle // ∃ n : ℕ, p = sinkPoint n}

/-- The within-rung coordinate of a content at the sink. -/
def SinkContent.pos (x : SinkContent) : ℝ := x.val.2.1

/-- The phase of a content at the sink. -/
def SinkContent.ph (x : SinkContent) : PhaseCircle := x.val.2.2

/-! ## §3 — the content at the sink is the passage count -/

/-- The content deposited by the return of passage `n`. -/
noncomputable def ofPassages (n : ℕ) : SinkContent := ⟨sinkPoint n, n, rfl⟩

/-- **F — distinct passages deposit distinct content.** -/
theorem ofPassages_injective : Function.Injective ofPassages := by
  intro m n h
  have h1 : sinkPoint m = sinkPoint n := congrArg Subtype.val h
  rw [sinkPoint_eq, sinkPoint_eq] at h1
  have h2 : (m : ℤ) = n := congrArg (fun p : ℤ × ℝ × PhaseCircle => p.1) h1
  exact_mod_cast h2

/-- **F — every content at the sink is deposited by some passage.** -/
theorem ofPassages_surjective : Function.Surjective ofPassages := by
  rintro ⟨p, n, rfl⟩
  exact ⟨n, rfl⟩

/-- **The content at the sink is the passage count.** -/
noncomputable def countsEquiv : ℕ ≃ SinkContent :=
  Equiv.ofBijective ofPassages ⟨ofPassages_injective, ofPassages_surjective⟩

theorem countsEquiv_apply (n : ℕ) : countsEquiv n = ofPassages n := rfl

/-- **F — the sink is inhabited.** -/
theorem the_sink_is_inhabited : Nonempty SinkContent := ⟨ofPassages 0⟩

/-! ## §4 — GPN-strong at the sink -/

/-- **The literal identity at the sink**: the distinguishing structures on the sink's content and on the
passage count, in canonical bijection. -/
noncomputable def sinkLiteralIdentity :
    DistinguishingStructure SinkContent ≃ DistinguishingStructure ℕ :=
  transportEquiv countsEquiv.symm

/-- **F — the transported structure reads the passage's content.** -/
theorem sinkLiteralIdentity_predicate (ds : DistinguishingStructure SinkContent) (n : ℕ) :
    (sinkLiteralIdentity ds).predicate n ↔ ds.predicate (ofPassages n) := by
  show ds.predicate (countsEquiv.symm.symm n) ↔ ds.predicate (ofPassages n)
  rw [Equiv.symm_symm, countsEquiv_apply]

/-- **F — THE SINK CARRIES DISTINCTIONS**: the first passage's deposit differs from the others'. -/
theorem the_sink_carries_distinctions : Nonempty (DistinguishingStructure SinkContent) :=
  ⟨sinkLiteralIdentity.symm
    { predicate := fun n => n = 0
      yes_witness := ⟨0, rfl⟩
      no_witness := ⟨1, by norm_num⟩ }⟩

/-- **F — GPN-STRONG AT THE SINK. Every distinction on generated content is sourced by its
generator.** Every distinguishing structure on the content at the sink agrees, on every content, with
exactly one distinguishing structure on the passage count. -/
theorem every_distinction_at_the_sink_is_the_generators (ds : DistinguishingStructure SinkContent) :
    ∃! dc : DistinguishingStructure ℕ, ∀ n : ℕ, ds.predicate (ofPassages n) ↔ dc.predicate n := by
  refine ⟨sinkLiteralIdentity ds, fun n => (sinkLiteralIdentity_predicate ds n).symm, ?_⟩
  intro dc' h
  exact ds_ext (funext fun n => propext ((h n).symm.trans (sinkLiteralIdentity_predicate ds n).symm))

/-! ## §5 — the weld's presentations, the position, and the two views of one landing -/

/-- **F — THE DEPOSIT LANDS AT EVERY PRESENTATION'S WELD LOCUS.** What the return of passage `n`
deposits lands
* on the depth ruler at `½`, the locus the ends' exchange fixes;
* on the cells at the within closure, which spans exactly that locus;
* on the scale ruler at `φ`;
* on the phase circle at the half-turn: fixed by the circle's reversal, and not the bedrock. -/
theorem the_deposit_lands_at_each_presentations_locus (n : ℕ) :
    (residue 1 (depth (2 * n + 1)) = 1 / 2 ∧
      feScale (residue 1 (depth (2 * n + 1))) = residue 1 (depth (2 * n + 1))) ∧
    span (1 / 2) bridgeCell = {residue 1 (depth (2 * n + 1))} ∧
    scaleAddress (residue 1 (depth (2 * n + 1))) = phi ∧
    (phase (2 * n + 1) = half ∧ -phase (2 * n + 1) = phase (2 * n + 1) ∧ phase (2 * n + 1) ≠ 0) := by
  have hr := (the_carry_after_the_forward_leg n).1
  have hp := (the_isometric_register_preserves_every_passage n).2
  refine ⟨⟨hr, by rw [hr]; unfold feScale; norm_num⟩, by rw [hr]; exact bridge_span,
    by rw [hr]; exact RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection.scaleAddress_half,
    hp, ?_, by rw [hp]; exact half_ne_zero⟩
  rw [hp]
  exact neg_eq_of_add_eq_zero_left half_add_half

/-- **F — the deposit's phase is its within-rung residue, read on the circle**: the residue `½`, fixed by
the ends' exchange, reads as the half-turn; the landing's residue `0`, moved by the exchange, reads as
`0`. Both are fixed by the circle's reversal, and the ruler separates them. -/
theorem the_deposits_phase_is_its_residue (n : ℕ) :
    phase (2 * n + 1) = ((residue 1 (depth (2 * n + 1)) : ℝ) : PhaseCircle) ∧
    residue 1 (depth (2 * n + 1)) = 1 / 2 ∧
    phase (2 * (n + 1)) = ((residue 1 (depth (2 * (n + 1))) : ℝ) : PhaseCircle) ∧
    residue 1 (depth (2 * (n + 1))) = 0 ∧
    feScale (1 / 2) = 1 / 2 ∧ feScale 0 ≠ 0 :=
  ⟨RET.Convergence.TheLandingsAreThePassageCount.phase_is_the_residue_on_the_circle _,
   (the_carry_after_the_forward_leg n).1,
   RET.Convergence.TheLandingsAreThePassageCount.phase_is_the_residue_on_the_circle _,
   (RET.Convergence.ThePassageCountIsTheReturnCount.the_carry_after_the_return_leg (n + 1)).1,
   by unfold feScale; norm_num, by unfold feScale; norm_num⟩

/-- **F — every content at the sink is fixed by the ends' exchange**, its source and sink roles
reconciled; on the depth ruler this reads as the weld locus `½`, and its phase is the half-turn. -/
theorem every_deposit_is_fixed_by_the_exchange (x : SinkContent) :
    feScale x.pos = x.pos ∧ x.pos = 1 / 2 ∧ x.ph = half := by
  obtain ⟨p, n, rfl⟩ := x
  show feScale (sinkPoint n).2.1 = (sinkPoint n).2.1 ∧ (sinkPoint n).2.1 = 1 / 2 ∧
    (sinkPoint n).2.2 = half
  rw [sinkPoint_eq]
  refine ⟨?_, rfl, rfl⟩
  show feScale (1 / 2) = 1 / 2
  unfold feScale; norm_num

/-- **F — the within-rung position sources no distinction.** No distinguishing structure on the sink's
content is invariant under its within-rung position. -/
theorem the_position_sources_no_distinction (ds : DistinguishingStructure SinkContent)
    (h : ∀ x y : SinkContent, x.pos = y.pos → (ds.predicate x ↔ ds.predicate y)) : False := by
  obtain ⟨x, hx⟩ := ds.yes_witness
  obtain ⟨y, hy⟩ := ds.no_witness
  exact hy ((h x y (by rw [(every_deposit_is_fixed_by_the_exchange x).2.1,
    (every_deposit_is_fixed_by_the_exchange y).2.1])).mp hx)

/-- **F — THE TWO VIEWS OF ONE LANDING.** Read from its own rung the return of passage `n` deposits at
`(n, ½, half)`, the within-rung position fixed by the ends' exchange; read from the next passage it lands
at `(n + 1, 0, 0)`, an end of its rung. -/
theorem the_two_views_of_one_landing (n : ℕ) :
    sinkPoint n = ((n : ℤ), 1 / 2, half) ∧ feScale (1 / 2) = 1 / 2 ∧
    landingPoint (n + 1) = (((n + 1 : ℕ) : ℤ), 0, 0) ∧ feScale 0 ≠ 0 :=
  ⟨sinkPoint_eq n, by unfold feScale; norm_num, landingPoint_eq (n + 1),
   by unfold feScale; norm_num⟩

/-! ## §6 — capstone -/

/-- **F (capstone) — GPN-strong at both ends of Nothing's arrow.**

(i) At the source: under Privation and Predication a carrier bears no distinguishing structure.
(ii) A count the collapse translates and the section conserves is conserved by the collapse after the
section; the number of returns is a count the collapse and the section conserve and the integration
advances by one.
(iii) At the sink: the content the returns deposit is inhabited and carries distinguishing structures,
and it is exactly the passage count, `ℕ ≃ SinkContent`.
(iv) Every distinguishing structure on it agrees with exactly one on the passage count.
(v) Every content is fixed by the ends' exchange, so the within-rung position sources no
distinction. -/
theorem gpn_strong_at_both_ends {α : Type} :
    (∀ (β : Type), Privation β → Predication β → ¬ Nonempty (DistinguishingStructure β)) ∧
    ((∀ (κ : GenF α → ℤ) (a : ℤ), (∀ q, κ (gccF q) = κ q + a) → (∀ q, κ (granularF q) = κ q) →
      a = 0 ∧ ∀ q, κ (gccF (granularF q)) = κ q) ∧
      ∃ κ : GenF α → ℤ, (∀ q, κ (gccF q) = κ q) ∧ (∀ q, κ (granularF q) = κ q) ∧
        (∀ q, κ (integrationF q) = κ q + 1) ∧ κ (GenF.mk Gen.irc) = 0) ∧
    Nonempty SinkContent ∧
    Nonempty (DistinguishingStructure SinkContent) ∧
    Function.Bijective ofPassages ∧
    (∀ ds : DistinguishingStructure SinkContent,
      ∃! dc : DistinguishingStructure ℕ, ∀ n : ℕ, ds.predicate (ofPassages n) ↔ dc.predicate n) ∧
    (∀ x : SinkContent, feScale x.pos = x.pos) :=
  ⟨fun β priv pred => GPNStrong_typed β priv pred,
   ⟨fun κ a hgcc hsec => the_forward_collapse_and_the_carry_carry_no_count κ a hgcc hsec,
    the_return_carries_the_count⟩,
   the_sink_is_inhabited,
   the_sink_carries_distinctions,
   ⟨ofPassages_injective, ofPassages_surjective⟩,
   every_distinction_at_the_sink_is_the_generators,
   fun x => (every_deposit_is_fixed_by_the_exchange x).1⟩

/-! ## Axiom footprint -/

#print axioms the_forward_collapse_and_the_carry_carry_no_count
#print axioms returnCount_respects
#print axioms the_return_carries_the_count
#print axioms sinkPoint_eq
#print axioms ofPassages_injective
#print axioms ofPassages_surjective
#print axioms the_sink_is_inhabited
#print axioms sinkLiteralIdentity_predicate
#print axioms the_sink_carries_distinctions
#print axioms every_distinction_at_the_sink_is_the_generators
#print axioms the_deposit_lands_at_each_presentations_locus
#print axioms the_deposits_phase_is_its_residue
#print axioms every_deposit_is_fixed_by_the_exchange
#print axioms the_position_sources_no_distinction
#print axioms the_two_views_of_one_landing
#print axioms gpn_strong_at_both_ends

end RET.Convergence.TheSinksDistinctionsAreTheGenerators
