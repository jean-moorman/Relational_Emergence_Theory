/-
Copyright (c) 2026 RET program. GPL-3.0.

# CanonicalCouplingOrder — `Prec` on `Coupling`, whose chain edges are propositions of
  `EachCouplingActsOnItsPredecessorsOutput` and `TheCarryIsSplitAtTheCollapsesWeld` naming both couplings'
  objects; `rank` is the unique bounded
  rank respecting `Prec`; and on `Position` the shipped `scopeOfProfile` gives `lossy` at IRC, `limitOnly`
  at integration and `finiteExact` at the five positions between, which `dualScope` fixes while swapping
  the two ends

## `Prec`

`Prec` is a match table on `Coupling × Coupling`: at twelve pairs its value is a proposition, and at
every other pair it is `False` (`no_prec_off_the_edges`). Each of the twelve is a theorem of
`EachCouplingActsOnItsPredecessorsOutput` or of `TheCarryIsSplitAtTheCollapsesWeld`
(`every_edge_is_discharged`):

| edge | proposition | objects named |
|---|---|---|
| irc → gcc | `the_collapse_welds_the_arrows_ends` | `Source`, `Sink`, `gccCollapse` |
| gcc → granular | `∀ s, legExchange (carryContent s) = carryContent s ↔ gccCollapse s = s` | `gccCollapse`, `carryContent`, `legExchange` |
| gcc → phase, granular → phase | `∀ s, reconcileLegs (carryContent s) = carryContent (gccCollapse s)` | `gccCollapse`, `carryContent`, `reconcileLegs` |
| phase → internal | `hosting_loses_nothing_where_phase_fixes_the_carry` | `reconcileLegs`, `carryContent`, `host` |
| internal → crossView | `intermixing_composes_the_hosted_contents` | `host`, `ambientCarry` |
| each of the six → integration | `TheReturnClosesAfterTheForwardLeg` | `Leg`, `ambientCarry`, `theReturn`, `readAt` |

`carryContent s` (a definition, `TheCarryIsSplitAtTheCollapsesWeld`) is `systole * s.re` at the
position of `D`, `systole * s.im` at the position of `B`, and `systole * (1 - s.re)` at the position
of `S`. `gcc → granular` is
`TheCarryIsSplitAtTheCollapsesWeld.the_carry_is_symmetric_iff_the_collapse_fixes`: the leg exchange
(a definition: the contents at the positions of `D` and `S` exchanged; proved there to be the
trinary's exchange `D ↔ S` acting on the positions) fixes `carryContent s` exactly when
`gccCollapse` fixes `s`. `gcc → phase` and `granular → phase` are
`phase_after_the_carry_is_the_carry_after_the_collapse`: the legs' mean (a definition) of
`carryContent s` is `carryContent (gccCollapse s)`. `phase → internal` is
`EachCouplingActsOnItsPredecessorsOutput.hosting_loses_nothing_where_phase_fixes_the_carry`: on a
view, `host T` identifies no two contents whose carried contents the legs' mean fixes. The
statements on `ℂ`
(`EachCouplingActsOnItsPredecessorsOutput.the_carry_agrees_with_the_collapse_exactly_on_its_image`,
`phase_fixes_exactly_the_agreement`, `hosting_loses_nothing_on_reconciled_content`) remain theorems
there; they are not edges of `Prec`.

The six edges into `integration` share one proposition: the one leg departing from where the forward
leg arrives is the return leg, no leg departs from where the return leg arrives
(`TheTwoLegsAreTheMinimalBinary.the_leg_after_the_forward_leg`, `nothing_departs_from_the_sink`), and
`theReturn` of `ambientCarry` of whole-pitch windings is `0` at every view
(`the_return_closes_the_intermixed_content`) while `readAt` reads each non-zero one as non-zero
(`the_intermixed_windings_are_visible_on_the_cover`), and `theReturn` is `readAt` taken in
`IsometricRegister`. With `theReturn` replaced by the constantly-zero map the proposition fails
(`EachCouplingActsOnItsPredecessorsOutput.the_zero_map_fails_the_return_ground`). Which proposition sits at which pair is the
table's; the table is not derived here.

## The order

`unique_linearization`: any `r : Coupling → ℕ` bounded by seven with `Prec p c → r p < r c` is `rank`.
The six chain edges alone pin it (`uniqueness_needs_only_the_chain`), and dropping any one of them admits
a second bounded rank respecting the rest (`each_chain_edge_is_necessary`). A relation containing `Prec`
pins the same rank (`extension_determines_the_same_order`, `forward_extension_is_still_pinned`), and
`Sink` bears no distinguishing structure (`the_end_of_the_chain_bears_no_structure`); assembled as
`completeness_is_immaterial`. At each stage below seven exactly one coupling has every `Prec`-predecessor
of rank below the stage and is not itself below it (`exactly_one_becomes_available`).

Also proved, and not used by `Prec`: the four IRC labels are distinct and their `viewsOf` differ
(`irc_loci_are_four`, `irc_loci_are_differentiated`); `gccF` is idempotent
(`the_collapse_is_idempotent`); a left inverse makes a map injective and its inverse surjective
(`section_presupposes_retraction`); `transmit` is injective and `gccCollapse` has zero `radialDisp`
(`carry_is_faithful_collapse_is_lossy`, `carry_agrees_with_collapse_on_its_image`); a return face of `σ`
needs an inhabited `Weld σ`, and `Weld zUnifier` is inhabited (`phase_forcing_condition`,
`phase_condition_is_met`); every endomorphism of a subsingleton is the identity
(`internal_is_trivial_without_a_bearing_carrier`); a `ScopeLegs` pair on a source type with only the
identity endomorphism has trivial round trip, and the shipped `crossViewLegs` does not
(`crossView_is_degenerate_without_internal_content`, `the_shipped_crossView_is_non_degenerate`,
`nondegenerate_crossView_forces_a_nontrivial_endomorphism`); both legs exist at every carrier and
`Prior Source Sink` (`the_forward_leg_is_automatic`, `the_return_leg_is_automatic`,
`the_arrow_points_from_source_to_sink`).

## The ambient beside the seven

`Position` carries `ambient` beside the seven, and the within-predicates exclude it by the clause
`q ≠ ambient`. `Step` is read off `rank`;
`ReturnLeg` runs from integration to the ambient (`return_lands_outside_the_passage`).

| position | (receives, sends) within | `scopeOfProfile` |
|---|---|---|
| IRC | (false, true) | `lossy` |
| GCC, granular, phase, internal, cross-view | (true, true) | `finiteExact` |
| integration | (true, false) | `limitOnly` |

(`the_profiles`, `the_meta_trinary`.) The `finiteExact` positions number five (`window_card`,
`window_is_the_gcc_span`). `dualScope` is the map the reversal of `Step` induces
(`dualScope_is_induced_by_the_reversal`); it fixes the window and swaps IRC's and integration's scopes
(`reversal_fixes_the_window`, `reversal_swaps_the_poles`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.SevenCouplingTowerLevels
import RET.Convergence.GranularAmbientViewAsPointing
import RET.Convergence.ReturnFaceIsTheSymmetrization
import RET.Convergence.GPNStrongFullCouplingLaws
import RET.Convergence.TrinaryRegistersAndTheCrossViewLegs
import RET.Convergence.EachCouplingActsOnItsPredecessorsOutput
import RET.Convergence.TheCarryIsSplitAtTheCollapsesWeld
import RET.Neuro.DualScopeIsTheRegisterExchange
import RET.Neuro.IndividuationTypesAreSeven
import RET.Philosophy.Q2Undifferentiated
import RET.Philosophy.Q3SelfRelation
import RET.Philosophy.PriorityFromInitiality
import RET.Philosophy.TheTwoLegsAreTheMinimalBinary
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.CanonicalCouplingOrder

open RET.Neuro.ScopeIsIndexedByTheVertex (Scope)
open RET.Neuro.DualScopeIsTheRegisterExchange
  (scopeOfProfile dualScope dualScope_involutive dualScope_fixes_only_the_bridge
   dualScope_swaps_the_poles)
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (EdgeLabel Vertex)
open RET.Neuro.IndividuationTypesAreSeven (viewsOf empty_type_is_realised)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (forward_leg_is_automatic return_leg_is_automatic Leg)
open RET.Philosophy.PriorityFromInitiality (Source Sink Prior source_prior_of_inhabited sinkPoint)
open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped
  (DistinguishingStructure no_DistinguishingStructure_of_empty)
open RET.Convergence.GranularAmbientViewAsPointing
  (transmit radialDisp transmit_faithful transmit_injective collapse_overwrites_radial
   collapse_eq_transmit_iff_onLine closure_is_radial_vanishing)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Convergence.ReturnFaceIsTheSymmetrization
  (IsReturnFace Weld no_returnFace_of_fixedPointFree weld_nonempty_of_returnFace
   FE_weld_is_inhabited)
open RET.Convergence.GPNStrongSevenCouplingGeneration (Gen)
open RET.Convergence.TrinaryRegistersAndTheCrossViewLegs (ScopeLegs roundTrip)
open RET.Convergence.GPNStrongFullCouplingLaws (GenF gccF gccF_idem)
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier)
open RET.Convergence.TheViewsContentsComposeOnTheirPositions (ambientCarry readAt)
open RET.Convergence.EachCouplingActsOnItsPredecessorsOutput
  (host theReturn the_collapse_welds_the_arrows_ends
   hosting_loses_nothing_where_phase_fixes_the_carry intermixing_composes_the_hosted_contents
   the_return_follows_the_forward_leg_and_closes_the_intermixed_content)
open RET.Convergence.TheCarryIsSplitAtTheCollapsesWeld
  (legExchange reconcileLegs carryContent the_carry_is_symmetric_iff_the_collapse_fixes
   phase_after_the_carry_is_the_carry_after_the_collapse)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch)
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (CD)
open RET.Convergence.TheReturnClosesTheIsometricRegister (IsometricRegister)

/-! ## §1 — theorems on the couplings' objects -/

/-! ### the IRC labels -/

/-- **F — the four IRC labels are distinct.** -/
theorem irc_loci_are_four :
    ({EdgeLabel.IRC_A, EdgeLabel.IRC_D, EdgeLabel.IRC_B, EdgeLabel.IRC_S} :
      Finset EdgeLabel).card = 4 := by decide

/-- **F — `viewsOf IRC_A` differs from `viewsOf IRC_D`.** -/
theorem irc_loci_are_differentiated : viewsOf EdgeLabel.IRC_A ≠ viewsOf EdgeLabel.IRC_D := by
  decide

/-- **F — `viewsOf IRC_A = ∅`.** -/
theorem ambient_bedrock_individuates_nothing : viewsOf EdgeLabel.IRC_A = ∅ :=
  empty_type_is_realised

/-- The distinguishing structure on `Finset Vertex` given by the two distinct values
`viewsOf IRC_A ≠ viewsOf IRC_D` (`Q2_distinct_inhabitants_give_DS`). -/
def bedrock_distinguishing_structure : DistinguishingStructure (Finset RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex) :=
  RET.Philosophy.Q2Undifferentiated.Q2_distinct_inhabitants_give_DS irc_loci_are_differentiated

/-- **F — `Nothing` bears no distinguishing structure.** -/
theorem nothing_bears_no_such_structure :
    ¬ Nonempty (DistinguishingStructure RET.Philosophy.PriorityFromInitiality.Nothing.{0}) :=
  RET.Philosophy.PriorityFromInitiality.nothing_bears_no_distinguishing_structure

/-- **F — `gccF` is idempotent.** -/
theorem the_collapse_is_idempotent (q : GenF Empty) : gccF (gccF q) = gccF q := gccF_idem q

/-! ### `gccCollapse` and `transmit` -/

/-- **F — a left inverse makes a map injective and its inverse surjective**: if `r ∘ s = id` then `s`
is injective and `r` is onto. Over arbitrary carriers. -/
theorem section_presupposes_retraction {A B : Type*} (s : A → B) (r : B → A)
    (h : ∀ a, r (s a) = a) : Function.Injective s ∧ Function.Surjective r := by
  constructor
  · intro a a' hs
    have : r (s a) = r (s a') := by rw [hs]
    rwa [h a, h a'] at this
  · intro a; exact ⟨s a, h a⟩

/-- **F — `transmit` is injective, and every value of `gccCollapse` has zero `radialDisp`.** -/
theorem carry_is_faithful_collapse_is_lossy :
    Function.Injective transmit ∧ (∀ s : ℂ, radialDisp (gccCollapse s) = 0) :=
  ⟨transmit_injective, collapse_overwrites_radial⟩

/-- **F — `gccCollapse s = transmit s` exactly when `radialDisp s = 0`, and `gccCollapse s` has zero
`radialDisp`.** -/
theorem carry_agrees_with_collapse_on_its_image (s : ℂ) :
    (gccCollapse s = transmit s ↔ radialDisp s = 0) ∧ radialDisp (gccCollapse s) = 0 := by
  refine ⟨?_, collapse_overwrites_radial s⟩
  rw [collapse_eq_transmit_iff_onLine s, closure_is_radial_vanishing s]

/-! ### return faces -/

/-- **F — over an arbitrary carrier, a return face of `σ` needs an inhabited `Weld σ`, and a
fixed-point-free `σ` has no return face.** -/
theorem phase_forcing_condition {X : Type*} [Nonempty X] (σ : X → X) :
    (∀ C : X → X, IsReturnFace σ C → ∃ x, x ∈ Weld σ) ∧
    ((∀ x, σ x ≠ x) → ∀ C : X → X, ¬ IsReturnFace σ C) :=
  ⟨fun C h => weld_nonempty_of_returnFace h,
   fun hfree C => no_returnFace_of_fixedPointFree hfree C⟩

/-- **F — `Weld zUnifier` is inhabited.** -/
theorem phase_condition_is_met : ∃ s : ℂ, s ∈ Weld zUnifier :=
  FE_weld_is_inhabited

/-! ### endomorphisms of a carrier with no distinction -/

/-- **F — every endomorphism of a subsingleton is the identity** (Q3). -/
theorem internal_is_trivial_without_a_bearing_carrier {α : Type} [Subsingleton α] (f : α → α) :
    f = id :=
  RET.Philosophy.Q3SelfRelation.Q3_self_relation_is_identity f

/-- **F — a `ScopeLegs` pair whose source type has only the identity endomorphism has trivial
round trip.** -/
theorem crossView_is_degenerate_without_internal_content
    {Src Tgt : Type} (L : ScopeLegs Src Tgt) (htriv : ∀ f : Src → Src, f = id) (x : Src) :
    roundTrip L x = x := by
  have h : (fun y : Src => roundTrip L y) = id := htriv _
  exact congrFun h x

/-- **F — the round trip of the shipped `crossViewLegs` is not the identity.** -/
theorem the_shipped_crossView_is_non_degenerate :
    ¬ (∀ x, roundTrip RET.Convergence.TrinaryRegistersAndTheCrossViewLegs.crossViewLegs x = x) :=
  RET.Convergence.TrinaryRegistersAndTheCrossViewLegs.crossView_is_non_degenerate

/-- **F — a `ScopeLegs` pair with non-trivial round trip has a source type with an endomorphism
other than the identity.** -/
theorem nondegenerate_crossView_forces_a_nontrivial_endomorphism
    {Src Tgt : Type} (L : ScopeLegs Src Tgt) (hnd : ¬ ∀ x, roundTrip L x = x) :
    ¬ (∀ f : Src → Src, f = id) :=
  fun htriv => hnd (fun x => crossView_is_degenerate_without_internal_content L htriv x)

/-! ### the legs -/

/-- **F (re-exported) — the forward leg exists at every carrier**: a map out of the source. -/
theorem the_forward_leg_is_automatic (β : Type) : Nonempty (Source.{0} → β) :=
  forward_leg_is_automatic β

/-- **F (re-exported) — the return leg exists at every carrier**: a map into the sink. -/
theorem the_return_leg_is_automatic (β : Type) : Nonempty (β → Sink.{0}) :=
  return_leg_is_automatic β

/-- **F — `Prior Source Sink`**: a map one way and none back, since the inhabited sink has no map into
the empty source. -/
theorem the_arrow_points_from_source_to_sink : Prior Source.{0} Sink.{0} :=
  source_prior_of_inhabited sinkPoint

/-- **Definition — the proposition shared by the six edges into `integration`**: the one leg departing
from where the forward leg arrives is the return leg; no leg departs from where the return leg arrives;
`theReturn` of `ambientCarry` of whole-pitch windings is `0` at every view; and `readAt` of that
content is non-zero at every view whose winding is non-zero; and `theReturn` is `readAt` taken in
`IsometricRegister`. -/
def TheReturnClosesAfterTheForwardLeg : Prop :=
  (∀ l : Leg, l.departure = Leg.forward.arrival ↔ l = .back) ∧
  (∀ l : Leg, l.departure ≠ Leg.back.arrival) ∧
  (∀ (n : Vertex → ℤ) (T : Vertex), T ≠ Vertex.A →
    theReturn (ambientCarry (fun U => (n U : ℝ) * pitch)) T = 0) ∧
  (∀ (n : Vertex → ℤ) (T : Vertex), T ≠ Vertex.A → n T ≠ 0 →
    readAt (ambientCarry (fun U => (n U : ℝ) * pitch)) T ≠ 0) ∧
  (∀ (x : CD (CD ℝ)) (T : Vertex), theReturn x T = (readAt x T : IsometricRegister))

/-- **F — it holds** (`the_return_follows_the_forward_leg_and_closes_the_intermixed_content`). -/
theorem the_return_closes_after_the_forward_leg : TheReturnClosesAfterTheForwardLeg :=
  the_return_follows_the_forward_leg_and_closes_the_intermixed_content

/-! ## §2 — the seven positions, and `Prec` -/

/-- The seven couplings. The ambient is not among them. -/
inductive Coupling
  | irc | gcc | granular | phase | internal | crossView | integration
  deriving DecidableEq, Repr, Fintype

/-- **`Prec`, a match table.** At each of twelve pairs its value is the statement of a theorem
of `EachCouplingActsOnItsPredecessorsOutput` or `TheCarryIsSplitAtTheCollapsesWeld`; at every other pair it
is `False`. At the six chain pairs the proposition names both couplings' objects (`Source`/`Sink`
and `gccCollapse`; `gccCollapse` and `carryContent`, `legExchange`; `carryContent`, `gccCollapse`
and `reconcileLegs`; `reconcileLegs`, `carryContent` and `host`; `host` and `ambientCarry`;
`ambientCarry` and `theReturn`).
`gcc → phase` and `granular → phase` share one proposition, and the six pairs into `integration` share
`TheReturnClosesAfterTheForwardLeg`. The assignment of propositions to pairs is the table's. -/
def Prec : Coupling → Coupling → Prop
  | .irc, .gcc =>
      gccCollapse ((Fintype.card Source.{0} : ℝ) : ℂ) = gccCollapse ((Fintype.card Sink.{0} : ℝ) : ℂ) ∧
      ∀ s : ℂ, (gccCollapse s).re = ((Fintype.card Source.{0} : ℝ) + (Fintype.card Sink.{0} : ℝ)) / 2
  | .gcc, .granular =>
      ∀ s : ℂ, legExchange (carryContent s) = carryContent s ↔ gccCollapse s = s
  | .gcc, .phase =>
      ∀ s : ℂ, reconcileLegs (carryContent s) = carryContent (gccCollapse s)
  | .granular, .phase =>
      ∀ s : ℂ, reconcileLegs (carryContent s) = carryContent (gccCollapse s)
  | .phase, .internal =>
      ∀ T : Vertex, T ≠ Vertex.A → ∀ s t : ℂ,
        reconcileLegs (carryContent s) = carryContent s →
        reconcileLegs (carryContent t) = carryContent t → host T s = host T t → s = t
  | .internal, .crossView =>
      ∀ s : Vertex → ℂ, ambientCarry (fun T => (s T).im) =
        host Vertex.D (s Vertex.D) + host Vertex.B (s Vertex.B) + host Vertex.S (s Vertex.S)
  | .irc, .integration       => TheReturnClosesAfterTheForwardLeg
  | .gcc, .integration       => TheReturnClosesAfterTheForwardLeg
  | .granular, .integration  => TheReturnClosesAfterTheForwardLeg
  | .phase, .integration     => TheReturnClosesAfterTheForwardLeg
  | .internal, .integration  => TheReturnClosesAfterTheForwardLeg
  | .crossView, .integration => TheReturnClosesAfterTheForwardLeg
  | _, _ => False

/-! ### the twelve edges, each discharged by a theorem of `EachCouplingActsOnItsPredecessorsOutput` or
`TheCarryIsSplitAtTheCollapsesWeld` -/

/-- **F — irc → gcc**: `gccCollapse` sends the source's and the sink's degrees to one point, and the
real part of each of its values is their half-sum (`the_collapse_welds_the_arrows_ends`). -/
theorem prec_irc_gcc : Prec .irc .gcc := the_collapse_welds_the_arrows_ends

/-- **F — gcc → granular**: for every `s`, `legExchange (carryContent s) = carryContent s` exactly
when `gccCollapse s = s` (`the_carry_is_symmetric_iff_the_collapse_fixes`). -/
theorem prec_gcc_granular : Prec .gcc .granular :=
  the_carry_is_symmetric_iff_the_collapse_fixes

/-- **F — gcc → phase**: for every `s`, `reconcileLegs (carryContent s) =
carryContent (gccCollapse s)` (`phase_after_the_carry_is_the_carry_after_the_collapse`). -/
theorem prec_gcc_phase : Prec .gcc .phase := phase_after_the_carry_is_the_carry_after_the_collapse

/-- **F — granular → phase**: the same proposition as gcc → phase
(`phase_after_the_carry_is_the_carry_after_the_collapse`). -/
theorem prec_granular_phase : Prec .granular .phase :=
  phase_after_the_carry_is_the_carry_after_the_collapse

/-- **F — phase → internal**: on a view `T ≠ A`, if `reconcileLegs` fixes `carryContent s` and
`carryContent t` and `host T s = host T t`, then `s = t`
(`hosting_loses_nothing_where_phase_fixes_the_carry`). -/
theorem prec_phase_internal : Prec .phase .internal :=
  fun T hT _ _ hs ht h => hosting_loses_nothing_where_phase_fixes_the_carry T hT hs ht h

/-- **F — internal → crossView**: `ambientCarry` of the three imaginary parts is the sum of the three
hosted contents (`intermixing_composes_the_hosted_contents`). -/
theorem prec_internal_crossView : Prec .internal .crossView :=
  intermixing_composes_the_hosted_contents

/-- **F — irc → integration** (`the_return_closes_after_the_forward_leg`). -/
theorem prec_irc_integration : Prec .irc .integration := the_return_closes_after_the_forward_leg

/-- **F — gcc → integration** (`the_return_closes_after_the_forward_leg`). -/
theorem prec_gcc_integration : Prec .gcc .integration := the_return_closes_after_the_forward_leg

/-- **F — granular → integration** (`the_return_closes_after_the_forward_leg`). -/
theorem prec_granular_integration : Prec .granular .integration :=
  the_return_closes_after_the_forward_leg

/-- **F — phase → integration** (`the_return_closes_after_the_forward_leg`). -/
theorem prec_phase_integration : Prec .phase .integration := the_return_closes_after_the_forward_leg

/-- **F — internal → integration** (`the_return_closes_after_the_forward_leg`). -/
theorem prec_internal_integration : Prec .internal .integration :=
  the_return_closes_after_the_forward_leg

/-- **F — crossView → integration** (`the_return_closes_after_the_forward_leg`). -/
theorem prec_crossView_integration : Prec .crossView .integration :=
  the_return_closes_after_the_forward_leg

/-- **F — all twelve edges are discharged.** -/
theorem every_edge_is_discharged :
    Prec .irc .gcc ∧ Prec .gcc .granular ∧ Prec .gcc .phase ∧ Prec .granular .phase ∧
    Prec .phase .internal ∧ Prec .internal .crossView ∧
    Prec .irc .integration ∧ Prec .gcc .integration ∧ Prec .granular .integration ∧
    Prec .phase .integration ∧ Prec .internal .integration ∧ Prec .crossView .integration :=
  ⟨prec_irc_gcc, prec_gcc_granular, prec_gcc_phase, prec_granular_phase, prec_phase_internal,
   prec_internal_crossView, prec_irc_integration, prec_gcc_integration, prec_granular_integration,
   prec_phase_integration, prec_internal_integration, prec_crossView_integration⟩

/-- The rank of a coupling; `unique_linearization` shows it is the only bounded rank respecting `Prec`. -/
def rank : Coupling → ℕ
  | .irc => 0 | .gcc => 1 | .granular => 2 | .phase => 3
  | .internal => 4 | .crossView => 5 | .integration => 6

theorem rank_lt_seven (c : Coupling) : rank c < 7 := by cases c <;> decide

theorem rank_injective : Function.Injective rank := by
  intro a b h; cases a <;> cases b <;> simp_all [rank]

/-- **F — `rank` respects `Prec`.** Case analysis over the forty-nine ordered pairs: at the twelve
edges the inequality is decided, and at the other thirty-seven `Prec` is `False`. -/
theorem prec_sound : ∀ p c : Coupling, Prec p c → rank p < rank c := by
  intro p c h
  cases p <;> cases c <;> first | exact h.elim | decide

/-- **F — off the twelve edges `Prec` is `False`.** -/
theorem no_prec_off_the_edges (p c : Coupling)
    (h : ¬ (p = .irc ∧ c = .gcc) ∧ ¬ (p = .gcc ∧ c = .granular) ∧
         ¬ (p = .gcc ∧ c = .phase) ∧ ¬ (p = .granular ∧ c = .phase) ∧
         ¬ (p = .phase ∧ c = .internal) ∧ ¬ (p = .internal ∧ c = .crossView) ∧
         ¬ (p = .irc ∧ c = .integration) ∧ ¬ (p = .gcc ∧ c = .integration) ∧
         ¬ (p = .granular ∧ c = .integration) ∧ ¬ (p = .phase ∧ c = .integration) ∧
         ¬ (p = .internal ∧ c = .integration) ∧ ¬ (p = .crossView ∧ c = .integration)) :
    ¬ Prec p c := by
  cases p <;> cases c <;>
    first
      | exact fun hp => hp.elim
      | exact fun _ => by simp_all

/-! ## §3 — any bounded rank respecting `Prec` is `rank` -/

/-- **F — the linearization is unique.** Any `r : Coupling → ℕ` bounded by seven that respects `Prec`
is `rank`. Injectivity of `r` is not assumed. -/
theorem unique_linearization (r : Coupling → ℕ)
    (hbound : ∀ c, r c < 7) (hmono : ∀ p c, Prec p c → r p < r c) : r = rank := by
  have h1 : r .irc < r .gcc := hmono _ _ prec_irc_gcc
  have h2 : r .gcc < r .granular := hmono _ _ prec_gcc_granular
  have h3 : r .granular < r .phase := hmono _ _ prec_granular_phase
  have h4 : r .phase < r .internal := hmono _ _ prec_phase_internal
  have h5 : r .internal < r .crossView := hmono _ _ prec_internal_crossView
  have h6 : r .crossView < r .integration := hmono _ _ prec_crossView_integration
  have b : r Coupling.integration < 7 := hbound _
  funext c
  cases c <;> simp only [rank] <;> omega

/-- **F — `rank` itself is bounded by seven and respects `Prec`.** -/
theorem rank_is_compatible :
    (∀ c, rank c < 7) ∧ (∀ p c, Prec p c → rank p < rank c) :=
  ⟨rank_lt_seven, prec_sound⟩

/-! ### §3b — the six chain edges pin `rank`, and none of them can be dropped

`unique_linearization` uses six of the twelve edges, the chain
`irc ≺ gcc ≺ granular ≺ phase ≺ internal ≺ crossView ≺ integration`. -/

/-- A rank **respects `Prec` except at one edge**. -/
def RespectsExcept (r : Coupling → ℕ) (skip : Coupling × Coupling) : Prop :=
  ∀ p c : Coupling, Prec p c → (p, c) ≠ skip → r p < r c

/-- The alternative order obtained by exchanging two positions. Used only as a witness. -/
def swapRank (a b : Coupling) : Coupling → ℕ :=
  fun c => if c = a then rank b else if c = b then rank a else rank c

/-- **F — the six chain inequalities alone pin `rank`.** So `gcc ≺ phase` and the five non-chain
edges into `integration` (`irc`, `gcc`, `granular`, `phase`, `internal` ≺ `integration`) add no
constraint to the rank. -/
theorem uniqueness_needs_only_the_chain (r : Coupling → ℕ)
    (hbound : ∀ c, r c < 7)
    (h1 : r .irc < r .gcc) (h2 : r .gcc < r .granular) (h3 : r .granular < r .phase)
    (h4 : r .phase < r .internal) (h5 : r .internal < r .crossView)
    (h6 : r .crossView < r .integration) : r = rank := by
  have b : r Coupling.integration < 7 := hbound _
  funext c
  cases c <;> simp only [rank] <;> omega

/-- **F — every chain edge is necessary.** For each of the six, some bounded rank other than `rank`
respects every other edge of `Prec`. The witness exchanges the two ranks the dropped edge
separated. -/
theorem each_chain_edge_is_necessary :
    (∃ r, (∀ c, r c < 7) ∧ RespectsExcept r (.irc, .gcc) ∧ r ≠ rank) ∧
    (∃ r, (∀ c, r c < 7) ∧ RespectsExcept r (.gcc, .granular) ∧ r ≠ rank) ∧
    (∃ r, (∀ c, r c < 7) ∧ RespectsExcept r (.granular, .phase) ∧ r ≠ rank) ∧
    (∃ r, (∀ c, r c < 7) ∧ RespectsExcept r (.phase, .internal) ∧ r ≠ rank) ∧
    (∃ r, (∀ c, r c < 7) ∧ RespectsExcept r (.internal, .crossView) ∧ r ≠ rank) ∧
    (∃ r, (∀ c, r c < 7) ∧ RespectsExcept r (.crossView, .integration) ∧ r ≠ rank) := by
  refine ⟨⟨swapRank .irc .gcc, ?_, ?_, ?_⟩, ⟨swapRank .gcc .granular, ?_, ?_, ?_⟩,
          ⟨swapRank .granular .phase, ?_, ?_, ?_⟩, ⟨swapRank .phase .internal, ?_, ?_, ?_⟩,
          ⟨swapRank .internal .crossView, ?_, ?_, ?_⟩,
          ⟨swapRank .crossView .integration, ?_, ?_, ?_⟩⟩ <;>
    first
      | (intro c; cases c <;> decide)
      | (intro p c h hne
         cases p <;> cases c <;>
           first | exact h.elim | exact absurd rfl hne | decide)
      | (intro hc; exact absurd (congrFun hc Coupling.irc) (by decide))
      | (intro hc; exact absurd (congrFun hc Coupling.gcc) (by decide))
      | (intro hc; exact absurd (congrFun hc Coupling.granular) (by decide))
      | (intro hc; exact absurd (congrFun hc Coupling.phase) (by decide))
      | (intro hc; exact absurd (congrFun hc Coupling.internal) (by decide))
      | (intro hc; exact absurd (congrFun hc Coupling.crossView) (by decide))

/-! ### §3c — relations containing `Prec` -/

/-- An **extension** of `Prec`: any relation containing every edge of `Prec`. -/
def Extends (P : Coupling → Coupling → Prop) : Prop := ∀ p c, Prec p c → P p c

/-- **F — any extension pins the same rank.** A bounded rank respecting `P` respects `Prec`, hence is
`rank`. -/
theorem extension_determines_the_same_order (P : Coupling → Coupling → Prop) (hP : Extends P)
    (r : Coupling → ℕ) (hbound : ∀ c, r c < 7) (hmono : ∀ p c, P p c → r p < r c) : r = rank :=
  unique_linearization r hbound (fun p c h => hmono p c (hP p c h))

/-- **F — an extension that `rank` respects is respected by `rank` alone among bounded ranks.** -/
theorem forward_extension_is_still_pinned (P : Coupling → Coupling → Prop) (hP : Extends P)
    (hfwd : ∀ p c, P p c → rank p < rank c) :
    (∀ p c, P p c → rank p < rank c) ∧
    (∀ r : Coupling → ℕ, (∀ c, r c < 7) → (∀ p c, P p c → r p < r c) → r = rank) :=
  ⟨hfwd, fun r hb hm => extension_determines_the_same_order P hP r hb hm⟩

/-- **F — `Sink` bears no distinguishing structure** (`Q3_no_DistinguishingStructure_under_undetermined`):
it is a subsingleton. -/
theorem the_end_of_the_chain_bears_no_structure : ¬ Nonempty (DistinguishingStructure Sink.{0}) :=
  RET.Philosophy.Q3SelfRelation.Q3_no_DistinguishingStructure_under_undetermined

/-- **F — a distinguishing structure on `Sink` gives `False`.** -/
theorem no_forcing_issues_from_the_returned (ds : DistinguishingStructure Sink.{0}) : False :=
  the_end_of_the_chain_bears_no_structure ⟨ds⟩

/-- **F (assembled).**
(i) Any extension of `Prec` pins `rank` among bounded ranks.
(ii) An extension that `rank` respects is respected by `rank` alone among bounded ranks.
(iii) `Sink` bears no distinguishing structure. -/
theorem completeness_is_immaterial :
    (∀ (P : Coupling → Coupling → Prop), Extends P →
      ∀ r : Coupling → ℕ, (∀ c, r c < 7) → (∀ p c, P p c → r p < r c) → r = rank) ∧
    (∀ (P : Coupling → Coupling → Prop), Extends P → (∀ p c, P p c → rank p < rank c) →
      ∀ r : Coupling → ℕ, (∀ c, r c < 7) → (∀ p c, P p c → r p < r c) → r = rank) ∧
    (¬ Nonempty (DistinguishingStructure Sink.{0})) :=
  ⟨fun P hP r hb hm => extension_determines_the_same_order P hP r hb hm,
   fun P hP hfwd r hb hm => (forward_extension_is_still_pinned P hP hfwd).2 r hb hm,
   the_end_of_the_chain_bears_no_structure⟩

/-! ### the stagewise form: at each stage exactly one coupling is available -/

/-- A coupling is **manifest at stage `n`** when its position is below `n`. -/
def Manifest (n : ℕ) (c : Coupling) : Prop := rank c < n

/-- A coupling is **available at stage `n`** when it is not manifest at `n` and every
`Prec`-predecessor is. -/
def Available (n : ℕ) (c : Coupling) : Prop :=
  ¬ Manifest n c ∧ ∀ p, Prec p c → Manifest n p

/-- **F — every coupling of non-zero rank has a `Prec`-predecessor of rank one less.** -/
theorem has_immediate_predecessor (c : Coupling) (h : rank c ≠ 0) :
    ∃ p : Coupling, Prec p c ∧ rank p + 1 = rank c := by
  cases c
  · exact absurd rfl h
  · exact ⟨.irc, prec_irc_gcc, rfl⟩
  · exact ⟨.gcc, prec_gcc_granular, rfl⟩
  · exact ⟨.granular, prec_granular_phase, rfl⟩
  · exact ⟨.phase, prec_phase_internal, rfl⟩
  · exact ⟨.internal, prec_internal_crossView, rfl⟩
  · exact ⟨.crossView, prec_crossView_integration, rfl⟩

/-- **F — availability at stage `n` is exactly occupying position `n`.** -/
theorem available_iff_rank (n : ℕ) (c : Coupling) : Available n c ↔ rank c = n := by
  constructor
  · rintro ⟨hnm, hpre⟩
    have hge : n ≤ rank c := by
      unfold Manifest at hnm; omega
    rcases Nat.eq_zero_or_pos (rank c) with h0 | hpos
    · omega
    · obtain ⟨p, hp, hrp⟩ := has_immediate_predecessor c (by omega)
      have := hpre p hp
      unfold Manifest at this
      omega
  · intro h
    refine ⟨?_, ?_⟩
    · unfold Manifest; omega
    · intro p hp
      have := prec_sound p c hp
      unfold Manifest; omega

/-- **F — at each stage below seven exactly one coupling is available.** -/
theorem exactly_one_becomes_available (n : ℕ) (hn : n < 7) : ∃! c : Coupling, Available n c := by
  have hsurj : ∃ c : Coupling, rank c = n := by
    interval_cases n
    · exact ⟨.irc, rfl⟩
    · exact ⟨.gcc, rfl⟩
    · exact ⟨.granular, rfl⟩
    · exact ⟨.phase, rfl⟩
    · exact ⟨.internal, rfl⟩
    · exact ⟨.crossView, rfl⟩
    · exact ⟨.integration, rfl⟩
  obtain ⟨c, hc⟩ := hsurj
  refine ⟨c, (available_iff_rank n c).mpr hc, ?_⟩
  intro y hy
  exact rank_injective (((available_iff_rank n y).mp hy).trans hc.symm)

/-- **F — the canonical order, read off.** -/
theorem the_canonical_order :
    rank .irc = 0 ∧ rank .gcc = 1 ∧ rank .granular = 2 ∧ rank .phase = 3 ∧
    rank .internal = 4 ∧ rank .crossView = 5 ∧ rank .integration = 6 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## §4 — `Position`, `Step`, and the within-predicates -/

/-- A **position**: the seven couplings together with `ambient`. -/
inductive Position
  | ambient | irc | gcc | granular | phase | internal | crossView | integration
  deriving DecidableEq, Repr, Fintype

/-- The site a coupling occupies. -/
def site : Coupling → Position
  | .irc => .irc | .gcc => .gcc | .granular => .granular | .phase => .phase
  | .internal => .internal | .crossView => .crossView | .integration => .integration

theorem site_injective : Function.Injective site := by
  intro a b h; cases a <;> cases b <;> simp_all [site]

/-- **F — no coupling's `site` is `Position.ambient`.** -/
theorem ambient_is_not_a_coupling : ∀ c : Coupling, site c ≠ Position.ambient := by
  intro c; cases c <;> decide

/-- **`Step p q`**: `p` is `ambient` and `q` is `irc`, or `p` and `q` are the sites of couplings whose
ranks differ by one, `q`'s the larger. -/
def Step (p q : Position) : Prop :=
  (p = Position.ambient ∧ q = Position.irc) ∨
  (∃ c d : Coupling, p = site c ∧ q = site d ∧ rank d = rank c + 1)

instance (p q : Position) : Decidable (Step p q) := by unfold Step; infer_instance

/-- **`ReturnLeg p q`**: `p` is `integration` and `q` is `ambient`. -/
def ReturnLeg (p q : Position) : Prop :=
  p = Position.integration ∧ q = Position.ambient

/-- **F — `ReturnLeg integration ambient` holds, and no coupling's `site` is `ambient`.** -/
theorem return_lands_outside_the_passage :
    ReturnLeg Position.integration Position.ambient ∧
    ∀ c : Coupling, site c ≠ Position.ambient :=
  ⟨⟨rfl, rfl⟩, ambient_is_not_a_coupling⟩

/-- **Receives within**: some position other than `ambient` and other than `p` has a `Step` into `p`. -/
def ReceivesWithin (p : Position) : Prop :=
  ∃ q : Position, q ≠ Position.ambient ∧ q ≠ p ∧ Step q p

/-- **Sends within**: `p` has a `Step` into some position other than `ambient` and other than `p`. -/
def SendsWithin (p : Position) : Prop :=
  ∃ q : Position, q ≠ Position.ambient ∧ q ≠ p ∧ Step p q

instance (p : Position) : Decidable (ReceivesWithin p) := by unfold ReceivesWithin; infer_instance
instance (p : Position) : Decidable (SendsWithin p) := by unfold SendsWithin; infer_instance

/-- The two bits `(ReceivesWithin p, SendsWithin p)`. -/
def profile (p : Position) : Bool × Bool :=
  (decide (ReceivesWithin p), decide (SendsWithin p))

/-- **F — `irc` does not receive within.** -/
theorem irc_receives_nothing_within : ¬ ReceivesWithin Position.irc := by decide

/-- **F — `integration` does not send within.** -/
theorem integration_sends_nothing_within : ¬ SendsWithin Position.integration := by decide

/-- **F — every position other than `ambient` receives within or sends within.** -/
theorem no_isolated_position :
    ∀ p : Position, p ≠ Position.ambient → ReceivesWithin p ∨ SendsWithin p := by decide

/-- **F — the profiles**: `(false, true)` at `irc`, `(true, true)` at the five positions between,
`(true, false)` at `integration`. -/
theorem the_profiles :
    profile Position.irc = (false, true) ∧
    profile Position.gcc = (true, true) ∧
    profile Position.granular = (true, true) ∧
    profile Position.phase = (true, true) ∧
    profile Position.internal = (true, true) ∧
    profile Position.crossView = (true, true) ∧
    profile Position.integration = (true, false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## §5 — `scopeOfProfile` on the profiles -/

/-- The scope of a position: `scopeOfProfile` (`DualScopeIsTheRegisterExchange`) applied to
`profile p`. -/
def scopeAtPosition (p : Position) : Scope := scopeOfProfile (profile p)

/-- **F — `scopeAtPosition` is `lossy` at `irc`, `limitOnly` at `integration`, and `finiteExact` at
`gcc`, `granular`, `phase`, `internal` and `crossView`.** -/
theorem the_meta_trinary :
    scopeAtPosition Position.irc = Scope.lossy ∧
    scopeAtPosition Position.gcc = Scope.finiteExact ∧
    scopeAtPosition Position.granular = Scope.finiteExact ∧
    scopeAtPosition Position.phase = Scope.finiteExact ∧
    scopeAtPosition Position.internal = Scope.finiteExact ∧
    scopeAtPosition Position.crossView = Scope.finiteExact ∧
    scopeAtPosition Position.integration = Scope.limitOnly := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **F — `irc` and `integration` have different scopes.** -/
theorem the_poles_differ :
    scopeAtPosition Position.irc ≠ scopeAtPosition Position.integration := by decide

/-- The **window**: the positions whose scope is `finiteExact`. -/
def window : Finset Position :=
  Finset.univ.filter (fun p => scopeAtPosition p = Scope.finiteExact)

/-- **F — the window has five positions.** -/
theorem window_card : window.card = 5 := by decide

/-- **F — the window is `{gcc, granular, phase, internal, crossView}`.** -/
theorem window_is_the_gcc_span :
    window = {Position.gcc, Position.granular, Position.phase, Position.internal,
              Position.crossView} := by decide

/-- **F — `irc`, `integration` and `ambient` are not in the window.** -/
theorem poles_and_ambient_outside_the_window :
    Position.irc ∉ window ∧ Position.integration ∉ window ∧ Position.ambient ∉ window := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ## §6 — `Step` reversed, and `dualScope` -/

/-- **`MirrorStep p q`** is `Step q p`. -/
def MirrorStep (p q : Position) : Prop := Step q p

instance (p q : Position) : Decidable (MirrorStep p q) := by unfold MirrorStep; infer_instance

def ReceivesOnMirror (p : Position) : Prop :=
  ∃ q : Position, q ≠ Position.ambient ∧ q ≠ p ∧ MirrorStep q p

def SendsOnMirror (p : Position) : Prop :=
  ∃ q : Position, q ≠ Position.ambient ∧ q ≠ p ∧ MirrorStep p q

instance (p : Position) : Decidable (ReceivesOnMirror p) := by
  unfold ReceivesOnMirror; infer_instance
instance (p : Position) : Decidable (SendsOnMirror p) := by unfold SendsOnMirror; infer_instance

def mirrorProfile (p : Position) : Bool × Bool :=
  (decide (ReceivesOnMirror p), decide (SendsOnMirror p))

/-- **F — `mirrorProfile p` is `profile p` with its two bits swapped.** -/
theorem mirrorProfile_is_the_swap : ∀ p : Position, mirrorProfile p = Prod.swap (profile p) := by
  decide

/-- **F — at every position, `dualScope` of its scope is `scopeOfProfile` of its `mirrorProfile`.** -/
theorem dualScope_is_induced_by_the_reversal :
    ∀ p : Position, dualScope (scopeAtPosition p) = scopeOfProfile (mirrorProfile p) := by
  decide

/-- **F — `dualScope` fixes exactly `finiteExact`** (`dualScope_fixes_only_the_bridge`), **and it
fixes the scope of every position in the window** (decided over the window). -/
theorem reversal_fixes_the_window :
    (∀ s : Scope, dualScope s = s ↔ s = Scope.finiteExact) ∧
    (∀ p ∈ window, dualScope (scopeAtPosition p) = scopeAtPosition p) := by
  refine ⟨dualScope_fixes_only_the_bridge, ?_⟩
  decide

/-- **F — `dualScope` exchanges the scopes of `irc` and `integration`.** -/
theorem reversal_swaps_the_poles :
    dualScope (scopeAtPosition Position.irc) = scopeAtPosition Position.integration ∧
    dualScope (scopeAtPosition Position.integration) = scopeAtPosition Position.irc := by
  refine ⟨?_, ?_⟩ <;> decide

/-- **F — `dualScope` is an involution, and it exchanges `lossy` and `limitOnly`.** -/
theorem the_exchange_is_not_a_collapse :
    (∀ s : Scope, dualScope (dualScope s) = s) ∧
    (dualScope Scope.lossy = Scope.limitOnly ∧ dualScope Scope.limitOnly = Scope.lossy) :=
  ⟨dualScope_involutive, dualScope_swaps_the_poles⟩

/-! ## §7 — capstone -/

/-- **F (capstone) — `Prec`, `rank`, and the scopes of the positions.**

(i) All twelve edges of `Prec` hold, each by a theorem of `EachCouplingActsOnItsPredecessorsOutput` or
`TheCarryIsSplitAtTheCollapsesWeld`;
dropping the edge `irc → gcc` admits a second bounded rank respecting the rest.
(ii) Any bounded rank respecting `Prec` is `rank`, and at each stage below seven exactly one coupling is
available.
(iii) No coupling sits at the ambient's position; IRC receives nothing within and integration sends
nothing within.
(iv) `scopeOfProfile` gives `lossy` at IRC and `limitOnly` at integration; the `finiteExact` positions
are the five between, `{gcc, granular, phase, internal, crossView}`.
(v) `dualScope` is the map the reversal of `Step` induces, and it swaps IRC's and integration's
scopes. -/
theorem canonical_coupling_order :
    (Prec .irc .gcc ∧ Prec .gcc .granular ∧ Prec .gcc .phase ∧ Prec .granular .phase ∧
      Prec .phase .internal ∧ Prec .internal .crossView ∧
      Prec .irc .integration ∧ Prec .gcc .integration ∧ Prec .granular .integration ∧
      Prec .phase .integration ∧ Prec .internal .integration ∧ Prec .crossView .integration) ∧
    (∃ r, (∀ c, r c < 7) ∧ RespectsExcept r (.irc, .gcc) ∧ r ≠ rank) ∧
    (∀ r : Coupling → ℕ, (∀ c, r c < 7) → (∀ p c, Prec p c → r p < r c) → r = rank) ∧
    (∀ n : ℕ, n < 7 → ∃! c : Coupling, Available n c) ∧
    (∀ c : Coupling, site c ≠ Position.ambient) ∧
    (¬ ReceivesWithin Position.irc ∧ ¬ SendsWithin Position.integration) ∧
    (scopeAtPosition Position.irc = Scope.lossy ∧
      scopeAtPosition Position.integration = Scope.limitOnly) ∧
    (window.card = 5 ∧
      window = {Position.gcc, Position.granular, Position.phase, Position.internal,
                Position.crossView}) ∧
    (∀ p : Position, dualScope (scopeAtPosition p) = scopeOfProfile (mirrorProfile p)) ∧
    (dualScope (scopeAtPosition Position.irc) = scopeAtPosition Position.integration ∧
      dualScope (scopeAtPosition Position.integration) = scopeAtPosition Position.irc) :=
  ⟨every_edge_is_discharged, each_chain_edge_is_necessary.1,
   unique_linearization, exactly_one_becomes_available, ambient_is_not_a_coupling,
   ⟨irc_receives_nothing_within, integration_sends_nothing_within⟩,
   ⟨the_meta_trinary.1, the_meta_trinary.2.2.2.2.2.2⟩,
   ⟨window_card, window_is_the_gcc_span⟩,
   dualScope_is_induced_by_the_reversal, reversal_swaps_the_poles⟩

/-! ## Axiom footprint -/

#print axioms irc_loci_are_four
#print axioms irc_loci_are_differentiated
#print axioms ambient_bedrock_individuates_nothing
#print axioms nothing_bears_no_such_structure
#print axioms the_collapse_is_idempotent
#print axioms section_presupposes_retraction
#print axioms carry_is_faithful_collapse_is_lossy
#print axioms carry_agrees_with_collapse_on_its_image
#print axioms phase_forcing_condition
#print axioms phase_condition_is_met
#print axioms internal_is_trivial_without_a_bearing_carrier
#print axioms crossView_is_degenerate_without_internal_content
#print axioms the_shipped_crossView_is_non_degenerate
#print axioms nondegenerate_crossView_forces_a_nontrivial_endomorphism
#print axioms prec_irc_gcc
#print axioms prec_gcc_granular
#print axioms prec_gcc_phase
#print axioms prec_granular_phase
#print axioms prec_phase_internal
#print axioms prec_internal_crossView
#print axioms the_forward_leg_is_automatic
#print axioms the_return_leg_is_automatic
#print axioms the_arrow_points_from_source_to_sink
#print axioms the_return_closes_after_the_forward_leg
#print axioms prec_irc_integration
#print axioms prec_gcc_integration
#print axioms prec_granular_integration
#print axioms prec_phase_integration
#print axioms prec_internal_integration
#print axioms prec_crossView_integration
#print axioms every_edge_is_discharged
#print axioms no_prec_off_the_edges
#print axioms prec_sound
#print axioms unique_linearization
#print axioms extension_determines_the_same_order
#print axioms forward_extension_is_still_pinned
#print axioms the_end_of_the_chain_bears_no_structure
#print axioms no_forcing_issues_from_the_returned
#print axioms completeness_is_immaterial
#print axioms uniqueness_needs_only_the_chain
#print axioms each_chain_edge_is_necessary
#print axioms available_iff_rank
#print axioms exactly_one_becomes_available
#print axioms ambient_is_not_a_coupling
#print axioms irc_receives_nothing_within
#print axioms integration_sends_nothing_within
#print axioms the_profiles
#print axioms the_meta_trinary
#print axioms window_card
#print axioms window_is_the_gcc_span
#print axioms mirrorProfile_is_the_swap
#print axioms dualScope_is_induced_by_the_reversal
#print axioms reversal_fixes_the_window
#print axioms reversal_swaps_the_poles
#print axioms canonical_coupling_order

end RET.Convergence.CanonicalCouplingOrder
