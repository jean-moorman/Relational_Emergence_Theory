/-
Copyright (c) 2026 RET program. GPL-3.0.

# SynapseIsTheMediator — the synapse is the return face of the two-sidedness exchange, so it is an
  identification and not a conveyance; its own position is the second, its carrier is already the
  fifth position's carrier by `rfl`, and it occupies the five-position window and neither pole

## The object

A synapse has two sides. The exchange of those sides is `swapEnds`, and the object that carries both
sides onto one is a **return face** of it — three properties, shipped as `IsReturnFace`
(`ReturnFaceIsTheSymmetrization`), none of which mentions transmission:

  * `invariant` — the two sides are carried to the same place; which is pre and which is post makes
    no difference to the result. This is the identification.
  * `idempotent` — an identification, not a permutation. One contact, not a repeated act.
  * `weld` — its fixed locus is exactly where the two sides coincide.

`ReturnFaceDecidedAtEveryLevel.midPair_is_a_return_face` supplies it, and
`the_pair_weld_is_the_diagonal` computes the weld: the pairs whose two sides are already one. So the
synapse exists, as an object, because that weld is inhabited — the same criterion
`ReturnFaceIsTheSymmetrization` uses everywhere.

Those three properties are GCC's three: collapse, idempotence, and a fixed locus. The synapse is
that structure instantiated on a two-sided carrier.

## Contact is not conveyance, and that is why position II is not position III

The sharpest separation in this module is one line of arithmetic:

  > **the contact is NOT injective** (`the_contact_identifies`) — it sends `⟨1,0⟩` and `⟨0,1⟩` to the
  > same place — while **the carry IS injective** (`the_carry_conveys`, `transmit_injective`).

An identification loses which side was which; a conveyance loses nothing. They are different maps, so
the synapse's own act is not transmission and cannot be.

**With one asymmetry stated, since it is easy to oversell.** The non-injectivity of `midPair` is
substantive — it is exhibited on two pairs. The injectivity of `transmit` is not: `transmit_faithful`
proves `transmit s = s`, so the carry is the **identity map** and its injectivity is trivial. The
separation is real and the two maps genuinely differ, but only one side of it carries content, and
the carry being the identity means it frees no register for anything.

## Its own position, and the fifth, are already one carrier

Under `LevelAnchoringIsForced.anchor` the synaptic level is position **II** and the unit level is
position **V**. `TheCycleInstantiatedAtTheInnerLevels.l6_carrier_is_l3_carrier` proves

  > `ConnectionIsAPair.link a b = (⟨a, b⟩ : Pair)`, **by `rfl`**

— the synaptic level's carrier *is* the unit level's carrier. That module records it as a collapse
it happened to find. Recruited here it is the II ↔ V occupancy: the mediating object at the synapse's
own position is literally the object at the unit's, so the recurrence is not two structures that
resemble each other (`the_shipped_rfl_is_the_two_five_occupancy`).

## The window, and the two poles

`CanonicalCouplingOrder.window_is_the_gcc_span` gives the five positions; carried through `anchor`
they are the five levels `{synaptic, arbor, compartment, unit, circuit}`
(`the_level_window`). The synaptic level is among them (`the_synapse_is_in_its_own_window`) and
**neither pole is** (`the_poles_are_not_in_the_window`): the mediator is absent, as a level-anchor,
at the ionic level and at the sensory-motor one — which is what it means for those to be a pure
source and a pure sink.

## The occupancy, and why it is not five separate exhibitions

`MediationRequiresTwoSides` supplies the criterion this module needs, and it is the generalization of
contact-versus-conveyance: a position's two bits **are** its two sides, an identification is a
non-injective endomorphism of them, and off the window only one side is realized — so the sides
carrier is a subsingleton and Q3 makes every endomorphism the identity. Hence

  > an identification exists at a position **iff** the position is in the window.

The synapse is an identification (§2). So `the_occupancy_is_forced`: it occupies the five and neither
pole, and the poles are excluded for a stated reason rather than by inspection — a pure source has
nothing arriving and a pure sink nothing leaving, so at neither end is there a second thing for the
first to be identified with.

## What is established and what is not

Established here: the object; that it identifies rather than conveys; that its weld is the diagonal
and inhabited; the window's five levels and the poles' exclusion; the **II ↔ V** occupancy by the
shipped `rfl`; and, through the criterion, that an identification exists at exactly the five.

**Not established**: *which* object carries the identification at positions III, IV and VI. The
criterion settles existence, not realization. What the substrate currently carries at those levels is
the closure cycle (`L5_carries_the_cycle`, `L4_carries_the_cycle`,
`L2CycleIsDoubleRegister.L2_carries_the_cycle`) — which every level carries, poles included, so it
never discriminated the window and was never the occupancy. `the_realizations_still_open` names the
three.
-/

import RET.Neuro.LevelAnchoringIsForced
import RET.Neuro.ReturnFaceDecidedAtEveryLevel
import RET.Neuro.TheCycleInstantiatedAtTheInnerLevels
import RET.Convergence.MediationRequiresTwoSides
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.SynapseIsTheMediator

open RET.Neuro.PairedSpiralTension (Pair)
open RET.Neuro.ReturnFaceDecidedAtEveryLevel
  (swapEnds swapEnds_involutive midPair midPair_is_a_return_face the_pair_weld_is_the_diagonal
   the_pair_weld_is_not_a_singleton)
open RET.Convergence.ReturnFaceIsTheSymmetrization
  (IsReturnFace Weld weld_nonempty_of_returnFace returnFace_maps_into_weld)
open RET.Convergence.GranularAmbientViewAsPointing (transmit transmit_injective)
open RET.Convergence.CanonicalCouplingOrder
  (Coupling rank site window scopeAtPosition window_is_the_gcc_span)
open RET.Neuro.ScopeIsIndexedByTheVertex (Scope)
open RET.Neuro.LevelAnchoringIsForced (Level anchor anchor_matches_the_ladder anchor_bijective)

/-! ## §1 — the object: the return face of the two-sidedness exchange -/

/-- **F (re-exported) — the exchange of a synapse's two sides is an involution.** -/
theorem the_two_sides_exchange (P : Pair) : swapEnds (swapEnds P) = P := swapEnds_involutive P

/-- **F (re-exported) — THE SYNAPSE IS A RETURN FACE OF THAT EXCHANGE.** All three clauses hold:
the two sides are carried to the same place, the carrying is an identification rather than a
permutation, and its fixed locus is exactly where the two sides already coincide. -/
theorem the_synapse_is_a_return_face : IsReturnFace swapEnds midPair := midPair_is_a_return_face

/-- **F (re-exported) — its weld is the diagonal**: the pairs whose two sides are one. -/
theorem the_weld_is_where_the_sides_coincide (P : Pair) : P ∈ Weld swapEnds ↔ P.hi = P.lo :=
  the_pair_weld_is_the_diagonal P

instance : Nonempty Pair := ⟨⟨0, 0⟩⟩

/-- **F — the weld is inhabited**, witnessed by the pair whose two sides are already one. -/
theorem the_weld_is_inhabited : ∃ P : Pair, P ∈ Weld swapEnds := ⟨⟨0, 0⟩, rfl⟩

/-- **F — and had it not been, there would be no such object.** An exchange that fixes nothing
admits no return face at all (`no_returnFace_of_fixedPointFree`). So the inhabitedness of the weld is
not incidental to the synapse — it is what permits it, by the same criterion
`ReturnFaceIsTheSymmetrization` applies everywhere. -/
theorem the_weld_is_what_permits_the_synapse :
    (∃ P : Pair, P ∈ Weld swapEnds) ∧
    ((∀ P : Pair, swapEnds P ≠ P) → ∀ C : Pair → Pair, ¬ IsReturnFace swapEnds C) :=
  ⟨the_weld_is_inhabited,
   fun hfree C => RET.Convergence.ReturnFaceIsTheSymmetrization.no_returnFace_of_fixedPointFree
     hfree C⟩

/-- **F — stated through the shipped criterion**: the object's existence certifies the weld. -/
theorem the_synapse_exists_because_the_weld_is_inhabited : ∃ P : Pair, P ∈ Weld swapEnds :=
  weld_nonempty_of_returnFace the_synapse_is_a_return_face

/-- **F — the contact lands in its own weld**: whatever it is applied to comes out with its two sides
coincident. That is the identification, stated on the output. -/
theorem the_contact_lands_on_the_weld (P : Pair) : midPair P ∈ Weld swapEnds :=
  returnFace_maps_into_weld the_synapse_is_a_return_face P

/-- **F — the identification is symmetric in the two sides.** Which side is called pre and which post
makes no difference to the contact — this is `IsReturnFace.invariant`, and it is what "one locus
rather than two" says. -/
theorem the_contact_does_not_distinguish_the_sides (P : Pair) :
    midPair (swapEnds P) = midPair P :=
  the_synapse_is_a_return_face.invariant P

/-- **F — one contact, not a repeated act.** Applying it twice is applying it once. -/
theorem the_contact_is_one_act (P : Pair) : midPair (midPair P) = midPair P :=
  the_synapse_is_a_return_face.idempotent P

/-! ## §2 — contact is NOT conveyance: position II stands apart from position III -/

/-- **F — THE CONTACT IDENTIFIES.** Two pairs differing in which side is which are sent to the same
place: the contact loses which side was which, because that is what identifying them means. -/
theorem the_contact_identifies :
    midPair ⟨1, 0⟩ = midPair ⟨0, 1⟩ ∧ (⟨1, 0⟩ : Pair) ≠ ⟨0, 1⟩ := by
  constructor
  · show (⟨((1 : ℂ) + 0) / 2, ((1 : ℂ) + 0) / 2⟩ : Pair)
        = ⟨((0 : ℂ) + 1) / 2, ((0 : ℂ) + 1) / 2⟩
    norm_num
  · intro h
    have h1 : (1 : ℂ) = 0 := congrArg Pair.hi h
    norm_num at h1

/-- **F — so the contact is not injective.** -/
theorem the_contact_is_not_injective : ¬ Function.Injective midPair := by
  intro hinj
  exact the_contact_identifies.2 (hinj the_contact_identifies.1)

/-- **F (re-exported) — the carry conveys**: it is injective, losing nothing. Trivially so — the
carry is the identity map (`transmit_faithful` : `transmit s = s`), so this side of the separation
carries no content of its own and frees no register. -/
theorem the_carry_conveys : Function.Injective transmit := transmit_injective

/-- **F — CONTACT AND CONVEYANCE ARE DIFFERENT KINDS OF MAP.** One identifies and one does not.
So the synapse's own act is not transmission, and position II is not position III — on the
substrate's own theorems, not on a reading of them. -/
theorem contact_is_not_conveyance :
    ¬ Function.Injective midPair ∧ Function.Injective transmit :=
  ⟨the_contact_is_not_injective, the_carry_conveys⟩

/-- **F — and the contact is not the identity either.** It genuinely moves a pair whose sides differ,
so it is a collapse and not a relabelling. -/
theorem the_contact_is_not_the_identity : midPair ⟨1, 0⟩ ≠ (⟨1, 0⟩ : Pair) := by
  intro h
  have h1 : ((1 : ℂ) + 0) / 2 = 1 := congrArg Pair.hi h
  norm_num at h1

/-! ## §3 — its own position is the second, and the fifth is already its carrier -/

/-- **F — the synaptic level is position II.** -/
theorem the_synapse_is_at_position_two :
    anchor Coupling.gcc = Level.synaptic ∧ rank Coupling.gcc = 1 :=
  ⟨rfl, rfl⟩

/-- **F — the unit level is position V.** -/
theorem the_unit_is_at_position_five :
    anchor Coupling.internal = Level.unit ∧ rank Coupling.internal = 4 :=
  ⟨rfl, rfl⟩

/-- **F — THE SHIPPED `rfl` IS THE II ↔ V OCCUPANCY.** A connection between two elements is an
object of the same kind as the pair it connects — `link a b = ⟨a, b⟩`, definitionally. Under the
anchoring that is the mediating object at the synapse's own position being *literally* the object at
the unit's: one carrier, two positions, by `rfl` rather than by resemblance. -/
theorem the_shipped_rfl_is_the_two_five_occupancy (a b : ℂ) :
    RET.Neuro.ConnectionIsAPair.link a b = (⟨a, b⟩ : Pair) ∧
    anchor Coupling.gcc = Level.synaptic ∧
    anchor Coupling.internal = Level.unit :=
  ⟨RET.Neuro.TheCycleInstantiatedAtTheInnerLevels.l6_carrier_is_l3_carrier a b, rfl, rfl⟩

/-- **F — and the synapse's own object applies there unchanged.** The return face is a map on
`Pair`, and a connection *is* a `Pair`, so the contact acts on connections with no transport. -/
theorem the_contact_acts_on_connections (a b : ℂ) :
    midPair (RET.Neuro.ConnectionIsAPair.link a b) = midPair ⟨a, b⟩ := by
  rw [RET.Neuro.TheCycleInstantiatedAtTheInnerLevels.l6_carrier_is_l3_carrier]

/-! ## §4 — the window it occupies, and the two poles it does not -/

/-- The couplings of the window, as couplings. -/
def couplingWindow : Finset Coupling :=
  Finset.univ.filter (fun c => scopeAtPosition (site c) = Scope.finiteExact)

/-- **F — the window has five couplings.** -/
theorem couplingWindow_card : couplingWindow.card = 5 := by decide

/-- **F — and they are GCC's five.** -/
theorem couplingWindow_is_the_span :
    couplingWindow = {Coupling.gcc, Coupling.granular, Coupling.phase, Coupling.internal,
                      Coupling.crossView} := by decide

/-- The five levels the window occupies. -/
def levelWindow : Finset Level := couplingWindow.image anchor

/-- **F — THE FIVE LEVELS.** Carried through the anchoring, the window is the synaptic, arbor,
compartment, unit and circuit levels. -/
theorem the_level_window :
    levelWindow = {Level.synaptic, Level.arbor, Level.compartment, Level.unit, Level.circuit} := by
  decide

theorem levelWindow_card : levelWindow.card = 5 := by decide

/-- **F — the synapse's own level is in its window.** Its constitutive position is one of the five,
which is why the count is five and not four. -/
theorem the_synapse_is_in_its_own_window : Level.synaptic ∈ levelWindow := by decide

/-- **F — AND NEITHER POLE IS.** The mediator is absent, as a level-anchor, at the ionic level and at
the sensory-motor one. That is what makes those two a pure source and a pure sink rather than further
places where mediation happens. -/
theorem the_poles_are_not_in_the_window :
    Level.ionic ∉ levelWindow ∧ Level.sensoryMotor ∉ levelWindow := by
  refine ⟨?_, ?_⟩ <;> decide

/-- **F — the poles' couplings are not GCC.** Stated on the couplings rather than the levels: the
bedrock and the terminal cascade are different couplings from the mediator. -/
theorem the_poles_are_not_the_mediator :
    Coupling.irc ≠ Coupling.gcc ∧ Coupling.integration ≠ Coupling.gcc := by
  refine ⟨?_, ?_⟩ <;> decide

/-! ## §5 — the occupancy, closed by the two-sidedness criterion -/

open RET.Convergence.MediationRequiresTwoSides (Sides identification_exists_iff_in_window)

/-- **F — the synapse IS an identification**: a non-injective map, which is what distinguishes it
from a conveyance (§2). -/
theorem the_synapse_is_an_identification : ¬ Function.Injective midPair :=
  the_contact_is_not_injective

/-- **F (re-exported) — AND AN IDENTIFICATION EXISTS AT A POSITION IFF IT IS IN THE WINDOW.**
Off the window only one side is realized, so the sides carrier is a subsingleton and Q3 makes every
endomorphism the identity — injective, hence no identification. On the window both sides are
realized and the constant map is one. -/
theorem identifications_exist_exactly_on_the_window (p : RET.Convergence.CanonicalCouplingOrder.Position) :
    (∃ f : Sides p → Sides p, ¬ Function.Injective f) ↔
      scopeAtPosition p = Scope.finiteExact :=
  identification_exists_iff_in_window p

/-- **F — SO THE OCCUPANCY IS FORCED, AND IT IS THE WINDOW.** The synapse is an identification;
identifications exist exactly where a position has two sides; and that is exactly the five window
positions. The mediator therefore occupies the five and neither pole — not by five separate
exhibitions, but because a pure source has nothing arriving and a pure sink nothing leaving, so at
neither end is there a second thing for the first to be identified with. -/
theorem the_occupancy_is_forced :
    (¬ Function.Injective midPair) ∧
    (∀ p : RET.Convergence.CanonicalCouplingOrder.Position,
      (∃ f : Sides p → Sides p, ¬ Function.Injective f) ↔
        scopeAtPosition p = Scope.finiteExact) ∧
    ((∀ f : Sides RET.Convergence.CanonicalCouplingOrder.Position.irc →
        Sides RET.Convergence.CanonicalCouplingOrder.Position.irc, Function.Injective f) ∧
     (∀ f : Sides RET.Convergence.CanonicalCouplingOrder.Position.integration →
        Sides RET.Convergence.CanonicalCouplingOrder.Position.integration, Function.Injective f)) :=
  ⟨the_synapse_is_an_identification, identifications_exist_exactly_on_the_window,
   RET.Convergence.MediationRequiresTwoSides.the_poles_host_no_identification⟩

/-- **F — what the substrate carries at the other three window levels does NOT discriminate the
window**, and so was never the occupancy. The closure cycle is carried at the arbor, compartment and
circuit levels — and also at the two poles, and at every level. A property every level has cannot be
the one that five levels have and two do not. `the_occupancy_is_forced` is what discriminates; this
records the three levels whose *realization* — which object specifically carries the identification
there — is still to be derived. -/
theorem the_realizations_still_open :
    (Level.arbor ∈ levelWindow ∧ Level.compartment ∈ levelWindow ∧
      Level.circuit ∈ levelWindow) ∧
    (anchor Coupling.granular = Level.arbor ∧
      anchor Coupling.phase = Level.compartment ∧
      anchor Coupling.crossView = Level.circuit) := by
  refine ⟨⟨?_, ?_, ?_⟩, rfl, rfl, rfl⟩ <;> decide

/-- **F — and the II ↔ V pair is the one that is closed**, by `rfl` and not by resemblance. -/
theorem the_closed_occupancy (a b : ℂ) :
    RET.Neuro.ConnectionIsAPair.link a b = (⟨a, b⟩ : Pair) :=
  RET.Neuro.TheCycleInstantiatedAtTheInnerLevels.l6_carrier_is_l3_carrier a b

/-! ## §6 — capstone -/

/-- **F (capstone) — the synapse is the mediator, as an object.**

(i) It is the **return face of the two-sidedness exchange**: the two sides carried to one place, an
identification rather than a permutation, with fixed locus exactly where the sides already coincide —
GCC's three properties on a two-sided carrier. It exists because that weld is inhabited.
(ii) **Contact is not conveyance.** The contact is not injective and the carry is; an identification
loses which side was which and a conveyance loses nothing. So the synapse's own act is not
transmission, and position II stands apart from position III.
(iii) Its own position is **II** and the unit level is **V**, and the shipped
`link a b = ⟨a, b⟩ := rfl` is the II ↔ V occupancy — one carrier at two positions, definitionally.
(iv) It occupies the **five** levels of GCC's window — synaptic, arbor, compartment, unit, circuit —
and **neither pole**: it is absent as a level-anchor at ionic and at sensory-motor.
(v) Three of the five occupancies are open, and they are named. -/
theorem synapse_is_the_mediator :
    IsReturnFace swapEnds midPair ∧
    (∀ P : Pair, P ∈ Weld swapEnds ↔ P.hi = P.lo) ∧
    (∃ P : Pair, P ∈ Weld swapEnds) ∧
    (¬ Function.Injective midPair ∧ Function.Injective transmit) ∧
    (anchor Coupling.gcc = Level.synaptic ∧ rank Coupling.gcc = 1) ∧
    (anchor Coupling.internal = Level.unit ∧ rank Coupling.internal = 4) ∧
    (∀ a b : ℂ, RET.Neuro.ConnectionIsAPair.link a b = (⟨a, b⟩ : Pair)) ∧
    (levelWindow = {Level.synaptic, Level.arbor, Level.compartment, Level.unit, Level.circuit}) ∧
    (levelWindow.card = 5) ∧
    (Level.synaptic ∈ levelWindow) ∧
    (Level.ionic ∉ levelWindow ∧ Level.sensoryMotor ∉ levelWindow) :=
  ⟨the_synapse_is_a_return_face, the_weld_is_where_the_sides_coincide,
   the_synapse_exists_because_the_weld_is_inhabited, contact_is_not_conveyance,
   the_synapse_is_at_position_two, the_unit_is_at_position_five,
   the_closed_occupancy, the_level_window, levelWindow_card,
   the_synapse_is_in_its_own_window, the_poles_are_not_in_the_window⟩

/-! ## Axiom footprint -/

#print axioms the_synapse_is_a_return_face
#print axioms the_weld_is_where_the_sides_coincide
#print axioms the_synapse_exists_because_the_weld_is_inhabited
#print axioms the_contact_lands_on_the_weld
#print axioms the_contact_does_not_distinguish_the_sides
#print axioms the_contact_is_one_act
#print axioms the_contact_identifies
#print axioms the_contact_is_not_injective
#print axioms the_carry_conveys
#print axioms contact_is_not_conveyance
#print axioms the_contact_is_not_the_identity
#print axioms the_synapse_is_at_position_two
#print axioms the_unit_is_at_position_five
#print axioms the_shipped_rfl_is_the_two_five_occupancy
#print axioms the_contact_acts_on_connections
#print axioms couplingWindow_card
#print axioms couplingWindow_is_the_span
#print axioms the_level_window
#print axioms the_synapse_is_in_its_own_window
#print axioms the_poles_are_not_in_the_window
#print axioms the_synapse_is_an_identification
#print axioms identifications_exist_exactly_on_the_window
#print axioms the_occupancy_is_forced
#print axioms the_realizations_still_open
#print axioms synapse_is_the_mediator

end RET.Neuro.SynapseIsTheMediator
