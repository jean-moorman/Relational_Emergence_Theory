/-
Copyright (c) 2026 RET program. GPL-3.0.

# PassageThroughNothing — a passage through Nothing is the return leg into Nothing followed by the
  forward leg out of it, and the bridge makes that composite the unit; so whatever passes through
  Nothing and comes back as itself is undifferentiated, bears no distinguishing structure, has the
  identity as its only self-relation and hosts no identification: it is Nothing's own

## The passage

A **passage through Nothing** (`Passage X`) has a within carrier `X`, Nothing's carrier
`N` in its positive conception (`Q1ImpossibilityOfAbsencePositive.PositiveNothing`), the return leg
`ret : X → N` into Nothing and the forward leg `fwd : N → X` out of it, and one law: return then
forward is the unit, `fwd (ret x) = x` (`bridge_is_the_unit`).

The law is the bridge's. In the trinary's cell calculus the two composites of the legs are the two
closures, and return-then-forward is the within closure (`TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.
the_two_closures_are_the_two_composites`); a closure is a unit of composition (`closure_is_unit`), and
the within closure is the unique mediator of the passage from source to sink (`the_mediator_is_unique`).
Those theorems live outside the kernel and are cited by name; here the law is the defining clause of
a passage.

## Four readings, one carrier

From a passage through Nothing on `X`:

* **Q2** — `X` is undifferentiated (`the_passed_carrier_is_undifferentiated`);
* **GPN** — `X` bears no distinguishing structure (`the_passed_carrier_bears_no_distinction`);
* **Q3** — every self-relation of `X` is the identity (`every_self_relation_of_the_passed_carrier_is_the_identity`);
* **mediation** — no map on `X` loses a distinction (`the_passed_carrier_hosts_no_identification`).

Each is proved by its own route; they agree on one carrier.

## Exactly Nothing's own

A carrier admits a passage through Nothing exactly when it is itself positive Nothing — inhabited and
undifferentiated (`a_passage_exists_iff_positive_nothing`) — and such a carrier is equivalent to the
arrow's sink (`the_passed_carrier_is_the_sink`). The arrow's sink passes through itself
(`the_sink_passes_through_nothing`).

## The law is load-bearing

Without the bridge's law, any inhabited carrier has a return into Nothing and a forward out of it
(`without_the_bridge_any_carrier_has_legs`); `Bool` has both legs and no pair of them satisfies the law
(`bool_has_legs_but_no_bridge`), so `Bool` admits no passage
(`bool_admits_no_passage`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Philosophy.Q1ImpossibilityOfAbsencePositive
import RET.Philosophy.PriorityFromInitiality

namespace RET.Philosophy.PassageThroughNothing

open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped (DistinguishingStructure)
open RET.Philosophy.Q1ImpossibilityOfAbsencePositive
  (PositiveNothing positive_nothing_is_undifferentiated positiveNothing_iff)
open RET.Philosophy.PriorityFromInitiality
  (Sink sinkPoint sink_subsingleton positive_nothing_is_the_sink sink_is_positive_nothing)

universe u

/-! ## §1 — the passage -/

/-- A **passage through Nothing** on the within carrier `X`: the return leg into Nothing's carrier,
the forward leg out of it, and the bridge's law — return then forward is the unit. -/
structure Passage (X : Type u) where
  /-- Nothing's carrier. -/
  N : Type u
  /-- in its positive conception. -/
  nothing : PositiveNothing N
  /-- The return leg, into Nothing. -/
  ret : X → N
  /-- The forward leg, out of Nothing. -/
  fwd : N → X
  /-- The bridge: return then forward is the unit. -/
  bridge_is_the_unit : ∀ x, fwd (ret x) = x

/-! ## §2 — four readings -/

section
variable {X : Type u} (P : Passage X)
include P

/-- **F — Q2: the passed carrier is undifferentiated.** Two contents return into the one point of
Nothing, so the forward leg brings them back to one. -/
theorem the_passed_carrier_is_undifferentiated : Subsingleton X := by
  haveI := positive_nothing_is_undifferentiated P.nothing
  refine ⟨fun x y => ?_⟩
  rw [← P.bridge_is_the_unit x, ← P.bridge_is_the_unit y, Subsingleton.elim (P.ret x) (P.ret y)]

/-- **F — GPN: the passed carrier bears no distinguishing structure.** A predicate's yes- and
no-witnesses return into Nothing together, and the forward leg brings them back as one. -/
theorem the_passed_carrier_bears_no_distinction : ¬ Nonempty (DistinguishingStructure X) := by
  rintro ⟨ds⟩
  obtain ⟨x, hx⟩ := ds.yes_witness
  obtain ⟨y, hy⟩ := ds.no_witness
  have hN := positive_nothing_is_undifferentiated P.nothing
  have hxy : x = y := by
    rw [← P.bridge_is_the_unit x, ← P.bridge_is_the_unit y, hN.elim (P.ret x) (P.ret y)]
  exact hy (hxy ▸ hx)

/-- **F — Q3: every self-relation of the passed carrier is the identity.** Any self-relation `g`
sends `x` to a content returning into the same point of Nothing as `x`, so the forward leg returns
both to `x`. -/
theorem every_self_relation_of_the_passed_carrier_is_the_identity (g : X → X) : g = id := by
  have hN := positive_nothing_is_undifferentiated P.nothing
  funext x
  rw [← P.bridge_is_the_unit (g x), hN.elim (P.ret (g x)) (P.ret x), P.bridge_is_the_unit x]
  rfl

/-- **F — mediation: no map on the passed carrier loses a distinction.** -/
theorem the_passed_carrier_hosts_no_identification (g : X → X) : Function.Injective g := by
  rw [every_self_relation_of_the_passed_carrier_is_the_identity P g]
  exact Function.injective_id

/-- **F — the return leg loses nothing.** -/
theorem the_return_leg_loses_nothing : Function.Injective P.ret := by
  intro x y h
  rw [← P.bridge_is_the_unit x, ← P.bridge_is_the_unit y, h]

/-- **F — the passed carrier is inhabited**: Nothing's carrier is, and the forward leg leaves it. -/
theorem the_passed_carrier_is_inhabited : Nonempty X := by
  obtain ⟨n⟩ := (positiveNothing_iff P.N).mp P.nothing |>.1
  exact ⟨P.fwd n⟩

/-- **F — the passed carrier is positive Nothing.** -/
theorem the_passed_carrier_is_positive_nothing : PositiveNothing X :=
  (positiveNothing_iff X).mpr
    ⟨the_passed_carrier_is_inhabited P, the_passed_carrier_is_undifferentiated P⟩

/-- **F — and it is equivalent to the arrow's sink.** -/
theorem the_passed_carrier_is_the_sink : Nonempty (X ≃ Sink.{u}) :=
  positive_nothing_is_the_sink (the_passed_carrier_is_positive_nothing P)

end

/-! ## §3 — exactly Nothing's own -/

/-- **F — positive Nothing passes through itself.** -/
def passageOfPositiveNothing {X : Type u} (h : PositiveNothing X) : Passage X where
  N := X
  nothing := h
  ret := id
  fwd := id
  bridge_is_the_unit := fun _ => rfl

/-- **F — A CARRIER ADMITS A PASSAGE THROUGH NOTHING EXACTLY WHEN IT IS POSITIVE NOTHING.** -/
theorem a_passage_exists_iff_positive_nothing (X : Type u) :
    Nonempty (Passage X) ↔ PositiveNothing X :=
  ⟨fun ⟨P⟩ => the_passed_carrier_is_positive_nothing P, fun h => ⟨passageOfPositiveNothing h⟩⟩

/-- **F — the arrow's sink passes through Nothing.** -/
theorem the_sink_passes_through_nothing : Nonempty (Passage Sink.{u}) :=
  (a_passage_exists_iff_positive_nothing _).mpr sink_is_positive_nothing

/-! ## §4 — the bridge's law is load-bearing -/

/-- **F — without the bridge's law, any inhabited carrier has the two legs**: the return into the
sink, and a forward leg out of it. -/
theorem without_the_bridge_any_carrier_has_legs {X : Type u} (x : X) :
    Nonempty (X → Sink.{u}) ∧ Nonempty (Sink.{u} → X) :=
  ⟨⟨fun _ => sinkPoint⟩, ⟨fun _ => x⟩⟩

/-- **F — `Bool` has both legs, and no pair of them satisfies the bridge's law.** -/
theorem bool_has_legs_but_no_bridge :
    (Nonempty (Bool → Sink.{0}) ∧ Nonempty (Sink.{0} → Bool)) ∧
    ∀ (ret : Bool → Sink.{0}) (fwd : Sink.{0} → Bool), ¬ ∀ x, fwd (ret x) = x := by
  refine ⟨without_the_bridge_any_carrier_has_legs true, fun ret fwd h => ?_⟩
  have h1 := h true
  have h2 := h false
  rw [@Subsingleton.elim _ sink_subsingleton (ret false) (ret true)] at h2
  exact Bool.noConfusion (h1.symm.trans h2)

/-- **F — and `Bool` admits no passage.** -/
theorem bool_admits_no_passage : ¬ Nonempty (Passage Bool) := by
  rintro ⟨P⟩
  exact Bool.noConfusion ((the_passed_carrier_is_undifferentiated P).elim true false)

/-! ## §5 — capstone -/

/-- **F (capstone) — THE PASSAGE THROUGH NOTHING.**

(i) A passage through Nothing — return into Nothing's positive carrier, forward out of it, return
then forward the unit — makes its within carrier undifferentiated (Q2), free of distinguishing
structure (GPN), with the identity as its only self-relation (Q3), hosting no identification
(mediation), with a return leg that loses nothing.
(ii) A carrier admits such a passage exactly when it is positive Nothing, and it is then equivalent
to the arrow's sink.
(iii) The bridge's law is load-bearing: `Bool` has both legs and admits no passage. -/
theorem the_passage_through_nothing :
    (∀ (X : Type u) (P : Passage X),
      Subsingleton X ∧ ¬ Nonempty (DistinguishingStructure X) ∧ (∀ g : X → X, g = id) ∧
      (∀ g : X → X, Function.Injective g) ∧ Function.Injective P.ret ∧
      Nonempty (X ≃ Sink.{u})) ∧
    (∀ X : Type u, Nonempty (Passage X) ↔ PositiveNothing X) ∧
    ¬ Nonempty (Passage Bool) :=
  ⟨fun _ P => ⟨the_passed_carrier_is_undifferentiated P, the_passed_carrier_bears_no_distinction P,
     every_self_relation_of_the_passed_carrier_is_the_identity P,
     the_passed_carrier_hosts_no_identification P, the_return_leg_loses_nothing P,
     the_passed_carrier_is_the_sink P⟩,
   a_passage_exists_iff_positive_nothing, bool_admits_no_passage⟩

/-! ## Axiom footprint -/

#print axioms the_passed_carrier_is_undifferentiated
#print axioms the_passed_carrier_bears_no_distinction
#print axioms every_self_relation_of_the_passed_carrier_is_the_identity
#print axioms the_return_leg_loses_nothing
#print axioms the_passed_carrier_is_the_sink
#print axioms a_passage_exists_iff_positive_nothing
#print axioms bool_admits_no_passage
#print axioms the_passage_through_nothing

end RET.Philosophy.PassageThroughNothing
