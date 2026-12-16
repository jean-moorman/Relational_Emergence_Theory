/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheTrinaryIsTheMinimalBinaryAtTheTwoEnds — a relating has two ends, each at Nothing or within;
  the four combinations are Nothing's arrow, the two legs and the within closure; composition is
  fixed by the ends, reversal is the swap, the degrees are the return loop's, and each end that
  touches Nothing fixes what can be read there

## §1 — which end of Nothing an end touches

An end of a relating is either **at Nothing** (`false`) or **within** (`true`). Nothing is the arrow
`Source → Sink`, so an end at Nothing touches one of the arrow's two ends, and its position decides
which. A relating leaves its in-end and enters its out-end; the only end of the arrow that is left at
every carrier is the source, and the only one entered at every carrier is the sink
(`TheTwoLegsAreTheMinimalBinary.automatic_iff`). So an in-end at Nothing is the **source**
(`in_end_at_nothing_is_the_source`) and an out-end at Nothing is the **sink**
(`out_end_at_nothing_is_the_sink`). The two cells with exactly one end at Nothing are the two legs'
(`legCell`, `legCell_touches_the_legs_end`).

## §2 — a relating is a pair of end values; composition and reversal

`Cell := Bool × Bool`, in-end first. Two cells compose when the out-end of the first is the in-end of
the second, and the composite has the outer ends (`comp`). The composite depends on the two outer ends
alone (`comp_depends_only_on_the_outer_ends`); between any two end values there is exactly one cell
(`one_cell_per_pair_of_ends`); composition is associative with the closures as units. Reversal
exchanges the ends (`rev := Prod.swap`), reverses composition (`rev_comp`), is involutive, and fixes
exactly the cells whose ends agree (`rev_fixed_iff_closure`).

## §3 — the four cells

* `ambientCell = (false, false)` — both ends at Nothing: out of the source and into the sink, which is
  Nothing's arrow. It is the composite of the two leg cells, as the two legs compose to the arrow
  (`the_ambient_is_nothings_arrow`); the arrow is unique, its one self-relation is the identity, and
  Nothing bears no distinguishing structure.
* `sourceCell = (false, true)` — the forward leg, out of the source; `sinkCell = (true, false)` — the
  return leg, into the sink. Each is the other reversed (`the_legs_are_each_others_reversal`).
* `bridgeCell = (true, true)` — the closure at the within end.

The two closures are the two composites of the legs: forward then return is the ambient closure,
return then forward is the within closure (`the_two_closures_are_the_two_composites`).

## §4 — the degrees are the return loop's

`cellDegree c` counts `+1` when the out-end is within and `−1` when the in-end is. Then the forward
leg's degree is the degree a `GenC.fwd` step adds, the return's is the degree a `GenC.ret` step adds,
the within closure's is the degree `ReturnRel.close` preserves (`0`), and degree adds under
composition (`cellDegree_comp`). The cells fixed by reversal are exactly the degree-`0` cells.

## §5 — within-steps, from the ends

A within-step `p → q` is a composition at the within end between distinct cells. A cell receives a
within-step exactly when its in-end is within, and sends one exactly when its out-end is within
(`receives_iff_in_end_within`, `sends_iff_out_end_within`) — so the two position bits are the two end
values. The ambient cell has no within-step. The source composes within with the sink only through the
within closure (`the_legs_meet_within_only_through_the_bridge`), and the route through it is the
direct composite (`the_route_through_the_bridge_is_the_direct_one`). A within-step is **mediated** when
a third cell sits on it; the mediated within-step is exactly source → sink.

## §6 — what an end at Nothing fixes

A reading through an in-end at Nothing is a map out of the source; it exists and is unique at every
carrier (`readings_out_of_the_source`). A reading into an out-end at Nothing is a map into the sink; it
too exists and is unique at every carrier (`readings_into_the_sink`). So no family of readings through
an end at Nothing separates anything.

## §7 — the positions, the count, the relatedness, and the vertices

The positions are the cells other than the ambient closure; they number `2² − 1`
(`positions_card`). Any two distinct cells either compose, one way or the other, or are the two
composites of one pair (`cells_are_pairwise_related`). The four vertices `D, B, S, A` are carried to
cells by `ends`, the unique map sending `D` to the cell with in-end at Nothing and out-end within,
`S` to its reversal, `B` to the within closure and `A` to the ambient closure (`ends_unique`), and it
is a bijection (`ends_bijective`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Philosophy.TheTwoLegsAreTheMinimalBinary
import RET.Convergence.GPNStrongIntegerBase
import RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds

open RET.Philosophy.PriorityFromInitiality
  (Source Sink Nothing theArrow initialMap terminalMap initialMap_unique terminalMap_unique
   nothing_subsingleton nothing_self_relation_is_identity nothing_bears_no_distinguishing_structure)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary
  (Leg End Dir Automatic automatic_iff the_passage_is_the_arrow)
open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped (DistinguishingStructure)
open RET.Convergence.GPNStrongReturnFlow (GenC ReturnRel)
open RET.Convergence.GPNStrongIntegerBase (degree degree_fwd degree_ret degree_respects)
open RET.Convergence.SevenCouplingTower (TowerLevel)
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)

/-! ## §1 — which end of Nothing an end touches -/

/-- **F — an in-end at Nothing is the source.** A relating leaves its in-end, and the only end of the
arrow left at every carrier is the source. -/
theorem in_end_at_nothing_is_the_source (e : End) : Automatic.{0} e .out ↔ e = .source := by
  rw [automatic_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact h
    · cases h
  · intro h; exact Or.inl ⟨h, rfl⟩

/-- **F — an out-end at Nothing is the sink.** A relating enters its out-end, and the only end of the
arrow entered at every carrier is the sink. -/
theorem out_end_at_nothing_is_the_sink (e : End) : Automatic.{0} e .into ↔ e = .sink := by
  rw [automatic_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · cases h
    · exact h
  · intro h; exact Or.inr ⟨h, rfl⟩

/-! ## §2 — a relating is a pair of end values; composition and reversal -/

/-- A **cell**: a relating given by its in-end value and its out-end value. -/
abbrev Cell := Bool × Bool

/-- **Composition** of two cells meeting at a shared end: the composite carries the outer ends. -/
def comp (p q : Cell) (h : p.2 = q.1) : Cell := (p.1, q.2)

/-- **F — the composite depends on the outer ends alone.** -/
theorem comp_depends_only_on_the_outer_ends (p q p' q' : Cell) (h : p.2 = q.1) (h' : p'.2 = q'.1)
    (h1 : p.1 = p'.1) (h2 : q.2 = q'.2) : comp p q h = comp p' q' h' := by
  unfold comp; rw [h1, h2]

/-- **F — between any two end values there is exactly one cell.** -/
theorem one_cell_per_pair_of_ends (a b : Bool) : ∃! c : Cell, c.1 = a ∧ c.2 = b :=
  ⟨(a, b), ⟨rfl, rfl⟩, fun c ⟨h1, h2⟩ => Prod.ext h1 h2⟩

/-- The **closure** at an end: the cell whose two ends are that end. -/
def closureAt (b : Bool) : Cell := (b, b)

/-- **F — composition is associative.** -/
theorem comp_assoc (p q r : Cell) (h1 : p.2 = q.1) (h2 : q.2 = r.1) :
    comp (comp p q h1) r h2 = comp p (comp q r h2) h1 := rfl

/-- **F — the closures are units.** -/
theorem closure_is_unit (p : Cell) :
    comp (closureAt p.1) p rfl = p ∧ comp p (closureAt p.2) rfl = p := ⟨rfl, rfl⟩

/-- **Reversal**: the two ends exchanged. -/
def rev (p : Cell) : Cell := Prod.swap p

/-- **F — reversal reverses composition.** -/
theorem rev_comp (p q : Cell) (h : p.2 = q.1) :
    rev (comp p q h) = comp (rev q) (rev p) h.symm := rfl

/-- **F — reversal is involutive.** -/
theorem rev_involutive (p : Cell) : rev (rev p) = p := rfl

/-- **F — reversal fixes exactly the closures.** -/
theorem rev_fixed_iff_closure (p : Cell) : rev p = p ↔ ∃ b, p = closureAt b := by
  obtain ⟨a, b⟩ := p
  cases a <;> cases b <;> simp [rev, closureAt]

/-! ## §3 — the four cells -/

/-- Both ends at Nothing. -/
def ambientCell : Cell := closureAt false
/-- In-end at Nothing, out-end within: the forward leg. -/
def sourceCell : Cell := (false, true)
/-- In-end within, out-end at Nothing: the return. -/
def sinkCell : Cell := (true, false)
/-- Both ends within. -/
def bridgeCell : Cell := closureAt true

/-- The cell of each leg: the forward leg's in-end is at Nothing, the return leg's out-end is. -/
def legCell : Leg → Cell
  | .forward => sourceCell
  | .back => sinkCell

/-- **F — each leg cell touches Nothing at the end its leg belongs to.** The forward leg cell's in-end
is at Nothing and the forward leg is out of the source; the return leg cell's out-end is at Nothing and
the return leg is into the sink. -/
theorem legCell_touches_the_legs_end :
    ((legCell .forward).1 = false ∧ (legCell .forward).2 = true ∧
      Leg.site .forward = (End.source, Dir.out)) ∧
    ((legCell .back).1 = true ∧ (legCell .back).2 = false ∧
      Leg.site .back = (End.sink, Dir.into)) :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

/-- **F — the cells with exactly one end at Nothing are the two leg cells.** -/
theorem one_end_at_nothing_iff_leg (c : Cell) :
    (c.1 ≠ c.2) ↔ ∃ l : Leg, legCell l = c := by
  obtain ⟨a, b⟩ := c
  constructor
  · intro h
    cases a <;> cases b
    · exact absurd rfl h
    · exact ⟨.forward, rfl⟩
    · exact ⟨.back, rfl⟩
    · exact absurd rfl h
  · rintro ⟨l, hl⟩
    rw [← hl]
    cases l <;> decide

/-- **F — the four cells are all the cells.** -/
theorem the_four_cells (c : Cell) :
    c = ambientCell ∨ c = sourceCell ∨ c = sinkCell ∨ c = bridgeCell := by
  obtain ⟨a, b⟩ := c; cases a <;> cases b <;> decide

/-- **F — the ambient cell is Nothing's arrow.** Both its ends are at Nothing — its in-end the source
and its out-end the sink — and it is the composite of the two leg cells, as the two legs compose to
the arrow at every carrier. The arrow is unique, its one self-relation is the identity, and Nothing
bears no distinguishing structure. -/
theorem the_ambient_is_nothings_arrow :
    (ambientCell.1 = false ∧ ambientCell.2 = false) ∧
    comp (legCell .forward) (legCell .back) rfl = ambientCell ∧
    (∀ β : Type, terminalMap β ∘ initialMap β = theArrow) ∧
    Subsingleton Nothing.{0} ∧
    (∀ f : Nothing.{0} → Nothing.{0}, f = id) ∧
    ¬ Nonempty (DistinguishingStructure Nothing.{0}) :=
  ⟨⟨rfl, rfl⟩, rfl, the_passage_is_the_arrow, nothing_subsingleton,
   nothing_self_relation_is_identity, nothing_bears_no_distinguishing_structure⟩

/-- **F — the two legs are each other's reversal.** -/
theorem the_legs_are_each_others_reversal : rev sourceCell = sinkCell ∧ rev sinkCell = sourceCell :=
  ⟨rfl, rfl⟩

/-- **F — the two closures are the two composites of the legs.** Forward then return is the ambient
closure; return then forward is the within closure. -/
theorem the_two_closures_are_the_two_composites :
    comp sourceCell sinkCell rfl = ambientCell ∧ comp sinkCell sourceCell rfl = bridgeCell :=
  ⟨rfl, rfl⟩

/-- **F — the cells reversal fixes are exactly the two closures.** -/
theorem rev_fixes_the_two_closures (c : Cell) :
    rev c = c ↔ (c = ambientCell ∨ c = bridgeCell) := by
  obtain ⟨a, b⟩ := c; cases a <;> cases b <;> decide

/-! ## §4 — the degrees are the return loop's -/

/-- The **degree** of a cell: `+1` for an out-end within, `−1` for an in-end within. -/
def cellDegree (c : Cell) : ℤ := (if c.2 then 1 else 0) - (if c.1 then 1 else 0)

/-- **F — degree adds under composition.** -/
theorem cellDegree_comp (p q : Cell) (h : p.2 = q.1) :
    cellDegree (comp p q h) = cellDegree p + cellDegree q := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
  simp only at h; subst h
  cases a <;> cases b <;> cases d <;> decide

/-- **F — the forward leg's degree is what a forward step of the return loop adds.** -/
theorem source_degree_is_the_forward_step {α : Type} (L : TowerLevel) (x : GenC α) :
    cellDegree sourceCell = degree (GenC.fwd L x) - degree x := by
  rw [degree_fwd]; simp [cellDegree, sourceCell]

/-- **F — the return's degree is what a return step adds.** -/
theorem sink_degree_is_the_return_step {α : Type} (L : TowerLevel) (x : GenC α) :
    cellDegree sinkCell = degree (GenC.ret L x) - degree x := by
  rw [degree_ret]; simp [cellDegree, sinkCell]

/-- **F — the within closure's degree is what the return loop's closure preserves.** -/
theorem bridge_degree_is_the_closure {α : Type} (L : TowerLevel) (x : GenC α) :
    cellDegree bridgeCell = degree (GenC.fwd L (GenC.ret L x)) - degree x := by
  rw [degree_respects (ReturnRel.close L x)]; simp [cellDegree, bridgeCell, closureAt]

/-- **F — the ambient closure's degree is `0`, the degree of forward then return.** -/
theorem ambient_degree_is_out_and_back {α : Type} (L : TowerLevel) (x : GenC α) :
    cellDegree ambientCell = degree (GenC.ret L (GenC.fwd L x)) - degree x := by
  rw [degree_ret, degree_fwd]; simp [cellDegree, ambientCell, closureAt]

/-- **F — reversal fixes a cell exactly when its degree is `0`.** -/
theorem rev_fixed_iff_degree_zero (c : Cell) : rev c = c ↔ cellDegree c = 0 := by
  obtain ⟨a, b⟩ := c; cases a <;> cases b <;> decide

/-! ## §5 — within-steps, from the ends -/

/-- A **within-step**: distinct cells composing at the within end. -/
def WithinStep (p q : Cell) : Prop := p ≠ q ∧ p.2 = q.1 ∧ p.2 = true

instance (p q : Cell) : Decidable (WithinStep p q) := by unfold WithinStep; infer_instance

/-- **F — a cell receives a within-step exactly when its in-end is within.** -/
theorem receives_iff_in_end_within (c : Cell) : (∃ p, WithinStep p c) ↔ c.1 = true := by
  obtain ⟨a, b⟩ := c; cases a <;> cases b <;> decide

/-- **F — a cell sends a within-step exactly when its out-end is within.** -/
theorem sends_iff_out_end_within (c : Cell) : (∃ q, WithinStep c q) ↔ c.2 = true := by
  obtain ⟨a, b⟩ := c; cases a <;> cases b <;> decide

/-- **F — the ambient cell has no within-step.** -/
theorem the_ambient_has_no_within_step (c : Cell) :
    ¬ WithinStep ambientCell c ∧ ¬ WithinStep c ambientCell := by
  obtain ⟨a, b⟩ := c; cases a <;> cases b <;> decide

/-- A within-step `p → q` is **mediated by** `m` when `m` is a third cell with `p → m` and `m → q`. -/
def MediatedBy (m p q : Cell) : Prop := m ≠ p ∧ m ≠ q ∧ WithinStep p m ∧ WithinStep m q

instance (m p q : Cell) : Decidable (MediatedBy m p q) := by unfold MediatedBy; infer_instance

/-- A within-step is **mediated** when some cell mediates it. -/
def Mediated (p q : Cell) : Prop := ∃ m, MediatedBy m p q

instance (p q : Cell) : Decidable (Mediated p q) := by unfold Mediated; infer_instance

/-- **F — the legs meet within only through the within closure.** -/
theorem the_legs_meet_within_only_through_the_bridge (m : Cell) :
    MediatedBy m sourceCell sinkCell ↔ m = bridgeCell := by
  obtain ⟨a, b⟩ := m; cases a <;> cases b <;> decide

/-- **F — and the route through it is the direct composite.** -/
theorem the_route_through_the_bridge_is_the_direct_one :
    comp (comp sourceCell bridgeCell rfl) sinkCell rfl = comp sourceCell sinkCell rfl ∧
    comp sourceCell bridgeCell rfl = sourceCell ∧ comp bridgeCell sinkCell rfl = sinkCell :=
  ⟨rfl, rfl, rfl⟩

/-- **F — the mediated within-step is exactly source → sink.** -/
theorem mediated_iff_source_to_sink (p q : Cell) :
    (WithinStep p q ∧ Mediated p q) ↔ (p = sourceCell ∧ q = sinkCell) := by
  revert q; revert p; decide

/-- **F — the within closure is the only cell that mediates any within-step.** -/
theorem the_mediator_is_unique (m p q : Cell) (h : MediatedBy m p q) : m = bridgeCell := by
  revert h; revert q; revert p; revert m; decide

/-! ## §6 — what an end at Nothing fixes -/

/-- **F — a reading through an in-end at Nothing is a map out of the source: it exists, and any two
agree.** -/
theorem readings_out_of_the_source (β : Type) :
    Nonempty (Source.{0} → β) ∧ ∀ f g : Source.{0} → β, f = g :=
  ⟨⟨initialMap β⟩, fun f g => (initialMap_unique β).elim f g⟩

/-- **F — a reading into an out-end at Nothing is a map into the sink: it exists, and any two
agree.** -/
theorem readings_into_the_sink (β : Type) :
    Nonempty (β → Sink.{0}) ∧ ∀ f g : β → Sink.{0}, f = g :=
  ⟨⟨terminalMap β⟩, fun f g => (terminalMap_unique β).elim f g⟩

/-! ## §7 — the positions, the count, the relatedness, and the vertices -/

/-- **F — the cells other than the ambient closure number `2² − 1`.** -/
theorem positions_card : Fintype.card {c : Cell // c ≠ ambientCell} = 2 ^ 2 - 1 := by decide

/-- Two cells are **related** when they compose one way or the other, or are the two composites of
one pair of cells. -/
def Related (p q : Cell) : Prop :=
  p.2 = q.1 ∨ q.2 = p.1 ∨
  ∃ r s : Cell, ∃ (h : r.2 = s.1) (h' : s.2 = r.1), comp r s h = p ∧ comp s r h' = q

/-- **F — any two distinct cells are related.** -/
theorem cells_are_pairwise_related (p q : Cell) (hpq : p ≠ q) : Related p q := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [Related, comp]

/-- The cell each vertex is carried to. -/
def ends : Vertex → Cell
  | .D => sourceCell
  | .B => bridgeCell
  | .S => sinkCell
  | .A => ambientCell

/-- **F — `ends` is the unique map sending `D` to the cell with in-end at Nothing and out-end within,
`S` to that cell's reversal, `B` to the within closure and `A` to the ambient closure.** -/
theorem ends_unique (f : Vertex → Cell)
    (hD : (f .D).1 = false ∧ (f .D).2 = true) (hS : f .S = rev (f .D))
    (hB : f .B = closureAt true) (hA : f .A = closureAt false) : f = ends := by
  have hD' : f .D = sourceCell := Prod.ext hD.1 hD.2
  funext v
  cases v
  · exact hD'
  · exact hB
  · rw [hS, hD']; rfl
  · exact hA

/-- **F — `ends` is a bijection.** -/
theorem ends_bijective : Function.Bijective ends := by decide

/-! ## §8 — capstone -/

/-- **F (capstone).** -/
theorem the_trinary_is_the_minimal_binary_at_the_two_ends :
    (∀ e : End, Automatic.{0} e .out ↔ e = .source) ∧
    (∀ e : End, Automatic.{0} e .into ↔ e = .sink) ∧
    (∀ c : Cell, c.1 ≠ c.2 ↔ ∃ l : Leg, legCell l = c) ∧
    (∀ a b : Bool, ∃! c : Cell, c.1 = a ∧ c.2 = b) ∧
    (∀ c : Cell, rev c = c ↔ (c = ambientCell ∨ c = bridgeCell)) ∧
    (comp sourceCell sinkCell rfl = ambientCell ∧ comp sinkCell sourceCell rfl = bridgeCell) ∧
    (rev sourceCell = sinkCell) ∧
    (∀ p q (h : p.2 = q.1), cellDegree (comp p q h) = cellDegree p + cellDegree q) ∧
    (∀ {α : Type} (L : TowerLevel) (x : GenC α),
      cellDegree sourceCell = degree (GenC.fwd L x) - degree x ∧
      cellDegree sinkCell = degree (GenC.ret L x) - degree x ∧
      cellDegree bridgeCell = degree (GenC.fwd L (GenC.ret L x)) - degree x) ∧
    (∀ c : Cell, (∃ p, WithinStep p c) ↔ c.1 = true) ∧
    (∀ c : Cell, (∃ q, WithinStep c q) ↔ c.2 = true) ∧
    (∀ m, MediatedBy m sourceCell sinkCell ↔ m = bridgeCell) ∧
    (∀ p q, (WithinStep p q ∧ Mediated p q) ↔ (p = sourceCell ∧ q = sinkCell)) ∧
    (∀ β : Type, Nonempty (Source.{0} → β) ∧ ∀ f g : Source.{0} → β, f = g) ∧
    (∀ β : Type, Nonempty (β → Sink.{0}) ∧ ∀ f g : β → Sink.{0}, f = g) ∧
    Fintype.card {c : Cell // c ≠ ambientCell} = 2 ^ 2 - 1 ∧
    (∀ p q : Cell, p ≠ q → Related p q) ∧
    Function.Bijective ends :=
  ⟨in_end_at_nothing_is_the_source, out_end_at_nothing_is_the_sink, one_end_at_nothing_iff_leg,
   one_cell_per_pair_of_ends, rev_fixes_the_two_closures,
   the_two_closures_are_the_two_composites, rfl, cellDegree_comp,
   fun L x => ⟨source_degree_is_the_forward_step L x, sink_degree_is_the_return_step L x,
     bridge_degree_is_the_closure L x⟩,
   receives_iff_in_end_within, sends_iff_out_end_within, the_legs_meet_within_only_through_the_bridge,
   mediated_iff_source_to_sink, readings_out_of_the_source,
   readings_into_the_sink, positions_card,
   cells_are_pairwise_related, ends_bijective⟩

/-! ## Axiom footprint -/

#print axioms in_end_at_nothing_is_the_source
#print axioms out_end_at_nothing_is_the_sink
#print axioms legCell_touches_the_legs_end
#print axioms one_end_at_nothing_iff_leg
#print axioms comp_depends_only_on_the_outer_ends
#print axioms one_cell_per_pair_of_ends
#print axioms rev_fixed_iff_closure
#print axioms the_ambient_is_nothings_arrow
#print axioms readings_out_of_the_source
#print axioms readings_into_the_sink
#print axioms the_two_closures_are_the_two_composites
#print axioms cellDegree_comp
#print axioms source_degree_is_the_forward_step
#print axioms sink_degree_is_the_return_step
#print axioms bridge_degree_is_the_closure
#print axioms ambient_degree_is_out_and_back
#print axioms rev_fixed_iff_degree_zero
#print axioms receives_iff_in_end_within
#print axioms sends_iff_out_end_within
#print axioms the_legs_meet_within_only_through_the_bridge
#print axioms mediated_iff_source_to_sink
#print axioms the_mediator_is_unique
#print axioms positions_card
#print axioms cells_are_pairwise_related
#print axioms ends_unique
#print axioms ends_bijective
#print axioms the_trinary_is_the_minimal_binary_at_the_two_ends

end RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
