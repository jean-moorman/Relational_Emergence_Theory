/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheCouplingsAreTheDerivedEdges — `DerivedEdge`, defined as the sum of three families of edges on
  the four cells, has six kinds read off each edge; under the family rules their cardinalities are
  counts of `Cell`, `Pos`, the out-and-back's iterates and `StepAt true`; the one step composing to
  `ambientCell` is the mediated one and no step joins the two poles unmediated; `Suppressed` (landing on
  `sourceCell` and carrying a relating that is not a closure) holds of exactly four edges; and
  `StepAt false` has one instance, `sinkCell → sourceCell`, with composite `bridgeCell`

## §1–§3 — the three families, by definition

`Cell := Bool × Bool` (`TheTrinaryIsTheMinimalBinaryAtTheTwoEnds`). `DerivedEdge` is **defined** as the sum
of three families, each cut out by a rule:
- **loops** (`LoopEdge`): a locus and a relating whose two end values are available there, under the
  either-end rule `Available` — the Nothing value everywhere, the within value at any locus with a
  within end. One loop at `ambientCell`, every cell at a position (`loops_at_the_ambient`,
  `loops_at_a_position`);
- **drives** (`DriveEdge := Pos × Bool`): one from `ambientCell` into each position per value of the index.
  The out-and-back `retQ ∘ fwdQ` is idempotent and not the identity, so its iterates are exactly two
  maps (`iterates_of_the_out_and_back`), and the index counts them (`driveIndex_card_eq_iterates`);
- **steps** (`StepEdge`): `StepAt true`, distinct positions composing at the within end — the within-steps
  (`stepAt_true_iff_withinStep`).

The counts below are counts under these three rules; the rules are definitions, not theorems.

## §4–§5 — six kinds and their counts

`IsIntrinsic` (a loop reading `ambientCell`), `IsInternal` (a loop reading a position), `IsGranular` /
`IsIntegration` (a drive with index `false` / `true`), `IsCrossView` / `IsMediatedStep` (an unmediated /
mediated step). Each edge has exactly one kind (`kinds_partition`; this follows from the kinds being
defined by cases on the edge's data). The counts: `intrinsic_card = card Cell`,
`internal_card = card Pos * card Pos`, `granular_card = integration_card = card Pos`,
`crossView_card = 2`, `mediated_card = 1`; and `derivedEdge_card_formula`:
`card DerivedEdge = card Cell + card Pos * card Pos + card Pos * card Bool + card StepEdge`, value `22`
(`derivedEdge_card`).

## §6 — what the steps alone carry

A step's composite (`stepComposite`) is a cell. Exactly one step composes to `ambientCell`, and it is
the mediated one (`composes_to_the_ambient_iff_mediated`, `collapse_card`). The step from `sourceCell` to
`sinkCell` is mediated (`the_pole_joining_step_is_mediated`), so no step joins the two poles unmediated
(`unmediated_pole_card`).

## §7 — the edges landing on `sourceCell` whose relating is not a closure

`carried` is the relating an edge carries: a loop the relating it reads, a drive the cell of its two
endpoints' end values (`carried_drive`: `sourceCell`), a step its composite. A cell is fixed by reversal
exactly when it is a closure (`fixed_iff_closure`). `Suppressed d` holds when `d` lands on `sourceCell`
and `carried d` is not a closure: exactly four edges (`suppressed_card`), the two drives into `sourceCell`
and the two loops there reading `sourceCell` and `sinkCell` (`suppressed_iff`); the loops at `sourceCell`
that are not suppressed read `ambientCell` and `bridgeCell` (`unsuppressed_loops_at_the_source`). Eighteen
edges are not suppressed (`unsuppressed_card`). Relative to `ScopeIsIndexedByTheVertex.scopeAt`'s rule
(receives nothing from within ↦ `lossy`), `sourceCell` is the position whose vertex scope is `lossy`
(`Neuro.WhichCellsALevelOwns.sourceCell_is_the_lossy_position`).

## §8 — the one step at the Nothing end

`NothingStep` is `StepAt false`. There is exactly one (`nothingStep_card`), `sinkCell → rev sinkCell`, with
composite `bridgeCell` (`the_nothing_step`). `ExtendedEdge := DerivedEdge ⊕ NothingStep` has `23`
elements (`extendedEdge_card`); with `Suppressed` extended by the same formula (`SuppressedExt`), four are
suppressed and nineteen not (`extended_unsuppressed_card`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
import RET.Convergence.GPNStrongReturnFlow
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheCouplingsAreTheDerivedEdges

open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
  (Cell ambientCell sourceCell sinkCell bridgeCell comp rev WithinStep Mediated MediatedBy)
open RET.Convergence.GPNStrongReturnFlow (GenC GenCQ ReturnRel fwdQ retQ fwdQ_retQ_id)
open RET.Convergence.SevenCouplingTower (TowerLevel)

/-! ## §1 — which end values are available at a locus, and the loops -/

/-- The **either-end availability rule**: an end value is available at a locus when it is the Nothing
value, or when the locus has a within end (at either of its ends). -/
def Available (loc : Cell) (b : Bool) : Prop := b = false ∨ loc.1 = true ∨ loc.2 = true

instance (loc : Cell) (b : Bool) : Decidable (Available loc b) := by
  unfold Available; infer_instance

/-- The **loop readings** at a locus: relatings both of whose end values are available there. -/
abbrev LoopReading (loc : Cell) : Type := {d : Cell // Available loc d.1 ∧ Available loc d.2}

/-- The **positions**: the cells other than the ambient closure. -/
abbrev Pos : Type := {c : Cell // c ≠ ambientCell}

/-- **F — the positions number `2² − 1`.** -/
theorem pos_card : Fintype.card Pos = 2 ^ 2 - 1 :=
  RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.positions_card

/-- **F — at the ambient only the ambient closure is a loop reading.** -/
theorem loops_at_the_ambient : Fintype.card (LoopReading ambientCell) = 1 := by decide

/-- **F — at a position every cell is a loop reading.** -/
theorem loops_at_a_position (loc : Pos) : Fintype.card (LoopReading loc.1) = Fintype.card Cell := by
  obtain ⟨loc, h⟩ := loc; revert h; revert loc; decide

/-! ## §2 — the out-and-back's iterates: the identity and the out-and-back -/

/-- The **out-and-back** on the return cascade: a forward step, then a return. -/
def outAndBack {α : Type} (L : TowerLevel) (q : GenCQ α) : GenCQ α := retQ L (fwdQ L q)

/-- **F — the out-and-back is idempotent**: the closure `fwd ∘ ret = id` cancels its middle. -/
theorem outAndBack_idempotent {α : Type} (L : TowerLevel) (q : GenCQ α) :
    outAndBack L (outAndBack L q) = outAndBack L q := by
  unfold outAndBack; rw [fwdQ_retQ_id]

/-- A witness on the cascade: a return adds one, a forward step removes one down to zero. -/
def witness {α : Type} : GenC α → ℕ
  | .irc => 0
  | .raw _ => 0
  | .fwd _ x => witness x - 1
  | .ret _ x => witness x + 1

theorem witness_respects {α : Type} {a b : GenC α} (h : ReturnRel a b) : witness a = witness b := by
  induction h with
  | close L x => simp [witness]
  | fwd_congr _ ih => simp [witness, ih]
  | ret_congr _ ih => simp [witness, ih]

def witnessQ {α : Type} : GenCQ α → ℕ := Quot.lift witness (fun _ _ h => witness_respects h)

/-- **F — the out-and-back is not the identity.** -/
theorem outAndBack_ne_id {α : Type} (L : TowerLevel) : outAndBack (α := α) L ≠ id := by
  intro h
  have h0 := congrArg witnessQ (congrFun h (GPNStrongReturnFlow.GenCQ.mk GenC.irc))
  change witness (GenC.ret L (GenC.fwd L GenC.irc)) = witness (GenC.irc : GenC α) at h0
  simp [witness] at h0

theorem iterate_outAndBack {α : Type} (L : TowerLevel) (k : ℕ) :
    (outAndBack (α := α) L)^[k + 1] = outAndBack L := by
  induction k with
  | zero => rfl
  | succ n ih =>
      funext q
      rw [Function.iterate_succ_apply', ih, outAndBack_idempotent]

/-- The out-and-back's iterates, indexed: the identity and the out-and-back. -/
def cascadeSelf {α : Type} (L : TowerLevel) : Bool → (GenCQ α → GenCQ α)
  | false => id
  | true => outAndBack L

theorem cascadeSelf_injective {α : Type} (L : TowerLevel) :
    Function.Injective (cascadeSelf (α := α) L) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exact absurd h.symm (outAndBack_ne_id L)
  · exact absurd h (outAndBack_ne_id L)
  · rfl

/-- **F — the iterates of the out-and-back are exactly the two indexed maps.** -/
theorem iterates_of_the_out_and_back {α : Type} (L : TowerLevel) :
    Set.range (fun k : ℕ => (outAndBack (α := α) L)^[k]) = Set.range (cascadeSelf (α := α) L) := by
  ext f
  constructor
  · rintro ⟨k, rfl⟩
    cases k with
    | zero => exact ⟨false, rfl⟩
    | succ n => exact ⟨true, (iterate_outAndBack L n).symm⟩
  · rintro ⟨b, rfl⟩
    cases b
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-! ## §3 — the derived edges -/

/-- `StepAt b p q`: distinct positions `p`, `q` composing at the end value `b` (`b = true`: at the within
end; `b = false`: at the Nothing end). -/
def StepAt (b : Bool) (p q : Cell) : Prop :=
  p ≠ ambientCell ∧ q ≠ ambientCell ∧ p ≠ q ∧ p.2 = q.1 ∧ p.2 = b

instance (b : Bool) (p q : Cell) : Decidable (StepAt b p q) := by unfold StepAt; infer_instance

/-- **F — a step at the within end is a within-step.** -/
theorem stepAt_true_iff_withinStep (p q : Cell) : StepAt true p q ↔ WithinStep p q := by
  revert q; revert p; decide

/-- Loop edges: a locus and a loop reading at it. -/
abbrev LoopEdge : Type := Σ loc : Cell, LoopReading loc
/-- Drive edges: a position and an index `Bool`; `driveIndex_card_eq_iterates` counts the index by the
out-and-back's iterates. -/
abbrev DriveEdge : Type := Pos × Bool
/-- Step edges: the steps at the within end. -/
abbrev StepEdge : Type := {pq : Cell × Cell // StepAt true pq.1 pq.2}

/-- The **derived edges**. -/
abbrev DerivedEdge : Type := LoopEdge ⊕ DriveEdge ⊕ StepEdge

instance : DecidableEq DerivedEdge := instDecidableEqSum

/-- The derived endpoints. -/
def dEndpoints : DerivedEdge → Cell × Cell
  | .inl ⟨loc, _⟩ => (loc, loc)
  | .inr (.inl (c, _)) => (ambientCell, c.1)
  | .inr (.inr ⟨pq, _⟩) => pq

/-! ## §4 — the six kinds, read off the edge -/

/-- A loop reading the ambient closure. -/
def IsIntrinsic : DerivedEdge → Prop
  | .inl ⟨_, d⟩ => d.1 = ambientCell
  | _ => False

/-- A loop reading a position. -/
def IsInternal : DerivedEdge → Prop
  | .inl ⟨_, d⟩ => d.1 ≠ ambientCell
  | _ => False

/-- A drive with index `false` (the identity among the out-and-back's iterates). -/
def IsGranular : DerivedEdge → Prop
  | .inr (.inl (_, via)) => via = false
  | _ => False

/-- A drive with index `true` (the out-and-back). -/
def IsIntegration : DerivedEdge → Prop
  | .inr (.inl (_, via)) => via = true
  | _ => False

/-- An unmediated within-step. -/
def IsCrossView : DerivedEdge → Prop
  | .inr (.inr ⟨pq, _⟩) => ¬ Mediated pq.1 pq.2
  | _ => False

/-- A mediated within-step. -/
def IsMediatedStep : DerivedEdge → Prop
  | .inr (.inr ⟨pq, _⟩) => Mediated pq.1 pq.2
  | _ => False

instance : DecidablePred IsIntrinsic := fun d => by
  rcases d with ⟨_, _⟩ | (_ | _) <;> unfold IsIntrinsic <;> infer_instance
instance : DecidablePred IsInternal := fun d => by
  rcases d with ⟨_, _⟩ | (_ | _) <;> unfold IsInternal <;> infer_instance
instance : DecidablePred IsGranular := fun d => by
  rcases d with ⟨_, _⟩ | (⟨_, _⟩ | _) <;> unfold IsGranular <;> infer_instance
instance : DecidablePred IsIntegration := fun d => by
  rcases d with ⟨_, _⟩ | (⟨_, _⟩ | _) <;> unfold IsIntegration <;> infer_instance
instance : DecidablePred IsCrossView := fun d => by
  rcases d with ⟨_, _⟩ | (_ | ⟨_, _⟩) <;> unfold IsCrossView <;> infer_instance
instance : DecidablePred IsMediatedStep := fun d => by
  rcases d with ⟨_, _⟩ | (_ | ⟨_, _⟩) <;> unfold IsMediatedStep <;> infer_instance

/-- **F — EVERY EDGE HAS EXACTLY ONE KIND.** The six kinds partition the derived edges: each edge
satisfies one of them, and no edge satisfies two. -/
theorem kinds_partition (d : DerivedEdge) :
    (IsIntrinsic d ∨ IsInternal d ∨ IsGranular d ∨ IsIntegration d ∨ IsCrossView d ∨
      IsMediatedStep d) ∧
    ¬ (IsIntrinsic d ∧ IsInternal d) ∧ ¬ (IsGranular d ∧ IsIntegration d) ∧
    ¬ (IsCrossView d ∧ IsMediatedStep d) ∧
    ((IsIntrinsic d ∨ IsInternal d) → ¬ (IsGranular d ∨ IsIntegration d ∨ IsCrossView d ∨
      IsMediatedStep d)) ∧
    ((IsGranular d ∨ IsIntegration d) → ¬ (IsCrossView d ∨ IsMediatedStep d)) := by
  rcases d with ⟨loc, d⟩ | (⟨c, via⟩ | ⟨pq, h⟩)
  · simp only [IsIntrinsic, IsInternal, IsGranular, IsIntegration, IsCrossView, IsMediatedStep]
    tauto
  · simp only [IsIntrinsic, IsInternal, IsGranular, IsIntegration, IsCrossView, IsMediatedStep]
    cases via <;> simp
  · simp only [IsIntrinsic, IsInternal, IsGranular, IsIntegration, IsCrossView, IsMediatedStep]
    tauto

/-! ## §5 — the kinds' cardinalities are counts of the relatings -/

/-- **F — one intrinsic loop per locus**: the intrinsic edges number the cells. -/
theorem intrinsic_card : Fintype.card {d : DerivedEdge // IsIntrinsic d} = Fintype.card Cell := by
  decide

/-- **F — the internal loops are the positions read at the positions.** -/
theorem internal_card :
    Fintype.card {d : DerivedEdge // IsInternal d} = Fintype.card Pos * Fintype.card Pos := by
  decide

/-- **F — one granular drive per position.** -/
theorem granular_card : Fintype.card {d : DerivedEdge // IsGranular d} = Fintype.card Pos := by
  decide

/-- **F — one integration drive per position.** -/
theorem integration_card : Fintype.card {d : DerivedEdge // IsIntegration d} = Fintype.card Pos := by
  decide

/-- **F — the unmediated within-steps number two.** -/
theorem crossView_card : Fintype.card {d : DerivedEdge // IsCrossView d} = 2 := by decide

/-- **F — there is one mediated within-step, and it is source → sink.** -/
theorem mediated_card : Fintype.card {d : DerivedEdge // IsMediatedStep d} = 1 := by decide

theorem mediated_step_is_source_to_sink (d : DerivedEdge) (h : IsMediatedStep d) :
    dEndpoints d = (sourceCell, sinkCell) := by
  rcases d with ⟨_, _⟩ | (_ | ⟨⟨p, q⟩, hpq⟩)
  · exact h.elim
  · exact h.elim
  · have := (RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.mediated_iff_source_to_sink
      p q).mp ⟨(stepAt_true_iff_withinStep p q).mp hpq, h⟩
    simp [dEndpoints, this.1, this.2]

/-- **F — the steps at the within end number three.** -/
theorem step_card : Fintype.card StepEdge = 3 := by decide

/-- **F — the drive index counts the out-and-back's iterates**: at every level and carrier the set of
iterates of `outAndBack` has as many elements as `Bool`. -/
theorem driveIndex_card_eq_iterates {α : Type} (L : TowerLevel) :
    Nat.card (Set.range (fun k : ℕ => (outAndBack (α := α) L)^[k])) = Fintype.card Bool := by
  rw [iterates_of_the_out_and_back, Nat.card_range_of_injective (cascadeSelf_injective L),
    Nat.card_eq_fintype_card]

/-- **F — the total, under the three family rules.** The derived edges number the cells (one intrinsic
loop at each locus), plus the positions read at the positions, plus one drive per position and per
iterate of the out-and-back (`driveIndex_card_eq_iterates`), plus the steps at the within end. -/
theorem derivedEdge_card_formula :
    Fintype.card DerivedEdge =
      Fintype.card Cell + Fintype.card Pos * Fintype.card Pos +
        Fintype.card Pos * Fintype.card Bool + Fintype.card StepEdge := by
  decide

/-- **F — and its value.** -/
theorem derivedEdge_card : Fintype.card DerivedEdge = 22 := by
  rw [derivedEdge_card_formula, step_card, pos_card]; decide

/-- **F — the six kinds' cardinalities sum to the total.** -/
theorem kinds_sum :
    Fintype.card {d : DerivedEdge // IsIntrinsic d} +
      Fintype.card {d : DerivedEdge // IsInternal d} +
      Fintype.card {d : DerivedEdge // IsGranular d} +
      Fintype.card {d : DerivedEdge // IsIntegration d} +
      Fintype.card {d : DerivedEdge // IsCrossView d} +
      Fintype.card {d : DerivedEdge // IsMediatedStep d} = Fintype.card DerivedEdge := by
  decide

/-- **F — the loops number 13, the drives 6, the steps 3.** -/
theorem loop_card : Fintype.card LoopEdge = 13 ∧ Fintype.card DriveEdge = 6 ∧
    Fintype.card StepEdge = 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ## §6 — what the steps alone carry -/

/-- The composite of a step's two cells. -/
def stepComposite (s : StepEdge) : Cell := comp s.1.1 s.1.2 s.2.2.2.2.1

/-- **F — a step composes to the ambient closure exactly when it is mediated.** -/
theorem composes_to_the_ambient_iff_mediated (s : StepEdge) :
    stepComposite s = ambientCell ↔ Mediated s.1.1 s.1.2 := by
  obtain ⟨⟨p, q⟩, h⟩ := s
  revert h; revert q; revert p; decide

/-- A derived edge **carries the collapse** when it is a step composing to the ambient closure. -/
def CarriesTheCollapse : DerivedEdge → Prop
  | .inr (.inr s) => stepComposite s = ambientCell
  | _ => False

/-- A derived edge **joins the poles alone** when it is an unmediated step from `sourceCell` to
`sinkCell`. -/
def JoinsThePolesAlone : DerivedEdge → Prop
  | .inr (.inr s) => s.1 = (sourceCell, sinkCell) ∧ ¬ Mediated s.1.1 s.1.2
  | _ => False

instance : DecidablePred CarriesTheCollapse := fun d => by
  rcases d with ⟨_, _⟩ | (_ | _) <;> unfold CarriesTheCollapse <;> infer_instance
instance : DecidablePred JoinsThePolesAlone := fun d => by
  rcases d with ⟨_, _⟩ | (_ | _) <;> unfold JoinsThePolesAlone <;> infer_instance

/-- **F — exactly one edge carries the collapse.** -/
theorem collapse_card : Fintype.card {d : DerivedEdge // CarriesTheCollapse d} = 1 := by decide

/-- **F — and it is the mediated step.** -/
theorem carriesTheCollapse_iff_mediated (d : DerivedEdge) :
    CarriesTheCollapse d ↔ IsMediatedStep d := by
  rcases d with ⟨_, _⟩ | (_ | s)
  · exact Iff.rfl
  · exact Iff.rfl
  · exact composes_to_the_ambient_iff_mediated s

/-- **F — the step joining the poles is mediated**, and its route through `bridgeCell` is the direct
composite. -/
theorem the_pole_joining_step_is_mediated (s : StepEdge) (h : s.1 = (sourceCell, sinkCell)) :
    Mediated s.1.1 s.1.2 ∧
    comp (comp sourceCell bridgeCell rfl) sinkCell rfl = comp sourceCell sinkCell rfl := by
  refine ⟨?_, rfl⟩
  rw [h]; decide

/-- **F — no edge joins the poles alone.** -/
theorem unmediated_pole_card : Fintype.card {d : DerivedEdge // JoinsThePolesAlone d} = 0 := by
  decide

/-! ## §7 — the edges landing on `sourceCell` whose relating is not a closure -/

/-- The end value of a locus: within exactly when it is a position. -/
def endValue (loc : Cell) : Bool := decide (loc ≠ ambientCell)

/-- The relating an edge carries: a loop the relating it reads; a drive the cell whose ends are the end
values of its two endpoints; a step the composite of its two cells. -/
def carried : DerivedEdge → Cell
  | .inl ⟨_, d⟩ => d.1
  | d@(.inr (.inl _)) => (endValue (dEndpoints d).1, endValue (dEndpoints d).2)
  | .inr (.inr s) => stepComposite s

/-- **F — a drive carries the forward leg's cell**: it runs from `ambientCell`, end value Nothing, into a
position, end value within. -/
theorem carried_drive (c : DriveEdge) : carried (.inr (.inl c)) = sourceCell := by
  obtain ⟨⟨c, hc⟩, v⟩ := c
  simp only [carried, dEndpoints, endValue, sourceCell]
  simp only [ne_eq, not_true_eq_false, decide_false, decide_eq_true_eq, Prod.mk.injEq, true_and]
  exact hc

/-- **F — a cell is fixed by reversal exactly when its two ends agree.** -/
theorem fixed_iff_closure (c : Cell) : rev c = c ↔ c.1 = c.2 := by
  obtain ⟨a, b⟩ := c; cases a <;> cases b <;> decide

/-- `Suppressed d`: `d` lands on `sourceCell` and the relating it carries is not a closure. -/
def Suppressed (d : DerivedEdge) : Prop :=
  (dEndpoints d).2 = sourceCell ∧ (carried d).1 ≠ (carried d).2

instance : DecidablePred Suppressed := fun d => by unfold Suppressed; infer_instance

/-- **F — four edges are suppressed.** -/
theorem suppressed_card : Fintype.card {d : DerivedEdge // Suppressed d} = 4 := by decide

/-- **F — eighteen are not.** -/
theorem unsuppressed_card : Fintype.card {d : DerivedEdge // ¬ Suppressed d} = 18 := by decide

/-- **F — the suppressed edges are the drives into `sourceCell` and the loops at `sourceCell` reading
a leg cell.** -/
theorem suppressed_iff (d : DerivedEdge) :
    Suppressed d ↔
      (IsGranular d ∨ IsIntegration d) ∧ (dEndpoints d).2 = sourceCell ∨
      (IsInternal d ∧ (dEndpoints d).1 = sourceCell ∧
        (carried d = sourceCell ∨ carried d = sinkCell)) := by
  revert d; decide

/-- **F — no step is suppressed**: nothing within lands on `sourceCell`. -/
theorem no_step_is_suppressed (s : StepEdge) : ¬ Suppressed (.inr (.inr s)) := by
  revert s; decide

/-- **F — the loops at `sourceCell` that are not suppressed read the two closures**, the cells reversal
fixes. -/
theorem unsuppressed_loops_at_the_source (r : LoopReading sourceCell) :
    ¬ Suppressed (.inl ⟨sourceCell, r⟩) ↔ (r.1 = ambientCell ∨ r.1 = bridgeCell) := by
  revert r; decide

/-! ## §8 — the one step through Nothing -/

/-- The steps at the Nothing end: `StepAt false`, the formula of `StepEdge` at the other end value. -/
abbrev NothingStep : Type := {pq : Cell × Cell // StepAt false pq.1 pq.2}

/-- **F — there is exactly one step through Nothing.** -/
theorem nothingStep_card : Fintype.card NothingStep = 1 := by decide

/-- **F — it runs from `sinkCell` to its reversal `sourceCell`, and its composite is `bridgeCell`.** -/
theorem the_nothing_step (s : NothingStep) :
    s.1 = (sinkCell, rev sinkCell) ∧ comp s.1.1 s.1.2 s.2.2.2.2.1 = bridgeCell := by
  obtain ⟨⟨p, q⟩, h⟩ := s
  revert h; revert q; revert p; decide

/-- The derived edges together with the step through Nothing. -/
abbrev ExtendedEdge : Type := DerivedEdge ⊕ NothingStep

instance : DecidableEq ExtendedEdge := instDecidableEqSum

/-- Endpoints on the extension. -/
def extEndpoints : ExtendedEdge → Cell × Cell
  | .inl d => dEndpoints d
  | .inr s => s.1

/-- The carried relating on the extension: the step through Nothing carries its composite. -/
def extCarried : ExtendedEdge → Cell
  | .inl d => carried d
  | .inr s => comp s.1.1 s.1.2 s.2.2.2.2.1

/-- `Suppressed`, by the same formula on the extension. -/
def SuppressedExt (e : ExtendedEdge) : Prop :=
  (extEndpoints e).2 = sourceCell ∧ (extCarried e).1 ≠ (extCarried e).2

instance : DecidablePred SuppressedExt := fun e => by unfold SuppressedExt; infer_instance

/-- **F — the extension has `card DerivedEdge + 1` elements.** -/
theorem extendedEdge_card_formula :
    Fintype.card ExtendedEdge = Fintype.card DerivedEdge + Fintype.card NothingStep := by
  simp [ExtendedEdge]

theorem extendedEdge_card : Fintype.card ExtendedEdge = 23 := by
  rw [extendedEdge_card_formula, derivedEdge_card, nothingStep_card]

/-- **F — the step through Nothing lands on `sourceCell` and is not suppressed**: it carries
`bridgeCell`, a closure. -/
theorem the_nothing_step_is_not_suppressed (s : NothingStep) :
    (extEndpoints (.inr s)).2 = sourceCell ∧ ¬ SuppressedExt (.inr s) := by
  revert s; decide

/-- **F — on the extension four edges are suppressed and nineteen are not.** -/
theorem extended_suppressed_card : Fintype.card {e : ExtendedEdge // SuppressedExt e} = 4 := by
  decide

theorem extended_unsuppressed_card :
    Fintype.card {e : ExtendedEdge // ¬ SuppressedExt e} = 19 := by decide

/-! ## §9 — capstone -/

/-- **F (capstone).**
(i) The positions number `2² − 1`; the out-and-back's iterates are exactly two maps.
(ii) Every derived edge has one of six kinds; the kinds number `card Cell`, `card Pos * card Pos`,
`card Pos` (twice), `2` and `1`; the total is `card Cell + card Pos * card Pos + card Pos * card Bool +
card StepEdge`, which is `22`.
(iii) One edge composes to `ambientCell`, the mediated step; no edge joins the poles unmediated.
(iv) Four edges land on `sourceCell` carrying a relating that is not a closure: the two drives into it
and the two loops there reading a leg cell.
(v) One step composes two distinct positions at the Nothing end: `sinkCell → rev sinkCell`, with
composite `bridgeCell`; with it the edges number `23`, of which four are suppressed. -/
theorem the_couplings_are_the_derived_edges :
    Fintype.card Pos = 2 ^ 2 - 1 ∧
    (∀ {α : Type} (L : TowerLevel),
      Set.range (fun k : ℕ => (outAndBack (α := α) L)^[k]) = Set.range (cascadeSelf (α := α) L) ∧
      Function.Injective (cascadeSelf (α := α) L)) ∧
    (∀ d : DerivedEdge, IsIntrinsic d ∨ IsInternal d ∨ IsGranular d ∨ IsIntegration d ∨
      IsCrossView d ∨ IsMediatedStep d) ∧
    Fintype.card {d : DerivedEdge // IsIntrinsic d} = Fintype.card Cell ∧
    Fintype.card {d : DerivedEdge // IsInternal d} = Fintype.card Pos * Fintype.card Pos ∧
    Fintype.card {d : DerivedEdge // IsGranular d} = Fintype.card Pos ∧
    Fintype.card {d : DerivedEdge // IsIntegration d} = Fintype.card Pos ∧
    Fintype.card {d : DerivedEdge // IsCrossView d} = 2 ∧
    Fintype.card {d : DerivedEdge // IsMediatedStep d} = 1 ∧
    Fintype.card DerivedEdge =
      Fintype.card Cell + Fintype.card Pos * Fintype.card Pos +
        Fintype.card Pos * Fintype.card Bool + Fintype.card StepEdge ∧
    Fintype.card DerivedEdge = 22 ∧
    (∀ d : DerivedEdge, CarriesTheCollapse d ↔ IsMediatedStep d) ∧
    Fintype.card {d : DerivedEdge // JoinsThePolesAlone d} = 0 ∧
    Fintype.card {d : DerivedEdge // Suppressed d} = 4 ∧
    (∀ s : NothingStep, s.1 = (sinkCell, rev sinkCell) ∧ comp s.1.1 s.1.2 s.2.2.2.2.1 = bridgeCell) ∧
    Fintype.card ExtendedEdge = 23 ∧
    Fintype.card {e : ExtendedEdge // SuppressedExt e} = 4 :=
  ⟨pos_card, fun L => ⟨iterates_of_the_out_and_back L, cascadeSelf_injective L⟩,
   fun d => (kinds_partition d).1, intrinsic_card, internal_card, granular_card,
   integration_card, crossView_card, mediated_card, derivedEdge_card_formula, derivedEdge_card,
   carriesTheCollapse_iff_mediated, unmediated_pole_card, suppressed_card, the_nothing_step,
   extendedEdge_card, extended_suppressed_card⟩

/-! ## Axiom footprint -/

#print axioms pos_card
#print axioms loops_at_a_position
#print axioms outAndBack_idempotent
#print axioms outAndBack_ne_id
#print axioms iterates_of_the_out_and_back
#print axioms kinds_partition
#print axioms intrinsic_card
#print axioms internal_card
#print axioms granular_card
#print axioms integration_card
#print axioms crossView_card
#print axioms mediated_card
#print axioms mediated_step_is_source_to_sink
#print axioms derivedEdge_card_formula
#print axioms derivedEdge_card
#print axioms kinds_sum
#print axioms loop_card
#print axioms composes_to_the_ambient_iff_mediated
#print axioms collapse_card
#print axioms carriesTheCollapse_iff_mediated
#print axioms the_pole_joining_step_is_mediated
#print axioms unmediated_pole_card
#print axioms fixed_iff_closure
#print axioms suppressed_card
#print axioms unsuppressed_card
#print axioms suppressed_iff
#print axioms no_step_is_suppressed
#print axioms unsuppressed_loops_at_the_source
#print axioms nothingStep_card
#print axioms the_nothing_step
#print axioms extendedEdge_card
#print axioms the_nothing_step_is_not_suppressed
#print axioms extended_suppressed_card
#print axioms extended_unsuppressed_card
#print axioms stepAt_true_iff_withinStep
#print axioms driveIndex_card_eq_iterates
#print axioms carried_drive
#print axioms the_couplings_are_the_derived_edges

end RET.Convergence.TheCouplingsAreTheDerivedEdges
