/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.WhichCellsALevelOwns — the passage's seven and the taxonomy's seven are joined by the
  cell fiber, which pins five of them outright; the remaining two share every endpoint invariant and
  are separated in the passage, not by incidence; and the level ladder acquires its cells — the
  compartment owning none

## The gap

Two seven-element types carry the same seven CA-0 couplings and **nothing maps between them**:

  * `CanonicalCouplingOrder.Coupling` — what `rank` orders (`unique_linearization`) and what
    `LevelAnchoringIsForced.anchor` carries onto the seven levels;
  * `TheoremProper.CouplingClass` — what the 22 cells map into (`couplingToClass`), and where every
    fiber count, span and relation kind lives.

Every other link of the chain is built: `EdgeLabel ≃ Architecture.CA0.Coupling`
(`CA0TwentyTwoBridge.bridgeEquiv`), `→ CouplingClass` (`couplingToClass`), and `Coupling → Level`
(`anchor`). This one is absent, so no level knows which cells it owns, and all 22-cell content —
spans, fibers, kinds — is unreachable from the ladder. Two sevens sharing seven names is the
substrate's own recorded hazard, and shipping a bijection warranted only by the spelling would be
that hazard rather than its repair.

## What forces it, and what does not

**The cell fiber pins five.** The seven fibers are `9, 3, 2, 3, 0, 4, 1` (`TheoremProper.fiber_*`,
summing to 22). Five of those values are distinct and occur once each — `internal` at 9, `crossView`
at 2, `phase` at 0, `intrinsicRecursive` at 4, `globalCollapsed` at 1 — so any bijection respecting
the fiber is determined at five of the seven (`fiber_values_off_the_pair_are_distinct`).

**And it provably cannot pin the other two.** `granularAmbient` and `integration` both have fiber 3,
and the collision is not an accident of counting: their cells are **parallel** — `endpoints I_D =
endpoints sigma_D` (`CA0MirrorGraph.sigma_parallel_integration`) — hence carry the same span
(`IndividuationTypesAreSeven.two_kinds_one_type_drive`). So fiber, endpoints and individuation type
*all three* fail to separate them, and `the_pair_shares_every_endpoint_invariant` states that
outright rather than leaving it to be noticed. `the_pair_is_all_that_is_free` is the corresponding
uniqueness: five pinned, and the last two free up to one transposition.

**They are separated in the passage, not by incidence.** The cells present couplings, and endpoints
are the least of a coupling's data. Granular and integration differ in scope
(`CanonicalCouplingOrder.the_meta_trinary`: finite-exact against limit-only), in generativity
(`OnlyTheCascadeGenerates.generative_iff_integration`), and in face
(`TheSinkReadingIsTheSourceReading.the_flow_face_loses_nothing` against
`TheSinkReadingIsTheSourceReading.sinkReading_radialDisp`).

**Retracted 2026-09-13 — the composition-depth tie-break.** This section cited
`DepthBreaksTheSigmaIntegrationTie`, which separated the pair by factor count: the section one cell,
integration the two-cell list `[sigma_D, phi]` read off `integration = gcc ∘ granular`. That reads the
composition as a definition of integration from GCC and granular; all seven couplings are primitive, and
integration's own cells are `I_D`, `I_B`, `I_S`. `integration = gcc ∘ granular` is the radial
presentation of the return collapse, derived
(`TheReturnIsRealizedOnTheCover.the_radial_presentation_in_every_return_realization`), not a clause of
the coupling quotient. See that module's header.

## ⚠ RETRACTED 2026-09-04 — "two independently shipped facts"

This section previously read:

  > *"**Composedness separates them, and it is shipped on both sides.** The taxonomy assigns the two
  > different relation kinds — `σ_* ↦ .pointing`, `I_* ↦ .composedCorrespondence` — and the passage
  > independently carries the composition as a law … **Two independently shipped facts**, each saying
  > the integration coupling is a composite and the section is not."*

**One of the two was not a fact of that kind.** `couplingToRelationKind` is a definition by cases over
constructor names in its own module, so the "taxonomy side" was a *naming*, and matching a naming to
a law is weaker than two independent facts. The module's own text half-said so — it called
the identification "exactly one step" — but the framing above claimed independence the pair did not
have.

The theorems in §5 are true and are kept; what is withdrawn is their role as the tie-break. Nothing
in the replacement consumes `couplingToRelationKind`.

## On the derived edges (§6b)

`couplingToClass` is `kindClass ∘ label` (`TheoremProper`), so `cellsOf` reads each name's class off the
derived edge it labels. On the derived edges themselves (`derivedCellsOf`) the fibres are `4, 1, 3, 0, 9,
2, 3` (`derived_cells_card`); the phase coupling owns no derived edge, because the one step joining
`sourceCell` to `sinkCell` is mediated (`TheoremProper.kindClass_ne_phase`,
`the_compartment_owns_no_derived_edge`); and the granular and integration couplings own the drives with
index `false` and `true` respectively, the index counting the out-and-back's iterates
(`the_pair_is_separated_by_the_drive_index`, `TheCouplingsAreTheDerivedEdges.driveIndex_card_eq_iterates`).

Relative to `ScopeIsIndexedByTheVertex.scopeAt`'s rule (mediates ↦ `finiteExact`; otherwise receives from
within ↦ `limitOnly`; otherwise `lossy`), `sourceCell` is the one position whose vertex scope is `lossy`
(`sourceCell_is_the_lossy_position`), so `Suppressed` is landing on a vertex of scope `lossy` with a
carried relating that is not a closure (`suppressed_iff_lands_on_a_lossy_vertex`). The scope rule is
`scopeAt`'s; pairing `limitOnly` with "sends within" instead would make `sinkCell` the `lossy` position.

No domain term occurs in any statement.
-/

import RET.Neuro.LevelAnchoringIsForced
import RET.Neuro.IndividuationTypesAreSeven
import RET.Convergence.CA0SkeletonIsTetrahedron
import RET.Convergence.TheCouplingsAreTheDerivedEdges
import RET.Neuro.ScopeIsIndexedByTheVertex
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.WhichCellsALevelOwns

open RET.Convergence.CanonicalCouplingOrder (Coupling rank)
open RET.Neuro.LevelAnchoringIsForced (Level anchor)
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (EdgeLabel Vertex endpoints)
open RET.Foundations.GroundedRoutes.CA0.TheoremProper
  (CouplingClass couplingToClass fiber_internal fiber_granular_ambient fiber_cross_view
   fiber_integration fiber_phase fiber_intrinsic_recursive fiber_global_collapsed)
open RET.Foundations.GroundedRoutes.CA0.CouplingsAsRelationKinds
  (RelationKindCA0 couplingToRelationKind)
open RET.Convergence.CA0TwentyTwoBridge (bridge)
open RET.Neuro.IndividuationTypesAreSeven (viewsOf)

/-! ## §1 — the map, and the cells it gives a coupling -/

/-- The taxonomy class of a passage coupling. §3 pins five of the seven by the cell fiber; the
remaining pair's couplings are separated in the passage (header). -/
def classOfCoupling : Coupling → CouplingClass
  | .irc => .intrinsicRecursive
  | .gcc => .globalCollapsed
  | .granular => .granularAmbient
  | .phase => .phase
  | .internal => .internal
  | .crossView => .crossView
  | .integration => .integration

theorem classOfCoupling_injective : Function.Injective classOfCoupling := by
  intro a b h; cases a <;> cases b <;> simp_all [classOfCoupling]

theorem classOfCoupling_surjective : Function.Surjective classOfCoupling := by
  intro k; cases k
  · exact ⟨.gcc, rfl⟩
  · exact ⟨.internal, rfl⟩
  · exact ⟨.granular, rfl⟩
  · exact ⟨.crossView, rfl⟩
  · exact ⟨.integration, rfl⟩
  · exact ⟨.phase, rfl⟩
  · exact ⟨.irc, rfl⟩

/-- **THE CELLS A COUPLING OWNS**: the edges of the 22-cell multigraph whose taxonomy class is the
coupling's. This is the object the ladder was missing — with it, a level knows its cells. -/
def cellsOf (c : Coupling) : Finset EdgeLabel :=
  Finset.univ.filter (fun e => couplingToClass (bridge e) = classOfCoupling c)

/-! ## §2 — the fiber, and its agreement with the shipped counts -/

/-- **F — the cell fiber of each coupling.** -/
theorem cells_card :
    (cellsOf .irc).card = 4 ∧ (cellsOf .gcc).card = 1 ∧ (cellsOf .granular).card = 3 ∧
    (cellsOf .phase).card = 0 ∧ (cellsOf .internal).card = 9 ∧
    (cellsOf .crossView).card = 2 ∧ (cellsOf .integration).card = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **F — and it agrees with `TheoremProper`'s own fiber theorems**, class by class. The map
transports the shipped counts rather than recomputing a coincidence. -/
theorem cells_card_matches_the_shipped_fibers :
    (cellsOf .internal).card =
      (Finset.univ.filter (fun c : RET.Architecture.CA0.Coupling =>
        couplingToClass c = .internal)).card ∧
    (cellsOf .granular).card =
      (Finset.univ.filter (fun c : RET.Architecture.CA0.Coupling =>
        couplingToClass c = .granularAmbient)).card ∧
    (cellsOf .crossView).card =
      (Finset.univ.filter (fun c : RET.Architecture.CA0.Coupling =>
        couplingToClass c = .crossView)).card ∧
    (cellsOf .integration).card =
      (Finset.univ.filter (fun c : RET.Architecture.CA0.Coupling =>
        couplingToClass c = .integration)).card ∧
    (cellsOf .phase).card =
      (Finset.univ.filter (fun c : RET.Architecture.CA0.Coupling =>
        couplingToClass c = .phase)).card ∧
    (cellsOf .irc).card =
      (Finset.univ.filter (fun c : RET.Architecture.CA0.Coupling =>
        couplingToClass c = .intrinsicRecursive)).card ∧
    (cellsOf .gcc).card =
      (Finset.univ.filter (fun c : RET.Architecture.CA0.Coupling =>
        couplingToClass c = .globalCollapsed)).card := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **F — the fibers exhaust the 22 cells.** Nothing sits outside the seven. -/
theorem cells_exhaust :
    (cellsOf .irc).card + (cellsOf .gcc).card + (cellsOf .granular).card +
      (cellsOf .phase).card + (cellsOf .internal).card + (cellsOf .crossView).card +
      (cellsOf .integration).card = 22 := by decide

/-- **F — and the fibers are disjoint**, so a cell belongs to one coupling. -/
theorem cells_disjoint (c d : Coupling) (h : c ≠ d) : Disjoint (cellsOf c) (cellsOf d) := by
  revert h; revert c d; decide

/-! ## §3 — the fiber pins five of the seven -/

/-- **F — the five off-pair fiber values are pairwise distinct.** `4, 1, 0, 9, 2` occur once each,
so any correspondence respecting the cell fiber is determined at those five couplings. -/
theorem fiber_values_off_the_pair_are_distinct :
    ({4, 1, 0, 9, 2} : Finset ℕ).card = 5 ∧
    (cellsOf .irc).card = 4 ∧ (cellsOf .gcc).card = 1 ∧ (cellsOf .phase).card = 0 ∧
    (cellsOf .internal).card = 9 ∧ (cellsOf .crossView).card = 2 := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **F — and the remaining two collide.** -/
theorem the_pair_shares_its_fiber :
    (cellsOf .granular).card = (cellsOf .integration).card := by decide

/-! ## §4 — the collision is structural: no endpoint invariant separates the pair -/

/-- **F (re-exported) — the two families are PARALLEL**: each integration cell has its section
cell's endpoints exactly. -/
theorem the_pair_is_parallel :
    endpoints .I_D = endpoints .sigma_D ∧
    endpoints .I_B = endpoints .sigma_B ∧
    endpoints .I_S = endpoints .sigma_S :=
  RET.Convergence.CA0MirrorGraph.sigma_parallel_integration

/-- **F (re-exported) — hence they carry the same individuation type.** Span is built from the
unordered pair of ends, so parallel cells span alike. -/
theorem the_pair_shares_its_span : viewsOf EdgeLabel.sigma_D = viewsOf EdgeLabel.I_D :=
  RET.Neuro.IndividuationTypesAreSeven.two_kinds_one_type_drive

/-- **F (assembled) — FIBER, ENDPOINTS AND SPAN ALL FAIL on the pair.** The collision is not a gap
in the invariants tried; these are the invariants the 22-cell presentation carries, and all three
agree across the two families. So no strengthening of the endpoint data can pin the last two. -/
theorem the_pair_shares_every_endpoint_invariant :
    (cellsOf .granular).card = (cellsOf .integration).card ∧
    (endpoints .I_D = endpoints .sigma_D) ∧
    (viewsOf EdgeLabel.sigma_D = viewsOf EdgeLabel.I_D) :=
  ⟨the_pair_shares_its_fiber, the_pair_is_parallel.1, the_pair_shares_its_span⟩

/-- The transposition of the two colliding classes. -/
def swapPair : Coupling → CouplingClass
  | .granular => .integration
  | .integration => .granularAmbient
  | c => classOfCoupling c

/-- **F — THE UNIQUENESS. Five pinned, and the last two free up to exactly one transposition.**
Any bijection agreeing with the map away from the colliding pair sends that pair to the two
remaining classes, in one of two ways. So the fiber forces the correspondence to two candidates and
no further — stated as a limit on the forcing rather than as its completion.

*Corrected 2026-09-13:* the fiber alone leaves the pair one transposition; incidence is not what
separates the two couplings, and the passage separates them (header). -/
theorem the_pair_is_all_that_is_free (f : Coupling → CouplingClass)
    (hbij : Function.Bijective f)
    (h : ∀ c : Coupling, c ≠ .granular → c ≠ .integration → f c = classOfCoupling c) :
    (f .granular = .granularAmbient ∧ f .integration = .integration) ∨
    (f .granular = .integration ∧ f .integration = .granularAmbient) := by
  have key : ∀ c d : Coupling, c ≠ d → f c ≠ f d := fun c d hcd he => hcd (hbij.1 he)
  have hirc : f .irc = .intrinsicRecursive := h .irc (by decide) (by decide)
  have hgcc : f .gcc = .globalCollapsed := h .gcc (by decide) (by decide)
  have hph : f .phase = .phase := h .phase (by decide) (by decide)
  have hint : f .internal = .internal := h .internal (by decide) (by decide)
  have hcv : f .crossView = .crossView := h .crossView (by decide) (by decide)
  have hg : f .granular = .granularAmbient ∨ f .granular = .integration := by
    rcases hv : f Coupling.granular with _ | _ | _ | _ | _ | _ | _
    · exact absurd (hv.trans hgcc.symm) (key .granular .gcc (by decide))
    · exact absurd (hv.trans hint.symm) (key .granular .internal (by decide))
    · exact Or.inl rfl
    · exact absurd (hv.trans hcv.symm) (key .granular .crossView (by decide))
    · exact Or.inr rfl
    · exact absurd (hv.trans hph.symm) (key .granular .phase (by decide))
    · exact absurd (hv.trans hirc.symm) (key .granular .irc (by decide))
  have hi : f .integration = .granularAmbient ∨ f .integration = .integration := by
    rcases hv : f Coupling.integration with _ | _ | _ | _ | _ | _ | _
    · exact absurd (hv.trans hgcc.symm) (key .integration .gcc (by decide))
    · exact absurd (hv.trans hint.symm) (key .integration .internal (by decide))
    · exact Or.inl rfl
    · exact absurd (hv.trans hcv.symm) (key .integration .crossView (by decide))
    · exact Or.inr rfl
    · exact absurd (hv.trans hph.symm) (key .integration .phase (by decide))
    · exact absurd (hv.trans hirc.symm) (key .integration .irc (by decide))
  have hne : f .granular ≠ f .integration := key .granular .integration (by decide)
  rcases hg with hg | hg <;> rcases hi with hi | hi
  · exact absurd (hg.trans hi.symm) hne
  · exact Or.inl ⟨hg, hi⟩
  · exact Or.inr ⟨hg, hi⟩
  · exact absurd (hg.trans hi.symm) hne

/-! ## §5 — the superseded tie-break, kept as true statements

**These do not break the tie**, and neither does composition depth (`DepthBreaksTheSigmaIntegrationTie`,
retracted 2026-09-13); the pair is separated in the passage (header). The taxonomy assigns the two
relation kinds by a definition by constructor name. -/

/-- **F (re-exported) — the taxonomy side.** The section cells and the cascade cells carry different
relation kinds, and the cascade's names it a composite. -/
theorem the_taxonomy_calls_one_composed :
    couplingToRelationKind .σ_D = .pointing ∧
    couplingToRelationKind .I_D = .composedCorrespondence ∧
    (RelationKindCA0.pointing ≠ RelationKindCA0.composedCorrespondence) := by
  refine ⟨rfl, rfl, by decide⟩

/-- **F — the taxonomy's relation kinds and the class map on the pair, side by side. ⚠ NOT THE
TIE-BREAK.** `couplingToRelationKind` is a definition by constructor name, so its two values are a
naming; the pair is separated in the passage (header). -/
theorem the_tie_break_is_matched_not_derived :
    (couplingToRelationKind .I_D = .composedCorrespondence ∧
      couplingToRelationKind .σ_D = .pointing) ∧
    classOfCoupling .integration = .integration ∧
    classOfCoupling .granular = .granularAmbient :=
  ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-! ## §6 — the ladder acquires its cells -/

/-- **F — the cells of each level.** The map composed with the forced anchoring: every level now
knows which of the 22 cells it owns. -/
theorem the_level_cells :
    (anchor .irc = Level.ionic ∧ (cellsOf .irc).card = 4) ∧
    (anchor .gcc = Level.synaptic ∧ (cellsOf .gcc).card = 1) ∧
    (anchor .granular = Level.arbor ∧ (cellsOf .granular).card = 3) ∧
    (anchor .phase = Level.compartment ∧ (cellsOf .phase).card = 0) ∧
    (anchor .internal = Level.unit ∧ (cellsOf .internal).card = 9) ∧
    (anchor .crossView = Level.circuit ∧ (cellsOf .crossView).card = 2) ∧
    (anchor .integration = Level.sensoryMotor ∧ (cellsOf .integration).card = 3) := by
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩ <;> decide

/-- **F — THE COMPARTMENT OWNS NO CELL.** Its class's fiber is empty, so the level anchored there
has nothing at 22-cell granularity — no span, no relation kind, no individuation type. It is the
only level of the seven for which this holds. -/
theorem the_compartment_owns_no_cell :
    cellsOf .phase = ∅ ∧ anchor .phase = Level.compartment := by
  refine ⟨?_, rfl⟩
  decide

/-- **F — and it is the only one.** Every other level owns at least one cell, so the emptiness is a
property of the compartment rather than of the construction. -/
theorem only_the_compartment_is_empty (c : Coupling) (h : c ≠ .phase) :
    (cellsOf c).card ≠ 0 := by
  revert h; revert c; decide

/-- **F — the arbor's three cells are the three sections**, one per trinary view. -/
theorem the_arbor_cells :
    cellsOf .granular = {EdgeLabel.sigma_D, EdgeLabel.sigma_B, EdgeLabel.sigma_S} := by decide

/-- **F — and their spans are the three singletons.** The arbor is view-indexed: three carriers,
each individuating one view. -/
theorem the_arbor_spans :
    viewsOf EdgeLabel.sigma_D = {Vertex.D} ∧
    viewsOf EdgeLabel.sigma_B = {Vertex.B} ∧
    viewsOf EdgeLabel.sigma_S = {Vertex.S} := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **F — the circuit's two cells carry the only size-two spans.** So the composite whose witness
the compartment's class is — `X_BS ∘ X_DB` — is carried one level up, at the circuit. -/
theorem the_circuit_cells :
    cellsOf .crossView = {EdgeLabel.X_DB, EdgeLabel.X_BS} ∧
    viewsOf EdgeLabel.X_DB = {Vertex.D, Vertex.B} ∧
    viewsOf EdgeLabel.X_BS = {Vertex.B, Vertex.S} := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **F — and the ionic level's four cells include the empty span.** The bedrock's four loci, one of
which individuates no view — the ambient relating to itself. -/
theorem the_ionic_cells :
    cellsOf .irc = {EdgeLabel.IRC_D, EdgeLabel.IRC_B, EdgeLabel.IRC_S, EdgeLabel.IRC_A} ∧
    viewsOf EdgeLabel.IRC_A = ∅ := by
  refine ⟨?_, ?_⟩ <;> decide

/-! ## §6b — the cells a coupling owns, on the derived edges -/

/-- The derived edges a passage coupling owns: those whose class is the coupling's. -/
def derivedCellsOf (c : Coupling) : Finset RET.Convergence.TheCouplingsAreTheDerivedEdges.DerivedEdge :=
  Finset.univ.filter (fun d =>
    RET.Foundations.GroundedRoutes.CA0.TheoremProper.kindClass d = classOfCoupling c)

/-- **F — the derived fibres.** -/
theorem derived_cells_card :
    (derivedCellsOf .irc).card = 4 ∧ (derivedCellsOf .gcc).card = 1 ∧
    (derivedCellsOf .granular).card = 3 ∧ (derivedCellsOf .phase).card = 0 ∧
    (derivedCellsOf .internal).card = 9 ∧ (derivedCellsOf .crossView).card = 2 ∧
    (derivedCellsOf .integration).card = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **F — the phase coupling owns no derived edge**: no derived edge has class `phase`. -/
theorem the_compartment_owns_no_derived_edge : derivedCellsOf .phase = ∅ := by
  rw [derivedCellsOf, Finset.filter_eq_empty_iff]
  intro d _
  exact RET.Foundations.GroundedRoutes.CA0.TheoremProper.kindClass_ne_phase d

/-- **F — the granular coupling owns the drives with index `false`, the integration coupling the drives
with index `true`.** -/
theorem the_pair_is_separated_by_the_drive_index :
    (∀ d ∈ derivedCellsOf .granular, ∃ c, d = .inr (.inl (c, false))) ∧
    (∀ d ∈ derivedCellsOf .integration, ∃ c, d = .inr (.inl (c, true))) := by
  constructor
  · intro d hd
    have h := (Finset.mem_filter.mp hd).2
    rcases d with ⟨_, ⟨r, _⟩⟩ | (⟨c, v⟩ | ⟨pq, _⟩)
    · simp only [RET.Foundations.GroundedRoutes.CA0.TheoremProper.kindClass, classOfCoupling] at h
      split_ifs at h
    · cases v
      · exact ⟨c, rfl⟩
      · simp [RET.Foundations.GroundedRoutes.CA0.TheoremProper.kindClass, classOfCoupling] at h
    · simp only [RET.Foundations.GroundedRoutes.CA0.TheoremProper.kindClass, classOfCoupling] at h
      split_ifs at h
  · intro d hd
    have h := (Finset.mem_filter.mp hd).2
    rcases d with ⟨_, ⟨r, _⟩⟩ | (⟨c, v⟩ | ⟨pq, _⟩)
    · simp only [RET.Foundations.GroundedRoutes.CA0.TheoremProper.kindClass, classOfCoupling] at h
      split_ifs at h
    · cases v
      · simp [RET.Foundations.GroundedRoutes.CA0.TheoremProper.kindClass, classOfCoupling] at h
      · exact ⟨c, rfl⟩
    · simp only [RET.Foundations.GroundedRoutes.CA0.TheoremProper.kindClass, classOfCoupling] at h
      split_ifs at h

/-- **F — relative to `scopeAt`'s rule, `sourceCell` is the lossy position**: among the trinary vertices,
the one whose scope under `scopeAt` (mediates ↦ `finiteExact`; otherwise receives from within ↦
`limitOnly`; otherwise `lossy`) is `lossy` is the one `ends` sends to `sourceCell`. -/
theorem sourceCell_is_the_lossy_position (v : Vertex) (hv : v ≠ Vertex.A) :
    RET.Neuro.ScopeIsIndexedByTheVertex.scopeAt v = RET.Neuro.ScopeIsIndexedByTheVertex.Scope.lossy ↔
      RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.ends v =
        RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.sourceCell := by
  revert hv; revert v; decide

/-- **F — `Suppressed` is landing on a vertex of scope `lossy` with a carried relating that is not a
closure.** -/
theorem suppressed_iff_lands_on_a_lossy_vertex
    (d : RET.Convergence.TheCouplingsAreTheDerivedEdges.DerivedEdge) :
    RET.Convergence.TheCouplingsAreTheDerivedEdges.Suppressed d ↔
      (∃ v : Vertex, v ≠ Vertex.A ∧
        RET.Neuro.ScopeIsIndexedByTheVertex.scopeAt v = RET.Neuro.ScopeIsIndexedByTheVertex.Scope.lossy ∧
        (RET.Convergence.TheCouplingsAreTheDerivedEdges.dEndpoints d).2 =
          RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.ends v) ∧
      (RET.Convergence.TheCouplingsAreTheDerivedEdges.carried d).1 ≠
        (RET.Convergence.TheCouplingsAreTheDerivedEdges.carried d).2 := by
  revert d; decide

/-! ## §7 — capstone -/

/-- **F (capstone) — the level ladder acquires its cells, forced to two candidates and settled.**

(i) The map joins the passage's seven to the taxonomy's seven, and gives each coupling its cells:
fibers `4, 1, 3, 0, 9, 2, 3`, matching `TheoremProper`'s own counts class by class, disjoint, and
exhausting the 22.
(ii) Five of the seven fiber values are distinct and occur once each, so the fiber pins five.
(iii) The remaining two provably cannot be pinned by it: their cells are parallel, hence share fiber,
endpoints and span alike. Any bijection agreeing off the pair sends it to the two remaining classes
in one of exactly two ways.
(iv) The taxonomy assigns the pair's cells different relation kinds (`.pointing` against
`.composedCorrespondence`); the two couplings are separated in the passage, not by incidence
(header).
(v) So every level knows its cells: the arbor owns three sections with the three singleton spans, the
circuit owns the two cross-views with the only size-two spans, the ionic owns the four bedrock loci
one of which spans nothing — and **the compartment owns none, uniquely**. -/
theorem which_cells_a_level_owns :
    (Function.Injective classOfCoupling ∧ Function.Surjective classOfCoupling) ∧
    ((cellsOf .irc).card = 4 ∧ (cellsOf .gcc).card = 1 ∧ (cellsOf .granular).card = 3 ∧
      (cellsOf .phase).card = 0 ∧ (cellsOf .internal).card = 9 ∧
      (cellsOf .crossView).card = 2 ∧ (cellsOf .integration).card = 3) ∧
    ((cellsOf .irc).card + (cellsOf .gcc).card + (cellsOf .granular).card +
      (cellsOf .phase).card + (cellsOf .internal).card + (cellsOf .crossView).card +
      (cellsOf .integration).card = 22) ∧
    ((cellsOf .granular).card = (cellsOf .integration).card ∧
      endpoints .I_D = endpoints .sigma_D ∧
      viewsOf EdgeLabel.sigma_D = viewsOf EdgeLabel.I_D) ∧
    (∀ f : Coupling → CouplingClass, Function.Bijective f →
      (∀ c : Coupling, c ≠ .granular → c ≠ .integration → f c = classOfCoupling c) →
      (f .granular = .granularAmbient ∧ f .integration = .integration) ∨
      (f .granular = .integration ∧ f .integration = .granularAmbient)) ∧
    (couplingToRelationKind .σ_D = .pointing ∧
      couplingToRelationKind .I_D = .composedCorrespondence) ∧
    (cellsOf .phase = ∅ ∧ anchor .phase = Level.compartment) ∧
    (∀ c : Coupling, c ≠ .phase → (cellsOf c).card ≠ 0) ∧
    (cellsOf .granular = {EdgeLabel.sigma_D, EdgeLabel.sigma_B, EdgeLabel.sigma_S}) :=
  ⟨⟨classOfCoupling_injective, classOfCoupling_surjective⟩,
   cells_card, cells_exhaust, the_pair_shares_every_endpoint_invariant,
   fun f hbij h => the_pair_is_all_that_is_free f hbij h,
   ⟨the_taxonomy_calls_one_composed.1, the_taxonomy_calls_one_composed.2.1⟩,
   the_compartment_owns_no_cell, only_the_compartment_is_empty, the_arbor_cells⟩

/-! ## Axiom footprint -/

#print axioms classOfCoupling_injective
#print axioms classOfCoupling_surjective
#print axioms cells_card
#print axioms cells_card_matches_the_shipped_fibers
#print axioms cells_exhaust
#print axioms cells_disjoint
#print axioms fiber_values_off_the_pair_are_distinct
#print axioms the_pair_shares_its_fiber
#print axioms the_pair_is_parallel
#print axioms the_pair_shares_its_span
#print axioms the_pair_shares_every_endpoint_invariant
#print axioms the_pair_is_all_that_is_free
#print axioms the_taxonomy_calls_one_composed
#print axioms the_tie_break_is_matched_not_derived
#print axioms the_level_cells
#print axioms the_compartment_owns_no_cell
#print axioms only_the_compartment_is_empty
#print axioms the_arbor_cells
#print axioms the_arbor_spans
#print axioms the_circuit_cells
#print axioms the_ionic_cells
#print axioms derived_cells_card
#print axioms the_compartment_owns_no_derived_edge
#print axioms the_pair_is_separated_by_the_drive_index
#print axioms sourceCell_is_the_lossy_position
#print axioms suppressed_iff_lands_on_a_lossy_vertex
#print axioms which_cells_a_level_owns

end RET.Neuro.WhichCellsALevelOwns
