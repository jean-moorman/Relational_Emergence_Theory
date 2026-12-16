/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheIonicFourAreSeparated — the ionic level's four cells are each fixed by their vertex
  (empty span at the ambient, exchange-fixed at the bridge, lossy with a view at the discrete pole); a
  pole's two bits are where its leg departs from and arrives at; and under a named attachment rule the
  four cells are attached to the four bedrock faces as `D ↦ rad`, `S ↦ iso`, while the rule with the
  receiving bit in place of the sending bit gives the transposition

## The cells, by their vertex

The ionic cells (`WhichCellsALevelOwns`) are loops at the four vertices. Their three properties are
fixed by the vertex through shipped rules:

* a loop's span is empty exactly at the ambient (`empty_span_iff_ambient`, from `viewsOf`);
* a vertex's scope is fixed by the exchange exactly at the bridge, `trinaryVertex .Bridge`
  (`exchange_fixed_iff_bridge`), the one non-ambient vertex whose relating reversal fixes
  (`exchange_fixed_iff_reversal_fixed`);
* `scopeAt` is lossy exactly when the vertex receives nothing from within (`scopeAt_lossy_iff`, through
  `mediates_implies_receives`), so a lossy cell with a view is the cell at `D`
  (`lossy_with_a_view_iff_discrete`).

## The poles' bits are their legs'

The pole vertex of a leg (`TheScaleDualIsTheLegReversal.legVertex`) receives from within exactly when the
leg departs from the carrier, and sends within exactly when it arrives at the carrier
(`legVertex_bits`). Something departs from where a leg arrives exactly for the forward leg
(`legContinues_iff`), so a pole sends within exactly when its leg continues (`sendsWithin_legVertex_iff`).

## The faces

`FaceContinues f` says `f` moves some point of its image — `f` is not idempotent (`faceContinues_iff`).
The radial face and the bridge continue; the isometric face and the ambient do not
(`the_faces_continuation`). This is one undirected bit: on a total endomorphism moving a point of the
image and having a moved point in the image are the same condition, so the faces' profile is
(continues, continues) for `rad` and `bridge` and (no, no) for `iso` and `ambient` — the profiles of `B`
and `A`, not of a pole.

## The attachment, under a rule

`AttachmentRule` has four clauses: the ambient cell to the ambient face, the bridge cell to the bridge
face, a cell's vertex **sending** within exactly when its face continues, distinct cells to distinct
faces. Under it the four are attached as `IRC_D ↦ rad`, `IRC_S ↦ iso`, `IRC_B ↦ bridge`,
`IRC_A ↦ ambient` (`the_ionic_four_are_attached`), and that attachment meets the rule while the
transposed one fails it (`the_attachment_meets_the_rule`). `AttachmentRuleByReceiving`, the same rule
with the **receiving** bit in the third clause, is met by the transposed attachment and fails for
`attachment` (`the_receiving_rule_gives_the_transposition`). The face side does not distinguish the two
rules, so the pole orientation is fixed by the rule's choice of bit, not by the faces.

This stands beside `Convergence.PolesAreNotRegisters` and `ThePoleFacesAreTheBridgesLegs`
(`the_cells_are_ordered_the_faces_are_not`: a directed separator on the cells, an exchange-symmetric pair
on the faces) and `ThePolesCrossMediateTheRegisters.idempotence_does_not_determine_a_register`; nothing
here identifies a pole with a register.

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Neuro.WhichCellsALevelOwns
import RET.Neuro.IRCVertexSelfRelations
import RET.Neuro.ThePolesCrossMediateTheRegisters
import RET.Neuro.IdempotenceSeparatesAmbientFromBridge
import RET.Foundations.GroundedRoutes.P4.RoleTrinaryMatrix
import RET.Convergence.TheScaleDualIsTheLegReversal
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheIonicFourAreSeparated

open Complex
open RET.Convergence.CanonicalCouplingOrder (Coupling)
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (EdgeLabel Vertex endpoints)
open RET.Neuro.IndividuationTypesAreSeven (viewsOf)
open RET.Neuro.ScopeIsIndexedByTheVertex
  (Scope scopeAt Mediates ReceivesFromWithin SendsWithin mediates_implies_receives
   no_isolated_trinary_vertex)
open RET.Neuro.DualScopeIsTheRegisterExchange
  (dualScope the_bridge_is_the_unique_fixed_vertex profile profile_bijective)
open RET.Neuro.WhichCellsALevelOwns (cellsOf the_ionic_cells)
open RET.Neuro.IRCVertexSelfRelations
  (isoSelfRel radSelfRel bridgeSelfRel ambientFace isoSelfRel_fixed_iff radSelfRel_fixed_iff
   isoSelfRel_idempotent radSelfRel_not_idempotent the_poles_commute bridgeSelfRel_fixed_iff
   the_bridge_is_neither_pole ambient_lands_in_the_bridge_locus ambient_fixes_the_bridge_locus
   ambientFace_idempotent ambientFace_re isoSelfRel_re radSelfRel_im)
open RET.Neuro.ThePolesCrossMediateTheRegisters
  (the_discrete_pole_is_lossy the_spectral_pole_is_limit_only
   the_lossy_scope_and_the_weld_reading)
open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds (rev ends)
open RET.Foundations.GroundedRoutes.P4.RoleTrinaryMatrix
  (trinaryVertex trinaryVertex_bridge_is_the_fixed_position)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary
  (Leg the_leg_after_the_forward_leg nothing_departs_from_the_sink)
open RET.Convergence.TheScaleDualIsTheLegReversal (legVertex)

/-! ## §1 — the four cells, each fixed by its vertex -/

/-- **F (re-exported) — the ionic level's four cells.** -/
theorem the_four_cells :
    cellsOf Coupling.irc =
      {EdgeLabel.IRC_D, EdgeLabel.IRC_B, EdgeLabel.IRC_S, EdgeLabel.IRC_A} :=
  the_ionic_cells.1

/-- **F — their spans are pairwise distinct.** So the four cells are told apart by individuation
type alone, before any face is attached. -/
theorem the_four_spans_are_distinct :
    viewsOf EdgeLabel.IRC_D ≠ viewsOf EdgeLabel.IRC_B ∧
    viewsOf EdgeLabel.IRC_D ≠ viewsOf EdgeLabel.IRC_S ∧
    viewsOf EdgeLabel.IRC_D ≠ viewsOf EdgeLabel.IRC_A ∧
    viewsOf EdgeLabel.IRC_B ≠ viewsOf EdgeLabel.IRC_S ∧
    viewsOf EdgeLabel.IRC_B ≠ viewsOf EdgeLabel.IRC_A ∧
    viewsOf EdgeLabel.IRC_S ≠ viewsOf EdgeLabel.IRC_A := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **F — THE SCOPE RULE AT THE LOSSY BRANCH.** `scopeAt` is lossy exactly when the vertex receives
nothing from within: a mediator receives (`mediates_implies_receives`), so the first two branches are
exactly the receiving vertices. -/
theorem scopeAt_lossy_iff (v : Vertex) : scopeAt v = Scope.lossy ↔ ¬ ReceivesFromWithin v := by
  unfold scopeAt
  by_cases hm : Mediates v
  · have hr := mediates_implies_receives v hm
    simp only [if_pos hm]
    exact ⟨fun h => absurd h (by decide), fun h => absurd hr h⟩
  · by_cases hr : ReceivesFromWithin v
    · simp only [if_neg hm, if_pos hr]
      exact ⟨fun h => absurd h (by decide), fun h => absurd hr h⟩
    · simp only [if_neg hm, if_neg hr]
      exact ⟨fun _ => hr, fun _ => trivial⟩

/-- **F — a non-ambient vertex receiving nothing from within is the discrete pole**: it sends within
(`no_isolated_trinary_vertex`), so its profile is `(no, yes)`, which is `D`'s. -/
theorem lossy_off_the_ambient_iff (v : Vertex) :
    (scopeAt v = Scope.lossy ∧ v ≠ Vertex.A) ↔ v = Vertex.D := by
  constructor
  · rintro ⟨hl, hA⟩
    have hr : ¬ ReceivesFromWithin v := (scopeAt_lossy_iff v).mp hl
    have hs : SendsWithin v := (no_isolated_trinary_vertex v hA).resolve_left hr
    apply profile_bijective.1
    have hD : profile Vertex.D = (false, true) := by decide
    rw [hD]
    show (decide (ReceivesFromWithin v), decide (SendsWithin v)) = (false, true)
    simp [hr, hs]
  · rintro rfl; exact ⟨by decide, by decide⟩

/-- **F — each ionic cell is a loop at one vertex** (the edge data). -/
theorem ionic_cells_are_loops :
    ∀ e ∈ cellsOf Coupling.irc, (endpoints e).2 = (endpoints e).1 := by decide

/-- **F — a loop's span is empty exactly at the ambient**, by `viewsOf`'s definition. -/
theorem loop_span_empty_iff (e : EdgeLabel) (h : (endpoints e).2 = (endpoints e).1) :
    viewsOf e = ∅ ↔ (endpoints e).1 = Vertex.A := by
  unfold viewsOf
  rw [h, Finset.pair_eq_singleton]
  constructor
  · intro he
    by_contra hA
    have : (endpoints e).1 ∈ ({(endpoints e).1} : Finset Vertex).filter (fun v => v ≠ Vertex.A) :=
      Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hA⟩
    rw [he] at this
    exact Finset.notMem_empty _ this
  · intro hA
    ext v
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    intro hv; rw [hv, hA]; exact fun h => h rfl

/-- **F — CLAUSE ONE: an ionic cell individuates no view exactly when its vertex is the ambient.** -/
theorem empty_span_iff_ambient :
    ∀ e ∈ cellsOf Coupling.irc, viewsOf e = ∅ ↔ (endpoints e).1 = Vertex.A :=
  fun e he => loop_span_empty_iff e (ionic_cells_are_loops e he)

/-- **F — CLAUSE TWO: a vertex's scope is fixed by the exchange exactly at the bridge**, which is the
one non-ambient vertex whose relating reversal fixes. -/
theorem exchange_fixed_iff_bridge (v : Vertex) :
    dualScope (scopeAt v) = scopeAt v ↔ v = trinaryVertex .Bridge :=
  the_bridge_is_the_unique_fixed_vertex v

/-- **F — and for a non-ambient vertex that is reversal fixing its relating.** -/
theorem exchange_fixed_iff_reversal_fixed (v : Vertex) (hv : v ≠ Vertex.A) :
    dualScope (scopeAt v) = scopeAt v ↔ rev (ends v) = ends v :=
  (exchange_fixed_iff_bridge v).trans (trinaryVertex_bridge_is_the_fixed_position v hv).symm

/-- **F — CLAUSE THREE: an ionic cell with a view and a lossy scope is the cell at the discrete pole**,
by the scope rule. -/
theorem lossy_with_a_view_iff_discrete :
    ∀ e ∈ cellsOf Coupling.irc,
      (viewsOf e ≠ ∅ ∧ scopeAt (endpoints e).1 = Scope.lossy) ↔ (endpoints e).1 = Vertex.D := by
  intro e he
  rw [Ne, empty_span_iff_ambient e he, ← lossy_off_the_ambient_iff]
  exact and_comm


/-! ## §2 — the four faces -/

/-- The bedrock's four endomorphisms, as an index. -/
inductive BedrockFace
  | iso | rad | bridge | ambient
  deriving DecidableEq, Repr, Fintype

/-- The map to the shipped endomorphisms. Nothing is defined here; these are
`IRCVertexSelfRelations`' own four. -/
noncomputable def faceOf : BedrockFace → (ℂ → ℂ)
  | .iso => isoSelfRel
  | .rad => radSelfRel
  | .bridge => bridgeSelfRel
  | .ambient => ambientFace

/-- **F (re-exported) — the two poles are separated by idempotence.** One repeats without gain; the
other provably cannot, its multiplier being neither `0` nor `1`. -/
theorem the_poles_are_separated :
    (∀ z : ℂ, isoSelfRel (isoSelfRel z) = isoSelfRel z) ∧
    ¬ (∀ z : ℂ, radSelfRel (radSelfRel z) = radSelfRel z) :=
  ⟨isoSelfRel_idempotent, radSelfRel_not_idempotent⟩

/-- **F — the bridge face is symmetric in the two poles**: it is their composite in either order. -/
theorem the_bridge_face_is_symmetric_in_the_poles (z : ℂ) :
    bridgeSelfRel z = radSelfRel (isoSelfRel z) ∧
    bridgeSelfRel z = isoSelfRel (radSelfRel z) :=
  ⟨rfl, the_poles_commute z⟩

/-- **F (re-exported) — the ambient face lands everything in the bridge's locus, fixes that locus, and
is idempotent.** -/
theorem the_ambient_face_has_no_locus_of_its_own :
    (∀ z : ℂ, bridgeSelfRel (ambientFace z) = ambientFace z) ∧
    (∀ z : ℂ, bridgeSelfRel z = z → ambientFace z = z) ∧
    (∀ z : ℂ, ambientFace (ambientFace z) = ambientFace z) :=
  ⟨ambient_lands_in_the_bridge_locus, ambient_fixes_the_bridge_locus, ambientFace_idempotent⟩

/-! ## §3 — the four faces are pairwise distinct -/

/-- A point off the weld line and off the deck lattice, used to separate the faces. -/
noncomputable def probe : ℂ := ⟨0, 0⟩

theorem iso_ne_rad : isoSelfRel ≠ radSelfRel := by
  intro h
  have hz : isoSelfRel probe = radSelfRel probe := by rw [h]
  have h1 : (isoSelfRel probe).re = 0 := rfl
  have h2 : (radSelfRel probe).re = 1 / 2 + RET.Convergence.GL2ZMobiusOrbits.phi ^ 2 * (0 - 1 / 2) :=
    rfl
  rw [hz, h2] at h1
  have hphi : (1 : ℝ) < RET.Convergence.GL2ZMobiusOrbits.phi ^ 2 := by
    nlinarith [RET.Convergence.GL2ZMobiusOrbits.phi_sq,
      RET.Convergence.GL2ZMobiusOrbits.one_lt_phi]
  linarith

theorem ambient_ne_iso : ambientFace ≠ isoSelfRel := by
  intro h
  have hz : ambientFace probe = isoSelfRel probe := by rw [h]
  have h1 : (ambientFace probe).re = 1 / 2 := ambientFace_re probe
  have h2 : (isoSelfRel probe).re = 0 := rfl
  rw [hz, h2] at h1
  norm_num at h1

theorem ambient_ne_rad : ambientFace ≠ radSelfRel := by
  intro h
  have hz : ambientFace (⟨1, 0⟩ : ℂ) = radSelfRel (⟨1, 0⟩ : ℂ) := by rw [h]
  have h1 : (ambientFace (⟨1, 0⟩ : ℂ)).re = 1 / 2 := ambientFace_re _
  have h2 : (radSelfRel (⟨1, 0⟩ : ℂ)).re
      = 1 / 2 + RET.Convergence.GL2ZMobiusOrbits.phi ^ 2 * (1 - 1 / 2) := rfl
  rw [hz, h2] at h1
  have hphi : (1 : ℝ) < RET.Convergence.GL2ZMobiusOrbits.phi ^ 2 := by
    nlinarith [RET.Convergence.GL2ZMobiusOrbits.phi_sq,
      RET.Convergence.GL2ZMobiusOrbits.one_lt_phi]
  linarith

/-- **F (re-exported) — the bridge is neither pole.** Each pole fixes a point the bridge does not, so
the containment is strict in both directions. -/
theorem bridge_is_neither_pole :
    (∃ z : ℂ, radSelfRel z = z ∧ bridgeSelfRel z ≠ z) ∧
    (∃ z : ℂ, isoSelfRel z = z ∧ bridgeSelfRel z ≠ z) :=
  the_bridge_is_neither_pole

theorem bridge_ne_iso : bridgeSelfRel ≠ isoSelfRel := by
  intro h
  obtain ⟨z, hz, hb⟩ := bridge_is_neither_pole.2
  exact hb (by rw [h]; exact hz)

theorem bridge_ne_rad : bridgeSelfRel ≠ radSelfRel := by
  intro h
  obtain ⟨z, hz, hb⟩ := bridge_is_neither_pole.1
  exact hb (by rw [h]; exact hz)

theorem ambient_ne_bridge : ambientFace ≠ bridgeSelfRel := by
  intro h
  have hz : ambientFace (⟨0, 0⟩ : ℂ) = bridgeSelfRel (⟨0, 0⟩ : ℂ) := by rw [h]
  have h1 : (ambientFace (⟨0, 0⟩ : ℂ)).re = 1 / 2 := ambientFace_re _
  have h2 : (bridgeSelfRel (⟨0, 0⟩ : ℂ)).re
      = 1 / 2 + RET.Convergence.GL2ZMobiusOrbits.phi ^ 2 * (0 - 1 / 2) := rfl
  rw [hz, h2] at h1
  have hphi : (1 : ℝ) < RET.Convergence.GL2ZMobiusOrbits.phi ^ 2 := by
    nlinarith [RET.Convergence.GL2ZMobiusOrbits.phi_sq,
      RET.Convergence.GL2ZMobiusOrbits.one_lt_phi]
  linarith

/-! ### §3b — which coordinate each face acts on, and the poles' scopes -/

/-- **F (re-exported) — the isometric face fixes the radial coordinate, and the radial face fixes the
isometric one.** -/
theorem the_faces_are_separated_by_coordinate (z : ℂ) :
    (isoSelfRel z).re = z.re ∧ (radSelfRel z).im = z.im :=
  ⟨isoSelfRel_re z, radSelfRel_im z⟩

/-- **F (re-exported) — the discrete vertex carries the `lossy` scope, whose content is stated about
`Int.fract`; the weld applies the residue to the real coordinate and fixes the imaginary one.** -/
theorem the_lossy_cell_scope_and_the_weld_reading {m : ℝ} (hm : m ≠ 0) :
    scopeAt Vertex.D = Scope.lossy ∧
    RET.Neuro.ScopeIsIndexedByTheVertex.ScopeContent Scope.lossy ∧
    (∀ d : ℝ, RET.Neuro.WeldIsCarryNotErasure.residue m d = m * Int.fract (d / m)) ∧
    (∀ z : ℂ, (RET.Neuro.WaveCycleClosure.weldRadial m z).re
        = RET.Neuro.WeldIsCarryNotErasure.residue m z.re ∧
      (RET.Neuro.WaveCycleClosure.weldRadial m z).im = z.im) :=
  the_lossy_scope_and_the_weld_reading hm

/-- **F — and the guard is necessary: the AMBIENT's scope is `lossy` too.** The ambient neither
mediates nor receives a within-step, so it falls to the same branch as the discrete vertex; the scope
alone does not separate `IRC_D` from `IRC_A`. -/
theorem the_ambient_scope_is_also_lossy : scopeAt Vertex.A = Scope.lossy := by decide

/-- **F (assembled) — the four faces are pairwise distinct.** -/
theorem the_four_faces_are_distinct :
    isoSelfRel ≠ radSelfRel ∧ bridgeSelfRel ≠ isoSelfRel ∧ bridgeSelfRel ≠ radSelfRel ∧
    ambientFace ≠ isoSelfRel ∧ ambientFace ≠ radSelfRel ∧ ambientFace ≠ bridgeSelfRel :=
  ⟨iso_ne_rad, bridge_ne_iso, bridge_ne_rad, ambient_ne_iso, ambient_ne_rad, ambient_ne_bridge⟩

/-- **F (re-exported) — the two poles' scopes**: the discrete vertex carries `lossy` and the spectral
vertex `limitOnly`. -/
theorem the_two_pole_scopes :
    scopeAt Vertex.D = Scope.lossy ∧ scopeAt Vertex.S = Scope.limitOnly :=
  ⟨the_discrete_pole_is_lossy, the_spectral_pole_is_limit_only⟩

/-! ## §4 — a pole's two bits are where its leg departs from and arrives at -/

/-- **F — the pole vertex of a leg receives from within exactly when the leg departs from the carrier,
and sends within exactly when it arrives at the carrier.** -/
theorem legVertex_bits (l : Leg) :
    (ReceivesFromWithin (legVertex l) ↔ l.departure = none) ∧
    (SendsWithin (legVertex l) ↔ l.arrival = none) := by
  cases l
  · refine ⟨⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ⟨fun _ => rfl, fun _ => by decide⟩⟩
  · refine ⟨⟨fun _ => rfl, fun _ => by decide⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩

/-- **Something departs from where a leg arrives.** -/
def LegContinues (l : Leg) : Prop := ∃ l' : Leg, l'.departure = l.arrival

/-- **F — exactly the forward leg continues**: the return leg departs from where it arrives, and
nothing departs from the sink. -/
theorem legContinues_iff (l : Leg) : LegContinues l ↔ l = .forward := by
  constructor
  · rintro ⟨l', h⟩
    cases l
    · rfl
    · exact absurd h (nothing_departs_from_the_sink l')
  · rintro rfl
    exact ⟨.back, (the_leg_after_the_forward_leg .back).mpr rfl⟩

/-- **F — so a pole vertex sends within exactly when its leg continues.** -/
theorem sendsWithin_legVertex_iff (l : Leg) : SendsWithin (legVertex l) ↔ LegContinues l := by
  rw [(legVertex_bits l).2, legContinues_iff]
  cases l
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

/-! ## §5 — the faces' continuation bit -/

/-- **A face continues** when it moves some point of its image. -/
def FaceContinues (f : ℂ → ℂ) : Prop := ∃ z, f (f z) ≠ f z

/-- **F — a face continues exactly when it is not idempotent.** -/
theorem faceContinues_iff (f : ℂ → ℂ) : FaceContinues f ↔ ¬ ∀ z, f (f z) = f z := by
  simp only [FaceContinues, not_forall]

/-- **F — moving a point of the image and having a moved point in the image are one condition.** -/
theorem faceContinues_iff_moves_an_image_point (f : ℂ → ℂ) :
    FaceContinues f ↔ ∃ w ∈ Set.range f, f w ≠ w := by
  constructor
  · rintro ⟨z, hz⟩; exact ⟨f z, ⟨z, rfl⟩, hz⟩
  · rintro ⟨w, ⟨z, rfl⟩, hw⟩; exact ⟨z, hw⟩

theorem continues_rad : FaceContinues (faceOf .rad) :=
  (faceContinues_iff _).mpr radSelfRel_not_idempotent
theorem not_continues_iso : ¬ FaceContinues (faceOf .iso) :=
  fun h => (faceContinues_iff _).mp h isoSelfRel_idempotent
theorem continues_bridge : FaceContinues (faceOf .bridge) :=
  (faceContinues_iff _).mpr RET.Neuro.IdempotenceSeparatesAmbientFromBridge.bridgeSelfRel_not_idempotent
theorem not_continues_ambient : ¬ FaceContinues (faceOf .ambient) :=
  fun h => (faceContinues_iff _).mp h ambientFace_idempotent

/-- **F — the four faces' continuation**: the radial face and the bridge continue, the isometric face
and the ambient do not. -/
theorem the_faces_continuation :
    FaceContinues (faceOf .rad) ∧ ¬ FaceContinues (faceOf .iso) ∧
    FaceContinues (faceOf .bridge) ∧ ¬ FaceContinues (faceOf .ambient) :=
  ⟨continues_rad, not_continues_iso, continues_bridge, not_continues_ambient⟩

/-! ## §6 — the attachment -/

/-- **The attachment rule** (a rule, not derived): the ambient cell carries the ambient face, the
bridge cell the bridge face, a cell's vertex **sends** within exactly when its face continues, and
distinct cells carry distinct faces. -/
def AttachmentRule (F : EdgeLabel → BedrockFace) : Prop :=
  (∀ e ∈ cellsOf Coupling.irc, (endpoints e).1 = Vertex.A → F e = .ambient) ∧
  (∀ e ∈ cellsOf Coupling.irc, (endpoints e).1 = trinaryVertex .Bridge → F e = .bridge) ∧
  (∀ e ∈ cellsOf Coupling.irc, SendsWithin (endpoints e).1 ↔ FaceContinues (faceOf (F e))) ∧
  (∀ e ∈ cellsOf Coupling.irc, ∀ e' ∈ cellsOf Coupling.irc, F e = F e' → e = e')


/-- **F — under the attachment rule** the four cells are attached as `IRC_D ↦ rad`, `IRC_S ↦ iso`,
`IRC_B ↦ bridge`, `IRC_A ↦ ambient`. -/
theorem the_ionic_four_are_attached (F : EdgeLabel → BedrockFace) (h : AttachmentRule F) :
    F EdgeLabel.IRC_D = .rad ∧ F EdgeLabel.IRC_S = .iso ∧
    F EdgeLabel.IRC_B = .bridge ∧ F EdgeLabel.IRC_A = .ambient := by
  obtain ⟨hA, hB, hC, hinj⟩ := h
  have a : F EdgeLabel.IRC_A = .ambient := hA _ (by decide) (by decide)
  have b : F EdgeLabel.IRC_B = .bridge := hB _ (by decide) (by decide)
  have d : FaceContinues (faceOf (F EdgeLabel.IRC_D)) :=
    (hC EdgeLabel.IRC_D (by decide)).mp (by decide)
  have s : ¬ FaceContinues (faceOf (F EdgeLabel.IRC_S)) :=
    fun hs => absurd ((hC EdgeLabel.IRC_S (by decide)).mpr hs) (by decide)
  refine ⟨?_, ?_, b, a⟩
  · cases hd : F EdgeLabel.IRC_D
    · rw [hd] at d; exact absurd d not_continues_iso
    · rfl
    · exact absurd (hinj _ (by decide) _ (by decide) (hd.trans b.symm)) (by decide)
    · rw [hd] at d; exact absurd d not_continues_ambient
  · cases hs : F EdgeLabel.IRC_S
    · rfl
    · rw [hs] at s; exact absurd continues_rad s
    · rw [hs] at s; exact absurd continues_bridge s
    · exact absurd (hinj _ (by decide) _ (by decide) (hs.trans a.symm)) (by decide)

/-- The attachment the rule forces. -/
def attachment : EdgeLabel → BedrockFace
  | .IRC_D => .rad
  | .IRC_S => .iso
  | .IRC_B => .bridge
  | _ => .ambient

/-- **F — and it meets the rule, while the transposed attachment fails its third clause.** -/
theorem the_attachment_meets_the_rule :
    AttachmentRule attachment ∧
    ¬ AttachmentRule (fun e => match e with
      | .IRC_D => .iso | .IRC_S => .rad | .IRC_B => .bridge | _ => .ambient) := by
  refine ⟨⟨by decide, by decide, ?_, by decide⟩, ?_⟩
  · intro e he
    have hcases : e = .IRC_D ∨ e = .IRC_B ∨ e = .IRC_S ∨ e = .IRC_A := by revert e; decide
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨fun _ => continues_rad, fun _ => by decide⟩
    · exact ⟨fun _ => continues_bridge, fun _ => by decide⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h not_continues_iso⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h not_continues_ambient⟩
  · rintro ⟨-, -, hC, -⟩
    exact not_continues_iso ((hC EdgeLabel.IRC_D (by decide)).mp (by decide))

/-- **The rule with the receiving bit**: as `AttachmentRule`, with a cell's vertex **receiving** from
within exactly when its face continues. -/
def AttachmentRuleByReceiving (F : EdgeLabel → BedrockFace) : Prop :=
  (∀ e ∈ cellsOf Coupling.irc, (endpoints e).1 = Vertex.A → F e = .ambient) ∧
  (∀ e ∈ cellsOf Coupling.irc, (endpoints e).1 = trinaryVertex .Bridge → F e = .bridge) ∧
  (∀ e ∈ cellsOf Coupling.irc, ReceivesFromWithin (endpoints e).1 ↔ FaceContinues (faceOf (F e))) ∧
  (∀ e ∈ cellsOf Coupling.irc, ∀ e' ∈ cellsOf Coupling.irc, F e = F e' → e = e')

/-- **F — the receiving rule is met by the transposed attachment and not by `attachment`.** -/
theorem the_receiving_rule_gives_the_transposition :
    AttachmentRuleByReceiving (fun e => match e with
      | .IRC_D => .iso | .IRC_S => .rad | .IRC_B => .bridge | _ => .ambient) ∧
    ¬ AttachmentRuleByReceiving attachment := by
  refine ⟨⟨by decide, by decide, ?_, by decide⟩, ?_⟩
  · intro e he
    have hcases : e = .IRC_D ∨ e = .IRC_B ∨ e = .IRC_S ∨ e = .IRC_A := by revert e; decide
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h not_continues_iso⟩
    · exact ⟨fun _ => continues_bridge, fun _ => by decide⟩
    · exact ⟨fun _ => continues_rad, fun _ => by decide⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h not_continues_ambient⟩
  · rintro ⟨-, -, hC, -⟩
    exact absurd ((hC EdgeLabel.IRC_D (by decide)).mpr continues_rad) (by decide)

/-! ## §7 — capstone -/

/-- **F (capstone) — the ionic four.**

(i) The ionic level's four cells have pairwise distinct spans; a cell's span is empty exactly at the
ambient, its vertex's scope is exchange-fixed exactly at the bridge, and a lossy cell with a view is the
cell at the discrete pole.
(ii) The four faces are pairwise distinct; the bridge face is symmetric in the two poles, and the
ambient face lands everything in the bridge's locus and fixes it.
(iii) A pole vertex's two bits are where its leg departs from and arrives at; exactly the forward leg
continues; the radial face and the bridge continue, the isometric face and the ambient do not.
(iv) Under the attachment rule the four are `IRC_D ↦ rad`, `IRC_S ↦ iso`, `IRC_B ↦ bridge`,
`IRC_A ↦ ambient`, and that attachment meets it; the same rule with the receiving bit is met by the
transposed attachment instead. -/
theorem the_ionic_four_are_separated :
    (cellsOf Coupling.irc =
      {EdgeLabel.IRC_D, EdgeLabel.IRC_B, EdgeLabel.IRC_S, EdgeLabel.IRC_A}) ∧
    (∀ e ∈ cellsOf Coupling.irc, viewsOf e = ∅ ↔ (endpoints e).1 = Vertex.A) ∧
    (∀ v : Vertex, dualScope (scopeAt v) = scopeAt v ↔ v = trinaryVertex .Bridge) ∧
    (∀ e ∈ cellsOf Coupling.irc,
      (viewsOf e ≠ ∅ ∧ scopeAt (endpoints e).1 = Scope.lossy) ↔ (endpoints e).1 = Vertex.D) ∧
    (isoSelfRel ≠ radSelfRel ∧ bridgeSelfRel ≠ isoSelfRel ∧ bridgeSelfRel ≠ radSelfRel ∧
      ambientFace ≠ isoSelfRel ∧ ambientFace ≠ radSelfRel ∧ ambientFace ≠ bridgeSelfRel) ∧
    (∀ z : ℂ, bridgeSelfRel z = isoSelfRel (radSelfRel z)) ∧
    ((∀ z : ℂ, bridgeSelfRel (ambientFace z) = ambientFace z) ∧
      (∀ z : ℂ, bridgeSelfRel z = z → ambientFace z = z)) ∧
    (∀ l : Leg, (ReceivesFromWithin (legVertex l) ↔ l.departure = none) ∧
      (SendsWithin (legVertex l) ↔ l.arrival = none)) ∧
    (∀ l : Leg, LegContinues l ↔ l = .forward) ∧
    (FaceContinues (faceOf .rad) ∧ ¬ FaceContinues (faceOf .iso) ∧
      FaceContinues (faceOf .bridge) ∧ ¬ FaceContinues (faceOf .ambient)) ∧
    (∀ F : EdgeLabel → BedrockFace, AttachmentRule F →
      F EdgeLabel.IRC_D = .rad ∧ F EdgeLabel.IRC_S = .iso ∧
      F EdgeLabel.IRC_B = .bridge ∧ F EdgeLabel.IRC_A = .ambient) ∧
    AttachmentRule attachment ∧
    (AttachmentRuleByReceiving (fun e => match e with
      | .IRC_D => .iso | .IRC_S => .rad | .IRC_B => .bridge | _ => .ambient) ∧
      ¬ AttachmentRuleByReceiving attachment) :=
  ⟨the_four_cells, empty_span_iff_ambient, exchange_fixed_iff_bridge, lossy_with_a_view_iff_discrete,
   the_four_faces_are_distinct,
   fun z => (the_bridge_face_is_symmetric_in_the_poles z).2,
   ⟨the_ambient_face_has_no_locus_of_its_own.1, the_ambient_face_has_no_locus_of_its_own.2.1⟩,
   legVertex_bits, legContinues_iff, the_faces_continuation, the_ionic_four_are_attached,
   the_attachment_meets_the_rule.1, the_receiving_rule_gives_the_transposition⟩

/-! ## Axiom footprint -/

#print axioms the_four_cells
#print axioms the_four_spans_are_distinct
#print axioms scopeAt_lossy_iff
#print axioms lossy_off_the_ambient_iff
#print axioms empty_span_iff_ambient
#print axioms exchange_fixed_iff_bridge
#print axioms exchange_fixed_iff_reversal_fixed
#print axioms lossy_with_a_view_iff_discrete
#print axioms the_four_faces_are_distinct
#print axioms legVertex_bits
#print axioms legContinues_iff
#print axioms sendsWithin_legVertex_iff
#print axioms faceContinues_iff
#print axioms faceContinues_iff_moves_an_image_point
#print axioms the_faces_continuation
#print axioms the_ionic_four_are_attached
#print axioms the_attachment_meets_the_rule
#print axioms the_receiving_rule_gives_the_transposition
#print axioms the_ionic_four_are_separated

end RET.Neuro.TheIonicFourAreSeparated
