/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheIntegrationCascadeIsTheReturnFace — for every equivariant reading of the cells, a return into the
  ambient, whose two clauses are the return leg's two readings, is unique: its radial part factors through the sink at the ambient's reading, which the
  reversal fixes, and its isometric part is the return loop's own step, invisible on the closed register;
  it is the projection onto the equilibrium fibre and a return face of the end-exchange; under a
  realization carrying the integration cascade to it every generated term lands on the equilibrium
  fibre, and a realization carrying the collapse to the projection and the section to the identity
  sends the collapse of a section output and the integration output to one stage

## §1 — the closed isometric register, on which the reversal is invisible

A **closed stage** is a radial scale address together with a point of the isometric register
`ℝ ⧸ pitch·ℤ` (`TheReturnClosesTheIsometricRegister.IsometricRegister`). Each leg of the return loop
displaces the isometric coordinate by `legShift`: `pitch` forward, `−pitch` back
(`legShift_is_the_return_loops_step`). On the closed register each leg's displacement is invisible
(`each_leg_is_invisible`), so exchanging the legs changes nothing there
(`the_reversal_is_invisible_on_the_closed_register`). The end-exchange on closed stages is
`endExC (σ, θ) = (−σ, θ)`; its fixed locus is `σ = 0` (`weld_endExC`), where the stage's body is in
equilibrium and the lifted reversal carries the body into itself (`weldC_is_the_equilibrium`).

## §2 — readings of the cells on the radial register

A reading `Φ : Cell → ℝ` is **equivariant** when it carries the reversal of cells to negation. Every
equivariant reading sends the ambient cell and the bridge cell to `0`
(`equivariant_reading_fixes_the_closures`), since the reversal fixes both. The span centre — the midpoint
of a cell's span on the rung's ruler, measured from the weld — is an equivariant reading
(`spanCentre_is_equivariant`) that separates the two legs (`spanCentre_values`).

## §3 — the return into the ambient

`IsReturnIntoTheAmbient Φ f` has as its two clauses the return leg's two readings: the radial part of `f` factors
through the sink — the return leg is the one map into the sink (`terminalMap_unique`) — at the point that
reads the ambient cell, where the return lands (`CanonicalCouplingOrder.return_lands_outside_the_passage`);
and the isometric part of `f` is the return loop's own step (`legShift_is_the_return_loops_step`). Any map whose radial part
factors through the sink is invariant under precomposition on the radial coordinate
(`factoring_through_the_sink_is_invariant`). For an equivariant reading, a return into the ambient is the
projection `toWeldC` (`the_return_into_the_ambient_is_the_projection`); the projection is a return into
the ambient for the span centre (`toWeldC_is_a_return_into_the_ambient`); and it is a return face of the
end-exchange (`toWeldC_is_a_return_face`). So every return into the ambient is a return face of the
end-exchange (`every_return_into_the_ambient_is_a_return_face`).

## §4 — generated terms land on the equilibrium fibre

For any equivariant reading, any return into the ambient `f`, and any realization carrying the
integration cascade to `f`, every generated term's closed stage is on the end-exchange's fixed locus, its
body is in equilibrium, and the lifted reversal carries its body into itself
(`generated_terms_land_at_equilibrium`). If the realization also carries the collapse to the projection
`toWeldC` and the section to the identity, it sends `gccF (granularF p)` and `integrationF p` to one
stage (`the_collapse_and_the_return_agree_on_the_sections_image`). A realization of all three exists at
every bedrock scale and every isometric point, and separates the bedrock from its collapse at a
non-zero scale (`witnessC_realizes_the_integration`, `witnessC_realizes_the_collapse`,
`witnessC_realizes_the_section`, `witnessC_separates`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheReturnLandsOnTheEquilibrium
import RET.Convergence.TheThreeLivesWithinTheRung
import RET.Convergence.TheReturnClosesTheIsometricRegister
import RET.Convergence.CanonicalCouplingOrder
import RET.Convergence.OnlyTheCascadeGenerates
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheIntegrationCascadeIsTheReturnFace

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (CD)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (scaleAddress scaleAddress_pos)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch pitch_pos)
open RET.Philosophy.PriorityFromInitiality (Sink terminalMap terminalMap_unique sinkPoint)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)
open RET.Convergence.TheLegsForceTheDoubling (legSwap)
open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
  (Cell rev ambientCell bridgeCell sourceCell sinkCell rev_fixes_the_two_closures)
open RET.Convergence.TheThreeLivesWithinTheRung (inRead outRead)
open RET.Convergence.TheReturnClosesTheIsometricRegister
  (IsometricRegister isoCoord isoCoord_fwd isoCoord_ret)
open RET.Convergence.ThePositionsAreTheAnticommutingUnits (body)
open RET.Convergence.TheReversalLiftsToTheBridgeProduct
  (swapIJ swapIJ_preserves_the_body_iff_equilibrium)
open RET.Convergence.TheReturnLandsOnTheEquilibrium (scaleAddress_eq_one_iff)
open RET.Convergence.ReturnFaceIsTheSymmetrization (IsReturnFace Weld returnFace_maps_into_weld)
open RET.Convergence.GPNStrongSevenCouplingGeneration (Gen)
open RET.Convergence.GPNStrongFullCouplingLaws (GenF gccF granularF integrationF)
open RET.Convergence.GeneratedTermsAreRealizedOnTheWeld (GeneratedTerm)
open RET.Convergence.IdempotentLawForcesTheFaceMultiplier
  (rad rad_gccF rad_granularF rad_integrationF rad_bedrock)
open RET.Convergence.GPNStrongReturnFlow (GenC)
open RET.Convergence.SevenCouplingTower (TowerLevel)
open RET.Convergence.JitterbugHalfSystolePassage (Equilibrium equilibrium_iff)
open RET.Convergence.CanonicalCouplingOrder
  (Coupling Position ReturnLeg return_lands_outside_the_passage integration_sends_nothing_within)

/-! ## §1 — the closed isometric register, on which the reversal is invisible -/

/-- A **closed stage**: a radial scale address and a point of the closed isometric register. -/
abbrev ClosedStage := ℝ × IsometricRegister

/-- The body of a closed stage. -/
def stageBodyC (z : ClosedStage) : Set (CD (CD ℝ)) := body (scaleAddress z.1)

/-- Each leg's displacement of the isometric coordinate. -/
noncomputable def legShift : Leg → ℝ
  | .forward => pitch
  | .back => -pitch

/-- **F — the displacements are the return loop's own steps.** -/
theorem legShift_is_the_return_loops_step {α : Type} (L : TowerLevel) (x : GenC α) :
    isoCoord (GenC.fwd L x) - isoCoord x = legShift .forward ∧
    isoCoord (GenC.ret L x) - isoCoord x = legShift .back := by
  refine ⟨?_, ?_⟩
  · rw [isoCoord_fwd]; simp [legShift]
  · rw [isoCoord_ret]; simp [legShift]

/-- **F — EACH LEG IS INVISIBLE ON THE CLOSED REGISTER.** -/
theorem each_leg_is_invisible (l : Leg) (θ : IsometricRegister) :
    θ + ((legShift l : ℝ) : IsometricRegister) = θ := by
  cases l
  · simp [legShift, AddCircle.coe_period]
  · simp [legShift, AddCircle.coe_period]

/-- **F — SO THE REVERSAL OF THE LEGS IS INVISIBLE THERE.** Exchanging the legs leaves every leg's
action on the closed register unchanged. -/
theorem the_reversal_is_invisible_on_the_closed_register (l : Leg) (θ : IsometricRegister) :
    θ + ((legShift (legSwap l) : ℝ) : IsometricRegister) =
      θ + ((legShift l : ℝ) : IsometricRegister) := by
  rw [each_leg_is_invisible, each_leg_is_invisible]

/-- The **end-exchange on closed stages**. -/
def endExC (z : ClosedStage) : ClosedStage := (-z.1, z.2)

/-- **F — its fixed locus is `σ = 0`.** -/
theorem weld_endExC (z : ClosedStage) : z ∈ Weld endExC ↔ z.1 = 0 := by
  show endExC z = z ↔ z.1 = 0
  unfold endExC
  constructor
  · intro h
    have := congrArg Prod.fst h
    simp only at this
    linarith
  · intro h
    ext
    · simp only; rw [h]; norm_num
    · rfl

/-- **F — the fixed locus is the equilibrium, where the lifted reversal fixes the body.** -/
theorem weldC_is_the_equilibrium (z : ClosedStage) :
    (z ∈ Weld endExC ↔ Equilibrium (scaleAddress z.1)) ∧
    (z ∈ Weld endExC ↔ ∀ x ∈ stageBodyC z, swapIJ x ∈ stageBodyC z) := by
  have h1 : z ∈ Weld endExC ↔ Equilibrium (scaleAddress z.1) := by
    rw [weld_endExC, equilibrium_iff, scaleAddress_eq_one_iff]
  refine ⟨h1, ?_⟩
  rw [h1]
  exact (swapIJ_preserves_the_body_iff_equilibrium _ (scaleAddress_pos z.1)).symm

/-! ## §2 — readings of the cells on the radial register -/

/-- A reading of the cells is **equivariant** when it carries the reversal to negation. -/
def EquivariantReading (Φ : Cell → ℝ) : Prop := ∀ c : Cell, Φ (rev c) = -(Φ c)

/-- **F — EVERY EQUIVARIANT READING SENDS THE TWO CLOSURES TO `0`.** The reversal fixes the ambient cell
and the bridge cell, so each is read at a point equal to its own negation. -/
theorem equivariant_reading_fixes_the_closures {Φ : Cell → ℝ} (hΦ : EquivariantReading Φ) :
    Φ ambientCell = 0 ∧ Φ bridgeCell = 0 := by
  have hA : rev ambientCell = ambientCell := (rev_fixes_the_two_closures _).mpr (Or.inl rfl)
  have hB : rev bridgeCell = bridgeCell := (rev_fixes_the_two_closures _).mpr (Or.inr rfl)
  have eA := hΦ ambientCell
  have eB := hΦ bridgeCell
  rw [hA] at eA
  rw [hB] at eB
  constructor <;> linarith

/-- The **span centre** of a cell: the midpoint of its span on the rung's ruler, measured from the
weld. -/
noncomputable def spanCentre (c : Cell) : ℝ := (inRead (1 / 2) c.1 + outRead (1 / 2) c.2) / 2 - 1 / 2

/-- **F — the span centre's values**: the closures at `0`, the forward leg at `−¼`, the return leg at
`¼`. -/
theorem spanCentre_values :
    spanCentre ambientCell = 0 ∧ spanCentre bridgeCell = 0 ∧
    spanCentre sourceCell = -1 / 4 ∧ spanCentre sinkCell = 1 / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [spanCentre, ambientCell, bridgeCell, sourceCell, sinkCell,
      RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.closureAt] <;> norm_num

/-- **F — the span centre is an equivariant reading.** -/
theorem spanCentre_is_equivariant : EquivariantReading spanCentre := by
  intro c
  obtain ⟨a, b⟩ := c
  cases a <;> cases b <;> simp [spanCentre, rev, Prod.swap] <;> norm_num

/-! ## §3 — the return into the ambient -/

/-- A **return into the ambient**, for a reading `Φ`, whose clauses are the return leg's two readings. Its
radial part factors through the sink at the point reading the ambient cell, and its isometric part is
the return loop's own step. -/
def IsReturnIntoTheAmbient (Φ : Cell → ℝ) (f : ClosedStage → ClosedStage) : Prop :=
  (∃ p : Sink.{0} → ℝ, p sinkPoint = Φ ambientCell ∧ ∀ z, (f z).1 = p (terminalMap ℝ z.1)) ∧
  (∀ z, (f z).2 = z.2 + ((legShift .back : ℝ) : IsometricRegister))

/-- **F — A MAP WHOSE RADIAL PART FACTORS THROUGH THE SINK IS INVARIANT UNDER ANY PRECOMPOSITION ON
THE RADIAL COORDINATE.** Every map into the sink is the one map into it. -/
theorem factoring_through_the_sink_is_invariant (p : Sink.{0} → ℝ) (g : ℝ → ℝ) (σ : ℝ) :
    p (terminalMap ℝ (g σ)) = p (terminalMap ℝ σ) := by
  have h : (fun x => terminalMap ℝ (g x)) = terminalMap ℝ := (terminalMap_unique ℝ).elim _ _
  exact congrArg p (congrFun h σ)

/-- The **projection onto the equilibrium fibre**, on closed stages. -/
def toWeldC (z : ClosedStage) : ClosedStage := (0, z.2)

/-- **F — FOR AN EQUIVARIANT READING, A RETURN INTO THE AMBIENT IS THE PROJECTION.** -/
theorem the_return_into_the_ambient_is_the_projection {Φ : Cell → ℝ} (hΦ : EquivariantReading Φ)
    {f : ClosedStage → ClosedStage} (hf : IsReturnIntoTheAmbient Φ f) : f = toWeldC := by
  obtain ⟨⟨p, hp, hrad⟩, hiso⟩ := hf
  funext z
  ext
  · rw [hrad z]
    show p sinkPoint = 0
    rw [hp]
    exact (equivariant_reading_fixes_the_closures hΦ).1
  · rw [hiso z, each_leg_is_invisible]
    rfl

/-- **F — and the projection is one, for the span centre.** -/
theorem toWeldC_is_a_return_into_the_ambient : IsReturnIntoTheAmbient spanCentre toWeldC := by
  refine ⟨⟨fun _ => 0, spanCentre_values.1.symm, fun z => rfl⟩, fun z => ?_⟩
  rw [each_leg_is_invisible]
  rfl

/-- **F — the projection is a return face of the end-exchange.** -/
theorem toWeldC_is_a_return_face : IsReturnFace endExC toWeldC where
  invariant := fun z => rfl
  idempotent := fun z => rfl
  weld := fun z => by
    rw [show (endExC z = z) = (z ∈ Weld endExC) from rfl, weld_endExC]
    constructor
    · intro h; have := congrArg Prod.fst h; simp only [toWeldC] at this; exact this.symm
    · intro h; ext
      · simp only [toWeldC]; exact h.symm
      · rfl

/-- **F — SO EVERY RETURN INTO THE AMBIENT IS A RETURN FACE OF THE END-EXCHANGE**, for every equivariant
reading. -/
theorem every_return_into_the_ambient_is_a_return_face {Φ : Cell → ℝ} (hΦ : EquivariantReading Φ)
    {f : ClosedStage → ClosedStage} (hf : IsReturnIntoTheAmbient Φ f) : IsReturnFace endExC f := by
  rw [the_return_into_the_ambient_is_the_projection hΦ hf]
  exact toWeldC_is_a_return_face

/-! ## §4 — generated terms land on the equilibrium fibre -/

/-- A **realization on closed stages** of a quotient operation by a closed-stage map. -/
def RealizesC {α : Type} (Cq : GenF α → GenF α) (f : ClosedStage → ClosedStage)
    (R : GenF α → ClosedStage) : Prop :=
  ∀ q : GenF α, R (Cq q) = f (R q)

/-- **F — GENERATED TERMS LAND AT EQUILIBRIUM.** For any equivariant reading, any return into the
ambient, and any realization carrying the integration cascade to it, every generated term's closed
stage is on the end-exchange's fixed locus, its body is in equilibrium, and the lifted reversal carries
its body into itself. -/
theorem generated_terms_land_at_equilibrium {α : Type} {Φ : Cell → ℝ} (hΦ : EquivariantReading Φ)
    {f : ClosedStage → ClosedStage} (hf : IsReturnIntoTheAmbient Φ f)
    (R : GenF α → ClosedStage) (hR : RealizesC integrationF f R)
    {q : GenF α} (hq : GeneratedTerm q) :
    R q ∈ Weld endExC ∧ Equilibrium (scaleAddress (R q).1) ∧
      (∀ x ∈ stageBodyC (R q), swapIJ x ∈ stageBodyC (R q)) := by
  obtain ⟨p, rfl⟩ := hq
  rw [hR p]
  have hw := returnFace_maps_into_weld (every_return_into_the_ambient_is_a_return_face hΦ hf) (R p)
  exact ⟨hw, ((weldC_is_the_equilibrium _).1).mp hw, ((weldC_is_the_equilibrium _).2).mp hw⟩

/-- **F — THE COLLAPSE AND THE RETURN AGREE ON THE SECTION'S IMAGE.** For an equivariant reading and a
return into the ambient `f`, a realization carrying the collapse to `toWeldC`, the section to the
identity and the integration cascade to `f` sends `gccF (granularF p)` and `integrationF p` to one
stage. -/
theorem the_collapse_and_the_return_agree_on_the_sections_image {α : Type} {Φ : Cell → ℝ}
    (hΦ : EquivariantReading Φ) {f : ClosedStage → ClosedStage} (hf : IsReturnIntoTheAmbient Φ f)
    (R : GenF α → ClosedStage) (hG : RealizesC gccF toWeldC R) (hS : RealizesC granularF id R)
    (hI : RealizesC integrationF f R) (p : GenF α) :
    R (gccF (granularF p)) = R (integrationF p) := by
  rw [hG, hS, hI, the_return_into_the_ambient_is_the_projection hΦ hf]
  rfl

/-- The **closed-stage witness**: the coupling quotient's radial coordinate at bedrock scale `c`, at
isometric point `θ`. -/
noncomputable def witnessC {α : Type} (c : ℝ) (θ : IsometricRegister) (q : GenF α) : ClosedStage :=
  (rad c q, θ)

/-- **F — the witness realizes the integration cascade by the projection.** -/
theorem witnessC_realizes_the_integration {α : Type} (c : ℝ) (θ : IsometricRegister) :
    RealizesC (α := α) integrationF toWeldC (witnessC c θ) := by
  intro q
  simp only [witnessC, toWeldC, rad_integrationF]

/-- **F — the collapse by the projection.** -/
theorem witnessC_realizes_the_collapse {α : Type} (c : ℝ) (θ : IsometricRegister) :
    RealizesC (α := α) gccF toWeldC (witnessC c θ) := by
  intro q
  simp only [witnessC, toWeldC, rad_gccF]

/-- **F — and the section by the identity.** -/
theorem witnessC_realizes_the_section {α : Type} (c : ℝ) (θ : IsometricRegister) :
    RealizesC (α := α) granularF id (witnessC c θ) := by
  intro q
  simp only [witnessC, rad_granularF, id]

/-- **F — the witness separates**: at a non-zero bedrock scale the bedrock's stage is off the fixed
locus while its collapse is on it. -/
theorem witnessC_separates {α : Type} (c : ℝ) (hc : c ≠ 0) (θ : IsometricRegister) :
    witnessC c θ (GenF.mk (Gen.irc : Gen α)) ∉ Weld endExC ∧
    witnessC c θ (gccF (GenF.mk (Gen.irc : Gen α))) ∈ Weld endExC := by
  rw [weld_endExC, weld_endExC]
  exact ⟨by simp only [witnessC, rad_bedrock]; exact hc, by simp only [witnessC, rad_gccF]⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — a return into the ambient is the equilibrium projection, and a realization carrying
the integration cascade to it lands every generated term on the equilibrium fibre.**

(i) The integration cascade's only outbound leg is the return into the ambient, and it sends nothing
within the passage; the reversal fixes the ambient cell and the bridge cell; every map into the sink is
the one map into it.
(ii) Each leg of the return loop is invisible on the closed isometric register, so exchanging the legs
changes nothing there; the end-exchange's fixed locus is the equilibrium, where the lifted reversal fixes
the body.
(iii) Every equivariant reading of the cells sends the ambient cell to `0`, and the span centre is such a
reading, separating the legs.
(iv) For an equivariant reading, every return into the ambient is the projection onto the equilibrium
fibre and is a return face of the end-exchange; the projection is a return into the ambient.
(v) Under any realization carrying the integration cascade to a return into the ambient, every generated
term lands on the equilibrium fibre, with its body fixed by the lifted reversal; carrying also the
collapse to the projection and the section to the identity, the realization sends the collapse of a
section output and the integration output to one stage; and a realization of all three exists,
separating the bedrock from its collapse. -/
theorem a_return_into_the_ambient_is_the_equilibrium_projection :
    (ReturnLeg Position.integration Position.ambient ∧
      ¬ RET.Convergence.CanonicalCouplingOrder.SendsWithin Position.integration) ∧
    (rev ambientCell = ambientCell ∧ rev bridgeCell = bridgeCell) ∧
    (Subsingleton (ℝ → Sink.{0})) ∧
    (∀ (l : Leg) (θ : IsometricRegister),
      θ + ((legShift (legSwap l) : ℝ) : IsometricRegister) =
        θ + ((legShift l : ℝ) : IsometricRegister)) ∧
    (∀ z : ClosedStage, z ∈ Weld endExC ↔ Equilibrium (scaleAddress z.1)) ∧
    (∀ Φ : Cell → ℝ, EquivariantReading Φ → Φ ambientCell = 0) ∧
    EquivariantReading spanCentre ∧
    (spanCentre sourceCell = -1 / 4 ∧ spanCentre sinkCell = 1 / 4) ∧
    (∀ (Φ : Cell → ℝ) (f : ClosedStage → ClosedStage), EquivariantReading Φ →
      IsReturnIntoTheAmbient Φ f → f = toWeldC ∧ IsReturnFace endExC f) ∧
    IsReturnIntoTheAmbient spanCentre toWeldC ∧
    (∀ {α : Type} (Φ : Cell → ℝ) (f : ClosedStage → ClosedStage), EquivariantReading Φ →
      IsReturnIntoTheAmbient Φ f → ∀ R : GenF α → ClosedStage, RealizesC integrationF f R →
      ∀ q : GenF α, GeneratedTerm q →
        R q ∈ Weld endExC ∧ Equilibrium (scaleAddress (R q).1) ∧
        (∀ x ∈ stageBodyC (R q), swapIJ x ∈ stageBodyC (R q))) ∧
    (∀ {α : Type} (Φ : Cell → ℝ) (f : ClosedStage → ClosedStage), EquivariantReading Φ →
      IsReturnIntoTheAmbient Φ f → ∀ R : GenF α → ClosedStage, RealizesC gccF toWeldC R →
      RealizesC granularF id R → RealizesC integrationF f R →
      ∀ p : GenF α, R (gccF (granularF p)) = R (integrationF p)) ∧
    (∀ {α : Type} (c : ℝ) (θ : IsometricRegister),
      RealizesC (α := α) integrationF toWeldC (witnessC c θ) ∧
      RealizesC (α := α) gccF toWeldC (witnessC c θ) ∧
      RealizesC (α := α) granularF id (witnessC c θ)) ∧
    (∀ {α : Type} (c : ℝ), c ≠ 0 → ∀ θ : IsometricRegister,
      witnessC c θ (GenF.mk (Gen.irc : Gen α)) ∉ Weld endExC) :=
  ⟨⟨return_lands_outside_the_passage.1, integration_sends_nothing_within⟩,
   ⟨(rev_fixes_the_two_closures _).mpr (Or.inl rfl), (rev_fixes_the_two_closures _).mpr (Or.inr rfl)⟩,
   terminalMap_unique ℝ,
   the_reversal_is_invisible_on_the_closed_register,
   fun z => (weldC_is_the_equilibrium z).1,
   fun Φ hΦ => (equivariant_reading_fixes_the_closures hΦ).1,
   spanCentre_is_equivariant,
   ⟨spanCentre_values.2.2.1, spanCentre_values.2.2.2⟩,
   fun Φ f hΦ hf => ⟨the_return_into_the_ambient_is_the_projection hΦ hf,
     every_return_into_the_ambient_is_a_return_face hΦ hf⟩,
   toWeldC_is_a_return_into_the_ambient,
   fun Φ f hΦ hf R hR q hq => generated_terms_land_at_equilibrium hΦ hf R hR hq,
   fun Φ f hΦ hf R hG hS hI p =>
     the_collapse_and_the_return_agree_on_the_sections_image hΦ hf R hG hS hI p,
   fun c θ => ⟨witnessC_realizes_the_integration c θ, witnessC_realizes_the_collapse c θ,
     witnessC_realizes_the_section c θ⟩,
   fun c hc θ => (witnessC_separates c hc θ).1⟩

/-! ## Axiom footprint -/

#print axioms legShift_is_the_return_loops_step
#print axioms each_leg_is_invisible
#print axioms the_reversal_is_invisible_on_the_closed_register
#print axioms weld_endExC
#print axioms weldC_is_the_equilibrium
#print axioms equivariant_reading_fixes_the_closures
#print axioms spanCentre_values
#print axioms spanCentre_is_equivariant
#print axioms factoring_through_the_sink_is_invariant
#print axioms the_return_into_the_ambient_is_the_projection
#print axioms toWeldC_is_a_return_into_the_ambient
#print axioms toWeldC_is_a_return_face
#print axioms every_return_into_the_ambient_is_a_return_face
#print axioms generated_terms_land_at_equilibrium
#print axioms the_collapse_and_the_return_agree_on_the_sections_image
#print axioms witnessC_realizes_the_integration
#print axioms witnessC_realizes_the_collapse
#print axioms witnessC_realizes_the_section
#print axioms witnessC_separates
#print axioms a_return_into_the_ambient_is_the_equilibrium_projection

end RET.Convergence.TheIntegrationCascadeIsTheReturnFace
