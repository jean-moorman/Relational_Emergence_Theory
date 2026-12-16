/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheReturnLandsOnTheEquilibrium — on the stage space of the twelve-point body, the lifted reversal is
  the end-exchange `(σ, θ) ↦ (−σ, θ)`; its return face with no privileged point is unique, the
  projection onto the equilibrium fibre; and every generated term, under any realization of the
  integration cascade by a return face of the end-exchange, sits on that fibre, where the lifted
  reversal fixes its body — at every isometric coordinate

## ⚠ AUDIT 2026-10-06 — uses the superseded radial coordinate

This module uses `IdempotentLawForcesTheFaceMultiplier.rad` or `TheRealizationIsTheSpiral.spiral` /
`collapseWitness`, whose radial coordinate is the displacement from one rung's weld with the bedrock at
a free value (audit in `IdempotentLawForcesTheFaceMultiplier`). The realization is re-founded on the
rung, its scale view and the winding in `TheRealizationIsTheSpiral` §2b; statements here resting on the
old coordinate are to be re-examined against it.

## §1 — the stage space and the end-exchange

A **stage** is a pair `(σ, θ)`: a radial scale address and an isometric coordinate. Its body is
`body (scaleAddress σ)`. The end-exchange is `endEx (σ, θ) = (−σ, θ)`. The lifted reversal `swapIJ` carries
a stage's body onto the end-exchanged stage's body, scaled (`the_reversal_on_bodies_is_the_end_exchange`).
The end-exchange's fixed locus is `σ = 0` (`weld_endEx`), which is exactly where the stage's body is in
equilibrium (`the_weld_is_the_equilibrium`) and exactly where the lifted reversal carries the body into
itself (`the_weld_is_where_the_reversal_fixes_the_body`).

## §2 — the return face, and its uniqueness

`toWeld (σ, θ) = (0, θ)` is a return face of the end-exchange (`toWeld_is_a_return_face`) with no
privileged point (`toWeld_has_no_privileged_point`). Every return face of the end-exchange with no
privileged point is `toWeld` (`the_return_face_is_unique`).

## §3 — generated terms sit on the equilibrium fibre

For any return face `C` of the end-exchange and any realization of the coupling quotient on stages
carrying `integrationF` to `C`, every generated term's stage is on the end-exchange's fixed locus, its
body is in equilibrium, and the lifted reversal carries its body into itself
(`generated_terms_sit_at_equilibrium`). Nothing is assumed about the isometric coordinate.

## §4 — the realization exists and separates

`stageWitness c g q = (rad c q, degree g · pitch)` realizes `integrationF` and `gccF` by `toWeld` and
`granularF` by the identity (`stageWitness_realizes_the_integration`,
`stageWitness_realizes_the_collapse`, `stageWitness_realizes_the_section`). At a non-zero
bedrock scale the bedrock's stage is off the fixed locus while its collapse is on it
(`stageWitness_separates`), and a forward step of the return loop moves the isometric coordinate by the
pitch (`stageWitness_moves_isometrically`).

## §5 — convergence with the closure on `ℂ`

`toStage s = (Re s − ½, Im s)` carries `zUnifier` to the end-exchange and `gccCollapse` to `toWeld`
(`toStage_zUnifier`, `toStage_gccCollapse`), and a point's stage is on the fixed locus exactly when the
point satisfies `SelfRelates` (`toStage_weld_iff_selfRelates`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheProductReadsTheBody
import RET.Convergence.ReturnFaceIsTheSymmetrization
import RET.Convergence.GenerativeLinearityForcing
import RET.Convergence.IdempotentLawForcesTheFaceMultiplier
import RET.Convergence.RETRiemannClosureNative
import RET.Convergence.GPNStrongIntegerBase
import RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheReturnLandsOnTheEquilibrium

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (CD)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (scaleAddress scaleAddress_pos scaleAddress_injective)
open RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection
  (scaleAddress_zero' ambient_reflection)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch pitch_pos)
open RET.Convergence.ThePositionsAreTheAnticommutingUnits (body scaleQ)
open RET.Convergence.TheReversalLiftsToTheBridgeProduct
  (swapIJ swapIJ_carries_the_body swapIJ_preserves_the_body_iff_equilibrium)
open RET.Convergence.ReturnFaceIsTheSymmetrization
  (IsReturnFace Weld returnFace_maps_into_weld returnFace_fixes_the_weld)
open RET.Convergence.GenerativeLinearityForcing (NoPrivilegedPoint)
open RET.Convergence.GPNStrongSevenCouplingGeneration (Gen)
open RET.Convergence.GPNStrongFullCouplingLaws (GenF gccF granularF integrationF)
open RET.Convergence.GeneratedTermsAreRealizedOnTheWeld (GeneratedTerm)
open RET.Convergence.IdempotentLawForcesTheFaceMultiplier
  (rad rad_gccF rad_granularF rad_integrationF rad_bedrock)
open RET.Convergence.GPNStrongReturnFlow (GenC)
open RET.Convergence.SevenCouplingTower (TowerLevel)
open RET.Convergence.GPNStrongIntegerBase (degree degree_fwd)
open RET.Convergence.JitterbugHalfSystolePassage (Equilibrium equilibrium_iff)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier)
open RET.Convergence.RETRiemannClosureNative (SelfRelates selfRelates_iff_onWeld)

/-! ## §1 — the stage space and the end-exchange -/

/-- A **stage**: a radial scale address and an isometric coordinate. -/
abbrev Stage := ℝ × ℝ

/-- The **body of a stage**: the twelve-point body at the stage's scale. -/
def stageBody (z : Stage) : Set (CD (CD ℝ)) := body (scaleAddress z.1)

/-- The **end-exchange** on stages. -/
def endEx (z : Stage) : Stage := (-z.1, z.2)

/-- **F — the scale address of `−σ` is the inverse of that of `σ`.** -/
theorem scaleAddress_neg (σ : ℝ) : scaleAddress (-σ) = (scaleAddress σ)⁻¹ :=
  eq_inv_of_mul_eq_one_right (ambient_reflection σ)

/-- **F — THE LIFTED REVERSAL ON BODIES IS THE END-EXCHANGE ON STAGES.** `swapIJ` carries a stage's
body onto the end-exchanged stage's body, scaled by the stage's scale. -/
theorem the_reversal_on_bodies_is_the_end_exchange (z : Stage) :
    swapIJ '' stageBody z = scaleQ (scaleAddress z.1) '' stageBody (endEx z) := by
  unfold stageBody endEx
  rw [swapIJ_carries_the_body _ (scaleAddress_pos z.1).ne', scaleAddress_neg]

/-- **F — the end-exchange's fixed locus is `σ = 0`.** -/
theorem weld_endEx (z : Stage) : z ∈ Weld endEx ↔ z.1 = 0 := by
  show endEx z = z ↔ z.1 = 0
  unfold endEx
  constructor
  · intro h
    have := congrArg Prod.fst h
    simp only at this
    linarith
  · intro h
    ext
    · simp only; rw [h]; norm_num
    · rfl

theorem scaleAddress_eq_one_iff (σ : ℝ) : scaleAddress σ = 1 ↔ σ = 0 := by
  constructor
  · intro h
    exact scaleAddress_injective (h.trans scaleAddress_zero'.symm)
  · rintro rfl
    exact scaleAddress_zero'

/-- **F — THE FIXED LOCUS IS THE EQUILIBRIUM.** -/
theorem the_weld_is_the_equilibrium (z : Stage) :
    z ∈ Weld endEx ↔ Equilibrium (scaleAddress z.1) := by
  rw [weld_endEx, equilibrium_iff, scaleAddress_eq_one_iff]

/-- **F — and it is exactly where the lifted reversal carries the body into itself.** -/
theorem the_weld_is_where_the_reversal_fixes_the_body (z : Stage) :
    z ∈ Weld endEx ↔ ∀ x ∈ stageBody z, swapIJ x ∈ stageBody z := by
  rw [the_weld_is_the_equilibrium]
  exact (swapIJ_preserves_the_body_iff_equilibrium _ (scaleAddress_pos z.1)).symm

/-! ## §2 — the return face, and its uniqueness -/

/-- The **projection onto the equilibrium fibre**. -/
def toWeld (z : Stage) : Stage := (0, z.2)

/-- **F — the projection is a return face of the end-exchange.** -/
theorem toWeld_is_a_return_face : IsReturnFace endEx toWeld where
  invariant := fun z => rfl
  idempotent := fun z => rfl
  weld := fun z => by
    rw [show (endEx z = z) = (z ∈ Weld endEx) from rfl, weld_endEx]
    constructor
    · intro h; have := congrArg Prod.fst h; simp only [toWeld] at this; exact this.symm
    · intro h; ext
      · simp only [toWeld]; exact h.symm
      · rfl

/-- **F — and it has no privileged point.** -/
theorem toWeld_has_no_privileged_point : NoPrivilegedPoint toWeld :=
  ⟨toWeld, fun x a => by ext <;> simp [toWeld]⟩

/-- **F — THE RETURN FACE IS UNIQUE.** Every return face of the end-exchange with no privileged point
is the projection onto the equilibrium fibre. -/
theorem the_return_face_is_unique (C : Stage → Stage) (hC : IsReturnFace endEx C)
    (hn : NoPrivilegedPoint C) : C = toWeld := by
  obtain ⟨φ, hφ⟩ := hn
  have hfib : ∀ θ : ℝ, C (0, θ) = (0, θ) := fun θ =>
    returnFace_fixes_the_weld hC ((weld_endEx (0, θ)).mpr rfl)
  have h0 : C 0 = 0 := hfib 0
  have hφC : ∀ a : Stage, φ a = C a := by
    intro a
    have h := hφ 0 a
    rw [zero_add, h0, zero_add] at h
    exact h.symm
  have hadd : ∀ x a : Stage, C (x + a) = C x + C a := by
    intro x a; rw [hφ x a, hφC a]
  have hrad : ∀ σ : ℝ, C (σ, 0) = 0 := by
    intro σ
    have hinv : C (-σ, 0) = C (σ, 0) := hC.invariant (σ, 0)
    have hsum : C (σ, 0) + C (-σ, 0) = 0 := by
      rw [← hadd, show ((σ, 0) : Stage) + (-σ, 0) = 0 by ext <;> simp, h0]
    rw [hinv] at hsum
    have e1 := congrArg Prod.fst hsum
    have e2 := congrArg Prod.snd hsum
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at e1 e2
    ext
    · simp only [Prod.fst_zero]; linarith
    · simp only [Prod.snd_zero]; linarith
  funext z
  obtain ⟨σ, θ⟩ := z
  rw [show ((σ, θ) : Stage) = (σ, 0) + (0, θ) by ext <;> simp, hadd, hrad, hfib, zero_add]
  ext <;> simp [toWeld]

/-! ## §3 — generated terms sit on the equilibrium fibre -/

/-- A **realization on stages** of a quotient operation `Cq` by a stage map `f`. -/
def StageRealizes {α : Type} (Cq : GenF α → GenF α) (f : Stage → Stage) (R : GenF α → Stage) :
    Prop :=
  ∀ q : GenF α, R (Cq q) = f (R q)

/-- **F — GENERATED TERMS SIT AT EQUILIBRIUM.** For any return face `C` of the end-exchange and any
realization carrying the integration cascade to `C`, every generated term's stage is on the
end-exchange's fixed locus, its body is in equilibrium, and the lifted reversal carries its body into
itself. -/
theorem generated_terms_sit_at_equilibrium {α : Type} (C : Stage → Stage)
    (hC : IsReturnFace endEx C) (R : GenF α → Stage) (hR : StageRealizes integrationF C R)
    {q : GenF α} (hq : GeneratedTerm q) :
    R q ∈ Weld endEx ∧ Equilibrium (scaleAddress (R q).1) ∧
      (∀ x ∈ stageBody (R q), swapIJ x ∈ stageBody (R q)) := by
  obtain ⟨r, rfl⟩ := hq
  rw [hR r]
  have hw := returnFace_maps_into_weld hC (R r)
  exact ⟨hw, (the_weld_is_the_equilibrium _).mp hw,
    (the_weld_is_where_the_reversal_fixes_the_body _).mp hw⟩

/-! ## §4 — the realization exists and separates -/

/-- The **stage witness**: the coupling quotient's radial coordinate, and the return loop's winding. -/
noncomputable def stageWitness {α : Type} (c : ℝ) (g : GenC α) (q : GenF α) : Stage :=
  (rad c q, (degree g : ℝ) * pitch)

/-- **F — the witness realizes the integration cascade by the projection.** -/
theorem stageWitness_realizes_the_integration {α : Type} (c : ℝ) (g : GenC α) :
    StageRealizes integrationF toWeld (stageWitness c g) := by
  intro q
  simp only [stageWitness, toWeld, rad_integrationF]

/-- **F — and the collapse by the projection.** -/
theorem stageWitness_realizes_the_collapse {α : Type} (c : ℝ) (g : GenC α) :
    StageRealizes gccF toWeld (stageWitness c g) := by
  intro q
  simp only [stageWitness, toWeld, rad_gccF]

/-- **F — and the section by the identity.** -/
theorem stageWitness_realizes_the_section {α : Type} (c : ℝ) (g : GenC α) :
    StageRealizes granularF id (stageWitness c g) := by
  intro q
  simp only [stageWitness, rad_granularF, id]

/-- **F — THE WITNESS SEPARATES.** At a non-zero bedrock scale the bedrock's stage is off the fixed
locus, while its collapse is on it. -/
theorem stageWitness_separates {α : Type} (c : ℝ) (hc : c ≠ 0) (g : GenC α) :
    stageWitness c g (GenF.mk (Gen.irc : Gen α)) ∉ Weld endEx ∧
    stageWitness c g (gccF (GenF.mk (Gen.irc : Gen α))) ∈ Weld endEx := by
  rw [weld_endEx, weld_endEx]
  exact ⟨by simp only [stageWitness, rad_bedrock]; exact hc,
    by simp only [stageWitness, rad_gccF]⟩

/-- **F — and a forward step of the return loop moves the isometric coordinate by the pitch.** -/
theorem stageWitness_moves_isometrically {α : Type} (c : ℝ) (L : TowerLevel) (g : GenC α)
    (q : GenF α) :
    (stageWitness c (GenC.fwd L g) q).2 = (stageWitness c g q).2 + pitch := by
  simp only [stageWitness, degree_fwd]
  push_cast
  ring

/-! ## §5 — convergence with the closure on `ℂ` -/

/-- A point of `ℂ` read as a stage. -/
noncomputable def toStage (s : ℂ) : Stage := (s.re - 1 / 2, s.im)

/-- **F — the functional-equation reflection is the end-exchange.** -/
theorem toStage_zUnifier (s : ℂ) : toStage (zUnifier s) = endEx (toStage s) := by
  ext
  · simp [toStage, endEx, zUnifier]; ring
  · simp [toStage, endEx, zUnifier]

/-- **F — the collapse is the projection onto the equilibrium fibre.** -/
theorem toStage_gccCollapse (s : ℂ) : toStage (gccCollapse s) = toWeld (toStage s) := by
  ext
  · simp [toStage, toWeld, gccCollapse]
  · simp [toStage, toWeld, gccCollapse]

/-- **F — a point's stage is on the fixed locus exactly when the point self-relates.** -/
theorem toStage_weld_iff_selfRelates (s : ℂ) : toStage s ∈ Weld endEx ↔ SelfRelates s := by
  rw [weld_endEx, selfRelates_iff_onWeld]
  simp only [toStage]
  constructor <;> intro h <;> linarith

/-! ## §6 — capstone -/

/-- **F (capstone) — the return lands on the equilibrium.**

(i) The lifted reversal carries a stage's body onto the end-exchanged stage's body, scaled; the
end-exchange's fixed locus is `σ = 0`, which is where the body is in equilibrium and where the lifted
reversal carries the body into itself.
(ii) The projection onto the equilibrium fibre is a return face of the end-exchange with no privileged
point, and every such return face is that projection.
(iii) For any return face of the end-exchange and any realization carrying the integration cascade to
it, every generated term's stage is on the fixed locus, its body is in equilibrium, and the lifted
reversal fixes its body.
(iv) A realization carrying the integration cascade and the collapse to the projection exists and
separates the bedrock from its collapse.
(v) Read on `ℂ`, the functional-equation reflection is the end-exchange, the collapse is the projection,
and the fixed locus is `SelfRelates`. -/
theorem the_return_lands_on_the_equilibrium :
    (∀ z : Stage, swapIJ '' stageBody z = scaleQ (scaleAddress z.1) '' stageBody (endEx z)) ∧
    (∀ z : Stage, z ∈ Weld endEx ↔ Equilibrium (scaleAddress z.1)) ∧
    (∀ z : Stage, z ∈ Weld endEx ↔ ∀ x ∈ stageBody z, swapIJ x ∈ stageBody z) ∧
    IsReturnFace endEx toWeld ∧ NoPrivilegedPoint toWeld ∧
    (∀ C : Stage → Stage, IsReturnFace endEx C → NoPrivilegedPoint C → C = toWeld) ∧
    (∀ {α : Type} (C : Stage → Stage), IsReturnFace endEx C →
      ∀ R : GenF α → Stage, StageRealizes integrationF C R →
      ∀ q : GenF α, GeneratedTerm q →
        R q ∈ Weld endEx ∧ Equilibrium (scaleAddress (R q).1) ∧
        (∀ x ∈ stageBody (R q), swapIJ x ∈ stageBody (R q))) ∧
    (∀ {α : Type} (c : ℝ) (g : GenC α), StageRealizes integrationF toWeld (stageWitness c g) ∧
      StageRealizes gccF toWeld (stageWitness c g)) ∧
    (∀ {α : Type} (c : ℝ), c ≠ 0 → ∀ g : GenC α,
      stageWitness c g (GenF.mk (Gen.irc : Gen α)) ∉ Weld endEx) ∧
    (∀ s : ℂ, toStage (zUnifier s) = endEx (toStage s)) ∧
    (∀ s : ℂ, toStage (gccCollapse s) = toWeld (toStage s)) ∧
    (∀ s : ℂ, toStage s ∈ Weld endEx ↔ SelfRelates s) :=
  ⟨the_reversal_on_bodies_is_the_end_exchange, the_weld_is_the_equilibrium,
   the_weld_is_where_the_reversal_fixes_the_body, toWeld_is_a_return_face,
   toWeld_has_no_privileged_point, the_return_face_is_unique,
   fun C hC R hR q hq => generated_terms_sit_at_equilibrium C hC R hR hq,
   fun c g => ⟨stageWitness_realizes_the_integration c g, stageWitness_realizes_the_collapse c g⟩,
   fun c hc g => (stageWitness_separates c hc g).1,
   toStage_zUnifier, toStage_gccCollapse, toStage_weld_iff_selfRelates⟩

/-! ## Axiom footprint -/

#print axioms scaleAddress_neg
#print axioms the_reversal_on_bodies_is_the_end_exchange
#print axioms weld_endEx
#print axioms the_weld_is_the_equilibrium
#print axioms the_weld_is_where_the_reversal_fixes_the_body
#print axioms toWeld_is_a_return_face
#print axioms toWeld_has_no_privileged_point
#print axioms the_return_face_is_unique
#print axioms generated_terms_sit_at_equilibrium
#print axioms stageWitness_realizes_the_integration
#print axioms stageWitness_realizes_the_collapse
#print axioms stageWitness_realizes_the_section
#print axioms stageWitness_separates
#print axioms stageWitness_moves_isometrically
#print axioms toStage_zUnifier
#print axioms toStage_gccCollapse
#print axioms toStage_weld_iff_selfRelates
#print axioms the_return_lands_on_the_equilibrium

end RET.Convergence.TheReturnLandsOnTheEquilibrium
