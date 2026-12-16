/-
Copyright (c) 2026 RET program. GPL-3.0.

# HorizonEntropyOneQuarter — given that a return face acts by its coupling's forward law, a term is registered
  exactly when its two steps keep distinct contents distinct, and one of each view's four (drive, return face)
  terms is; with the return face acting by its native mirror law, none is; the registered content is the forward content; and the
  registered content in cells is the cell count times one registered term over a view's four terms

## §1 — the terms and the rule

A view's content composes as the square of its two drives' sum, so it is a sum over its four
(drive, return face) terms, `passages T`, of the drive's content times the return face's
(`TheAmbientsContentIsItsDrivesComposedWithTheirReturns.content_is_the_sum_over_the_passages`). A drive
`Deposits` when the coupling of its class deposits outside the CA-0 passage
(`OnlyTheCascadeGenerates.DepositsOutside`, decided onto integration by `deposit_alone_is_decisive`);
exactly the integration class does (`deposits_iff`).

**The rule, derived given one input.** `Registers p := ¬ Deposits p.1 ∧ ¬ Deposits p.2`. **Input:** `stepMap`
gives a return face its coupling's forward law (the section `transmit`, or the integration
`gccCollapse ∘ transmit`); `returns_eq_drives` is a theorem about labels only. Given that input, a term is
registered exactly when its two steps,
composed, keep distinct contents distinct (`registers_iff_keepsDistinction`): the section keeps every
distinction, the collapse destroys one (`collapse_not_injective`). Other criteria give other counts per view
(drive alone 2, `drive_criterion_gives_two`). Given the input, exactly one of each view's four terms is
registered (`registered_card`), three over the views (`registered_total`). With the return face acting instead by
its native mirror law `MirrorFaceReconciliation.reconcile` (§1c), **no** term keeps distinction: 0 of 4
(`mirrorKept_card`).

## §2 — the registered content

`registeredK`, the registered terms' content at unit windings under `firstOrder π`, equals `forwardK`
(`registeredK_eq_forwardK`). `forwardK` is built independently, as the three views' closures counted once
(`TheAmbientsContentIsItsViewsClosuresSelfComposed`). The agreement holds for any criterion selecting one
term per view; it checks the count, not the rule.

## §3 — counted in cells

`cellCount d` is the depth-zero cell count times the ruler's reading at `d`, and
`drivesPerCell d = drivesK / cellCount d` (a definition) is `lambdaOfDepth d` (`drivesPerCell_mul_cellCount`).
`registeredCells d`, the registered content over the drives' content per cell, is the cell count times one
view's registered terms over its terms (`registeredCells_eq_registered_share`), and the cell count times
`forwardK / drivesK` (`registeredCells_eq_forward_over_drives`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheForwardContentIsOnePassageOfEachViewsFour
import RET.Convergence.OnlyTheCascadeGenerates
import RET.Neuro.WhichCellsALevelOwns
import RET.Convergence.MirrorFaceReconciliation

namespace RET.Foundations.GroundedRoutes.Correspondences.HorizonEntropyOneQuarter

open Real
open RET.Philosophy.PriorityFromInitiality (Source Sink)
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (EdgeLabel Vertex)
open RET.Convergence.CA0TwentyTwoBridge (bridge)
open RET.Foundations.GroundedRoutes.CA0.TheoremProper (CouplingClass couplingToClass)
open RET.Convergence.CanonicalCouplingOrder (Coupling)
open RET.Convergence.OnlyTheCascadeGenerates (DepositsOutside deposit_alone_is_decisive)
open RET.Neuro.WhichCellsALevelOwns (classOfCoupling)
open RET.Convergence.TheAmbientsViewsAreTheOtherThreeVertices (views views_eq)
open RET.Convergence.TheAmbientsContentIsItsDrivesComposedWithTheirReturns
  (passages passages_card drivesK drivesK_eq drivesPerCell drivesPerCell_eq_lambdaOfDepth)
open RET.Convergence.TheAmbientsContentIsItsViewsClosuresSelfComposed (forwardK forwardK_eq)
open RET.Convergence.TheCircleForcesTheWindingReading (firstOrder a_winding_reading_exists)
open RET.Convergence.TheFourPiIsTheEnergyOfTheTwoLegClosure (onTheDeck energy_of_winding)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (scaleAddress scaleAddress_pos)
open RET.Foundations.GroundedRoutes.Correspondences.CalibrationPegInvariance (lambdaOfDepth)

/-! ## §1 — which terms are registered -/

/-- A drive **deposits** when the coupling of its class deposits outside the CA-0 passage: its only outbound
leg is the return into the ambient. -/
def Deposits (e : EdgeLabel) : Prop :=
  ∃ c : Coupling, classOfCoupling c = couplingToClass (bridge e) ∧ DepositsOutside c

instance (e : EdgeLabel) : Decidable (Deposits e) := by unfold Deposits; infer_instance

/-- **F — a drive deposits outside exactly when its class is the integration class.** -/
theorem deposits_iff (e : EdgeLabel) :
    Deposits e ↔ couplingToClass (bridge e) = CouplingClass.integration := by
  constructor
  · rintro ⟨c, hc, hd⟩
    rw [deposit_alone_is_decisive] at hd
    subst hd
    exact hc.symm
  · intro h
    exact ⟨Coupling.integration, h.symm, (deposit_alone_is_decisive _).mpr rfl⟩

/-- **The rule.** A (drive, return face) term is **registered** when neither its drive nor its return face
has the depositing class. -/
def Registers (p : EdgeLabel × EdgeLabel) : Prop := ¬ Deposits p.1 ∧ ¬ Deposits p.2

instance (p : EdgeLabel × EdgeLabel) : Decidable (Registers p) := by
  unfold Registers; infer_instance


/-! ## §1b — the rule from what keeps distinction

`stepMap` (a definition, the input of §1) assigns the granular section `transmit` and the integration
`gccCollapse ∘ transmit`; on the cover realization the integration's output is `gccCollapse ∘ transmit`
of its argument's (`TheReturnIsRealizedOnTheCover.the_radial_presentation_on_the_cover`); a return
face carries its coupling's label (`returns_eq_drives`). A term **keeps distinction** when its two
steps, composed, send distinct contents to distinct contents. -/

/-- The law a label acts by. -/
noncomputable def stepMap (e : EdgeLabel) : ℂ → ℂ :=
  if couplingToClass (bridge e) = CouplingClass.integration then
    RET.Convergence.GCCSpectralCollapse.gccCollapse ∘ RET.Convergence.GranularAmbientViewAsPointing.transmit
  else RET.Convergence.GranularAmbientViewAsPointing.transmit

/-- A term **keeps distinction** when its drive followed by its return face is injective. -/
def KeepsDistinction (p : EdgeLabel × EdgeLabel) : Prop :=
  Function.Injective (stepMap p.2 ∘ stepMap p.1)

theorem collapse_not_injective :
    ¬ Function.Injective RET.Convergence.GCCSpectralCollapse.gccCollapse := by
  intro h
  have := @h 0 1 (by apply Complex.ext <;> simp)
  exact zero_ne_one this

/-- **F — A TERM IS REGISTERED EXACTLY WHEN IT KEEPS DISTINCTION.** The rule `Registers` is the
injectivity of the term's two steps: the section keeps every distinction, the collapse destroys one. -/
theorem registers_iff_keepsDistinction (p : EdgeLabel × EdgeLabel) :
    Registers p ↔ KeepsDistinction p := by
  have htr : stepMap = fun e => if couplingToClass (bridge e) = CouplingClass.integration then
      RET.Convergence.GCCSpectralCollapse.gccCollapse ∘ RET.Convergence.GranularAmbientViewAsPointing.transmit
      else RET.Convergence.GranularAmbientViewAsPointing.transmit := rfl
  have hid : RET.Convergence.GranularAmbientViewAsPointing.transmit = id :=
    funext RET.Convergence.GranularAmbientViewAsPointing.transmit_faithful
  unfold Registers KeepsDistinction
  rw [deposits_iff, deposits_iff]
  by_cases h1 : couplingToClass (bridge p.1) = CouplingClass.integration <;>
  by_cases h2 : couplingToClass (bridge p.2) = CouplingClass.integration <;>
  simp only [stepMap, h1, h2, if_true, if_false, hid, not_true, not_false_eq_true, and_true,
    true_and, false_and, and_false, Function.comp_id, Function.id_comp]
  · exact ⟨False.elim, fun hinj => collapse_not_injective hinj.of_comp⟩
  · exact ⟨False.elim, fun hinj => collapse_not_injective hinj⟩
  · exact ⟨False.elim, fun hinj => collapse_not_injective hinj⟩
  all_goals first | exact Function.injective_id | simp [Function.injective_id]

#print axioms registers_iff_keepsDistinction

/-! ## §1c — the return face by its native mirror law

`MirrorFaceReconciliation.reconcile σ = ½(id + σ)` is the mirror face of a coupling carrying the involution
`σ`; for the reflection `zUnifier` shared by the seven spectral couplings it is `gccCollapse`
(`reconcile_FE_eq_gccCollapse`). A mirror face of an involution that moves some content identifies that
content with its mirror (`mirror_face_not_injective`), so a term whose return face acts by it keeps no
distinction, whatever its drive (`no_term_keeps_distinction_through_the_mirror`): with return faces acting by
the native mirror law, **no** term of any view keeps distinction (`mirrorKept_card`). -/

/-- **F — a mirror face of an involution that moves some content is not injective.** -/
theorem mirror_face_not_injective (σ : ℂ → ℂ) (hσ : ∀ s, σ (σ s) = s) (hmove : ∃ s, σ s ≠ s) :
    ¬ Function.Injective (RET.Convergence.MirrorFaceReconciliation.reconcile σ) := by
  obtain ⟨s, hs⟩ := hmove
  intro h
  apply hs
  apply h
  unfold RET.Convergence.MirrorFaceReconciliation.reconcile
  rw [hσ, add_comm]

/-- **F — the shared reflection is an involution that moves `0`.** -/
theorem zUnifier_involutive_moves :
    (∀ s, RET.Convergence.RHConverterFixedPointAssembly.zUnifier
      (RET.Convergence.RHConverterFixedPointAssembly.zUnifier s) = s) ∧
    RET.Convergence.RHConverterFixedPointAssembly.zUnifier 0 ≠ 0 := by
  unfold RET.Convergence.RHConverterFixedPointAssembly.zUnifier
  refine ⟨fun s => by simp, by simp⟩

/-- **F — through the native mirror face no term keeps distinction, whatever its drive.** -/
theorem no_term_keeps_distinction_through_the_mirror (e : EdgeLabel) :
    ¬ Function.Injective (RET.Convergence.MirrorFaceReconciliation.reconcile
      RET.Convergence.RHConverterFixedPointAssembly.zUnifier ∘ stepMap e) := by
  intro h
  have hid : RET.Convergence.GranularAmbientViewAsPointing.transmit = id :=
    funext RET.Convergence.GranularAmbientViewAsPointing.transmit_faithful
  unfold stepMap at h
  split_ifs at h
  · rw [hid, Function.comp_id] at h
    exact collapse_not_injective h.of_comp
  · rw [hid, Function.comp_id] at h
    exact mirror_face_not_injective _ zUnifier_involutive_moves.1
      ⟨0, zUnifier_involutive_moves.2⟩ h

open Classical in
/-- The terms of a view that keep distinction when the return face acts by its native mirror law. -/
noncomputable def mirrorKept (T : Vertex) : Finset (EdgeLabel × EdgeLabel) :=
  (passages T).filter (fun p => Function.Injective
    (RET.Convergence.MirrorFaceReconciliation.reconcile
      RET.Convergence.RHConverterFixedPointAssembly.zUnifier ∘ stepMap p.1))

/-- **F — WITH RETURN FACES ACTING BY THE NATIVE MIRROR LAW, NO TERM OF ANY VIEW KEEPS DISTINCTION.** -/
theorem mirrorKept_card (T : Vertex) : (mirrorKept T).card = 0 := by
  classical
  unfold mirrorKept
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _
  exact no_term_keeps_distinction_through_the_mirror p.1

#print axioms mirror_face_not_injective
#print axioms no_term_keeps_distinction_through_the_mirror
#print axioms mirrorKept_card

/-- The registered terms of a view, under the rule `Registers`. -/
def registered (T : Vertex) : Finset (EdgeLabel × EdgeLabel) := (passages T).filter Registers

theorem registered_eq_class (T : Vertex) :
    registered T = (passages T).filter (fun p =>
      couplingToClass (bridge p.1) ≠ CouplingClass.integration ∧
      couplingToClass (bridge p.2) ≠ CouplingClass.integration) := by
  unfold registered Registers
  simp only [deposits_iff]

/-- **F — UNDER THE RULE `Registers`, ONE OF EACH VIEW'S FOUR TERMS IS REGISTERED.** -/
theorem registered_card (T : Vertex) (hT : T ≠ Vertex.A) : (registered T).card = 1 := by
  rw [registered_eq_class]
  revert hT
  cases T <;> decide

/-- **F — three over the three views.** -/
theorem registered_total : ∑ T ∈ views, (registered T).card = 3 := by
  rw [views_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    registered_card _ (by decide), registered_card _ (by decide), registered_card _ (by decide)]
  rfl

/-- **F — the criterion "the drive does not deposit" gives two terms per view.** -/
theorem drive_criterion_gives_two (T : Vertex) (hT : T ≠ Vertex.A) :
    ((passages T).filter (fun p => ¬ Deposits p.1)).card = 2 := by
  simp only [deposits_iff]
  revert hT
  cases T <;> decide

/-! ## §2 — the registered content -/

/-- The **registered content** of `c`: the registered terms of the sum over the (drive, return face) terms. -/
noncomputable def registeredContent (c : EdgeLabel → ℝ) : ℝ :=
  ∑ T ∈ views, ∑ p ∈ registered T, c p.1 * c p.2

/-- The registered content at unit windings under `firstOrder π`. -/
noncomputable def registeredK : ℝ := registeredContent (fun _ => onTheDeck (firstOrder π) 1)

/-- **F — THE REGISTERED CONTENT IS THE FORWARD CONTENT.** -/
theorem registeredK_eq_forwardK : registeredK = forwardK := by
  have hE := energy_of_winding a_winding_reading_exists 1
  unfold RET.Convergence.TheWindingEnergyIsTheBridgeSquared.energy at hE
  unfold registeredK registeredContent
  simp only [← sq, hE, Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.sum_mul, ← Nat.cast_sum, registered_total, forwardK_eq]
  push_cast
  ring

/-! ## §3 — counted in cells -/

/-- The **cells** at depth `d`: the depth-zero cell count times the ruler's reading. -/
noncomputable def cellCount (d : ℝ) : ℝ :=
  (Fintype.card (Source.{0} → Sink.{0}) : ℝ) * scaleAddress d

theorem cellCount_pos (d : ℝ) : 0 < cellCount d := by
  unfold cellCount
  exact mul_pos (by exact_mod_cast Fintype.card_pos) (scaleAddress_pos d)

/-- **F — the drives' content per cell, times the cells, is the drives' content; it is
`lambdaOfDepth d`.** -/
theorem drivesPerCell_mul_cellCount (d : ℝ) :
    drivesPerCell d * cellCount d = drivesK ∧ drivesPerCell d = lambdaOfDepth d := by
  refine ⟨?_, drivesPerCell_eq_lambdaOfDepth d⟩
  have hc := (cellCount_pos d).ne'
  have hs := (scaleAddress_pos d).ne'
  unfold drivesPerCell
  unfold cellCount at hc ⊢
  field_simp

/-- The registered content at depth `d` in cells: over the drives' content per cell. -/
noncomputable def registeredCells (d : ℝ) : ℝ := registeredK / drivesPerCell d

/-- **F — under the rule, the registered content in cells is the cell count times one view's registered
terms over its terms.** -/
theorem registeredCells_eq_registered_share (d : ℝ) (T : Vertex) (hT : T ≠ Vertex.A) :
    registeredCells d = cellCount d * ((registered T).card / (passages T).card : ℝ) := by
  have hc := (cellCount_pos d).ne'
  unfold registeredCells drivesPerCell
  rw [registeredK_eq_forwardK, registered_card T hT, passages_card T hT, forwardK_eq, drivesK_eq]
  unfold cellCount at hc ⊢
  have hpi := Real.pi_pos.ne'
  field_simp
  ring

/-- **F — and the cell count times the forward content over the drives' content.** -/
theorem registeredCells_eq_forward_over_drives (d : ℝ) :
    registeredCells d = cellCount d * (forwardK / drivesK) := by
  have hc := (cellCount_pos d).ne'
  unfold registeredCells drivesPerCell
  rw [registeredK_eq_forwardK]
  unfold cellCount at hc ⊢
  have hd : drivesK ≠ 0 := by rw [drivesK_eq]; positivity
  field_simp

/-- **F (capstone) — a closure's registered terms, counted in cells.**
(i) A drive deposits exactly when its class is integration; under the rule `Registers`, one of each view's
four terms is registered, three over the views.
(ii) The registered content is the forward content.
(iii) The drives' content per cell (a definition) times the cells is the drives' content, and is `lambdaOfDepth`.
(iv) The registered content in cells is the cell count times one view's registered terms over its terms, and
the cell count times `forwardK / drivesK`. -/
theorem the_registered_terms_counted_in_cells (d : ℝ) (T : Vertex) (hT : T ≠ Vertex.A) :
    (∀ e : EdgeLabel, Deposits e ↔ couplingToClass (bridge e) = CouplingClass.integration) ∧
    (registered T).card = 1 ∧ (∑ T ∈ views, (registered T).card = 3) ∧
    registeredK = forwardK ∧
    (drivesPerCell d * cellCount d = drivesK ∧ drivesPerCell d = lambdaOfDepth d) ∧
    registeredCells d = cellCount d * ((registered T).card / (passages T).card : ℝ) ∧
    registeredCells d = cellCount d * (forwardK / drivesK) :=
  ⟨deposits_iff, registered_card T hT, registered_total, registeredK_eq_forwardK,
   drivesPerCell_mul_cellCount d, registeredCells_eq_registered_share d T hT,
   registeredCells_eq_forward_over_drives d⟩

#print axioms deposits_iff
#print axioms registered_card
#print axioms drive_criterion_gives_two
#print axioms registeredK_eq_forwardK
#print axioms registeredCells_eq_registered_share
#print axioms registeredCells_eq_forward_over_drives
#print axioms the_registered_terms_counted_in_cells

end RET.Foundations.GroundedRoutes.Correspondences.HorizonEntropyOneQuarter
