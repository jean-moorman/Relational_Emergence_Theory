/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheTwoFourFoldRoutesAreOneCount — a view's two drives are carried onto the two passages of the
  least cover closure, the granular coupling on the passage starting on the first sheet and the
  integration coupling on the passage starting on the other sheet; a view's four passages are carried
  onto the cover closure's four legs, the drive naming the cover passage and the return face naming
  the leg within it; and for every first-order reading the content of what the drives carry is the
  sum over the views of the cover closure's energy, so `drivesK` and the three cover closures agree
  as one sum before any number is read

## §1 — the drives on the cover passages

`coverPassageOf e` is `1` on an integration coupling and `0` otherwise. On each view's two drives it
is a bijection onto the two passages of the least cover closure (`coverPassageOf_bijective`,
`driveEquiv : drives T ≃ Fin passagesInCoverClosure`). The passage it assigns starts, on the cover,
at `0` for the granular coupling and at `half` — the other sheet, where the fundamental character
reads `−1` — for the integration coupling (`the_drive_names_the_starting_sheet`). The second passage
is the deck image of the first, leg by leg (`second_passage_is_the_deck_image`), so it lies over the
same base phases (`PhaseCircleDoubleCoverSqrt.deckτ_covers`); on content at the weld the integration
delivers what the section delivers
(`TheAmbientsContentIsItsDrivesComposedWithTheirReturns.the_integration_delivers_what_the_section_delivers`).
Each passage of the cover closure advances the depth by `1` (`each_cover_passage_winds_once`).

## §2 — the passages on the legs

`legOf (e, r) = coverPassageOf r + 2 · coverPassageOf e`. On a view's four passages it is a bijection
onto the four legs of the least cover closure (`legOf_bijective`,
`passageEquiv : passages T ≃ Fin coverClosingLength`). For the leg `k` of a passage `(e, r)`:
`k / closingLength` is the drive's cover passage (`passageEquiv_div`), `k % closingLength` is the
return face's (`passageEquiv_mod`), the leg is the forward leg exactly when the return face is not an
integration coupling (`passageEquiv_leg`), and the passage runs along one coupling's own cycle exactly
when its leg's passage index equals its position in the passage (`own_passage_iff`).

## §3 — the sheets are the leg phases, so passages and legs-per-passage agree

The deck of the double cover, `{z | z + z = 0}`, is exactly the set of phases the legs reach
(`the_sheets_are_the_leg_phases`). Its size is the number of passages in the cover closure and the
closing length (`passages_eq_sheets_eq_closingLength`), and the cover closure's legs number passages
times legs per passage (`coverClosingLength_eq_passages_mul_closingLength`).

## §4 — the contents, through the bijections

For every additive `μ : ℝ →+ ℝ`, with no winding-reading clause assumed:

* the drive windings of a view sum to the cover closure's winding (`drive_sum_is_the_cover_winding`),
  so the view's content is the cover closure's energy (`view_content_is_the_cover_closure_energy`);
* a view's passage contents, carried onto the legs, sum over the cover closure's legs
  (`content_over_the_cover_legs`), and the cover closure's energy is the same sum
  (`cover_closure_energy_over_its_legs`);
* the content of unit windings along every drive is the sum over the views of the cover closure's
  energy (`content_is_the_sum_of_the_cover_closures`); in particular `drivesK` is that sum at
  `firstOrder π` (`drivesK_is_the_sum_of_the_cover_closures`).

Under a winding reading both sides are `12π = universalK` (`both_routes_give_universalK`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheAmbientsContentIsItsDrivesComposedWithTheirReturns
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheTwoFourFoldRoutesAreOneCount

open Real
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (EdgeLabel Vertex)
open RET.Convergence.CA0TwentyTwoBridge (bridge)
open RET.Foundations.GroundedRoutes.CA0.TheoremProper (CouplingClass couplingToClass)
open RET.Convergence.TheAmbientsViewsAreTheOtherThreeVertices (views mem_views_iff)
open RET.Convergence.RotationFlowEigenvalue (PhaseCircle)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)
open RET.Convergence.TheLegsForceTheDoubling (legSwap traversal_closes_iff_even)
open RET.Convergence.ThePassageCountIsTheReturnCount (depth depth_eq)
open RET.Convergence.TheLandingsAreThePassageCount (phase phase_eq)
open RET.Convergence.PhaseCircleDoubleCoverSqrt
  (dbl half half_add_half deckτ deckτ_covers two_torsion deck_set_eq deck_card_two)
open RET.Convergence.TheCircleForcesTheWindingReading (WindingReading firstOrder)
open RET.Convergence.TheWindingEnergyIsTheBridgeSquared (energy)
open RET.Convergence.TheFourPiIsTheEnergyOfTheTwoLegClosure
  (onTheDeck closingLength closingLength_eq_two coverLift coverClosingLength coverClosingLength_eq_four
   passagesInCoverClosure passagesInCoverClosure_eq_two two_legs_lift_to_the_other_sheet
   K_from_view_spinor_closures)
open RET.Convergence.TheAmbientsContentIsItsDrivesComposedWithTheirReturns
  (drives returns passages returns_eq_drives contentAlong content_is_the_squared_drive_sums
   content_is_the_sum_over_the_passages drivesK drivesK_eq_universalK
   the_integration_delivers_what_the_section_delivers)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Convergence.GranularAmbientViewAsPointing (transmit)
open RET.Convergence.TheDeSitterConstantIsTheAmbientsOwnContent (universalK)

/-! ## §1 — the drives on the cover passages -/

/-- The passage of the least cover closure a coupling is carried on: the second (`1`) for an
integration coupling, the first (`0`) otherwise. -/
def coverPassageOf (e : EdgeLabel) : Fin 2 :=
  if couplingToClass (bridge e) = CouplingClass.integration then 1 else 0

/-- **F — on each view's drives it is a bijection onto the two passages.** -/
theorem coverPassageOf_bijective (T : Vertex) (hT : T ≠ Vertex.A) :
    Function.Bijective (fun e : {e // e ∈ drives T} => coverPassageOf e.1) := by
  revert hT; cases T <;> decide

/-- **The drives of a view, carried onto the passages of the least cover closure.** -/
noncomputable def driveEquiv (T : Vertex) (hT : T ≠ Vertex.A) :
    {e // e ∈ drives T} ≃ Fin passagesInCoverClosure :=
  (Equiv.ofBijective _ (coverPassageOf_bijective T hT)).trans
    (finCongr passagesInCoverClosure_eq_two.symm)

theorem driveEquiv_val (T : Vertex) (hT : T ≠ Vertex.A) (e : {e // e ∈ drives T}) :
    (driveEquiv T hT e : ℕ) = coverPassageOf e.1 := rfl

/-- **F — a view has as many drives as the cover closure has passages.** -/
theorem drives_card_eq_passages (T : Vertex) (hT : T ≠ Vertex.A) :
    (drives T).card = passagesInCoverClosure := by
  rw [← Fintype.card_coe, Fintype.card_congr (driveEquiv T hT), Fintype.card_fin]

/-- **F — THE DRIVE NAMES THE STARTING SHEET.** The passage a drive is carried on starts, on the
cover, at `half` — the other sheet, where the fundamental character reads `−1` — for an integration
coupling, and at `0` otherwise. -/
theorem the_drive_names_the_starting_sheet (e : EdgeLabel) :
    coverLift (closingLength * coverPassageOf e) =
      if couplingToClass (bridge e) = CouplingClass.integration then half else 0 := by
  unfold coverPassageOf
  split_ifs
  · rw [Fin.val_one, mul_one]
    exact two_legs_lift_to_the_other_sheet.1
  · rw [Fin.val_zero, mul_zero]
    unfold coverLift
    rw [depth_eq]
    simp

/-- **F — on each view, the granular drive starts on the first sheet and the integration drive on the
other.** -/
theorem the_drives_start_on_the_two_sheets (T : Vertex) (hT : T ≠ Vertex.A) :
    ∀ e ∈ drives T,
      (couplingToClass (bridge e) = CouplingClass.granularAmbient →
        coverLift (closingLength * coverPassageOf e) = 0) ∧
      (couplingToClass (bridge e) = CouplingClass.integration →
        coverLift (closingLength * coverPassageOf e) = half ∧ fourier 1 half = -1) := by
  intro e he
  refine ⟨fun h => ?_, fun h => ⟨?_, two_legs_lift_to_the_other_sheet.2.1⟩⟩
  · rw [the_drive_names_the_starting_sheet, if_neg (by rw [h]; decide)]
  · rw [the_drive_names_the_starting_sheet, if_pos h]

/-- **F — the second passage is the deck image of the first, leg by leg.** -/
theorem second_passage_is_the_deck_image (k : ℕ) :
    coverLift (k + closingLength) = deckτ (coverLift k) := by
  unfold coverLift deckτ half
  rw [depth_eq, depth_eq, closingLength_eq_two, ← AddCircle.coe_add]
  congr 1
  push_cast
  ring

/-- **F — each passage of the cover closure advances the depth by `1`.** -/
theorem each_cover_passage_winds_once (a : ℕ) :
    depth (closingLength * (a + 1)) - depth (closingLength * a) = 1 := by
  rw [depth_eq, depth_eq, closingLength_eq_two]
  push_cast
  ring

/-! ## §2 — the passages on the legs -/

/-- The leg of the least cover closure a passage `(drive, return face)` is carried on: the drive names
the cover passage, the return face the leg within it. -/
def legOf (p : EdgeLabel × EdgeLabel) : Fin (2 * 2) :=
  finProdFinEquiv (coverPassageOf p.1, coverPassageOf p.2)

theorem legOf_val (p : EdgeLabel × EdgeLabel) :
    (legOf p : ℕ) = coverPassageOf p.2 + 2 * coverPassageOf p.1 := rfl

/-- **F — on each view's passages it is a bijection onto the four legs.** -/
theorem legOf_bijective (T : Vertex) (hT : T ≠ Vertex.A) :
    Function.Bijective (fun p : {p // p ∈ passages T} => legOf p.1) := by
  revert hT; cases T <;> decide

/-- **The passages of a view, carried onto the legs of the least cover closure.** -/
noncomputable def passageEquiv (T : Vertex) (hT : T ≠ Vertex.A) :
    {p // p ∈ passages T} ≃ Fin coverClosingLength :=
  (Equiv.ofBijective _ (legOf_bijective T hT)).trans (finCongr coverClosingLength_eq_four.symm)

theorem passageEquiv_val (T : Vertex) (hT : T ≠ Vertex.A) (p : {p // p ∈ passages T}) :
    (passageEquiv T hT p : ℕ) = coverPassageOf p.1.2 + 2 * coverPassageOf p.1.1 := rfl

/-- **F — the leg's passage index is the drive's cover passage.** -/
theorem passageEquiv_div (T : Vertex) (hT : T ≠ Vertex.A) (p : {p // p ∈ passages T}) :
    (passageEquiv T hT p : ℕ) / closingLength = coverPassageOf p.1.1 := by
  rw [passageEquiv_val, closingLength_eq_two]
  have h1 := (coverPassageOf p.1.1).isLt
  have h2 := (coverPassageOf p.1.2).isLt
  omega

/-- **F — the leg's position in its passage is the return face's.** -/
theorem passageEquiv_mod (T : Vertex) (hT : T ≠ Vertex.A) (p : {p // p ∈ passages T}) :
    (passageEquiv T hT p : ℕ) % closingLength = coverPassageOf p.1.2 := by
  rw [passageEquiv_val, closingLength_eq_two]
  have h1 := (coverPassageOf p.1.1).isLt
  have h2 := (coverPassageOf p.1.2).isLt
  omega

/-- **F — THE LEG IS THE FORWARD LEG EXACTLY WHEN THE RETURN FACE IS NOT AN INTEGRATION
COUPLING.** -/
theorem passageEquiv_leg (T : Vertex) (hT : T ≠ Vertex.A) (p : {p // p ∈ passages T}) :
    legSwap^[(passageEquiv T hT p : ℕ)] Leg.forward = Leg.forward ↔
      couplingToClass (bridge p.1.2) ≠ CouplingClass.integration := by
  rw [traversal_closes_iff_even, Nat.even_iff, ← closingLength_eq_two, passageEquiv_mod]
  unfold coverPassageOf
  split_ifs with h <;> simp [h]

/-- **F — a passage runs along one coupling's own cycle exactly when its leg's passage index equals
its position in the passage.** -/
theorem own_passage_iff (T : Vertex) (hT : T ≠ Vertex.A) (p : {p // p ∈ passages T}) :
    p.1.1 = p.1.2 ↔
      (passageEquiv T hT p : ℕ) / closingLength = (passageEquiv T hT p : ℕ) % closingLength := by
  rw [passageEquiv_div, passageEquiv_mod]
  have hm : p.1.1 ∈ drives T ∧ p.1.2 ∈ drives T := by
    have h := p.2
    simp only [passages, returns_eq_drives, Finset.mem_product] at h
    exact h
  constructor
  · intro h; rw [h]
  · intro h
    have := (coverPassageOf_bijective T hT).1 (a₁ := ⟨p.1.1, hm.1⟩) (a₂ := ⟨p.1.2, hm.2⟩)
      (Fin.ext h)
    exact congrArg Subtype.val this

/-! ## §3 — the sheets are the leg phases -/

/-- **F — THE DECK OF THE DOUBLE COVER IS THE SET OF PHASES THE LEGS REACH.** -/
theorem the_sheets_are_the_leg_phases : {z : PhaseCircle | z + z = 0} = Set.range phase := by
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_range]
  constructor
  · intro h
    rcases (two_torsion z).mp h with rfl | rfl
    · exact ⟨0, by rw [phase_eq, zero_nsmul]⟩
    · exact ⟨1, by rw [phase_eq, one_nsmul]⟩
  · rintro ⟨k, rfl⟩
    rw [phase_eq, ← nsmul_add, half_add_half, nsmul_zero]

/-- **F — the passages of the cover closure number its sheets, which number the legs of one
passage.** -/
theorem passages_eq_sheets_eq_closingLength :
    passagesInCoverClosure = (Set.range phase).ncard ∧ passagesInCoverClosure = closingLength := by
  refine ⟨?_, by rw [passagesInCoverClosure_eq_two, closingLength_eq_two]⟩
  rw [← the_sheets_are_the_leg_phases, deck_card_two, passagesInCoverClosure_eq_two]

/-- **F — the cover closure's legs number its passages times the legs of one passage.** -/
theorem coverClosingLength_eq_passages_mul_closingLength :
    coverClosingLength = passagesInCoverClosure * closingLength := by
  rw [coverClosingLength_eq_four, passagesInCoverClosure_eq_two, closingLength_eq_two]

/-! ## §4 — the contents, through the bijections -/

/-- **F — THE DRIVE WINDINGS OF A VIEW SUM TO THE COVER CLOSURE'S WINDING**, for every first-order
reading: one unit winding per drive, one drive per cover passage. -/
theorem drive_sum_is_the_cover_winding (μ : ℝ →+ ℝ) (T : Vertex) (hT : T ≠ Vertex.A) :
    ∑ _e ∈ drives T, onTheDeck μ 1 = onTheDeck μ (passagesInCoverClosure : ℤ) := by
  rw [Finset.sum_const, drives_card_eq_passages T hT, ← map_nsmul, nsmul_one]

/-- **F — A VIEW'S CONTENT IS THE COVER CLOSURE'S ENERGY**, for every first-order reading. -/
theorem view_content_is_the_cover_closure_energy (μ : ℝ →+ ℝ) (T : Vertex) (hT : T ≠ Vertex.A) :
    (∑ _e ∈ drives T, onTheDeck μ 1) ^ 2 = energy (onTheDeck μ) (passagesInCoverClosure : ℤ) := by
  rw [drive_sum_is_the_cover_winding μ T hT]
  rfl

/-- **F — a view's passage contents, carried onto the legs, sum over the cover closure's legs.** -/
theorem content_over_the_cover_legs (c : EdgeLabel → ℝ) (T : Vertex) (hT : T ≠ Vertex.A) :
    ∑ p ∈ passages T, c p.1 * c p.2 =
      ∑ k : Fin coverClosingLength,
        c ((passageEquiv T hT).symm k).1.1 * c ((passageEquiv T hT).symm k).1.2 := by
  rw [← Finset.sum_coe_sort (passages T)]
  exact Fintype.sum_equiv (passageEquiv T hT) _ _ (fun p => by simp)

/-- **F — for the leg `k`, the carried drive names the cover passage `k / closingLength` and the
carried return face the position `k % closingLength`.** -/
theorem the_leg_names_its_drive_and_face (T : Vertex) (hT : T ≠ Vertex.A)
    (k : Fin coverClosingLength) :
    (coverPassageOf ((passageEquiv T hT).symm k).1.1 : ℕ) = (k : ℕ) / closingLength ∧
      (coverPassageOf ((passageEquiv T hT).symm k).1.2 : ℕ) = (k : ℕ) % closingLength := by
  have h1 := passageEquiv_div T hT ((passageEquiv T hT).symm k)
  have h2 := passageEquiv_mod T hT ((passageEquiv T hT).symm k)
  rw [Equiv.apply_symm_apply] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

/-- **F — the cover closure's energy is the same sum over its legs**, for every first-order
reading. -/
theorem cover_closure_energy_over_its_legs (μ : ℝ →+ ℝ) :
    energy (onTheDeck μ) (passagesInCoverClosure : ℤ) =
      ∑ _k : Fin coverClosingLength, onTheDeck μ 1 * onTheDeck μ 1 := by
  unfold energy
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have h : (passagesInCoverClosure : ℤ) = passagesInCoverClosure • (1 : ℤ) := (nsmul_one _).symm
  rw [h, map_nsmul, coverClosingLength_eq_passages_mul_closingLength,
    ← passages_eq_sheets_eq_closingLength.2, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- **F — a view's passage contents at unit windings sum to the cover closure's energy, through the
leg bijection.** -/
theorem view_passages_are_the_cover_legs (μ : ℝ →+ ℝ) (T : Vertex) (hT : T ≠ Vertex.A) :
    ∑ p ∈ passages T, (fun _ => onTheDeck μ 1) p.1 * (fun _ => onTheDeck μ 1) p.2 =
      energy (onTheDeck μ) (passagesInCoverClosure : ℤ) := by
  exact (content_over_the_cover_legs (fun _ => onTheDeck μ 1) T hT).trans
    (cover_closure_energy_over_its_legs μ).symm

/-- **F — THE CONTENT OF UNIT DRIVE WINDINGS IS THE SUM OVER THE VIEWS OF THE COVER CLOSURE'S
ENERGY**, for every first-order reading. -/
theorem content_is_the_sum_of_the_cover_closures (μ : ℝ →+ ℝ) :
    contentAlong (fun _ => onTheDeck μ 1) =
      ∑ _T ∈ views, energy (onTheDeck μ) (passagesInCoverClosure : ℤ) := by
  rw [content_is_the_squared_drive_sums]
  exact Finset.sum_congr rfl fun T hT =>
    view_content_is_the_cover_closure_energy μ T ((mem_views_iff T).mp hT)

/-- **F — and through the passages and the legs.** -/
theorem content_is_the_sum_over_the_cover_legs (μ : ℝ →+ ℝ) :
    contentAlong (fun _ => onTheDeck μ 1) =
      ∑ _T ∈ views, ∑ _k : Fin coverClosingLength, onTheDeck μ 1 * onTheDeck μ 1 := by
  rw [content_is_the_sum_over_the_passages]
  refine Finset.sum_congr rfl fun T hT => ?_
  exact (view_passages_are_the_cover_legs μ T ((mem_views_iff T).mp hT)).trans
    (cover_closure_energy_over_its_legs μ)

/-- **F — `drivesK` is the sum over the views of the cover closure's energy at `firstOrder π`.** -/
theorem drivesK_is_the_sum_of_the_cover_closures :
    drivesK = ∑ _T ∈ views, energy (onTheDeck (firstOrder π)) (passagesInCoverClosure : ℤ) :=
  content_is_the_sum_of_the_cover_closures (firstOrder π)

/-- **F — under every winding reading both routes give `12π = universalK`.** -/
theorem both_routes_give_universalK {μ : ℝ →+ ℝ} {R : ℝ → ℝ → ℝ} (h : WindingReading μ R) :
    contentAlong (fun _ => onTheDeck μ 1) =
        ∑ _T ∈ views, energy (onTheDeck μ) (passagesInCoverClosure : ℤ) ∧
      ∑ _T ∈ views, energy (onTheDeck μ) (passagesInCoverClosure : ℤ) = 12 * π ∧
      ∑ _T ∈ views, energy (onTheDeck μ) (passagesInCoverClosure : ℤ) = universalK ∧
      drivesK = universalK :=
  ⟨content_is_the_sum_of_the_cover_closures μ, (K_from_view_spinor_closures h).1,
   (K_from_view_spinor_closures h).2, drivesK_eq_universalK⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — the two four-fold routes are one count.**

(i) On each view, `coverPassageOf` is a bijection from the two drives onto the cover closure's two
passages; the integration coupling's passage starts at `half`, where the character reads `−1`, the
granular coupling's at `0`; the second passage is the deck image of the first, lying over the same
base phases; on content at the weld the integration delivers what the section delivers; each cover
passage advances the depth by `1`.
(ii) On each view, `passageEquiv` is a bijection from the four passages onto the cover closure's four
legs: the leg's passage index is the drive's cover passage, its position the return face's, it is the
forward leg exactly when the return face is not an integration coupling, and the passage runs along
one coupling's own cycle exactly when the two indices agree.
(iii) The deck of the double cover is the set of phases the legs reach; its size is the number of
passages and the closing length; the legs number passages times closing length.
(iv) For every first-order reading, a view's drive windings sum to the cover closure's winding, so its
content is the cover closure's energy, and the content of unit drive windings is the sum over the views
of the cover closure's energy, equally the sum over the views of the sums over the cover legs; `drivesK`
is that sum at `firstOrder π`; under every winding reading it is `12π = universalK`. -/
theorem the_two_four_fold_routes_are_one_count :
    (∀ T : Vertex, T ≠ Vertex.A →
      Function.Bijective (fun e : {e // e ∈ drives T} => coverPassageOf e.1) ∧
      (drives T).card = passagesInCoverClosure) ∧
    (∀ e : EdgeLabel, coverLift (closingLength * coverPassageOf e) =
      if couplingToClass (bridge e) = CouplingClass.integration then half else 0) ∧
    fourier 1 half = -1 ∧
    (∀ k : ℕ, coverLift (k + closingLength) = deckτ (coverLift k)) ∧
    (∀ x : PhaseCircle, dbl (deckτ x) = dbl x) ∧
    (∀ s : ℂ, s.re = 1 / 2 → gccCollapse (transmit s) = transmit s) ∧
    (∀ a : ℕ, depth (closingLength * (a + 1)) - depth (closingLength * a) = 1) ∧
    (∀ T : Vertex, ∀ hT : T ≠ Vertex.A, ∀ p : {p // p ∈ passages T},
      (passageEquiv T hT p : ℕ) / closingLength = coverPassageOf p.1.1 ∧
      (passageEquiv T hT p : ℕ) % closingLength = coverPassageOf p.1.2 ∧
      (legSwap^[(passageEquiv T hT p : ℕ)] Leg.forward = Leg.forward ↔
        couplingToClass (bridge p.1.2) ≠ CouplingClass.integration) ∧
      (p.1.1 = p.1.2 ↔
        (passageEquiv T hT p : ℕ) / closingLength = (passageEquiv T hT p : ℕ) % closingLength)) ∧
    {z : PhaseCircle | z + z = 0} = Set.range phase ∧
    (passagesInCoverClosure = (Set.range phase).ncard ∧ passagesInCoverClosure = closingLength) ∧
    coverClosingLength = passagesInCoverClosure * closingLength ∧
    (∀ μ : ℝ →+ ℝ, ∀ T : Vertex, T ≠ Vertex.A →
      ∑ _e ∈ drives T, onTheDeck μ 1 = onTheDeck μ (passagesInCoverClosure : ℤ) ∧
      (∑ _e ∈ drives T, onTheDeck μ 1) ^ 2 = energy (onTheDeck μ) (passagesInCoverClosure : ℤ)) ∧
    (∀ μ : ℝ →+ ℝ,
      contentAlong (fun _ => onTheDeck μ 1) =
        ∑ _T ∈ views, energy (onTheDeck μ) (passagesInCoverClosure : ℤ) ∧
      contentAlong (fun _ => onTheDeck μ 1) =
        ∑ _T ∈ views, ∑ _k : Fin coverClosingLength, onTheDeck μ 1 * onTheDeck μ 1) ∧
    drivesK = ∑ _T ∈ views, energy (onTheDeck (firstOrder π)) (passagesInCoverClosure : ℤ) ∧
    (∀ (μ : ℝ →+ ℝ) (R : ℝ → ℝ → ℝ), WindingReading μ R →
      ∑ _T ∈ views, energy (onTheDeck μ) (passagesInCoverClosure : ℤ) = 12 * π ∧
      ∑ _T ∈ views, energy (onTheDeck μ) (passagesInCoverClosure : ℤ) = universalK) ∧
    drivesK = universalK :=
  ⟨fun T hT => ⟨coverPassageOf_bijective T hT, drives_card_eq_passages T hT⟩,
   the_drive_names_the_starting_sheet, two_legs_lift_to_the_other_sheet.2.1,
   second_passage_is_the_deck_image, deckτ_covers,
   the_integration_delivers_what_the_section_delivers, each_cover_passage_winds_once,
   fun T hT p => ⟨passageEquiv_div T hT p, passageEquiv_mod T hT p, passageEquiv_leg T hT p,
     own_passage_iff T hT p⟩,
   the_sheets_are_the_leg_phases, passages_eq_sheets_eq_closingLength,
   coverClosingLength_eq_passages_mul_closingLength,
   fun μ T hT => ⟨drive_sum_is_the_cover_winding μ T hT,
     view_content_is_the_cover_closure_energy μ T hT⟩,
   fun μ => ⟨content_is_the_sum_of_the_cover_closures μ, content_is_the_sum_over_the_cover_legs μ⟩,
   drivesK_is_the_sum_of_the_cover_closures,
   fun _ _ h => K_from_view_spinor_closures h,
   drivesK_eq_universalK⟩

/-! ## Axiom footprint -/

#print axioms coverPassageOf_bijective
#print axioms driveEquiv_val
#print axioms drives_card_eq_passages
#print axioms the_drive_names_the_starting_sheet
#print axioms the_drives_start_on_the_two_sheets
#print axioms second_passage_is_the_deck_image
#print axioms each_cover_passage_winds_once
#print axioms legOf_val
#print axioms legOf_bijective
#print axioms passageEquiv_val
#print axioms passageEquiv_div
#print axioms passageEquiv_mod
#print axioms passageEquiv_leg
#print axioms own_passage_iff
#print axioms the_sheets_are_the_leg_phases
#print axioms passages_eq_sheets_eq_closingLength
#print axioms coverClosingLength_eq_passages_mul_closingLength
#print axioms drive_sum_is_the_cover_winding
#print axioms view_content_is_the_cover_closure_energy
#print axioms content_over_the_cover_legs
#print axioms the_leg_names_its_drive_and_face
#print axioms cover_closure_energy_over_its_legs
#print axioms view_passages_are_the_cover_legs
#print axioms content_is_the_sum_of_the_cover_closures
#print axioms content_is_the_sum_over_the_cover_legs
#print axioms drivesK_is_the_sum_of_the_cover_closures
#print axioms both_routes_give_universalK
#print axioms the_two_four_fold_routes_are_one_count

end RET.Convergence.TheTwoFourFoldRoutesAreOneCount
