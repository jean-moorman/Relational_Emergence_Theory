/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheAmbientsContentIsItsDrivesComposedWithTheirReturns — each view is driven from the ambient by two
  couplings, the granular and the integration, and returns to it by their two mirror faces; on content
  at the weld the integration delivers what the section delivers; contents carried onto one view's
  position compose without cancelling, so the self-composition of everything the ambient carries is
  `π` times the sum over the views of the squared drive windings, which is `π` per passage — a drive
  followed by a return face — through a view; with every drive carrying a positive whole winding the
  least such content is `12π`, attained at unit windings, four times `forwardK`

## §1 — the drives and the returns

`drives T` are the couplings whose structural map runs `A → T`; `returns T` the mirror edges running
`T → A` (`CA0MirrorGraph.mirrorEndpoints`). For each view the drives are `σ_T` and `I_T`
(`drives_eq`), two of them (`drives_card`), one of class granular-ambient and one of class integration
(`the_drives_are_granular_and_integration`) — the derived multigraph's drive edges, one per iterate
of the out-and-back (`TheCouplingsAreTheDerivedEdges.loop_card`, `cascadeSelf_injective`).
The returns are the drives' mirror faces (`returns_eq_drives`). Every coupling whose structural map
leaves the ambient is a drive into a view or the ambient's own loop `IRC_A` (`out_of_the_ambient`).
A **passage** through `T` is a drive followed by a return face (`passages`); each view has four
(`passages_card`), two along one coupling's own cycle and two mixing the couplings
(`own_and_mixed_passages`), and the views have twelve (`passages_total`).

## §2 — the two drives deliver one content at the weld

On the cover realization the integration's output is the collapse of the section's output
(`TheReturnIsRealizedOnTheCover.the_radial_presentation_on_the_cover`). The section transmits content
unchanged, and the collapse fixes content at the weld, so on content at the weld
`gccCollapse (transmit s) = transmit s` (`the_integration_delivers_what_the_section_delivers`); on every
content `gccCollapse (transmit s)` has the frequency of `transmit s`
(`the_integration_keeps_the_sections_frequency`).

## §3 — one position: the cross-compositions add

Carries onto one position add (`atView_add`, `atView_sum`), and two contents on one view's position
compose to minus their product (`one_position_composes_to_minus_the_product`): unlike distinct views
(`TheViewsContentsComposeOnTheirPositions.distinct_views_anticommute`) they do not cancel.
`carriedAlongDrives c` carries `c e` along every drive `e` onto its target's position; it is
`ambientCarry` of the per-view drive sums (`carriedAlongDrives_eq`), and its self-composition is minus
the sum over the views of the squared drive sums (`content_is_the_squared_drive_sums`), which is the sum
over the passages of the product of the drive's and the return's contents
(`content_is_the_sum_over_the_passages`).

## §4 — windings

Under a winding reading — the winding readings are the forward lines of the winding views readings
(`TheEnergyIsTheSelfCompositionOfTheViewsContent.every_winding_reading_is_a_forward_line`, cited by
name) — the content of whole drive windings `n` is `π · ∑_T (∑_{e ∈ drives T} n e)²`
(`content_of_drive_windings`). With every drive winding at least `1`, the least content is `12π`,
attained at unit windings (`isLeast_content_of_positive_drives`). `drivesK`, the content at unit
windings under `firstOrder π`, is `12π` (`drivesK_eq`), every winding reading gives it
(`every_reading_gives_drivesK`); at unit windings each view's content is `π` times its passage count
(`unit_view_content_is_its_passages`). `drivesK = 4 · forwardK = universalK`
(`drivesK_eq_four_forwardK`, `drivesK_eq_universalK`). The drives' own cycles alone, self-composed
separately, total `6π` at unit windings (`separate_cycles_total`).

## §5 — per cell, at the electron-read depth

`drivesPerCell d := drivesK / (card (Source → Sink) · scaleAddress d)` is `lambdaOfDepth d`
(`drivesPerCell_eq_lambdaOfDepth`), and at `dFromElectron planckMass electronMass electronGeneration`
it lies in `(3.05, 3.12) × 10⁻¹²²` (`drivesPerCell_at_the_electron_read_depth`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheForwardContentRunsDownTheRungs
import RET.Convergence.TheCouplingEdgesAreForcedByTheRelatings
import RET.Convergence.GranularAmbientViewAsPointing
import Mathlib

namespace RET.Convergence.TheAmbientsContentIsItsDrivesComposedWithTheirReturns

open Real
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (EdgeLabel Vertex endpoints)
open RET.Convergence.CA0MirrorGraph (mirrorEndpoints)
open RET.Convergence.CA0TwentyTwoBridge (bridge)
open RET.Foundations.GroundedRoutes.CA0.TheoremProper (CouplingClass couplingToClass)
open RET.Convergence.TheAmbientsViewsAreTheOtherThreeVertices (views views_eq mem_views_iff viewCount_real)
open RET.Convergence.TheViewsContentsComposeOnTheirPositions
  (atView ambientCarry ambientCarry_eq_sum ambient_self_composition_is_the_sum view_self_composition)
open RET.Convergence.TheAmbientsContentIsItsViewsClosuresSelfComposed (forwardK forwardK_eq)
open RET.Convergence.ThePositionsAreTheAnticommutingUnits (pureQ conj_CD conjR)
open RET.Convergence.TheGranularCouplingCarriesTheLegsOnTheirPositions (carry)
open RET.Convergence.TheCircleForcesTheWindingReading (WindingReading firstOrder a_winding_reading_exists)
open RET.Convergence.TheWindingEnergyIsTheBridgeSquared (energy)
open RET.Convergence.TheFourPiIsTheEnergyOfTheTwoLegClosure (onTheDeck energy_of_winding)
open RET.Convergence.GranularAmbientViewAsPointing (transmit transmit_faithful)
open RET.Convergence.GCCSpectralCollapse (gccCollapse gccCollapse_fixed_iff_onLine)
open RET.Convergence.TheCouplingsAreTheDerivedEdges (DriveEdge loop_card cascadeSelf_injective)
open RET.Convergence.TheDeSitterConstantIsTheAmbientsOwnContent (universalK universalK_eq_12pi)
open RET.Convergence.TheForwardContentRunsDownTheRungs (forwardLambda forwardLambda_eq_quarter)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter (scaleAddress)
open RET.Philosophy.PriorityFromInitiality (Source Sink)
open RET.Foundations.GroundedRoutes.Correspondences.CalibrationPegInvariance (lambdaOfDepth dFromElectron)
open RET.Convergence.TheElectronReadDepth
  (planckMass electronMass electronGeneration lambda_from_electron_tight)

/-! ## §1 — the drives and the returns -/

/-- The **drives** of `T`: the couplings whose structural map runs from the ambient to `T`. -/
def drives (T : Vertex) : Finset EdgeLabel :=
  Finset.univ.filter (fun e => endpoints e = (Vertex.A, T))

/-- The **returns** from `T`: the mirror edges running from `T` into the ambient. -/
def returns (T : Vertex) : Finset EdgeLabel :=
  Finset.univ.filter (fun e => mirrorEndpoints e = (T, Vertex.A))

/-- **F — each view's drives are its granular coupling and its integration coupling.** -/
theorem drives_eq :
    drives Vertex.D = {EdgeLabel.sigma_D, EdgeLabel.I_D} ∧
    drives Vertex.B = {EdgeLabel.sigma_B, EdgeLabel.I_B} ∧
    drives Vertex.S = {EdgeLabel.sigma_S, EdgeLabel.I_S} := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **F — EACH VIEW IS DRIVEN TWICE.** -/
theorem drives_card (T : Vertex) (hT : T ≠ Vertex.A) : (drives T).card = 2 := by
  revert hT; cases T <;> decide

/-- **F — the two drives are one granular-ambient coupling and one integration coupling.** -/
theorem the_drives_are_granular_and_integration (T : Vertex) (hT : T ≠ Vertex.A) :
    ((drives T).filter (fun e => couplingToClass (bridge e) = CouplingClass.granularAmbient)).card = 1 ∧
    ((drives T).filter (fun e => couplingToClass (bridge e) = CouplingClass.integration)).card = 1 := by
  revert hT; cases T <;> decide

/-- **F (re-exported) — the derived drive edges number six, one per position and per value of the
index, and the two indexed iterates of the out-and-back are distinct maps.** -/
theorem the_drives_are_indexed_by_the_out_and_backs_iterates :
    Fintype.card DriveEdge = 6 ∧
    (∀ {α : Type} (L : RET.Convergence.SevenCouplingTower.TowerLevel),
      Function.Injective (RET.Convergence.TheCouplingsAreTheDerivedEdges.cascadeSelf
        (α := α) L)) :=
  ⟨loop_card.2.1, fun L => cascadeSelf_injective L⟩

/-- **F — the returns from a vertex are the mirror faces of its drives.** -/
theorem returns_eq_drives : ∀ T : Vertex, returns T = drives T := by decide

/-- **F — every coupling leaving the ambient is a drive into a view or the ambient's own loop.** -/
theorem out_of_the_ambient :
    ∀ e : EdgeLabel, (endpoints e).1 = Vertex.A →
      (∃ T ∈ views, e ∈ drives T) ∨ e = EdgeLabel.IRC_A := by
  decide

/-- The **passages** through `T`: a drive followed by a return face. -/
def passages (T : Vertex) : Finset (EdgeLabel × EdgeLabel) := drives T ×ˢ returns T

/-- **F — each view has four passages.** -/
theorem passages_card (T : Vertex) (hT : T ≠ Vertex.A) : (passages T).card = 4 := by
  revert hT; cases T <;> decide

/-- **F — two of them run along one coupling's own cycle and two mix the couplings.** -/
theorem own_and_mixed_passages (T : Vertex) (hT : T ≠ Vertex.A) :
    ((passages T).filter (fun p => p.1 = p.2)).card = 2 ∧
    ((passages T).filter (fun p => p.1 ≠ p.2)).card = 2 := by
  revert hT; cases T <;> decide

/-- **F — THE VIEWS HAVE TWELVE PASSAGES.** -/
theorem passages_total : ∑ T ∈ views, (passages T).card = 12 := by decide

/-! ## §2 — the two drives deliver one content at the weld -/

/-- **F — ON CONTENT AT THE WELD THE COLLAPSE AFTER THE SECTION DELIVERS WHAT THE SECTION DELIVERS**:
`gccCollapse (transmit s) = transmit s` when `s` has real part `½`. -/
theorem the_integration_delivers_what_the_section_delivers (s : ℂ) (hs : s.re = 1 / 2) :
    gccCollapse (transmit s) = transmit s := by
  rw [transmit_faithful]
  exact (gccCollapse_fixed_iff_onLine s).mpr hs

/-- **F — on every content `gccCollapse (transmit s)` has the frequency of `transmit s`.** -/
theorem the_integration_keeps_the_sections_frequency (s : ℂ) :
    (gccCollapse (transmit s)).im = (transmit s).im := rfl

/-! ## §3 — one position: the cross-compositions add -/

/-- **F — carries onto one position add.** -/
theorem atView_add (T : Vertex) (a b : ℝ) : atView T a + atView T b = atView T (a + b) := by
  cases T <;> refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;> simp [atView, carry, pureQ]

theorem atView_zero (T : Vertex) : atView T 0 = 0 := by
  cases T <;> refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;> simp [atView, carry, pureQ]

/-- **F — and so do finite families of carries.** -/
theorem atView_sum {ι : Type*} (T : Vertex) (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, atView T (f i) = atView T (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [atView_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, atView_add]

/-- **F — TWO CONTENTS ON ONE VIEW'S POSITION COMPOSE TO MINUS THEIR PRODUCT**: their
cross-compositions add rather than cancel. -/
theorem one_position_composes_to_minus_the_product (T : Vertex) (hT : T ≠ Vertex.A) (a b : ℝ) :
    atView T a * atView T b = (⟨⟨-(a * b), 0⟩, 0⟩ : CD (CD ℝ)) := by
  cases T with
  | A => exact absurd rfl hT
  | D =>
    refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
      simp only [atView, carry, pureQ, re_mul, im_mul, re_add, im_add, conj_CD, conjR, re_zero, im_zero,
        sub_eq_add_neg, re_neg, im_neg] <;> ring
  | B =>
    refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
      simp only [atView, carry, pureQ, re_mul, im_mul, re_add, im_add, conj_CD, conjR, re_zero, im_zero,
        sub_eq_add_neg, re_neg, im_neg] <;> ring
  | S =>
    refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
      simp only [atView, carry, pureQ, re_mul, im_mul, re_add, im_add, conj_CD, conjR, re_zero, im_zero,
        sub_eq_add_neg, re_neg, im_neg] <;> ring

/-- The content `c e` carried along every drive `e` onto its target's position. -/
noncomputable def carriedAlongDrives (c : EdgeLabel → ℝ) : CD (CD ℝ) :=
  ∑ T ∈ views, ∑ e ∈ drives T, atView T (c e)

/-- **F — it is the three views carrying their drive sums.** -/
theorem carriedAlongDrives_eq (c : EdgeLabel → ℝ) :
    carriedAlongDrives c = ambientCarry (fun T => ∑ e ∈ drives T, c e) := by
  unfold carriedAlongDrives
  simp_rw [atView_sum]
  rw [ambientCarry_eq_sum, views_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, add_assoc]

/-- The **content** of `c`: minus the real part of the self-composition of what the drives carry. -/
noncomputable def contentAlong (c : EdgeLabel → ℝ) : ℝ :=
  -(carriedAlongDrives c * carriedAlongDrives c).re.re

/-- **F — THE CONTENT IS THE SUM OVER THE VIEWS OF THE SQUARED DRIVE SUMS.** -/
theorem content_is_the_squared_drive_sums (c : EdgeLabel → ℝ) :
    contentAlong c = ∑ T ∈ views, (∑ e ∈ drives T, c e) ^ 2 := by
  unfold contentAlong
  rw [carriedAlongDrives_eq, ambient_self_composition_is_the_sum]

/-- **F — THE CONTENT IS THE SUM OVER THE PASSAGES** of the drive's content times the return's. -/
theorem content_is_the_sum_over_the_passages (c : EdgeLabel → ℝ) :
    contentAlong c = ∑ T ∈ views, ∑ p ∈ passages T, c p.1 * c p.2 := by
  rw [content_is_the_squared_drive_sums]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [passages, returns_eq_drives, Finset.sum_product, sq, Finset.sum_mul_sum]

/-! ## §4 — windings -/

/-- **F — under a winding reading the content of whole drive windings is
`π · ∑_T (∑_{e ∈ drives T} n e)²`.** -/
theorem content_of_drive_windings {μ : ℝ →+ ℝ} {R : ℝ → ℝ → ℝ} (h : WindingReading μ R)
    (n : EdgeLabel → ℤ) :
    contentAlong (fun e => onTheDeck μ (n e)) =
      π * ∑ T ∈ views, (∑ e ∈ drives T, (n e : ℝ)) ^ 2 := by
  rw [content_is_the_squared_drive_sums, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← map_sum (onTheDeck μ) n (drives T)]
  have hE := energy_of_winding h (∑ e ∈ drives T, n e)
  unfold energy at hE
  rw [hE]
  push_cast
  ring

/-- **F — the explicit form over the three views.** -/
theorem content_of_drive_windings_explicit {μ : ℝ →+ ℝ} {R : ℝ → ℝ → ℝ} (h : WindingReading μ R)
    (n : EdgeLabel → ℤ) :
    contentAlong (fun e => onTheDeck μ (n e)) =
      π * (((n .sigma_D : ℝ) + n .I_D) ^ 2 + ((n .sigma_B : ℝ) + n .I_B) ^ 2 +
        ((n .sigma_S : ℝ) + n .I_S) ^ 2) := by
  rw [content_of_drive_windings h, views_eq, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, drives_eq.1, drives_eq.2.1, drives_eq.2.2,
    Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  ring

/-- **F — WITH EVERY DRIVE CARRYING A POSITIVE WHOLE WINDING, THE LEAST CONTENT IS `12π`**, attained
at unit windings. -/
theorem isLeast_content_of_positive_drives {μ : ℝ →+ ℝ} {R : ℝ → ℝ → ℝ} (h : WindingReading μ R) :
    IsLeast {k : ℝ | ∃ n : EdgeLabel → ℤ, (∀ T ∈ views, ∀ e ∈ drives T, 1 ≤ n e) ∧
      k = contentAlong (fun e => onTheDeck μ (n e))} (12 * π) := by
  refine ⟨⟨fun _ => 1, fun _ _ _ _ => le_rfl, ?_⟩, ?_⟩
  · rw [content_of_drive_windings_explicit h]; norm_num; ring
  · rintro k ⟨n, hn, rfl⟩
    rw [content_of_drive_windings_explicit h]
    have h1 : (1 : ℝ) ≤ n .sigma_D := by exact_mod_cast hn .D (by decide) .sigma_D (by decide)
    have h2 : (1 : ℝ) ≤ n .I_D := by exact_mod_cast hn .D (by decide) .I_D (by decide)
    have h3 : (1 : ℝ) ≤ n .sigma_B := by exact_mod_cast hn .B (by decide) .sigma_B (by decide)
    have h4 : (1 : ℝ) ≤ n .I_B := by exact_mod_cast hn .B (by decide) .I_B (by decide)
    have h5 : (1 : ℝ) ≤ n .sigma_S := by exact_mod_cast hn .S (by decide) .sigma_S (by decide)
    have h6 : (1 : ℝ) ≤ n .I_S := by exact_mod_cast hn .S (by decide) .I_S (by decide)
    have hs : (12 : ℝ) ≤ ((n .sigma_D : ℝ) + n .I_D) ^ 2 + ((n .sigma_B : ℝ) + n .I_B) ^ 2 +
        ((n .sigma_S : ℝ) + n .I_S) ^ 2 := by nlinarith
    have hπ := Real.pi_pos
    nlinarith

/-- The **drives' content**: unit windings along every drive, under the reading `firstOrder π`. -/
noncomputable def drivesK : ℝ := contentAlong (fun _ => onTheDeck (firstOrder π) 1)

/-- **F — every winding reading gives `12π` at unit drive windings.** -/
theorem every_reading_gives_twelve_pi {μ : ℝ →+ ℝ} {R : ℝ → ℝ → ℝ} (h : WindingReading μ R) :
    contentAlong (fun _ => onTheDeck μ 1) = 12 * π := by
  have := content_of_drive_windings_explicit h (fun _ => 1)
  simp only at this
  rw [this]; norm_num; ring

/-- **F — THE DRIVES' CONTENT IS `12π`.** -/
theorem drivesK_eq : drivesK = 12 * π := every_reading_gives_twelve_pi a_winding_reading_exists

/-- **F — and every winding reading gives it.** -/
theorem every_reading_gives_drivesK {μ : ℝ →+ ℝ} {R : ℝ → ℝ → ℝ} (h : WindingReading μ R) :
    contentAlong (fun _ => onTheDeck μ 1) = drivesK := by
  rw [every_reading_gives_twelve_pi h, drivesK_eq]

/-- **F — at unit windings each view's content is `π` times its passage count.** -/
theorem unit_view_content_is_its_passages {μ : ℝ →+ ℝ} {R : ℝ → ℝ → ℝ} (h : WindingReading μ R)
    (T : Vertex) :
    (∑ _e ∈ drives T, onTheDeck μ 1) ^ 2 = π * ((passages T).card : ℝ) := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_pow, passages, Finset.card_product, returns_eq_drives]
  have hE := energy_of_winding h 1
  unfold energy at hE
  rw [hE]
  push_cast
  ring

/-- **F — four times the forward content.** -/
theorem drivesK_eq_four_forwardK : drivesK = 4 * forwardK := by
  rw [drivesK_eq, forwardK_eq]; ring

/-- **F — and `universalK`.** -/
theorem drivesK_eq_universalK : drivesK = universalK := by
  rw [drivesK_eq, universalK_eq_12pi]

/-- **F — the drives' own cycles, self-composed separately, total `6π` at unit windings.** -/
theorem separate_cycles_total {μ : ℝ →+ ℝ} {R : ℝ → ℝ → ℝ} (h : WindingReading μ R) :
    ∑ T ∈ views, ∑ _e ∈ drives T, -(atView T (onTheDeck μ 1) * atView T (onTheDeck μ 1)).re.re
      = 6 * π := by
  have hv : ∀ T ∈ views, ∑ _e ∈ drives T,
      -(atView T (onTheDeck μ 1) * atView T (onTheDeck μ 1)).re.re = 2 * π := by
    intro T hT
    have hTA := (mem_views_iff T).mp hT
    rw [Finset.sum_const, drives_card T hTA, view_self_composition T hTA]
    have hE := energy_of_winding h 1
    unfold energy at hE
    simp only [hE]
    push_cast
    ring
  rw [Finset.sum_congr rfl hv, Finset.sum_const, nsmul_eq_mul, viewCount_real]
  ring

/-! ## §5 — per cell, at the electron-read depth -/

/-- The drives' content over the depth-zero cell count times the ruler's reading at depth `d`. -/
noncomputable def drivesPerCell (d : ℝ) : ℝ :=
  drivesK / ((Fintype.card (Source.{0} → Sink.{0}) : ℝ) * scaleAddress d)

/-- **F — it is `lambdaOfDepth d`.** -/
theorem drivesPerCell_eq_lambdaOfDepth (d : ℝ) : drivesPerCell d = lambdaOfDepth d := by
  have h4 : drivesPerCell d = 4 * forwardLambda d := by
    unfold drivesPerCell forwardLambda
    rw [drivesK_eq_four_forwardK]
    ring
  rw [h4, forwardLambda_eq_quarter]
  ring

/-- **F — AT THE ELECTRON-READ DEPTH IT LIES IN `(3.05, 3.12) × 10⁻¹²²`.** -/
theorem drivesPerCell_at_the_electron_read_depth :
    3.05e-122 < drivesPerCell (dFromElectron planckMass electronMass electronGeneration) ∧
      drivesPerCell (dFromElectron planckMass electronMass electronGeneration) < 3.12e-122 := by
  rw [drivesPerCell_eq_lambdaOfDepth]
  exact lambda_from_electron_tight

/-! ## §6 — capstone -/

/-- **F (capstone) — the ambient's content is its drives composed with their returns.**
(i) Each view is driven by two couplings, one granular-ambient and one integration; the returns are their
mirror faces; every coupling leaving the ambient is a drive into a view or the ambient's loop; each view
has four passages and the views twelve.
(ii) On content at the weld `gccCollapse (transmit s) = transmit s`.
(iii) Two contents on one view's position compose to minus their product; the content of what the drives
carry is the sum over the views of the squared drive sums, and the sum over the passages of the drive's
content times the return's.
(iv) Under every winding reading, with every drive winding a positive whole number, the least content is
`12π`; `drivesK = 12π = 4 · forwardK = universalK`.
(v) Per cell it is `lambdaOfDepth`, in `(3.05, 3.12) × 10⁻¹²²` at the electron-read depth. -/
theorem the_ambients_content_is_its_drives_composed_with_their_returns :
    (∀ T : Vertex, T ≠ Vertex.A → (drives T).card = 2) ∧
    (∀ T : Vertex, T ≠ Vertex.A →
      ((drives T).filter (fun e => couplingToClass (bridge e) = CouplingClass.granularAmbient)).card
        = 1 ∧
      ((drives T).filter (fun e => couplingToClass (bridge e) = CouplingClass.integration)).card
        = 1) ∧
    (∀ T : Vertex, returns T = drives T) ∧
    (∀ e : EdgeLabel, (endpoints e).1 = Vertex.A →
      (∃ T ∈ views, e ∈ drives T) ∨ e = EdgeLabel.IRC_A) ∧
    ∑ T ∈ views, (passages T).card = 12 ∧
    (∀ s : ℂ, s.re = 1 / 2 → gccCollapse (transmit s) = transmit s) ∧
    (∀ T : Vertex, T ≠ Vertex.A → ∀ a b : ℝ,
      atView T a * atView T b = (⟨⟨-(a * b), 0⟩, 0⟩ : CD (CD ℝ))) ∧
    (∀ c : EdgeLabel → ℝ, contentAlong c = ∑ T ∈ views, (∑ e ∈ drives T, c e) ^ 2) ∧
    (∀ c : EdgeLabel → ℝ, contentAlong c = ∑ T ∈ views, ∑ p ∈ passages T, c p.1 * c p.2) ∧
    (∀ (μ : ℝ →+ ℝ) (R : ℝ → ℝ → ℝ), WindingReading μ R →
      IsLeast {k : ℝ | ∃ n : EdgeLabel → ℤ, (∀ T ∈ views, ∀ e ∈ drives T, 1 ≤ n e) ∧
        k = contentAlong (fun e => onTheDeck μ (n e))} (12 * π)) ∧
    drivesK = 12 * π ∧ drivesK = 4 * forwardK ∧ drivesK = universalK ∧
    (3.05e-122 < drivesPerCell (dFromElectron planckMass electronMass electronGeneration) ∧
      drivesPerCell (dFromElectron planckMass electronMass electronGeneration) < 3.12e-122) :=
  ⟨drives_card, the_drives_are_granular_and_integration, returns_eq_drives, out_of_the_ambient,
   passages_total, the_integration_delivers_what_the_section_delivers,
   one_position_composes_to_minus_the_product, content_is_the_squared_drive_sums,
   content_is_the_sum_over_the_passages, fun _ _ h => isLeast_content_of_positive_drives h,
   drivesK_eq, drivesK_eq_four_forwardK, drivesK_eq_universalK,
   drivesPerCell_at_the_electron_read_depth⟩

/-! ## Axiom footprint -/

#print axioms drives_eq
#print axioms drives_card
#print axioms the_drives_are_granular_and_integration
#print axioms the_drives_are_indexed_by_the_out_and_backs_iterates
#print axioms returns_eq_drives
#print axioms out_of_the_ambient
#print axioms passages_card
#print axioms own_and_mixed_passages
#print axioms passages_total
#print axioms the_integration_delivers_what_the_section_delivers
#print axioms the_integration_keeps_the_sections_frequency
#print axioms atView_add
#print axioms atView_zero
#print axioms atView_sum
#print axioms one_position_composes_to_minus_the_product
#print axioms carriedAlongDrives_eq
#print axioms content_is_the_squared_drive_sums
#print axioms content_is_the_sum_over_the_passages
#print axioms content_of_drive_windings
#print axioms content_of_drive_windings_explicit
#print axioms isLeast_content_of_positive_drives
#print axioms every_reading_gives_twelve_pi
#print axioms drivesK_eq
#print axioms every_reading_gives_drivesK
#print axioms unit_view_content_is_its_passages
#print axioms drivesK_eq_four_forwardK
#print axioms drivesK_eq_universalK
#print axioms separate_cycles_total
#print axioms drivesPerCell_eq_lambdaOfDepth
#print axioms drivesPerCell_at_the_electron_read_depth
#print axioms the_ambients_content_is_its_drives_composed_with_their_returns

end RET.Convergence.TheAmbientsContentIsItsDrivesComposedWithTheirReturns
