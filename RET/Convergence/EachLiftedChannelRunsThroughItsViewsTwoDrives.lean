/-
Copyright (c) 2026 RET program. GPL-3.0.

# EachLiftedChannelRunsThroughItsViewsTwoDrives — a passage through a vertex composes the unit content on
  its position with itself, to `−1` on a view and `+1` on the ambient, so the passages after which the
  composite returns to the unit number two on a view and one on the ambient; that count is the number of
  couplings running from the ambient to the vertex, the number of passages along one coupling's own
  cycle, and on a view the number of passages of the least cover closure, one carried by each drive;
  composing a `2 × 2` return with eigenvalue `λ` once per drive gives the rank-one shadow radius
  `|λ|^{2n}`, so the channel through a vertex with level radius `R` has length `n · log R` and factor
  `1 − R^{−n s}`; placing each level on the vertex it lands on, the product of these factors is the
  shipped flow `∏ (1 − r^{−2s})`, for every placement of the lifts on the views that keeps the base on
  the ambient, while one passage per vertex gives the four-level channel flow

## §1 — the passage composite and its closing count

`passageUnit T` is the real part of the unit content on `T`'s position composed with itself; the
composite is that real scalar (`passage_composite_is_real`), `+1` on the ambient and `−1` on a view
(`passageUnit_eq`). `closingPassages T := orderOf (passageUnit T)` is `1` on the ambient and `2` on a view
(`closingPassages_eq`), and `n` passages return the composite to the unit exactly when `closingPassages T`
divides `n` (`closes_exactly_after`).

## §2 — three counts, one number

The couplings running from the ambient to `A` are its own loop alone (`drives_ambient`), so the drive
count is `1` on the ambient and `2` on a view (`drives_card_eq`). The passages along one coupling's own
cycle number the drives (`own_passages_card`). Hence `closingPassages T = (drives T).card` at every vertex
(`closingPassages_eq_drives_card`). On a view this is the number of passages of the least cover closure,
onto which the two drives are carried bijectively, the granular coupling on the passage starting on the
first sheet and the integration coupling on the one starting on the other
(`TheTwoFourFoldRoutesAreOneCount.coverPassageOf_bijective`, `the_closing_passages_are_the_drives`); on
content at the weld the integration delivers what the section delivers
(`TheAmbientsContentIsItsDrivesComposedWithTheirReturns.the_integration_delivers_what_the_section_delivers`).
On the ambient the count is the half-turn's one passage
(`TheLiftsRegisterOnTheCoverAndTheBaseOnTheCircle.half_turn_closes_after_one_passage`).

## §3 — the composite return over the drives

For a complex `2 × 2` matrix with `M u = λ u`, `Mⁿ u = λⁿ u` (`pow_mulVec_eigen`) and the shadow of
`Mⁿ` on `u u*` is `|λ|^{2n} u u*` (`composite_return_shadow`). With `n = (drives T).card`: the composite
shadow radius is `R^n` for `R = |λ|²`, its log is `n · log R`, and `chan (R^n) s = 1 − R^{−n s}`
(`the_channel_through_the_drives`).

## §4 — the placed flow

`levelRadius` is `φ²` at the base, `ρ_η`, `ρ_ν`, `λ_L` at the three lifts; `vertexLevel` is the inverse of
`EachLiftIsAViewOfTheAmbient.liftView`. At the base and the first two lifts the level radius is the shadow
radius of the level's `2 × 2` return (`the_radii_are_the_shadow_radii`). `placedFlow s := ∏_T chan
(levelRadius (vertexLevel T) ^ (drives T).card) s` equals the shipped `couplingFlow s`
(`placedFlow_eq_couplingFlow`); every bijection of the vertices onto the levels sending `A` to the base
gives the same product (`every_placement_gives_the_flow`); with one passage per vertex the product is
`nativeFlow s` (`one_passage_each_is_the_native_flow`).

## §5 — the values

`placedFlow 1 ∈ (0.0931, 0.0938)`, at the weld `(1 + rungDepth)/2` it lies in `(0.0863, 0.0904)`, and the
one-passage product at `1` lies in `(0.0224442, 0.0224443)` (`the_values`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.EachLiftIsAViewOfTheAmbient
import RET.Convergence.TheTwoFourFoldRoutesAreOneCount
import RET.Convergence.TheHigherCoxeterReturnsAreShadowsOfTwoByTwoReturns
import RET.Convergence.TheWeldFlowIsBracketed
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.EachLiftedChannelRunsThroughItsViewsTwoDrives

open Matrix
open Complex (normSq)
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (CD re_mul im_mul)
open RET.Foundations.GroundedRoutes.Correspondences.HopfTowerWithAmbient (HopfTowerElement)
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex EdgeLabel)
open RET.Convergence.EachLiftIsAViewOfTheAmbient (liftView liftView_bijective)
open RET.Convergence.TheViewsContentsComposeOnTheirPositions
  (atView view_self_composition ambient_self_composition)
open RET.Convergence.TheAmbientsContentIsItsDrivesComposedWithTheirReturns
  (drives returns passages drives_card returns_eq_drives
   the_integration_delivers_what_the_section_delivers)
open RET.Convergence.TheTwoFourFoldRoutesAreOneCount (coverPassageOf coverPassageOf_bijective)
open RET.Convergence.TheFourPiIsTheEnergyOfTheTwoLegClosure
  (passagesInCoverClosure passagesInCoverClosure_eq_two closingLength coverClosingLength)
open RET.Convergence.TheHigherCoxeterReturnsAreShadowsOfTwoByTwoReturns
  (rank_one_shadow base_cover_modulus eta_cover_modulus nu_cover_modulus
   flowFactor_is_chan_of_the_square)
open RET.Convergence.TheUniformChannelFlowIsBracketed (chan chan_goldenSq goldenSq_gt_one)
open RET.Convergence.TheNativeChannelFlowIsBracketed (nativeFlow nativeFlow_one)
open RET.Convergence.TheGaussianLevelsCoxeterElementTurnsByTwoPlusRootThree (goldenSq)
open RET.Convergence.TheTwoPresentationsExchangeAtTheirMediator (weldFlow)
open RET.Convergence.TheWeldFlowIsBracketed (the_weld_flow_is_bracketed)
open RET.Convergence.TheHalvingTowersReadTheHalfTurnAndTheRung (rungDepth)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Convergence.GranularAmbientViewAsPointing (transmit)
open RET.Foundations.GroundedRoutes.Correspondences.UnisonScaleFlow
  (flowFactor couplingFlow flow_one_eq_frozen)
open RET.Foundations.GroundedRoutes.Correspondences.CouplingValueG1 (g_value)
open RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade
  (rhoEta rhoNu rhoEta_gt_one rhoNu_gt_one)
open RET.Foundations.GroundedRoutes.Correspondences.LehmerSystoleC2 (lambdaL lambdaL_gt_one)
open RET.Foundations.GroundedRoutes.Correspondences.ScaleBridgeMultiViewZeta (phi_gt_one)

local notation "φ" => RET.Convergence.GL2ZMobiusOrbits.phi

/-! ## §1 — the passage composite and its closing count -/

/-- The **passage composite** on `T`: the real part of the unit content on `T`'s position composed with
itself. -/
noncomputable def passageUnit (T : Vertex) : ℝ := (atView T 1 * atView T 1).re.re

/-- **F — the passage composite is `+1` on the ambient and `−1` on a view.** -/
theorem passageUnit_eq (T : Vertex) : passageUnit T = if T = Vertex.A then 1 else -1 := by
  unfold passageUnit
  by_cases hT : T = Vertex.A
  · subst hT; rw [ambient_self_composition, if_pos rfl]; norm_num
  · rw [view_self_composition T hT, if_neg hT]; norm_num

/-- **F — the passage composite is that real scalar.** -/
theorem passage_composite_is_real (T : Vertex) :
    atView T 1 * atView T 1 = (⟨⟨passageUnit T, 0⟩, 0⟩ : CD (CD ℝ)) := by
  rw [passageUnit_eq]
  by_cases hT : T = Vertex.A
  · subst hT; rw [ambient_self_composition, if_pos rfl]; norm_num
  · rw [view_self_composition T hT, if_neg hT]; norm_num

/-- The **closing count** of `T`: the least number of passages after which the composite is the unit. -/
noncomputable def closingPassages (T : Vertex) : ℕ := orderOf (passageUnit T)

/-- **F — THE CLOSING COUNT IS `1` ON THE AMBIENT AND `2` ON A VIEW.** -/
theorem closingPassages_eq (T : Vertex) : closingPassages T = if T = Vertex.A then 1 else 2 := by
  unfold closingPassages
  rw [passageUnit_eq]
  by_cases hT : T = Vertex.A
  · rw [if_pos hT, if_pos hT, orderOf_one]
  · rw [if_neg hT, if_neg hT]
    exact orderOf_eq_prime (p := 2) (by norm_num) (by norm_num)

/-- **F — `n` passages return the composite to the unit exactly when the closing count divides `n`.** -/
theorem closes_exactly_after (T : Vertex) (n : ℕ) :
    passageUnit T ^ n = 1 ↔ closingPassages T ∣ n :=
  orderOf_dvd_iff_pow_eq_one.symm

/-! ## §2 — three counts, one number -/

/-- **F — the only coupling running from the ambient to the ambient is its own loop.** -/
theorem drives_ambient : drives Vertex.A = {EdgeLabel.IRC_A} := by decide

/-- **F — THE DRIVE COUNT IS `1` ON THE AMBIENT AND `2` ON A VIEW.** -/
theorem drives_card_eq (T : Vertex) : (drives T).card = if T = Vertex.A then 1 else 2 := by
  cases T <;> decide

/-- **F — the passages along one coupling's own cycle number the drives.** -/
theorem own_passages_card :
    ∀ T : Vertex, ((passages T).filter (fun p => p.1 = p.2)).card = (drives T).card := by
  decide

/-- **F — THE CLOSING COUNT IS THE DRIVE COUNT, AT EVERY VERTEX.** -/
theorem closingPassages_eq_drives_card (T : Vertex) : closingPassages T = (drives T).card := by
  rw [closingPassages_eq, drives_card_eq]

/-- **F — ON A VIEW THE CLOSING PASSAGES ARE THE COVER CLOSURE'S PASSAGES, ONE CARRIED BY EACH
DRIVE.** -/
theorem the_closing_passages_are_the_drives (T : Vertex) (hT : T ≠ Vertex.A) :
    closingPassages T = passagesInCoverClosure ∧
    Function.Bijective (fun e : {e // e ∈ drives T} => coverPassageOf e.1) := by
  refine ⟨?_, coverPassageOf_bijective T hT⟩
  rw [closingPassages_eq, if_neg hT, passagesInCoverClosure_eq_two]

/-! ## §3 — the composite return over the drives -/

/-- **F — an eigenvector of `M` is one of `Mⁿ`, with eigenvalue `λⁿ`.** -/
theorem pow_mulVec_eigen (M : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → ℂ) (l : ℂ)
    (h : M *ᵥ u = l • u) (n : ℕ) : (M ^ n) *ᵥ u = l ^ n • u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
      mul_comm]

/-- **F — THE SHADOW OF THE COMPOSITE RETURN**: `Mⁿ (u u*) (Mⁿ)ᴴ = |λ|^{2n} (u u*)`. -/
theorem composite_return_shadow (M : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → ℂ) (l : ℂ)
    (h : M *ᵥ u = l • u) (n : ℕ) :
    M ^ n * vecMulVec u (star u) * (M ^ n)ᴴ = ((normSq l ^ n : ℝ) : ℂ) • vecMulVec u (star u) := by
  rw [rank_one_shadow (M ^ n) u (l ^ n) (pow_mulVec_eigen M u l h n), map_pow]

/-- **F — the channel at a power of a radius**: `chan (R^n) s = 1 − R^{−n s}` for `R > 0`. -/
theorem chan_pow (R s : ℝ) (hR : 0 < R) (n : ℕ) : chan (R ^ n) s = 1 - R ^ (-((n : ℝ) * s)) := by
  unfold chan
  rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
  ring_nf

/-- **F — THE CHANNEL THROUGH THE DRIVES.** For a `2 × 2` return with eigenvalue `λ`, `λ ≠ 0`, composed once
per drive into `T`: the composite's shadow radius is `|λ|²` to the closing count, its log is the closing
count times `log |λ|²`, and its channel is `1 − |λ|^{−2 n s}` with `n` the closing count. -/
theorem the_channel_through_the_drives (T : Vertex) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (u : Fin 2 → ℂ) (l : ℂ) (hl : l ≠ 0) (h : M *ᵥ u = l • u) (s : ℝ) :
    M ^ (drives T).card * vecMulVec u (star u) * (M ^ (drives T).card)ᴴ =
        ((normSq l ^ closingPassages T : ℝ) : ℂ) • vecMulVec u (star u) ∧
      Real.log (normSq l ^ closingPassages T) = (closingPassages T : ℝ) * Real.log (normSq l) ∧
      chan (normSq l ^ closingPassages T) s =
        1 - normSq l ^ (-((closingPassages T : ℝ) * s)) := by
  refine ⟨?_, Real.log_pow _ _, chan_pow _ _ (Complex.normSq_pos.mpr hl) _⟩
  rw [closingPassages_eq_drives_card]
  exact composite_return_shadow M u l h _

/-! ## §4 — the placed flow -/

/-- The radius of each level's return: `φ²` at the base, `ρ_η`, `ρ_ν`, `λ_L` at the lifts. -/
noncomputable def levelRadius : HopfTowerElement → ℝ
  | .iota => goldenSq
  | .eta => rhoEta
  | .nu => rhoNu
  | .sigma => lambdaL

/-- The level landing on each vertex. -/
def vertexLevel : Vertex → HopfTowerElement
  | .A => .iota
  | .D => .eta
  | .S => .nu
  | .B => .sigma

/-- **F — `vertexLevel` inverts the landing.** -/
theorem vertexLevel_inverts :
    (∀ T : Vertex, liftView (vertexLevel T) = T) ∧
    (∀ k : HopfTowerElement, vertexLevel (liftView k) = k) := by
  refine ⟨?_, ?_⟩ <;> decide

/-- The landing, as an equivalence from the vertices onto the levels. -/
def vertexLevelEquiv : Vertex ≃ HopfTowerElement where
  toFun := vertexLevel
  invFun := liftView
  left_inv := vertexLevel_inverts.1
  right_inv := vertexLevel_inverts.2

theorem levelRadius_pos : ∀ k : HopfTowerElement, 0 < levelRadius k := by
  intro k
  cases k
  · exact lt_trans one_pos goldenSq_gt_one
  · exact lt_trans one_pos rhoEta_gt_one
  · exact lt_trans one_pos rhoNu_gt_one
  · exact lt_trans one_pos lambdaL_gt_one

/-- **F — AT THE BASE AND THE FIRST TWO LIFTS THE LEVEL RADIUS IS THE SHADOW RADIUS** of the level's
`2 × 2` return: a root of modulus `> 1` of `λ² − λ − 1`, of `λ² − τλ + 1`, of `λ² − τλ − 1` (with
`τ² + τ + 1 = 0`) has `|λ|²` the radius at `A`, `D`, `S`. -/
theorem the_radii_are_the_shadow_radii :
    (∀ l : ℂ, l ^ 2 - l - 1 = 0 → 1 < normSq l → normSq l = levelRadius (vertexLevel .A)) ∧
    (∀ τ l : ℂ, τ ^ 2 + τ + 1 = 0 → l ^ 2 - τ * l + 1 = 0 → 1 < normSq l →
      normSq l = levelRadius (vertexLevel .D)) ∧
    (∀ τ l : ℂ, τ ^ 2 + τ + 1 = 0 → l ^ 2 - τ * l - 1 = 0 → 1 < normSq l →
      normSq l = levelRadius (vertexLevel .S)) := by
  refine ⟨fun l h hl => ?_, fun τ l hτ h hl => ?_, fun τ l hτ h hl => ?_⟩
  · rcases base_cover_modulus l h with h1 | h1
    · exact h1
    · exfalso
      have : goldenSq⁻¹ < 1 := inv_lt_one_of_one_lt₀ goldenSq_gt_one
      linarith
  · rcases eta_cover_modulus τ l hτ h with h1 | h1
    · exact h1
    · exfalso
      have : rhoEta⁻¹ < 1 := inv_lt_one_of_one_lt₀ rhoEta_gt_one
      linarith
  · rcases nu_cover_modulus τ l hτ h with h1 | h1
    · exact h1
    · exfalso
      have : rhoNu⁻¹ < 1 := inv_lt_one_of_one_lt₀ rhoNu_gt_one
      linarith

/-- The **placed flow**: each vertex's channel at its level's radius, closed once per drive. -/
noncomputable def placedFlow (s : ℝ) : ℝ :=
  ∏ T : Vertex, chan (levelRadius (vertexLevelEquiv T) ^ (drives T).card) s

theorem univ_vertex : (Finset.univ : Finset Vertex) = {Vertex.D, Vertex.B, Vertex.S, Vertex.A} := rfl

/-- **F — THE PLACED FLOW IS THE SHIPPED FLOW.** -/
theorem placedFlow_eq_couplingFlow (s : ℝ) : placedFlow s = couplingFlow s := by
  unfold placedFlow
  rw [univ_vertex, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  rw [show (drives Vertex.D).card = 2 by decide, show (drives Vertex.B).card = 2 by decide,
    show (drives Vertex.S).card = 2 by decide, show (drives Vertex.A).card = 1 by decide, pow_one]
  show chan (rhoEta ^ 2) s * (chan (lambdaL ^ 2) s * (chan (rhoNu ^ 2) s * chan goldenSq s)) = _
  rw [← flowFactor_is_chan_of_the_square _ _ (lt_trans one_pos rhoEta_gt_one),
    ← flowFactor_is_chan_of_the_square _ _ (lt_trans one_pos lambdaL_gt_one),
    ← flowFactor_is_chan_of_the_square _ _ (lt_trans one_pos rhoNu_gt_one), chan_goldenSq]
  unfold couplingFlow
  ring

/-- A level's channel closed once at the base and twice at a lift. -/
noncomputable def levelChannel (s : ℝ) (k : HopfTowerElement) : ℝ :=
  chan (levelRadius k ^ (if k = .iota then 1 else 2)) s

theorem placement_pointwise (f : Vertex ≃ HopfTowerElement) (hf : f Vertex.A = .iota) (s : ℝ)
    (T : Vertex) : chan (levelRadius (f T) ^ (drives T).card) s = levelChannel s (f T) := by
  unfold levelChannel
  rw [drives_card_eq]
  congr 2
  by_cases hT : T = Vertex.A
  · rw [if_pos hT, if_pos (by rw [hT, hf])]
  · rw [if_neg hT, if_neg]
    intro h
    exact hT (f.injective (h.trans hf.symm))

/-- **F — EVERY PLACEMENT KEEPING THE BASE ON THE AMBIENT GIVES THE SHIPPED FLOW**: for every bijection
of the vertices onto the levels sending `A` to the base, the product of the channels closed once per
drive is `couplingFlow`. -/
theorem every_placement_gives_the_flow (f : Vertex ≃ HopfTowerElement) (hf : f Vertex.A = .iota)
    (s : ℝ) : ∏ T : Vertex, chan (levelRadius (f T) ^ (drives T).card) s = couplingFlow s := by
  have h1 : ∏ T : Vertex, chan (levelRadius (f T) ^ (drives T).card) s =
      ∏ k : HopfTowerElement, levelChannel s k := by
    rw [Finset.prod_congr rfl (fun T _ => placement_pointwise f hf s T)]
    exact Equiv.prod_comp f (levelChannel s)
  have h2 : ∏ T : Vertex, chan (levelRadius (vertexLevelEquiv T) ^ (drives T).card) s =
      ∏ k : HopfTowerElement, levelChannel s k := by
    rw [Finset.prod_congr rfl (fun T _ => placement_pointwise vertexLevelEquiv rfl s T)]
    exact Equiv.prod_comp vertexLevelEquiv (levelChannel s)
  rw [h1, ← h2]
  exact placedFlow_eq_couplingFlow s

/-- **F — ONE PASSAGE PER VERTEX GIVES THE FOUR-LEVEL CHANNEL FLOW.** -/
theorem one_passage_each_is_the_native_flow (s : ℝ) :
    ∏ T : Vertex, chan (levelRadius (vertexLevelEquiv T)) s = nativeFlow s := by
  rw [univ_vertex, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  show chan rhoEta s * (chan lambdaL s * (chan rhoNu s * chan goldenSq s)) = _
  unfold nativeFlow
  ring

/-! ## §5 — the values -/

/-- **F — the values**: the placed flow at `1` lies in `(0.0931, 0.0938)`, at the weld
`(1 + rungDepth)/2` in `(0.0863, 0.0904)`; the one-passage product at `1` lies in
`(0.0224442, 0.0224443)`. -/
theorem the_values :
    ((0.0931 : ℝ) < placedFlow 1 ∧ placedFlow 1 < 0.0938) ∧
    ((0.0863 : ℝ) < placedFlow ((1 + rungDepth) / 2) ∧ placedFlow ((1 + rungDepth) / 2) < 0.0904) ∧
    ((0.0224442 : ℝ) < ∏ T : Vertex, chan (levelRadius (vertexLevelEquiv T)) 1 ∧
      ∏ T : Vertex, chan (levelRadius (vertexLevelEquiv T)) 1 < 0.0224443) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [placedFlow_eq_couplingFlow, flow_one_eq_frozen]; exact g_value
  · rw [placedFlow_eq_couplingFlow]; exact the_weld_flow_is_bracketed
  · rw [one_passage_each_is_the_native_flow]; exact nativeFlow_one

/-! ## §6 — capstone -/

/-- **F (capstone) — each lifted channel runs through its view's two drives.**
(i) The passage composite on a position is the real scalar `+1` on the ambient and `−1` on a view; the
least number of passages returning it to the unit is `1` on the ambient and `2` on a view, and `n`
passages return it exactly when that count divides `n`.
(ii) That count is the number of couplings from the ambient to the vertex — the ambient's own loop alone
at `A` — and the number of passages along one coupling's own cycle; on a view it is the number of
passages of the least cover closure, onto which the two drives are carried bijectively; on content at the
weld the integration delivers what the section delivers; the half-turn returns after one passage.
(iii) A `2 × 2` return with eigenvalue `λ ≠ 0`, composed once per drive, has shadow `|λ|²` to the closing
count, log the closing count times `log |λ|²`, and channel `1 − |λ|^{−2 n s}`.
(iv) At `A`, `D`, `S` the level radius is the shadow radius of the level's `2 × 2` return; the placed
flow is `couplingFlow`, for every placement of the levels keeping the base on the ambient; one passage
per vertex gives `nativeFlow`.
(v) The placed flow lies in `(0.0931, 0.0938)` at `1` and in `(0.0863, 0.0904)` at the weld. -/
theorem each_lifted_channel_runs_through_its_views_two_drives :
    (∀ T : Vertex, atView T 1 * atView T 1 = (⟨⟨passageUnit T, 0⟩, 0⟩ : CD (CD ℝ)) ∧
      passageUnit T = (if T = Vertex.A then 1 else -1)) ∧
    (∀ T : Vertex, closingPassages T = if T = Vertex.A then 1 else 2) ∧
    (∀ (T : Vertex) (n : ℕ), passageUnit T ^ n = 1 ↔ closingPassages T ∣ n) ∧
    drives Vertex.A = {EdgeLabel.IRC_A} ∧
    (∀ T : Vertex, closingPassages T = (drives T).card) ∧
    (∀ T : Vertex, ((passages T).filter (fun p => p.1 = p.2)).card = (drives T).card) ∧
    (∀ T : Vertex, T ≠ Vertex.A → closingPassages T = passagesInCoverClosure ∧
      Function.Bijective (fun e : {e // e ∈ drives T} => coverPassageOf e.1)) ∧
    (∀ s : ℂ, s.re = 1 / 2 → gccCollapse (transmit s) = transmit s) ∧
    (addOrderOf RET.Convergence.PhaseCircleDoubleCoverSqrt.half = closingLength ∧
      RET.Convergence.ThePassageCountIsTheReturnCount.depth closingLength = 1) ∧
    (∀ (T : Vertex) (M : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → ℂ) (l : ℂ), l ≠ 0 →
      M *ᵥ u = l • u → ∀ s : ℝ,
      M ^ (drives T).card * vecMulVec u (star u) * (M ^ (drives T).card)ᴴ =
          ((normSq l ^ closingPassages T : ℝ) : ℂ) • vecMulVec u (star u) ∧
        Real.log (normSq l ^ closingPassages T) = (closingPassages T : ℝ) * Real.log (normSq l) ∧
        chan (normSq l ^ closingPassages T) s =
          1 - normSq l ^ (-((closingPassages T : ℝ) * s))) ∧
    ((∀ l : ℂ, l ^ 2 - l - 1 = 0 → 1 < normSq l → normSq l = levelRadius (vertexLevel .A)) ∧
      (∀ τ l : ℂ, τ ^ 2 + τ + 1 = 0 → l ^ 2 - τ * l + 1 = 0 → 1 < normSq l →
        normSq l = levelRadius (vertexLevel .D)) ∧
      (∀ τ l : ℂ, τ ^ 2 + τ + 1 = 0 → l ^ 2 - τ * l - 1 = 0 → 1 < normSq l →
        normSq l = levelRadius (vertexLevel .S))) ∧
    (∀ s : ℝ, placedFlow s = couplingFlow s) ∧
    (∀ (f : Vertex ≃ HopfTowerElement), f Vertex.A = .iota → ∀ s : ℝ,
      ∏ T : Vertex, chan (levelRadius (f T) ^ (drives T).card) s = couplingFlow s) ∧
    (∀ s : ℝ, ∏ T : Vertex, chan (levelRadius (vertexLevelEquiv T)) s = nativeFlow s) ∧
    ((0.0931 : ℝ) < placedFlow 1 ∧ placedFlow 1 < 0.0938) ∧
    ((0.0863 : ℝ) < placedFlow ((1 + rungDepth) / 2) ∧
      placedFlow ((1 + rungDepth) / 2) < 0.0904) :=
  ⟨fun T => ⟨passage_composite_is_real T, passageUnit_eq T⟩, closingPassages_eq,
   closes_exactly_after, drives_ambient, closingPassages_eq_drives_card, own_passages_card,
   the_closing_passages_are_the_drives, the_integration_delivers_what_the_section_delivers,
   ⟨RET.Convergence.TheLiftsRegisterOnTheCoverAndTheBaseOnTheCircle.half_turn_closes_after_one_passage.2.1,
    RET.Convergence.TheLiftsRegisterOnTheCoverAndTheBaseOnTheCircle.half_turn_closes_after_one_passage.2.2⟩,
   fun T M u l hl h s => the_channel_through_the_drives T M u l hl h s,
   the_radii_are_the_shadow_radii, placedFlow_eq_couplingFlow,
   fun f hf s => every_placement_gives_the_flow f hf s, one_passage_each_is_the_native_flow,
   the_values.1, the_values.2.1⟩

/-! ## Axiom footprint -/

#print axioms passageUnit_eq
#print axioms passage_composite_is_real
#print axioms closingPassages_eq
#print axioms closes_exactly_after
#print axioms drives_ambient
#print axioms drives_card_eq
#print axioms own_passages_card
#print axioms closingPassages_eq_drives_card
#print axioms the_closing_passages_are_the_drives
#print axioms pow_mulVec_eigen
#print axioms composite_return_shadow
#print axioms chan_pow
#print axioms the_channel_through_the_drives
#print axioms vertexLevel_inverts
#print axioms levelRadius_pos
#print axioms the_radii_are_the_shadow_radii
#print axioms placedFlow_eq_couplingFlow
#print axioms placement_pointwise
#print axioms every_placement_gives_the_flow
#print axioms one_passage_each_is_the_native_flow
#print axioms the_values
#print axioms each_lifted_channel_runs_through_its_views_two_drives

end RET.Convergence.EachLiftedChannelRunsThroughItsViewsTwoDrives
