/-
Copyright (c) 2026 RET program. GPL-3.0.

# EachCouplingActsOnItsPredecessorsOutput — `gccCollapse` welds the arrow's two ends; the leg exchange
  fixes the carried content `carryContent s` exactly when `gccCollapse` fixes `s`, and
  `reconcileLegs` of it is `carryContent (gccCollapse s)`; on `ℂ`, `transmit` agrees with
  `gccCollapse` exactly on `Set.range gccCollapse` and `reconcile zUnifier` fixes exactly
  `Reconciled`, which is exactly where `reconcileLegs` fixes the carried content; `host T` loses
  nothing there;
  `ambientCarry` is the sum of the hosted contents; and `theReturn` sends the whole-pitch windings of
  `ambientCarry` to `0` on `IsometricRegister` while `readAt` keeps each non-zero one non-zero

Each section after the first states its map together with a map of an earlier section. The
carry and phase have two presentations here: on the positions (`carryContent`, `reconcileLegs`)
and on `ℂ` (`transmit`, `reconcile zUnifier`). The carry relates them
(`TheCarryIsSplitAtTheCollapsesWeld`), and `Reconciled` content is exactly the content whose carried
content `reconcileLegs` fixes; `host` is stated on both.

## `gccCollapse` on the arrow's ends

The source's degree is `0` and the sink's `1` (`MinimalityIsTheArrowsTwoEnds`). `gccCollapse` sends both
to one point, and the real part of every value of `gccCollapse` is the ends' half-sum
(`the_collapse_welds_the_arrows_ends`).

## The carry on `gccCollapse`'s weld, on the positions

`TheCarryIsSplitAtTheCollapsesWeld`: `legExchange` is defined as the exchange of the contents at the
positions of `D` and `S`, and proved there to be the trinary's exchange `D ↔ S` acting on the positions.
`carryContent s` is defined there as `systole * s.re` at `D`, `systole * s.im` at `B`, and
`systole * (1 - s.re)` at `S`. For every `s`, `legExchange (carryContent s) = carryContent s`
exactly when `gccCollapse s = s` (`the_carry_is_symmetric_iff_the_collapse_fixes`). `reconcileLegs`
is defined as the mean of the `D` and `S` contents; for every `s`,
`reconcileLegs (carryContent s) = carryContent (gccCollapse s)`
(`phase_after_the_carry_is_the_carry_after_the_collapse`). These two are the propositions of the
edges `gcc → granular` and `gcc → phase`, `granular → phase` of `CanonicalCouplingOrder.Prec`
(`the_carry_on_the_positions`).

## `transmit` on `gccCollapse`'s weld, on `ℂ`

`transmit s` is `gccCollapse s` plus the radial displacement `radialDisp s` measured from the weld
(`the_carry_is_the_collapse_plus_the_radial`). The set where `gccCollapse` and `transmit` agree is
exactly `Set.range gccCollapse` (`the_carry_agrees_with_the_collapse_exactly_on_its_image`), and it is
not `Set.range transmit` (`the_agreement_is_not_the_carrys_image`).

## `reconcile zUnifier` on the pair, on `ℂ`

`Reconciled s` is **defined** as `gccCollapse s = transmit s`. `reconcile zUnifier` fixes `s` exactly
when `Reconciled s` (`phase_fixes_exactly_the_agreement`), and two `Reconciled` contents are equal
exactly when their imaginary parts are (`reconciled_content_is_its_isometric_coordinate`). `Reconciled s`
holds exactly when `reconcileLegs` fixes `carryContent s`
(`reconciled_iff_its_carry_is_fixed_by_phase`).

## `host` on `Reconciled` content

`host T s` is **defined** as `atView T s.im`: the imaginary part of `s` carried on the position of `T`.
For `T ≠ A`, `atView T` is injective (`atView_injective`), so `host T` identifies no two `Reconciled`
contents (`hosting_loses_nothing_on_reconciled_content`), so it identifies no two contents whose carried
contents `reconcileLegs` fixes (`hosting_loses_nothing_where_phase_fixes_the_carry`, the proposition
of the edge `phase → internal`); off `Reconciled` it identifies `0` and `1`
(`hosting_identifies_off_the_reconciled_content`).

## `ambientCarry` on the hosted contents

`ambientCarry` of the three imaginary parts is the sum of the three hosted contents
(`intermixing_composes_the_hosted_contents`), and its self-composition lies on the ambient's position,
at minus the sum of the squares (`the_intermixed_content_self_composes_on_the_ambients_position`).

## `theReturn` on `ambientCarry`

`readAt x T` (`TheViewsContentsComposeOnTheirPositions`) is defined as the coordinate of `x` in the slot
`atView T` occupies; it recovers what `atView` and `ambientCarry` carried (`readAt_atView`,
`readAt_ambientCarry`). `theReturn x T` is
`readAt x T` taken in `IsometricRegister = AddCircle pitch`. On `ambientCarry` of whole-pitch windings
it is `0` at every view (`the_return_closes_the_intermixed_content`), while `readAt` of the same content
is non-zero at every view whose winding is non-zero
(`the_intermixed_windings_are_visible_on_the_cover`).

Two further facts, not used by the proofs above: a whole multiple of `pitch` is `0` in `IsometricRegister`
(`whole_pitch_multiples_are_zero_on_the_isometric_register`), and `gccCollapse` fixes the point
`⟨½, n · pitch⟩` (`gccCollapse_fixes_the_weld_point_at_height_n_mul_pitch`; it fixes every point with
real part `½`).

The legs (`TheTwoLegsAreTheMinimalBinary`): the one leg departing from where the forward leg arrives is
the return leg, and no leg departs from where the return leg arrives
(`the_return_follows_the_forward_leg`). With `the_return_closes_the_intermixed_content` and
`the_intermixed_windings_are_visible_on_the_cover` this is
`the_return_follows_the_forward_leg_and_closes_the_intermixed_content`. Its last three conjuncts say:
`theReturn` sends whole-pitch windings of `ambientCarry` to `0`; `readAt` reads those windings as non-zero
where they are non-zero; and `theReturn` is `readAt` taken in `IsometricRegister` (its definition).

`ReturnGround R` is **defined** as that proposition with a map `R` in place of `theReturn`;
`ReturnGround theReturn` holds (`theReturn_satisfies_the_return_ground`), and the constantly-zero map does
not satisfy it (`the_zero_map_fails_the_return_ground`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.MirrorFaceReconciliation
import RET.Convergence.GranularAmbientViewAsPointing
import RET.Convergence.TheViewsContentsComposeOnTheirPositions
import RET.Convergence.TheReturnClosesTheIsometricRegister
import RET.Convergence.TheCarryIsSplitAtTheCollapsesWeld
import RET.Philosophy.TheTwoLegsAreTheMinimalBinary
import RET.Philosophy.MinimalityIsTheArrowsTwoEnds
import Mathlib

namespace RET.Convergence.EachCouplingActsOnItsPredecessorsOutput

open Complex
open RET.Philosophy.PriorityFromInitiality (Source Sink)
open RET.Philosophy.MinimalityIsTheArrowsTwoEnds (source_degree sink_degree)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)
open RET.Convergence.GCCSpectralCollapse (gccCollapse gccCollapse_fixed_iff_onLine)
open RET.Convergence.GranularAmbientViewAsPointing (transmit transmit_faithful radialDisp
  collapse_eq_transmit_iff_onLine)
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier)
open RET.Convergence.MirrorFaceReconciliation
  (reconcile mirror_closedLocus_onLine reconcile_FE_eq_gccCollapse)
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (CD)
open RET.Convergence.TheViewsContentsComposeOnTheirPositions
  (atView ambientCarry ambientCarry_eq_sum readAt readAt_atView readAt_ambientCarry)
open RET.Convergence.ThePositionsAreTheAnticommutingUnits (pureQ square_is_minus_the_norm conjR)
open RET.Convergence.TheGranularCouplingCarriesTheLegsOnTheirPositions (carry carry_injective)
open RET.Convergence.TheCarryIsSplitAtTheCollapsesWeld
  (legExchange reconcileLegs carryContent carryContent_injective
   the_carry_is_symmetric_iff_the_collapse_fixes
   phase_after_the_carry_is_the_carry_after_the_collapse)
open RET.Convergence.TheReturnClosesTheIsometricRegister (IsometricRegister)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch pitch_pos)

/-! ## §1 — `gccCollapse` on the arrow's ends -/

/-- **F — `gccCollapse` sends the source's degree and the sink's degree to one point, and the real
part of each of its values is the two degrees' half-sum.** -/
theorem the_collapse_welds_the_arrows_ends :
    gccCollapse ((Fintype.card Source.{0} : ℝ) : ℂ) = gccCollapse ((Fintype.card Sink.{0} : ℝ) : ℂ) ∧
    ∀ s : ℂ, (gccCollapse s).re = ((Fintype.card Source.{0} : ℝ) + (Fintype.card Sink.{0} : ℝ)) / 2 := by
  rw [source_degree, sink_degree]
  refine ⟨Complex.ext (by simp [gccCollapse]) (by simp [gccCollapse]), fun s => ?_⟩
  simp [gccCollapse]

/-! ## §2 — the carry on `gccCollapse`'s weld, on the positions -/

/-- **F — the carry on the positions.** For every `s`: `legExchange` fixes `carryContent s` exactly
when `gccCollapse s = s`, and `reconcileLegs (carryContent s) = carryContent (gccCollapse s)`
(`TheCarryIsSplitAtTheCollapsesWeld`). -/
theorem the_carry_on_the_positions :
    (∀ s : ℂ, legExchange (carryContent s) = carryContent s ↔ gccCollapse s = s) ∧
    (∀ s : ℂ, reconcileLegs (carryContent s) = carryContent (gccCollapse s)) :=
  ⟨the_carry_is_symmetric_iff_the_collapse_fixes,
   phase_after_the_carry_is_the_carry_after_the_collapse⟩

/-! ## §2b — `transmit` on `gccCollapse`'s weld, on `ℂ` -/

/-- **F — `transmit s` is `gccCollapse s` plus `radialDisp s`, the displacement from the weld.** -/
theorem the_carry_is_the_collapse_plus_the_radial (s : ℂ) :
    transmit s = gccCollapse s + ((radialDisp s : ℝ) : ℂ) := by
  rw [transmit_faithful]
  apply Complex.ext <;> simp [gccCollapse, radialDisp]

/-- **F — `transmit` agrees with `gccCollapse` exactly on `Set.range gccCollapse`.** -/
theorem the_carry_agrees_with_the_collapse_exactly_on_its_image :
    {s : ℂ | gccCollapse s = transmit s} = Set.range gccCollapse := by
  ext s
  simp only [Set.mem_setOf_eq, Set.mem_range]
  rw [collapse_eq_transmit_iff_onLine]
  constructor
  · intro h; exact ⟨s, (gccCollapse_fixed_iff_onLine s).mpr h⟩
  · rintro ⟨t, rfl⟩; rfl

/-- **F — and that set is not `Set.range transmit`**: `0` is a value of `transmit` at which the two
disagree. -/
theorem the_agreement_is_not_the_carrys_image :
    {s : ℂ | gccCollapse s = transmit s} ≠ Set.range transmit := by
  intro h
  have h0 : (0 : ℂ) ∈ Set.range transmit := ⟨0, transmit_faithful 0⟩
  rw [← h, Set.mem_setOf_eq, collapse_eq_transmit_iff_onLine] at h0
  norm_num at h0

/-! ## §3 — `reconcile zUnifier` on the pair (`gccCollapse`, `transmit`), on `ℂ` -/

/-- **Definition.** `Reconciled s` is `gccCollapse s = transmit s`: the content on which the two maps
agree. -/
def Reconciled (s : ℂ) : Prop := gccCollapse s = transmit s

/-- **F — `reconcile zUnifier` fixes `s` exactly when `Reconciled s`.** -/
theorem phase_fixes_exactly_the_agreement (s : ℂ) :
    reconcile zUnifier s = s ↔ Reconciled s := by
  rw [mirror_closedLocus_onLine, Reconciled, collapse_eq_transmit_iff_onLine]

/-- **F — `Reconciled s` exactly when `reconcileLegs` fixes the carried content of `s`**:
`Reconciled s ↔ reconcileLegs (carryContent s) = carryContent s`. -/
theorem reconciled_iff_its_carry_is_fixed_by_phase (s : ℂ) :
    Reconciled s ↔ reconcileLegs (carryContent s) = carryContent s := by
  rw [phase_after_the_carry_is_the_carry_after_the_collapse, carryContent_injective.eq_iff,
    gccCollapse_fixed_iff_onLine, Reconciled, collapse_eq_transmit_iff_onLine]

/-- **F — two `Reconciled` contents are equal exactly when their imaginary parts are.** -/
theorem reconciled_content_is_its_isometric_coordinate {s t : ℂ}
    (hs : Reconciled s) (ht : Reconciled t) : s = t ↔ s.im = t.im := by
  unfold Reconciled at hs ht
  rw [collapse_eq_transmit_iff_onLine] at hs ht
  constructor
  · rintro rfl; rfl
  · intro h; exact Complex.ext (by rw [hs, ht]) h

/-! ## §4 — `host` on `Reconciled` content -/

/-- **Definition.** `host T s` is `atView T s.im`: the imaginary part of `s` carried on the position
of `T`. -/
noncomputable def host (T : Vertex) (s : ℂ) : CD (CD ℝ) := atView T s.im

/-- **F — on a view, `atView T` is injective.** -/
theorem atView_injective (T : Vertex) (hT : T ≠ Vertex.A) : Function.Injective (atView T) := by
  intro a b h
  cases T with
  | A => exact absurd rfl hT
  | D => exact (carry_injective h).1
  | B => exact (carry_injective h).2.1
  | S => exact (carry_injective h).2.2

/-- **F — on a view, `host T` identifies no two `Reconciled` contents.** -/
theorem hosting_loses_nothing_on_reconciled_content (T : Vertex) (hT : T ≠ Vertex.A) {s t : ℂ}
    (hs : Reconciled s) (ht : Reconciled t) (h : host T s = host T t) : s = t :=
  (reconciled_content_is_its_isometric_coordinate hs ht).mpr (atView_injective T hT h)

/-- **F — phase → internal, on the positions: on a view, `host T` identifies no two contents whose
carried contents `reconcileLegs` fixes.** -/
theorem hosting_loses_nothing_where_phase_fixes_the_carry (T : Vertex) (hT : T ≠ Vertex.A) {s t : ℂ}
    (hs : reconcileLegs (carryContent s) = carryContent s)
    (ht : reconcileLegs (carryContent t) = carryContent t) (h : host T s = host T t) : s = t :=
  hosting_loses_nothing_on_reconciled_content T hT ((reconciled_iff_its_carry_is_fixed_by_phase s).mpr hs)
    ((reconciled_iff_its_carry_is_fixed_by_phase t).mpr ht) h

/-- **F — off `Reconciled` content, `host T` identifies `0` and `1`**, and `0` is not `Reconciled`. -/
theorem hosting_identifies_off_the_reconciled_content (T : Vertex) :
    host T 0 = host T 1 ∧ (0 : ℂ) ≠ 1 ∧ ¬ Reconciled 0 := by
  refine ⟨by simp [host], zero_ne_one, ?_⟩
  unfold Reconciled; rw [collapse_eq_transmit_iff_onLine]; norm_num

/-! ## §5 — `ambientCarry` on the hosted contents -/

/-- **F — `ambientCarry` of the three imaginary parts is the sum of the three hosted contents.** -/
theorem intermixing_composes_the_hosted_contents (s : Vertex → ℂ) :
    ambientCarry (fun T => (s T).im) =
      host Vertex.D (s Vertex.D) + host Vertex.B (s Vertex.B) + host Vertex.S (s Vertex.S) :=
  ambientCarry_eq_sum _

/-- **F — the self-composition of `ambientCarry c` is `atView A` of minus the sum of the three
squares.** -/
theorem the_intermixed_content_self_composes_on_the_ambients_position (c : Vertex → ℝ) :
    ambientCarry c * ambientCarry c =
      atView Vertex.A (-(c Vertex.D ^ 2 + c Vertex.B ^ 2 + c Vertex.S ^ 2)) := by
  show pureQ (c .D) (c .S) (c .B) * pureQ (c .D) (c .S) (c .B) = _
  rw [square_is_minus_the_norm conjR]
  show (⟨⟨_, 0⟩, 0⟩ : CD (CD ℝ)) = ⟨⟨_, 0⟩, 0⟩
  congr 2; ring

/-! ## §6 — `theReturn` on `ambientCarry` -/

/-- **F — a whole multiple of `pitch` is `0` in `IsometricRegister`.** -/
theorem whole_pitch_multiples_are_zero_on_the_isometric_register (n : Vertex → ℤ) (T : Vertex) :
    (((n T : ℝ) * pitch : ℝ) : IsometricRegister) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨n T, by simp [zsmul_eq_mul]⟩

/-- **F — `gccCollapse` fixes the point `⟨½, n · pitch⟩`.** (It fixes every point with real part `½`;
this is that fact at height `n · pitch`.) -/
theorem gccCollapse_fixes_the_weld_point_at_height_n_mul_pitch (n : ℤ) :
    gccCollapse ⟨1 / 2, (n : ℝ) * pitch⟩ = ⟨1 / 2, (n : ℝ) * pitch⟩ := rfl

/-- **F — the one leg departing from where the forward leg arrives is the return leg, and no leg
departs from where the return leg arrives.** -/
theorem the_return_follows_the_forward_leg :
    (∀ l : Leg, l.departure = Leg.forward.arrival ↔ l = .back) ∧
    (∀ l : Leg, l.departure ≠ Leg.back.arrival) :=
  ⟨RET.Philosophy.TheTwoLegsAreTheMinimalBinary.the_leg_after_the_forward_leg,
   RET.Philosophy.TheTwoLegsAreTheMinimalBinary.nothing_departs_from_the_sink⟩

/-- **Definition.** `theReturn x T` is `readAt x T` taken in `IsometricRegister`. -/
noncomputable def theReturn (x : CD (CD ℝ)) (T : Vertex) : IsometricRegister :=
  (readAt x T : IsometricRegister)

/-- **F — `theReturn` of `ambientCarry` of whole-pitch windings is `0` at every view.** -/
theorem the_return_closes_the_intermixed_content (n : Vertex → ℤ) (T : Vertex) (hT : T ≠ Vertex.A) :
    theReturn (ambientCarry (fun U => (n U : ℝ) * pitch)) T = 0 := by
  unfold theReturn
  rw [readAt_ambientCarry _ T hT, AddCircle.coe_eq_zero_iff]
  exact ⟨n T, by simp [zsmul_eq_mul]⟩

/-- **F — while `readAt` of the same content is non-zero at every view whose winding is non-zero.** -/
theorem the_intermixed_windings_are_visible_on_the_cover (n : Vertex → ℤ) (T : Vertex)
    (hT : T ≠ Vertex.A) (hn : n T ≠ 0) :
    readAt (ambientCarry (fun U => (n U : ℝ) * pitch)) T ≠ 0 := by
  rw [readAt_ambientCarry _ T hT]
  exact mul_ne_zero (by exact_mod_cast hn) pitch_pos.ne'

/-- **F — the legs' succession, `the_return_closes_the_intermixed_content`,
`the_intermixed_windings_are_visible_on_the_cover`, and `theReturn` is `readAt` taken in
`IsometricRegister`**: `theReturn` sends to `0` the whole-pitch windings of `ambientCarry` at every view,
`readAt` reads each non-zero one as non-zero, and `theReturn x T = ↑(readAt x T)`. -/
theorem the_return_follows_the_forward_leg_and_closes_the_intermixed_content :
    (∀ l : Leg, l.departure = Leg.forward.arrival ↔ l = .back) ∧
    (∀ l : Leg, l.departure ≠ Leg.back.arrival) ∧
    (∀ (n : Vertex → ℤ) (T : Vertex), T ≠ Vertex.A →
      theReturn (ambientCarry (fun U => (n U : ℝ) * pitch)) T = 0) ∧
    (∀ (n : Vertex → ℤ) (T : Vertex), T ≠ Vertex.A → n T ≠ 0 →
      readAt (ambientCarry (fun U => (n U : ℝ) * pitch)) T ≠ 0) ∧
    (∀ (x : CD (CD ℝ)) (T : Vertex), theReturn x T = (readAt x T : IsometricRegister)) :=
  ⟨the_return_follows_the_forward_leg.1, the_return_follows_the_forward_leg.2,
   the_return_closes_the_intermixed_content, the_intermixed_windings_are_visible_on_the_cover,
   fun _ _ => rfl⟩

/-- **Definition.** `ReturnGround R` is the statement of
`the_return_follows_the_forward_leg_and_closes_the_intermixed_content` with the map `R` in place of
`theReturn`. -/
def ReturnGround (R : CD (CD ℝ) → Vertex → IsometricRegister) : Prop :=
  (∀ l : Leg, l.departure = Leg.forward.arrival ↔ l = .back) ∧
  (∀ l : Leg, l.departure ≠ Leg.back.arrival) ∧
  (∀ (n : Vertex → ℤ) (T : Vertex), T ≠ Vertex.A →
    R (ambientCarry (fun U => (n U : ℝ) * pitch)) T = 0) ∧
  (∀ (n : Vertex → ℤ) (T : Vertex), T ≠ Vertex.A → n T ≠ 0 →
    readAt (ambientCarry (fun U => (n U : ℝ) * pitch)) T ≠ 0) ∧
  (∀ (x : CD (CD ℝ)) (T : Vertex), R x T = (readAt x T : IsometricRegister))

/-- **F — `theReturn` satisfies `ReturnGround`.** -/
theorem theReturn_satisfies_the_return_ground : ReturnGround theReturn :=
  the_return_follows_the_forward_leg_and_closes_the_intermixed_content

/-- **F — the constantly-zero map does not satisfy `ReturnGround`**: at `atView D (pitch / 2)` it would
have to equal `↑(pitch / 2)`, which is not `0` in `IsometricRegister`. -/
theorem the_zero_map_fails_the_return_ground : ¬ ReturnGround (fun _ _ => 0) := by
  rintro ⟨-, -, -, -, h⟩
  have h1 := h (atView Vertex.D (pitch / 2)) Vertex.D
  rw [readAt_atView] at h1
  have h2 : ((pitch / 2 : ℝ) : IsometricRegister) = 0 := h1.symm
  rw [AddCircle.coe_eq_zero_iff] at h2
  obtain ⟨k, hk⟩ := h2
  rw [zsmul_eq_mul] at hk
  have hk' : (k : ℝ) * 2 = 1 := by
    have := mul_right_cancel₀ pitch_pos.ne' (show (k : ℝ) * 2 * pitch = 1 * pitch by linarith)
    linarith
  have : (k : ℤ) * 2 = 1 := by exact_mod_cast hk'
  omega

/-! ## §7 — capstone -/

/-- **F (capstone) — each coupling's object, stated on its predecessor's.**
(i) `gccCollapse` sends the arrow's two ends to one point, its real part their half-sum.
(ii) For every `s`, `legExchange` (a definition: the `D` and `S` contents exchanged) fixes
`carryContent s` (a definition) exactly when `gccCollapse s = s`.
(iii) For every `s`, `reconcileLegs (carryContent s) = carryContent (gccCollapse s)`
(`reconcileLegs` a definition: the mean of the `D` and `S` contents).
(iv) On `ℂ`: `transmit` agrees with `gccCollapse` exactly on `Set.range gccCollapse`, and not on
`Set.range transmit`; `reconcile zUnifier` fixes exactly `Reconciled` content (a definition:
`gccCollapse s = transmit s`), which is exactly the content whose carried content `reconcileLegs`
fixes.
(v) On a view, `host T` (a definition: `atView T s.im`) identifies no two `Reconciled` contents, and no
two contents whose carried contents `reconcileLegs` fixes.
(vi) `ambientCarry` of the three imaginary parts is the sum of the three hosted contents.
(vii) The one leg after the forward leg is the return leg and none departs from the sink; `theReturn`
of `ambientCarry` of whole-pitch windings is `0` at every view, while `readAt` of it is non-zero at
every view with non-zero winding; and `theReturn` is `readAt` taken in `IsometricRegister`.
(viii) The constantly-zero map does not satisfy `ReturnGround`. -/
theorem each_coupling_acts_on_its_predecessors_output :
    (gccCollapse ((Fintype.card Source.{0} : ℝ) : ℂ) = gccCollapse ((Fintype.card Sink.{0} : ℝ) : ℂ) ∧
      ∀ s : ℂ, (gccCollapse s).re
        = ((Fintype.card Source.{0} : ℝ) + (Fintype.card Sink.{0} : ℝ)) / 2) ∧
    (∀ s : ℂ, legExchange (carryContent s) = carryContent s ↔ gccCollapse s = s) ∧
    (∀ s : ℂ, reconcileLegs (carryContent s) = carryContent (gccCollapse s)) ∧
    (({s : ℂ | gccCollapse s = transmit s} = Set.range gccCollapse ∧
      {s : ℂ | gccCollapse s = transmit s} ≠ Set.range transmit) ∧
      (∀ s : ℂ, reconcile zUnifier s = s ↔ Reconciled s) ∧
      (∀ s : ℂ, Reconciled s ↔ reconcileLegs (carryContent s) = carryContent s)) ∧
    ((∀ T : Vertex, T ≠ Vertex.A → ∀ s t : ℂ, Reconciled s → Reconciled t →
      host T s = host T t → s = t) ∧
      (∀ T : Vertex, T ≠ Vertex.A → ∀ s t : ℂ,
        reconcileLegs (carryContent s) = carryContent s →
        reconcileLegs (carryContent t) = carryContent t → host T s = host T t → s = t)) ∧
    (∀ s : Vertex → ℂ, ambientCarry (fun T => (s T).im) =
      host Vertex.D (s Vertex.D) + host Vertex.B (s Vertex.B) + host Vertex.S (s Vertex.S)) ∧
    ((∀ l : Leg, l.departure = Leg.forward.arrival ↔ l = .back) ∧
      (∀ l : Leg, l.departure ≠ Leg.back.arrival) ∧
      (∀ (n : Vertex → ℤ) (T : Vertex), T ≠ Vertex.A →
        theReturn (ambientCarry (fun U => (n U : ℝ) * pitch)) T = 0) ∧
      (∀ (n : Vertex → ℤ) (T : Vertex), T ≠ Vertex.A → n T ≠ 0 →
        readAt (ambientCarry (fun U => (n U : ℝ) * pitch)) T ≠ 0) ∧
      (∀ (x : CD (CD ℝ)) (T : Vertex), theReturn x T = (readAt x T : IsometricRegister))) ∧
    ¬ ReturnGround (fun _ _ => 0) :=
  ⟨the_collapse_welds_the_arrows_ends,
   the_carry_on_the_positions.1, the_carry_on_the_positions.2,
   ⟨⟨the_carry_agrees_with_the_collapse_exactly_on_its_image, the_agreement_is_not_the_carrys_image⟩,
    phase_fixes_exactly_the_agreement, reconciled_iff_its_carry_is_fixed_by_phase⟩,
   ⟨fun T hT _ _ hs ht h => hosting_loses_nothing_on_reconciled_content T hT hs ht h,
    fun T hT _ _ hs ht h => hosting_loses_nothing_where_phase_fixes_the_carry T hT hs ht h⟩,
   intermixing_composes_the_hosted_contents,
   the_return_follows_the_forward_leg_and_closes_the_intermixed_content,
   the_zero_map_fails_the_return_ground⟩

/-! ## Axiom footprint -/

#print axioms the_collapse_welds_the_arrows_ends
#print axioms the_carry_on_the_positions
#print axioms the_carry_is_the_collapse_plus_the_radial
#print axioms the_carry_agrees_with_the_collapse_exactly_on_its_image
#print axioms the_agreement_is_not_the_carrys_image
#print axioms phase_fixes_exactly_the_agreement
#print axioms reconciled_iff_its_carry_is_fixed_by_phase
#print axioms reconciled_content_is_its_isometric_coordinate
#print axioms atView_injective
#print axioms hosting_loses_nothing_on_reconciled_content
#print axioms hosting_loses_nothing_where_phase_fixes_the_carry
#print axioms hosting_identifies_off_the_reconciled_content
#print axioms intermixing_composes_the_hosted_contents
#print axioms the_intermixed_content_self_composes_on_the_ambients_position
#print axioms whole_pitch_multiples_are_zero_on_the_isometric_register
#print axioms gccCollapse_fixes_the_weld_point_at_height_n_mul_pitch
#print axioms the_return_follows_the_forward_leg
#print axioms the_return_closes_the_intermixed_content
#print axioms the_intermixed_windings_are_visible_on_the_cover
#print axioms the_return_follows_the_forward_leg_and_closes_the_intermixed_content
#print axioms theReturn_satisfies_the_return_ground
#print axioms the_zero_map_fails_the_return_ground
#print axioms each_coupling_acts_on_its_predecessors_output

end RET.Convergence.EachCouplingActsOnItsPredecessorsOutput
