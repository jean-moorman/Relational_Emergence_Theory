/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheLiftsRegisterOnTheCoverAndTheBaseOnTheCircle — the base register hosts no element squaring to
  `−1` and every lift's new unit squares to `−1`; a view's position squares to `−1` and the
  ambient's does not; a step whose double is the half-turn has order four, so a content carried by a
  quarter-turn closes on the circle after two passages while the base's half-turn closes after one;
  and the retraction acts on the radial coordinate only, the registering steps on the isometric one

## §1 — the split at the level of units

**The base.** No element of an ordered field squares to `−1`
(`RegisterArithmeticIsDerivedNotRead.no_mediator_in_any_ordered_field`), and neither does an integer,
the base of the doubling tower (`no_integer_squares_to_minus_one`).

**The lifts.** For any product on a doubled carrier `CD A` that is additive in its right argument, if
the new unit composed with its reversal is the unit, then the new unit squares to minus the unit
(`lift_forces_half_turn`): the reversal negates the new unit, and additivity carries the sign out. The
statement is uniform in the level. At `ℂ`, `i · i = φψ = −1`
(`TheArenaIsTheRadialRegisterWithItsMediator.the_arena_hosts_the_mediator`), and on the integral form
`CC = CD ℤ` the doubling product's new unit squares to `−1` (`new_unit_squares_CC`). At `ℍ` and `𝕆`
every product meeting the norm demands squares the new unit to `−1`
(`TheDoublingProductIsForcedByItsNormReading.norm_forces_half_turn_HH`, `_OO`), and the doubling
product meets them (`cd_meets_norm_HH`, `cd_meets_norm_OO`), so the statement is not vacuous.

**At `ℍ`, the cover over the arena.** Among the 24 Hurwitz units, a unit lies over a half-turn of the
arena (`TheCoverMapIsConjugation.permOf`, of order `2`) exactly when it squares to the mirror
(`over_a_half_turn_iff_quarter_turn`). Such a unit has order `4` (`quarter_turn_has_order_four`), its
square acts trivially on the arena while not being the unit (`quarter_turn_square_is_the_kernel`), and
its order is twice its shadow's (`quarter_turn_order_is_twice_its_shadow`). The Lipschitz quarter-turns
(`TheHurwitzUnitsSplitOverTheAspect.lipschitz_quarter_turns`), the kernel `{1, −1}`
(`kernel_is_the_mirror`) and the non-splitness (`the_extension_is_non_split`) are cited.

## §2 — the split at the views

The unit content squares to `−1` exactly on the views
(`TheViewsContentsComposeOnTheirPositions.squares_to_minus_one_iff_view`); on the ambient's
position it squares to `+1` (`ambient_self_composition`).

## §3 — the registration consequence

In any monoid, an element whose square `h` is not the unit and satisfies `h · h = 1` has order `4`
(`orderOf_eq_four_of_square_is_an_involution`), and additively
(`addOrderOf_eq_four_of_double_is_an_involution`). Instances: on the phase circle a step `w` with
`dbl w = half` has additive order `4` (`cover_step_order`, recovering
`TheFourPiIsTheEnergyOfTheTwoLegClosure.cover_step_addOrderOf`); in `ℂ`, `orderOf i = 4`
(`orderOf_I`); in each case the order is twice the order of the square
(`cover_step_order_is_twice_its_double`, `orderOf_I_is_twice_its_square`).

The cover's own step is `coverLift 1`: it lies over the half-turn (`dbl_coverLift_one`), every cover
lift is a multiple of it (`coverLift_eq_nsmul`), and its order is `coverClosingLength`
(`addOrderOf_coverLift_one`). Read through the fundamental character, every step over the half-turn is
a mediator of the radial pair — it squares to `φψ`, and so it is `i` or `−i`
(`cover_step_reads_as_a_mediator`) — while the half-turn itself reads as `−1 = i · i`
(`half_reads_as_the_mediator_squared`).

So a content carried by a quarter-turn step does not register the legs' closure
(`TheLegsCloseOnThePhaseCircleAndNotOnItsCover.no_cover_step_registers`); it returns after
`coverClosingLength = 4` legs, which is `coverClosingLength / closingLength = 2` passages
(`quarter_turn_closes_after_two_passages`). The base's half-turn is the one step that registers the
closure (`registers_iff_half`); its order is `closingLength`, and it returns after one passage
(`half_turn_closes_after_one_passage`).

## §4 — the two kinds of return act on different registers

The retraction `gccCollapse` multiplies the radial displacement by `0` and keeps the isometric
coordinate (`TheReturnRetractsToTheWeld.the_collapse_annihilates_the_radial`,
`the_collapse_preserves_the_isometric`); it is idempotent and is the return face of the reflection
`zUnifier` (`ReturnFaceIsTheSymmetrization.gccCollapse_is_the_returnFace`). A deck translation
`s ↦ s + deckHom n` keeps the radial displacement and moves the isometric coordinate by `n · pitch`
(`deck_translation_keeps_the_radial`); the cascade's return step moves the winding by one deck
generator back, and every winding has radial part `0` (cited). For `n ≠ 0` a deck translation fixes no
point and so admits no return face (`deck_translation_admits_no_return_face`); neither does the cover's
deck `deckτ` (`deckτ_admits_no_return_face`). The retraction commutes with every deck translation
(`collapse_commutes_with_the_deck`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheAmbientsContentIsItsViewsClosuresSelfComposed
import RET.Convergence.TheViewsContentsComposeOnTheirPositions
import RET.Convergence.TheArenaIsTheRadialRegisterWithItsMediator
import RET.Convergence.RegisterArithmeticIsDerivedNotRead
import RET.Convergence.TheHurwitzUnitsSplitOverTheAspect
import RET.Convergence.TheDoublingProductIsForcedByItsNormReading
import RET.Convergence.TheReturnRetractsToTheWeld
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheLiftsRegisterOnTheCoverAndTheBaseOnTheCircle

open RET.Neuro
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
  (StarConj CD CC HH OO)
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Convergence.RotationFlowEigenvalue (PhaseCircle)
open RET.Convergence.GL2ZMobiusOrbits (phi psi phi_mul_psi)
open RET.Convergence.PhaseCircleDoubleCoverSqrt
  (dbl half half_add_half half_ne_zero deckτ deckτ_ne_self dbl_character)
open RET.Convergence.ThePassageCountIsTheReturnCount (depth depth_eq)
open RET.Convergence.TheLandingsAreThePassageCount (phase phase_eq)
open RET.Convergence.TheFourPiIsTheEnergyOfTheTwoLegClosure
  (closingLength closingLength_eq_two coverLift dbl_coverLift coverClosingLength
   coverClosingLength_eq_four depth_closingLength two_legs_lift_to_the_other_sheet)
open RET.Convergence.TheLegsCloseOnThePhaseCircleAndNotOnItsCover
  (RegistersTheClosure registers_iff_half addOrderOf_half no_cover_step_registers)
open RET.Convergence.TheViewsContentsComposeOnTheirPositions
  (atView squares_to_minus_one_iff_view ambient_self_composition)
open RET.Convergence.TheArenaIsTheRadialRegisterWithItsMediator
  (the_arena_hosts_the_mediator exactly_two_mediators)
open RET.Convergence.RegisterArithmeticIsDerivedNotRead (no_mediator_in_any_ordered_field)
open RET.Convergence.TheDoublingProductIsForced (oneCC oneHH)
open RET.Convergence.TheDoublingProductIsForcedByItsNormReading
  (NormDemands rcH ambH rcO ambO norm_forces_half_turn_HH norm_forces_half_turn_OO
   cd_meets_norm_HH cd_meets_norm_OO)
open RET.Convergence.GCCSpectralCollapse (gccCollapse gccCollapse_idempotent)
open RET.Convergence.GranularAmbientViewAsPointing (radialDisp)
open RET.Convergence.ReturnFaceIsTheSymmetrization
  (IsReturnFace no_returnFace_of_fixedPointFree gccCollapse_is_the_returnFace)
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (deckHom deckHom_injective pitch)
open RET.Convergence.GPNStrongReturnFlow (GenC)
open RET.Convergence.SevenCouplingTower (TowerLevel)
open RET.Convergence.TheDeckIsTheDegreeSpectrum (winding)

/-! ## §1 — the split at the level of units -/

/-- **F — no integer squares to `−1`**: the base of the doubling tower hosts no quarter-turn. -/
theorem no_integer_squares_to_minus_one (x : ℤ) : x * x ≠ -1 := by
  intro h
  nlinarith [mul_self_nonneg x]

/-- **F — THE BASE HOSTS NO QUARTER-TURN.** No element of an ordered field squares to `−1`, and no
integer does. -/
theorem the_base_hosts_no_quarter_turn :
    (∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F], ¬ ∃ x : F, x ^ 2 = -1) ∧
    (∀ x : ℤ, x * x ≠ -1) :=
  ⟨fun F _ _ _ => no_mediator_in_any_ordered_field F, no_integer_squares_to_minus_one⟩

/-- **F — THE LIFT FORCES THE HALF-TURN, AT EVERY LEVEL.** On a doubled carrier `CD A`, a product
additive in its right argument which takes the new unit composed with its reversal to the unit squares
the new unit to minus the unit. The reversal negates the new unit, and additivity carries the sign
out. -/
theorem lift_forces_half_turn {A : Type*} [NonUnitalNonAssocRing A] [StarConj A] (one : A)
    (mul : CD A → CD A → CD A) (hadd : ∀ x y z, mul x (y + z) = mul x y + mul x z)
    (hlift : mul ⟨0, one⟩ (StarConj.conj (⟨0, one⟩ : CD A)) = ⟨one, 0⟩) :
    mul ⟨0, one⟩ ⟨0, one⟩ = ⟨-one, 0⟩ := by
  have hc : StarConj.conj (⟨0, one⟩ : CD A) = -⟨0, one⟩ := by
    refine CD.ext ?_ ?_
    · show StarConj.conj (0 : A) = -(0 : A)
      rw [StarConj.conj_zero, neg_zero]
    · rfl
  have hn : mul ⟨0, one⟩ (-⟨0, one⟩) = -mul ⟨0, one⟩ ⟨0, one⟩ :=
    map_neg (AddMonoidHom.mk' (mul ⟨0, one⟩) (hadd ⟨0, one⟩)) _
  rw [hc, hn] at hlift
  have h : mul ⟨0, one⟩ ⟨0, one⟩ = -⟨one, 0⟩ := by rw [← hlift, neg_neg]
  rw [h]
  refine CD.ext rfl ?_
  show -(0 : A) = 0
  exact neg_zero

/-- **F — on the integral form `CC = CD ℤ` the doubling product's new unit, composed with its
reversal, is the unit, and it squares to `−1`.** -/
theorem new_unit_squares_CC :
    (⟨0, 1⟩ : CC) * StarConj.conj (⟨0, 1⟩ : CC) = ⟨1, 0⟩ ∧ (⟨0, 1⟩ : CC) * ⟨0, 1⟩ = ⟨-1, 0⟩ :=
  ⟨by decide, lift_forces_half_turn (1 : ℤ) (· * ·) (fun x y z => mul_add x y z) (by decide)⟩

/-- **F — EVERY LIFT'S NEW UNIT SQUARES TO `−1`.** At `ℂ`, `i · i = φψ = −1`; on `CC` the new unit
squares to `−1`; at `ℍ` and `𝕆` every product meeting the norm demands squares the new unit to `−1`,
and the doubling product meets them. -/
theorem every_lifts_new_unit_squares_to_minus_one :
    (Complex.I * Complex.I = ((phi * psi : ℝ) : ℂ) ∧ Complex.I * Complex.I = -1) ∧
    (⟨0, 1⟩ : CC) * ⟨0, 1⟩ = ⟨-1, 0⟩ ∧
    (∀ mul : HH → HH → HH, NormDemands oneCC rcH ambH mul →
      mul ⟨0, oneCC⟩ ⟨0, oneCC⟩ = ⟨-oneCC, 0⟩) ∧
    (∀ mul : OO → OO → OO, NormDemands oneHH rcO ambO mul →
      mul ⟨0, oneHH⟩ ⟨0, oneHH⟩ = ⟨-oneHH, 0⟩) ∧
    NormDemands oneCC rcH ambH (fun x y : HH => x * y) ∧
    NormDemands oneHH rcO ambO (fun x y : OO => x * y) :=
  ⟨⟨the_arena_hosts_the_mediator, Complex.I_mul_I⟩, new_unit_squares_CC.2,
   fun _ h => norm_forces_half_turn_HH h, fun _ h => norm_forces_half_turn_OO h,
   cd_meets_norm_HH, cd_meets_norm_OO⟩

/-- **F — a Hurwitz unit squaring to the mirror has order four.** -/
theorem quarter_turn_has_order_four :
    ∀ x ∈ BinaryTetrahedralUnits.units,
      BinaryTetrahedralUnits.mul x x = BinaryTetrahedralUnits.negOne →
        TwoTGateWidths.order x = 4 := by
  decide

/-- **F — the mirror has order two.** -/
theorem negOne_order_two : TwoTGateWidths.order BinaryTetrahedralUnits.negOne = 2 := by decide

/-- **F — A UNIT LIES OVER A HALF-TURN OF THE ARENA EXACTLY WHEN IT SQUARES TO THE MIRROR.** Forward:
over an order-2 rotation the unit has order four (`the_extension_is_non_split`), and an order-four unit
squares to the mirror (`sq_of_order_four`). Backward: a unit squaring to the mirror has order four,
and order four acts with order two (`the_order_correspondence`). -/
theorem over_a_half_turn_iff_quarter_turn :
    ∀ q ∈ BinaryTetrahedralUnits.units,
      (ModulationIsTheClosingFigureCover.ord (TheCoverMapIsConjugation.permOf q) = 2 ↔
        BinaryTetrahedralUnits.mul q q = BinaryTetrahedralUnits.negOne) := by
  intro q hq
  constructor
  · intro h
    have h4 := TheCoverMapIsConjugation.the_extension_is_non_split q hq h
    have hs := AxisGateGroupIsCyclic.sq_of_order_four q hq h4
    have hn : AxisGateGroupIsCyclic.npow 2 q =
        BinaryTetrahedralUnits.mul (BinaryTetrahedralUnits.mul BinaryTetrahedralUnits.one q) q := rfl
    rw [hn, BinaryTetrahedralUnits.mul_one_left q hq] at hs
    exact hs
  · intro h
    exact TheCoverMapIsConjugation.the_order_correspondence.2.2.2.1 q hq
      (quarter_turn_has_order_four q hq h)

/-- **F — a quarter-turn's square acts trivially on the arena, and is not the unit.** -/
theorem quarter_turn_square_is_the_kernel :
    ∀ q ∈ BinaryTetrahedralUnits.units,
      BinaryTetrahedralUnits.mul q q = BinaryTetrahedralUnits.negOne →
        TheCoverMapIsConjugation.permOf (BinaryTetrahedralUnits.mul q q) =
            ModulationIsTheClosingFigureCover.idSym ∧
          BinaryTetrahedralUnits.mul q q ≠ BinaryTetrahedralUnits.one := by
  intro q hq h
  refine ⟨(TheCoverMapIsConjugation.kernel_is_the_mirror _
    (BinaryTetrahedralUnits.mul_closed q hq q hq)).mpr (Or.inr h), ?_⟩
  rw [h]
  decide

/-- **F — a quarter-turn's order is twice its shadow's on the arena, and twice its square's.** The
mirror lies in its cyclic subgroup, so the order halves under the cover map. -/
theorem quarter_turn_order_is_twice_its_shadow :
    ∀ q ∈ BinaryTetrahedralUnits.units,
      BinaryTetrahedralUnits.mul q q = BinaryTetrahedralUnits.negOne →
        TwoTGateWidths.order q =
            2 * ModulationIsTheClosingFigureCover.ord (TheCoverMapIsConjugation.permOf q) ∧
          TwoTGateWidths.order q = 2 * TwoTGateWidths.order (BinaryTetrahedralUnits.mul q q) := by
  intro q hq h
  have h4 := quarter_turn_has_order_four q hq h
  have hm : BinaryTetrahedralUnits.negOne ∈ AxisGateGroupIsCyclic.powers q :=
    (AxisGateGroupIsCyclic.mirror_in_powers_iff_even q hq).mpr (by rw [h4])
  refine ⟨(TheCoverMapIsConjugation.the_order_halves_exactly_on_the_mirror q hq).mp hm, ?_⟩
  rw [h, negOne_order_two, h4]

/-! ## §2 — the split at the views -/

/-- **F (re-exported) — the unit content squares to `−1` exactly on the views, and to `+1` on the
ambient's position.** -/
theorem a_view_squares_to_minus_one_and_the_ambient_does_not :
    (∀ T : Vertex, atView T 1 * atView T 1 = (⟨⟨-1, 0⟩, 0⟩ : CD (CD ℝ)) ↔ T ≠ Vertex.A) ∧
    atView Vertex.A 1 * atView Vertex.A 1 = (⟨⟨1, 0⟩, 0⟩ : CD (CD ℝ)) := by
  refine ⟨squares_to_minus_one_iff_view, ?_⟩
  rw [ambient_self_composition]; norm_num

/-! ## §3 — the registration consequence -/

/-- **F — IN ANY MONOID, AN ELEMENT WHOSE SQUARE IS A NON-TRIVIAL INVOLUTION HAS ORDER FOUR.** -/
theorem orderOf_eq_four_of_square_is_an_involution {G : Type*} [Monoid G] {x h : G}
    (hx : x * x = h) (h1 : h ≠ 1) (h2 : h * h = 1) : orderOf x = 4 := by
  have := orderOf_eq_prime_pow (p := 2) (n := 1) (x := x)
    (by rw [pow_one, pow_two, hx]; exact h1)
    (by rw [show (2 : ℕ) ^ (1 + 1) = 2 * 2 by norm_num, pow_mul, pow_two x, hx, pow_two h, h2])
  rw [this]; norm_num

/-- **F — the additive form: a step whose double is a non-trivial involution has order four.** -/
theorem addOrderOf_eq_four_of_double_is_an_involution {G : Type*} [AddMonoid G] {w h : G}
    (hw : w + w = h) (h1 : h ≠ 0) (h2 : h + h = 0) : addOrderOf w = 4 := by
  have := addOrderOf_eq_prime_pow (p := 2) (n := 1) (x := w)
    (by rw [pow_one, two_nsmul, hw]; exact h1)
    (by rw [show (2 : ℕ) ^ (1 + 1) = 2 + 2 by norm_num, add_nsmul, two_nsmul, hw, h2])
  rw [this]; norm_num

/-- **F — on the phase circle a step over the half-turn has order four.** -/
theorem cover_step_order (w : PhaseCircle) (hw : dbl w = half) : addOrderOf w = 4 :=
  addOrderOf_eq_four_of_double_is_an_involution hw half_ne_zero half_add_half

/-- **F — and that is twice the order of its double.** -/
theorem cover_step_order_is_twice_its_double (w : PhaseCircle) (hw : dbl w = half) :
    addOrderOf w = 2 * addOrderOf (dbl w) := by
  rw [cover_step_order w hw, hw, addOrderOf_half, closingLength_eq_two]

/-- **F — in `ℂ` the mediator has order four.** -/
theorem orderOf_I : orderOf Complex.I = 4 :=
  orderOf_eq_four_of_square_is_an_involution Complex.I_mul_I (by norm_num) (by norm_num)

/-- **F — and that is twice the order of its square.** -/
theorem orderOf_I_is_twice_its_square : orderOf Complex.I = 2 * orderOf (Complex.I * Complex.I) := by
  rw [orderOf_I, Complex.I_mul_I,
    orderOf_eq_prime (p := 2) (by norm_num) (by norm_num)]

/-- **F — the cover's own step lies over the half-turn.** -/
theorem dbl_coverLift_one : dbl (coverLift 1) = half := by
  rw [dbl_coverLift, phase_eq, one_nsmul]

/-- **F — every cover lift is a multiple of the cover's step.** -/
theorem coverLift_eq_nsmul (k : ℕ) : coverLift k = k • coverLift 1 := by
  unfold coverLift
  rw [← AddCircle.coe_nsmul, depth_eq, depth_eq]
  congr 1
  rw [nsmul_eq_mul]
  ring

/-- **F — THE COVER CLOSING LENGTH IS THE ORDER OF THE COVER'S STEP.** -/
theorem addOrderOf_coverLift_one : addOrderOf (coverLift 1) = coverClosingLength := by
  rw [coverClosingLength_eq_four, cover_step_order _ dbl_coverLift_one]

/-- **F — A STEP OVER THE HALF-TURN READS AS A MEDIATOR.** Through the fundamental character it
squares to `φψ`, so it is `i` or `−i`. -/
theorem cover_step_reads_as_a_mediator (w : PhaseCircle) (hw : dbl w = half) :
    fourier 1 w * fourier 1 w = ((phi * psi : ℝ) : ℂ) ∧
      (fourier 1 w = Complex.I ∨ fourier 1 w = -Complex.I) := by
  have h1 : fourier 1 w * fourier 1 w = -1 := by
    rw [← pow_two, ← dbl_character, hw]
    exact two_legs_lift_to_the_other_sheet.2.1
  have h2 : fourier 1 w * fourier 1 w = ((phi * psi : ℝ) : ℂ) := by
    rw [h1, phi_mul_psi]; push_cast; ring
  exact ⟨h2, (exactly_two_mediators _).mp h2⟩

/-- **F — the half-turn reads as the mediator squared**: `fourier 1 half = −1 = i · i`. -/
theorem half_reads_as_the_mediator_squared :
    fourier 1 half = Complex.I * Complex.I ∧ fourier 1 half = ((phi * psi : ℝ) : ℂ) := by
  have h : fourier 1 half = -1 := two_legs_lift_to_the_other_sheet.2.1
  refine ⟨by rw [h, Complex.I_mul_I], by rw [h, phi_mul_psi]; push_cast; ring⟩

/-- **F — A QUARTER-TURN STEP CLOSES AFTER TWO PASSAGES.** A step over the half-turn does not register
the legs' closure; it returns after `coverClosingLength` legs, which is two passages of
`closingLength` legs; and through the character it is a mediator. -/
theorem quarter_turn_closes_after_two_passages (w : PhaseCircle) (hw : dbl w = half) :
    ¬ RegistersTheClosure w ∧ addOrderOf w = coverClosingLength ∧
      coverClosingLength = 2 * closingLength ∧ coverClosingLength / closingLength = 2 ∧
      (fourier 1 w = Complex.I ∨ fourier 1 w = -Complex.I) := by
  refine ⟨no_cover_step_registers w hw, ?_, ?_, ?_, (cover_step_reads_as_a_mediator w hw).2⟩
  · rw [cover_step_order w hw, coverClosingLength_eq_four]
  · rw [coverClosingLength_eq_four, closingLength_eq_two]
  · rw [coverClosingLength_eq_four, closingLength_eq_two]

/-- **F — THE BASE'S HALF-TURN CLOSES AFTER ONE PASSAGE.** It is the one step that registers the legs'
closure; its order is the closing length, after which the depth is `1`. -/
theorem half_turn_closes_after_one_passage :
    (∀ z : PhaseCircle, RegistersTheClosure z ↔ z = half) ∧
    addOrderOf half = closingLength ∧ depth closingLength = 1 :=
  ⟨registers_iff_half, addOrderOf_half, depth_closingLength⟩

/-! ## §4 — the two kinds of return act on different registers -/

/-- **F — a deck translation keeps the radial displacement and moves the isometric coordinate by
`n · pitch`.** -/
theorem deck_translation_keeps_the_radial (s : ℂ) (n : ℤ) :
    radialDisp (s + deckHom n) = radialDisp s ∧ (s + deckHom n).im = s.im + n * pitch := by
  refine ⟨?_, ?_⟩
  · unfold radialDisp
    rw [Complex.add_re, TheReturnRetractsToTheWeld.deckHom_re, add_zero]
  · simp [deckHom]

/-- **F — the retraction commutes with every deck translation.** -/
theorem collapse_commutes_with_the_deck (s : ℂ) (n : ℤ) :
    gccCollapse (s + deckHom n) = gccCollapse s + deckHom n := by
  apply Complex.ext
  · show (1 : ℝ) / 2 = 1 / 2 + (deckHom n).re
    rw [TheReturnRetractsToTheWeld.deckHom_re, add_zero]
  · show (s + deckHom n).im = s.im + (deckHom n).im
    rw [Complex.add_im]

/-- **F — a non-zero deck translation fixes no point, and so admits no return face.** -/
theorem deck_translation_admits_no_return_face (n : ℤ) (hn : n ≠ 0) (C : ℂ → ℂ) :
    ¬ IsReturnFace (fun s => s + deckHom n) C := by
  refine no_returnFace_of_fixedPointFree (fun s h => hn ?_) C
  have h0 : deckHom n = deckHom 0 := by
    rw [map_zero]
    have := congrArg (fun z => z - s) h
    simpa using this
  exact deckHom_injective h0

/-- **F — the cover's deck fixes no point, and so admits no return face.** -/
theorem deckτ_admits_no_return_face (C : PhaseCircle → PhaseCircle) : ¬ IsReturnFace deckτ C :=
  no_returnFace_of_fixedPointFree deckτ_ne_self C

/-- **F — THE TWO KINDS OF RETURN ACT ON DIFFERENT REGISTERS.** The retraction multiplies the radial
displacement by `0`, keeps the isometric coordinate, is idempotent and is the reflection's return
face. The deck translations keep the radial displacement and move the isometric coordinate; the
cascade's return step moves the winding by one deck generator back, and every winding has radial part
`0`; a non-zero deck translation and the cover's deck admit no return face; and the retraction
commutes with every deck translation. -/
theorem the_two_returns_act_on_different_registers :
    (∀ s : ℂ, radialDisp (gccCollapse s) = 0 * radialDisp s ∧ (gccCollapse s).im = s.im) ∧
    (∀ s : ℂ, gccCollapse (gccCollapse s) = gccCollapse s) ∧
    IsReturnFace zUnifier gccCollapse ∧
    (∀ (s : ℂ) (n : ℤ), radialDisp (s + deckHom n) = radialDisp s ∧
      (s + deckHom n).im = s.im + n * pitch) ∧
    (∀ {α : Type} (L : TowerLevel) (x : GenC α),
      winding (GenC.ret L x) = winding x - (pitch : ℂ) * Complex.I) ∧
    (∀ {α : Type} (g : GenC α), (winding g).re = 0) ∧
    (∀ n : ℤ, n ≠ 0 → ∀ C : ℂ → ℂ, ¬ IsReturnFace (fun s => s + deckHom n) C) ∧
    (∀ C : PhaseCircle → PhaseCircle, ¬ IsReturnFace deckτ C) ∧
    (∀ (s : ℂ) (n : ℤ), gccCollapse (s + deckHom n) = gccCollapse s + deckHom n) :=
  ⟨fun s => ⟨TheReturnRetractsToTheWeld.the_collapse_annihilates_the_radial s,
     TheReturnRetractsToTheWeld.the_collapse_preserves_the_isometric s⟩,
   gccCollapse_idempotent, gccCollapse_is_the_returnFace, deck_translation_keeps_the_radial,
   fun L x => TheReturnRetractsToTheWeld.return_step_is_one_generator_back L x,
   fun g => TheReturnRetractsToTheWeld.winding_re_zero g,
   deck_translation_admits_no_return_face, deckτ_admits_no_return_face,
   collapse_commutes_with_the_deck⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — the lifts register on the cover and the base on the circle.**

(i) No element of an ordered field and no integer squares to `−1`. On every doubled carrier, a lift
whose new unit composed with its reversal is the unit squares the new unit to minus the unit; `i · i =
−1`; at `ℍ` and `𝕆` every product meeting the norm demands squares the new unit to `−1`.
(ii) Among the Hurwitz units, those over a half-turn of the arena are exactly those squaring to the
mirror; their square acts trivially and is not the unit; every unit over an order-2 rotation has order
four.
(iii) The unit content squares to `−1` exactly on the views.
(iv) In any monoid an element whose square is a non-trivial involution has order four; on the phase
circle a step over the half-turn has order four, does not register the closure, returns after two
passages, and reads through the character as `i` or `−i`; the half-turn registers the closure and
returns after one passage; `orderOf i = 4`.
(v) The retraction multiplies the radial displacement by `0` and keeps the isometric coordinate; the
deck translations keep the radial displacement; a non-zero deck translation and the cover's deck admit
no return face. -/
theorem the_lifts_register_on_the_cover_and_the_base_on_the_circle :
    ((∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F], ¬ ∃ x : F, x ^ 2 = -1) ∧
      (∀ x : ℤ, x * x ≠ -1)) ∧
    (∀ {A : Type} [NonUnitalNonAssocRing A] [StarConj A] (one : A) (mul : CD A → CD A → CD A),
      (∀ x y z, mul x (y + z) = mul x y + mul x z) →
      mul ⟨0, one⟩ (StarConj.conj (⟨0, one⟩ : CD A)) = ⟨one, 0⟩ →
      mul ⟨0, one⟩ ⟨0, one⟩ = ⟨-one, 0⟩) ∧
    Complex.I * Complex.I = -1 ∧
    (∀ mul : HH → HH → HH, NormDemands oneCC rcH ambH mul →
      mul ⟨0, oneCC⟩ ⟨0, oneCC⟩ = ⟨-oneCC, 0⟩) ∧
    (∀ mul : OO → OO → OO, NormDemands oneHH rcO ambO mul →
      mul ⟨0, oneHH⟩ ⟨0, oneHH⟩ = ⟨-oneHH, 0⟩) ∧
    (∀ q ∈ BinaryTetrahedralUnits.units,
      (ModulationIsTheClosingFigureCover.ord (TheCoverMapIsConjugation.permOf q) = 2 ↔
        BinaryTetrahedralUnits.mul q q = BinaryTetrahedralUnits.negOne)) ∧
    (∀ q ∈ BinaryTetrahedralUnits.units,
      BinaryTetrahedralUnits.mul q q = BinaryTetrahedralUnits.negOne →
        TheCoverMapIsConjugation.permOf (BinaryTetrahedralUnits.mul q q) =
            ModulationIsTheClosingFigureCover.idSym ∧
          BinaryTetrahedralUnits.mul q q ≠ BinaryTetrahedralUnits.one) ∧
    (∀ q ∈ BinaryTetrahedralUnits.units,
      ModulationIsTheClosingFigureCover.ord (TheCoverMapIsConjugation.permOf q) = 2 →
        TwoTGateWidths.order q = 4) ∧
    (∀ T : Vertex, atView T 1 * atView T 1 = (⟨⟨-1, 0⟩, 0⟩ : CD (CD ℝ)) ↔ T ≠ Vertex.A) ∧
    (∀ {G : Type} [Monoid G] {x h : G}, x * x = h → h ≠ 1 → h * h = 1 → orderOf x = 4) ∧
    (∀ w : PhaseCircle, dbl w = half →
      ¬ RegistersTheClosure w ∧ addOrderOf w = coverClosingLength ∧
        coverClosingLength / closingLength = 2 ∧
        (fourier 1 w = Complex.I ∨ fourier 1 w = -Complex.I)) ∧
    addOrderOf (coverLift 1) = coverClosingLength ∧
    ((∀ z : PhaseCircle, RegistersTheClosure z ↔ z = half) ∧
      addOrderOf half = closingLength ∧ depth closingLength = 1) ∧
    orderOf Complex.I = 4 ∧
    (∀ s : ℂ, radialDisp (gccCollapse s) = 0 * radialDisp s ∧ (gccCollapse s).im = s.im) ∧
    (∀ (s : ℂ) (n : ℤ), radialDisp (s + deckHom n) = radialDisp s) ∧
    (∀ n : ℤ, n ≠ 0 → ∀ C : ℂ → ℂ, ¬ IsReturnFace (fun s => s + deckHom n) C) ∧
    (∀ C : PhaseCircle → PhaseCircle, ¬ IsReturnFace deckτ C) :=
  ⟨the_base_hosts_no_quarter_turn,
   fun one mul hadd hlift => lift_forces_half_turn one mul hadd hlift,
   Complex.I_mul_I,
   fun _ h => norm_forces_half_turn_HH h, fun _ h => norm_forces_half_turn_OO h,
   over_a_half_turn_iff_quarter_turn, quarter_turn_square_is_the_kernel,
   TheCoverMapIsConjugation.the_extension_is_non_split,
   squares_to_minus_one_iff_view,
   fun hx h1 h2 => orderOf_eq_four_of_square_is_an_involution hx h1 h2,
   fun w hw => ⟨(quarter_turn_closes_after_two_passages w hw).1,
     (quarter_turn_closes_after_two_passages w hw).2.1,
     (quarter_turn_closes_after_two_passages w hw).2.2.2.1,
     (quarter_turn_closes_after_two_passages w hw).2.2.2.2⟩,
   addOrderOf_coverLift_one, half_turn_closes_after_one_passage, orderOf_I,
   the_two_returns_act_on_different_registers.1,
   fun s n => (deck_translation_keeps_the_radial s n).1,
   deck_translation_admits_no_return_face, deckτ_admits_no_return_face⟩

/-! ## Axiom footprint -/

#print axioms no_integer_squares_to_minus_one
#print axioms the_base_hosts_no_quarter_turn
#print axioms lift_forces_half_turn
#print axioms new_unit_squares_CC
#print axioms every_lifts_new_unit_squares_to_minus_one
#print axioms quarter_turn_has_order_four
#print axioms negOne_order_two
#print axioms over_a_half_turn_iff_quarter_turn
#print axioms quarter_turn_square_is_the_kernel
#print axioms quarter_turn_order_is_twice_its_shadow
#print axioms a_view_squares_to_minus_one_and_the_ambient_does_not
#print axioms orderOf_eq_four_of_square_is_an_involution
#print axioms addOrderOf_eq_four_of_double_is_an_involution
#print axioms cover_step_order
#print axioms cover_step_order_is_twice_its_double
#print axioms orderOf_I
#print axioms orderOf_I_is_twice_its_square
#print axioms dbl_coverLift_one
#print axioms coverLift_eq_nsmul
#print axioms addOrderOf_coverLift_one
#print axioms cover_step_reads_as_a_mediator
#print axioms half_reads_as_the_mediator_squared
#print axioms quarter_turn_closes_after_two_passages
#print axioms half_turn_closes_after_one_passage
#print axioms deck_translation_keeps_the_radial
#print axioms collapse_commutes_with_the_deck
#print axioms deck_translation_admits_no_return_face
#print axioms deckτ_admits_no_return_face
#print axioms the_two_returns_act_on_different_registers
#print axioms the_lifts_register_on_the_cover_and_the_base_on_the_circle

end RET.Convergence.TheLiftsRegisterOnTheCoverAndTheBaseOnTheCircle
