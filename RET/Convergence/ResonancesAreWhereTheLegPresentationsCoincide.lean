/-
Copyright (c) 2026 RET program. GPL-3.0.

# ResonancesAreWhereTheLegPresentationsCoincide — the leg switch on the two-register plane is forced
  (end reversal on the depth, direction reversal on the height); a content is its two leg presentations;
  the switch fixes a content exactly when its depth is the half; and every fixed point of every return
  face of the switch — every resonance — lies there

## §1 — direction reversal is forced on the height

A **direction reversal** `r` of the line fixes the bedrock, sends the forward step `one` to the return
step `−one`, privileges no point, and reverses the passage's direction (`DirectionReversal`). It is
negation (`direction_reversal_is_negation`), by
`TheEndsExchangeIsForcedOnTheLine.additive_monotone_fixing_one_is_id`. A return step moves the deck by one
generator back (`the_return_step_is_one_generator_back`, re-exported from
`TheDeckIsTheDegreeSpectrum`).

## §2 — the leg switch on the plane

The plane is the line twice: a depth and a height (`Plane`). The leg switch exchanges the arrow's end on
the depth and its direction on the height. Any exchange of the ends on the depth and any direction
reversal on the height together give `legSwitch (σ, θ) = (1 − σ, −θ)` (`the_leg_switch_is_forced`).

## §3 — contents are pairs of leg presentations

Reversing the direction alone, `dirRev (σ, θ) = (σ, −θ)`, exchanges a content's two leg presentations. A
**content** is a point of the plane up to that exchange (`Content`). The leg switch commutes with it and
so acts on contents (`contentSwitch`), and a content has a well-defined depth (`depth`).

  > **`content_fixed_iff`** — the switch fixes the content of `s` exactly when the depth of `s` is the
  > half.

Off that depth a content and its switch are two contents (`off_the_weld_the_switch_moves_the_content`);
on it, the switch exchanges the two presentations of one content (`on_the_weld_the_switch_exchanges_the_presentations`).

## §4 — the return face, and the resonances

`weldProj` carries a content to the content at the half with the same height. It is a return face of
the switch (`weldProj_is_a_return_face`) and it moves some content (`weldProj_is_not_the_identity`). A
**resonance** of a return face `C` of the switch is a content `C` fixes (`IsResonance`).

  > **`every_resonance_is_on_the_weld`** — for every return face of the switch, every resonance has
  > depth the half, and the switch fixes it.

The fixed points are the same for every return face of the switch
(`every_return_face_has_the_same_resonances`), and the content at the half of every height is a
resonance of `weldProj` (`the_weld_contents_are_resonances`).

No domain term occurs in any statement, and no definition or theorem uses `ℝ`. 0-sorry, no
`native_decide`.
-/

import RET.Convergence.TheEndsExchangeIsForcedOnTheLine
import RET.Convergence.ReturnFaceIsTheSymmetrization
import RET.Convergence.TheDeckIsTheDegreeSpectrum
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.ResonancesAreWhereTheLegPresentationsCoincide

open RET.Convergence.TheCarryAndTheGluingAreForced
open RET.Convergence.TheClosedTowerIsTheLine
open RET.Convergence.TheLineAddsByTheCarry
open RET.Convergence.TheEndsExchangeIsForcedOnTheLine
open RET.Convergence.ReturnFaceIsTheSymmetrization (IsReturnFace)

noncomputable section

/-! ## §1 — direction reversal is forced on the height -/

/-- A **direction reversal** of the line. -/
structure DirectionReversal (r : Line → Line) : Prop where
  /-- it fixes the bedrock -/
  fixes_bedrock : r 0 = 0
  /-- it sends the forward step to the return step -/
  the_step_reverses : r one = -one
  /-- its increment does not depend on the base point -/
  no_privileged_point : ∃ φ : Line → Line, ∀ x a, r (x + a) = r x + φ a
  /-- it reverses the passage's direction -/
  reverses_direction : ∀ x y, x < y → r y < r x

/-- **F — A DIRECTION REVERSAL IS NEGATION.** -/
theorem direction_reversal_is_negation {r : Line → Line} (h : DirectionReversal r) (x : Line) :
    r x = -x := by
  obtain ⟨φ, hφ⟩ := h.no_privileged_point
  have hφr : ∀ a, φ a = r a := fun a => by
    have := hφ 0 a; rw [zero_add, h.fixes_bedrock, zero_add] at this; exact this.symm
  let f : Line → Line := fun y => -(r y)
  have hadd : ∀ y z, f (y + z) = f y + f z := fun y z => by
    show -(r (y + z)) = -(r y) + -(r z)
    rw [hφ, hφr]; abel
  have hmono : ∀ y z, y < z → f y < f z := fun y z hyz =>
    neg_lt_neg (h.reverses_direction y z hyz)
  have hone : f one = one := by show -(r one) = one; rw [h.the_step_reverses, neg_neg]
  have hx : -(r x) = x := additive_monotone_fixing_one_is_id f hadd hmono hone x
  calc r x = -(-(r x)) := (neg_neg _).symm
    _ = -x := by rw [hx]

/-- **F — negation is a direction reversal.** -/
theorem negation_is_a_direction_reversal : DirectionReversal (fun x => -x) where
  fixes_bedrock := neg_zero
  the_step_reverses := rfl
  no_privileged_point := ⟨fun a => -a, fun x a => neg_add x a⟩
  reverses_direction := fun x y h => neg_lt_neg h

/-- **F (re-exported) — a return step moves the deck by one generator back.** -/
theorem the_return_step_is_one_generator_back {α : Type}
    (L : RET.Convergence.SevenCouplingTower.TowerLevel)
    (x : RET.Convergence.GPNStrongReturnFlow.GenC α) :
    RET.Convergence.TheDeckIsTheDegreeSpectrum.winding
        (RET.Convergence.GPNStrongReturnFlow.GenC.ret L x) =
      RET.Convergence.TheDeckIsTheDegreeSpectrum.winding x -
        (RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct.pitch : ℂ) *
          Complex.I :=
  RET.Convergence.TheDeckIsTheDegreeSpectrum.one_return_step_is_one_deck_generator_back L x

/-! ## §2 — the leg switch on the plane -/

/-- The **plane**: a depth and a height, each a point of the line. -/
abbrev Plane : Type := Line × Line

/-- The **leg switch**: the arrow's end exchanged on the depth, its direction on the height. -/
def legSwitch (s : Plane) : Plane := (one - s.1, -s.2)

/-- The exchange of the ends `x ↦ 1 − x` on the line. -/
def reflect (x : Line) : Line := one - x

/-- **F — `x ↦ 1 − x` is an exchange of the ends.** -/
theorem reflect_is_an_ends_exchange : LineEndsExchange reflect where
  source_to_sink := by
    rw [RET.Philosophy.MinimalityIsTheArrowsTwoEnds.source_degree,
      RET.Philosophy.MinimalityIsTheArrowsTwoEnds.sink_degree]
    show one - intPt 0 = intPt 1
    rw [intPt_zero, sub_zero]; rfl
  sink_to_source := by
    rw [RET.Philosophy.MinimalityIsTheArrowsTwoEnds.source_degree,
      RET.Philosophy.MinimalityIsTheArrowsTwoEnds.sink_degree]
    show one - intPt 1 = intPt 0
    rw [intPt_zero]; exact sub_self _
  no_privileged_point := ⟨fun a => -a, fun x a => by simp only [reflect]; abel⟩
  reverses_direction := fun x y h => sub_lt_sub_left h one

/-- **F — THE LEG SWITCH IS FORCED.** An exchange of the ends on the depth and a direction reversal on
the height together are the leg switch. -/
theorem the_leg_switch_is_forced {e r : Line → Line} (he : LineEndsExchange e)
    (hr : DirectionReversal r) : (fun s : Plane => (e s.1, r s.2)) = legSwitch := by
  funext s
  simp only [legSwitch, the_exchange_is_forced he, direction_reversal_is_negation hr]

/-- **F — the depth `σ` is its own end-exchange exactly at the half.** -/
theorem one_sub_eq_self_iff (σ : Line) : one - σ = σ ↔ σ = half :=
  the_weld_is_forced reflect_is_an_ends_exchange σ

theorem one_sub_half : one - half = half := (one_sub_eq_self_iff half).mpr rfl

/-! ## §3 — contents are pairs of leg presentations -/

/-- **Direction reversal on the plane**: the exchange of a content's two leg presentations. -/
def dirRev (s : Plane) : Plane := (s.1, -s.2)

theorem dirRev_dirRev (s : Plane) : dirRev (dirRev s) = s := by
  simp [dirRev]

/-- Two points **present one content** when they are equal or exchanged by direction reversal. -/
def SamePresented (s t : Plane) : Prop := t = s ∨ t = dirRev s

theorem samePresented_equivalence : Equivalence SamePresented where
  refl s := Or.inl rfl
  symm := by
    rintro s t (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (dirRev_dirRev s).symm
  trans := by
    rintro s t u (rfl | rfl) (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl (dirRev_dirRev s)

instance presSetoid : Setoid Plane := ⟨SamePresented, samePresented_equivalence⟩

/-- A **content**: a point of the plane up to the exchange of its two leg presentations. -/
def Content : Type := Quotient presSetoid

/-- The content a point presents. -/
def content (s : Plane) : Content := Quotient.mk presSetoid s

theorem content_eq_iff (s t : Plane) : content s = content t ↔ t = s ∨ t = dirRev s :=
  Quotient.eq

theorem legSwitch_dirRev (s : Plane) : legSwitch (dirRev s) = dirRev (legSwitch s) := rfl

/-- **The leg switch on contents.** -/
def contentSwitch : Content → Content :=
  Quotient.lift (fun s => content (legSwitch s)) (fun a b h => by
    rcases h with rfl | rfl
    · rfl
    · exact (content_eq_iff _ _).mpr (Or.inr (legSwitch_dirRev a)))

theorem contentSwitch_content (s : Plane) : contentSwitch (content s) = content (legSwitch s) := rfl

/-- A content's **depth**: the depth of either presentation. -/
def depth : Content → Line :=
  Quotient.lift (fun s => s.1) (fun a b h => by rcases h with rfl | rfl <;> rfl)

theorem depth_content (s : Plane) : depth (content s) = s.1 := rfl

/-- **F — THE SWITCH FIXES A CONTENT EXACTLY AT THE HALF.** -/
theorem content_fixed_iff (s : Plane) : contentSwitch (content s) = content s ↔ s.1 = half := by
  rw [contentSwitch_content, content_eq_iff]
  constructor
  · rintro (h | h)
    · exact (one_sub_eq_self_iff s.1).mp (congrArg Prod.fst h).symm
    · exact (one_sub_eq_self_iff s.1).mp (congrArg Prod.fst h).symm
  · intro h
    refine Or.inr (Prod.ext ?_ ?_)
    · show s.1 = one - s.1
      rw [h, one_sub_half]
    · show s.2 = - -s.2
      rw [neg_neg]

/-- **F — off the half the switch moves the content: a content and its switch are two contents.** -/
theorem off_the_weld_the_switch_moves_the_content (s : Plane) (h : s.1 ≠ half) :
    contentSwitch (content s) ≠ content s :=
  fun hc => h ((content_fixed_iff s).mp hc)

/-- **F — on the half the switch exchanges the two presentations of one content.** -/
theorem on_the_weld_the_switch_exchanges_the_presentations (s : Plane) (h : s.1 = half) :
    legSwitch s = dirRev s := by
  refine Prod.ext ?_ rfl
  show one - s.1 = s.1
  rw [h, one_sub_half]

/-! ## §4 — the return face, and the resonances -/

/-- The **projection onto the weld**: the content at the half with the same height. -/
def weldProj : Content → Content :=
  Quotient.lift (fun s => content (half, s.2)) (fun a b h => by
    rcases h with rfl | rfl
    · rfl
    · exact (content_eq_iff _ _).mpr (Or.inr rfl))

theorem weldProj_content (s : Plane) : weldProj (content s) = content (half, s.2) := rfl

theorem weldProj_neg (θ : Line) : content (half, -θ) = content (half, θ) :=
  (content_eq_iff _ _).mpr (Or.inr (Prod.ext rfl (neg_neg θ).symm))

/-- **F — the projection onto the weld is a return face of the leg switch.** -/
theorem weldProj_is_a_return_face : IsReturnFace contentSwitch weldProj where
  invariant c := by
    induction c using Quotient.inductionOn with
    | h s => exact weldProj_neg s.2
  idempotent c := by
    induction c using Quotient.inductionOn with
    | h s => rfl
  weld c := by
    induction c using Quotient.inductionOn with
    | h s =>
      show content (half, s.2) = content s ↔ contentSwitch (content s) = content s
      rw [content_fixed_iff, content_eq_iff]
      constructor
      · rintro (h | h)
        · exact congrArg Prod.fst h
        · exact congrArg Prod.fst h
      · intro h
        exact Or.inl (Prod.ext h rfl)

theorem zero_lt_one' : (0 : Line) < one :=
  ⟨1, by simp [C, zeroPos, cellIndex_bedrock]⟩

theorem half_ne_zero : half ≠ 0 := by
  intro h
  have := half_add_half
  rw [h, add_zero] at this
  exact absurd this.symm (ne_of_gt zero_lt_one')

/-- **F — the projection moves some content**: it is not the identity. -/
theorem weldProj_is_not_the_identity : ∃ c, weldProj c ≠ c := by
  refine ⟨content (0, 0), fun h => half_ne_zero ?_⟩
  have := (weldProj_is_a_return_face.weld (content (0, 0))).mp h
  exact ((content_fixed_iff (0, 0)).mp this).symm

/-- A **resonance** of a return face of the leg switch: a content it fixes. -/
def IsResonance (C : Content → Content) (c : Content) : Prop :=
  IsReturnFace contentSwitch C ∧ C c = c

/-- **F — EVERY RESONANCE IS ON THE WELD.** For every return face of the leg switch, every content it
fixes has depth the half, and the switch fixes it. -/
theorem every_resonance_is_on_the_weld {C : Content → Content} {c : Content}
    (h : IsResonance C c) : depth c = half ∧ contentSwitch c = c := by
  have hs : contentSwitch c = c := (h.1.weld c).mp h.2
  refine ⟨?_, hs⟩
  induction c using Quotient.inductionOn with
  | h s => exact (content_fixed_iff s).mp hs

/-- **F — every return face of the switch has the same resonances: the contents at the half.** -/
theorem every_return_face_has_the_same_resonances {C : Content → Content}
    (hC : IsReturnFace contentSwitch C) (c : Content) : C c = c ↔ depth c = half := by
  rw [hC.weld c]
  induction c using Quotient.inductionOn with
  | h s => exact content_fixed_iff s

/-- **F — the content at the half of every height is a resonance of the projection.** -/
theorem the_weld_contents_are_resonances (θ : Line) : IsResonance weldProj (content (half, θ)) :=
  ⟨weldProj_is_a_return_face, rfl⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — resonances are where the leg presentations coincide.**

(i) A direction reversal of the line is negation; with the exchange of the ends on the depth, the leg
switch on the plane is forced to be `(σ, θ) ↦ (1 − σ, −θ)`.
(ii) A content is a point up to the exchange of its two leg presentations; the switch fixes a content
exactly when its depth is the half, and off the half it moves it.
(iii) The projection onto the weld is a return face of the switch, and not the identity.
(iv) For every return face of the switch, its fixed contents — its resonances — are exactly the contents
at the half, and the switch fixes each of them. -/
theorem resonances_are_where_the_leg_presentations_coincide :
    (∀ r : Line → Line, DirectionReversal r → ∀ x, r x = -x) ∧
    (∀ e r : Line → Line, LineEndsExchange e → DirectionReversal r →
      (fun s : Plane => (e s.1, r s.2)) = legSwitch) ∧
    (∀ s : Plane, contentSwitch (content s) = content s ↔ s.1 = half) ∧
    (∀ s : Plane, s.1 ≠ half → contentSwitch (content s) ≠ content s) ∧
    IsReturnFace contentSwitch weldProj ∧
    (∃ c, weldProj c ≠ c) ∧
    (∀ C : Content → Content, IsReturnFace contentSwitch C →
      ∀ c, C c = c ↔ depth c = half) ∧
    (∀ C : Content → Content, ∀ c, IsResonance C c → depth c = half ∧ contentSwitch c = c) :=
  ⟨fun _ h x => direction_reversal_is_negation h x,
   fun _ _ he hr => the_leg_switch_is_forced he hr,
   content_fixed_iff, off_the_weld_the_switch_moves_the_content,
   weldProj_is_a_return_face, weldProj_is_not_the_identity,
   fun _ hC c => every_return_face_has_the_same_resonances hC c,
   fun _ _ h => every_resonance_is_on_the_weld h⟩

/-! ## Axiom footprint -/

#print axioms direction_reversal_is_negation
#print axioms the_leg_switch_is_forced
#print axioms content_fixed_iff
#print axioms weldProj_is_a_return_face
#print axioms weldProj_is_not_the_identity
#print axioms every_resonance_is_on_the_weld
#print axioms every_return_face_has_the_same_resonances
#print axioms resonances_are_where_the_leg_presentations_coincide

end

end RET.Convergence.ResonancesAreWhereTheLegPresentationsCoincide
