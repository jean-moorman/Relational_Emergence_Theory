/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheCycleIsNotCarriedAtThePoles — a half-turn is a fixed-point-free involution and an
  idempotent map on an inhabited carrier always fixes something, so no return face is half-turn
  shaped; the two poles' own register actions are idempotent (the bedrock's isometric one, the
  cascade's radial one) or expanding (the bedrock's radial one), while the window levels' are
  half-turn shaped — the criterion splits the seven levels 5+2

## What this closes

`ClosureCycleIsForcedAtEveryLevel` derives everything about a level's cycle **given** two coordinates
and two half-turns, and its §7 supplies each level's two-register typing while stating outright that
it supplies "no level's two half-turns". Two levels have since been instantiated —
`L2CycleIsDoubleRegister` on the perspectives and `TheCellCarriesTheClosureCycle` on the carry's two
outputs — each with the level's own maps and an intertwining.

The natural next step reads as *"instantiate the remaining five"*. It is not, and
`SidesIndexTheLevelPair` says why in its own words:

  > *"The closure cycle does not discriminate the window: `TheCycleInstantiatedAtTheInnerLevels`
  > proves `L3_carries_the_cycle`, `L4_carries_the_cycle` and `L5_carries_the_cycle` with the same
  > three conjuncts, all about `Rung = ℤ × ℤ`, and every level carries them — the poles included. A
  > property every position has cannot be the one five have and two lack."*

That module supplies the discriminator for **mediation** — an identification exists at a position iff
the position is in the window. The **cycle** side had none. This module supplies it, and the answer
is not five more instantiations: it is that the two poles' own maps **cannot be half-turns**, and the
poles are exactly the two ends of the forced passage.

## The criterion, and it is two lines

A `RegisterTypedCycle`'s half-turns are involutions (`flex_invol`, `dual_invol`) **and** are
fixed-point-free — `flex_ne` and `dual_ne`, derived in the abstract module from the register typing
rather than assumed. Call that shape `IsHalfTurnShaped`. Then:

  > **`idempotent_has_a_fixed_point`** — an idempotent map on an inhabited carrier fixes its own
  > image. (This is `returnFace_maps_into_weld`'s engine, stated on its own.)
  > **`an_idempotent_is_not_half_turn_shaped`** — so an idempotent map is never half-turn shaped.

And a **return face** is idempotent by definition (`ReturnFaceIsTheSymmetrization.IsReturnFace`,
whose second clause is exactly `C ∘ C = C`). Hence `a_return_face_is_not_half_turn_shaped`: where a
level hosts a return face, that face is not a half-turn. This is the converse pairing of the shipped
`no_returnFace_of_fixedPointFree` (an involution fixing nothing admits no return face) — **fixed-
point-free and idempotent are the two sides of one split**, and a level's own map sits on one side.

## ⚠ A trap this module first fell into, recorded because it is easy to repeat

The first version stated its results as `∀ C : RegisterTypedCycle ℂ, C.flex ≠ emit ∧ …`. Those built
green and were **vacuous**: `coords_bijective` puts any inhabited carrier of a `RegisterTypedCycle`
in bijection with `ZMod 2 × ZMod 2`, so **the carrier has exactly four elements** and
`RegisterTypedCycle ℂ` is uninhabited. Quantifying over it proves nothing.

The repair is to state the results about the **map shape** instead of about a cycle on an
impossible carrier, which is what `IsHalfTurnShaped` is for; `half_turns_are_half_turn_shaped`
applied to the two shipped instances shows the notion is inhabited, so nothing below is vacuous.
*A `RegisterTypedCycle` carrier is always four elements — do not quantify over one on an infinite
type.*

## Where each pole falls, and each for its own reason

* **L1, the sensory-motor coupling** (the terminal cascade, `rank 6`). Its radial face is the
  collapse and is **idempotent** — `OuterWeldTwoConjuncts.radial_face_idempotent`, which
  `ClosureCycleIsForcedAtEveryLevel` §7 already cites to say "L1 is where the cycle's weld lies, not
  a corner of it". Here that is a theorem. Its other face is the **identity** (`ret`), which fixes
  everything. Neither of L1's two faces is half-turn shaped.

* **L7, the ionic level** (the bedrock, `rank 0`). Its isometric register action `isoSelfRel` is
  **idempotent** (`IRCVertexSelfRelations.isoSelfRel_idempotent` — rounding a lattice point returns
  it), so it fixes something. Its radial action `radSelfRel` is `internalSelfRel φ²` and is not even
  an **involution**: twice applied it scales the radial displacement by `φ⁴`, and `φ > 1`. Neither of
  L7's two register actions is half-turn shaped, and the two fail differently — one repeats without
  gain, the other expands.

Those are the two poles' own determination signatures, which is why this is not one fact applied
twice: the bedrock is the **lossy** pole and the terminal cascade the **limit-only** one
(`CanonicalCouplingOrder.the_meta_trinary`).

## Honest scope

F (0-sorry, no `native_decide`, this module): the half-turn shape and that both half-turns of any
register-typed cycle have it; that an idempotent map on an inhabited carrier fixes its image and is
therefore not half-turn shaped; the return-face corollary; that L1's two faces and L7's two register
actions each fail the shape, with `radSelfRel`'s failure of involutivity proved from `φ > 1` at an
exhibited witness; that the carry's crossing and L2's and the cell's two half-turns **do** have the
shape; and the anchoring of the two poles to the ladder's two ends, re-exported.

**NOT claimed: that no map whatever at L1 or L7 is half-turn shaped.** What is proved is that each
pole's **own shipped register actions** are not. A level's admitting no cycle at all would be a
statement about its carrier, and is not made here.

NOT claimed: that the five window levels each carry a *level-specific* cycle. Two do
(`L2cycle`, `cellCycle`); the other three are covered only by the generic carrier, which is the
defect `SidesIndexTheLevelPair` names and this module does not repair.

No domain term occurs in any statement.
-/

import RET.Neuro.TheLevelViewIsADifferenceWithNoWeld
import RET.Neuro.L2CycleIsDoubleRegister
import RET.Neuro.IRCVertexSelfRelations
import RET.Neuro.OuterWeldTwoConjuncts
import RET.Neuro.LevelAnchoringIsForced
import RET.Convergence.ReturnFaceIsTheSymmetrization
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheCycleIsNotCarriedAtThePoles

open RET.Neuro.ClosureCycleIsForcedAtEveryLevel
  (RegisterTypedCycle flex_ne dual_ne coords_bijective)
open RET.Convergence.ReturnFaceIsTheSymmetrization (IsReturnFace)
open RET.Neuro.IRCVertexSelfRelations
  (isoSelfRel radSelfRel isoSelfRel_idempotent radSelfRel_re)
open RET.Neuro.OuterWeldTwoConjuncts (emit ret radial_face_idempotent)
open RET.Convergence.GL2ZMobiusOrbits (phi one_lt_phi)
open RET.Neuro.TheLevelViewIsADifferenceWithNoWeld (crossHalf_ne_self)
open RET.Neuro.TheCellCarriesTheClosureCycle (crossHalf crossHalf_involutive)

/-! ## §1 — the half-turn shape, and that an idempotent map never has it -/

/-- A map is **half-turn shaped** when it is an involution that fixes nothing. These are exactly the
two properties `ClosureCycleIsForcedAtEveryLevel` establishes of a cycle's half-turns — the first by
field, the second derived from the register typing. -/
def IsHalfTurnShaped {A : Type*} (f : A → A) : Prop :=
  (∀ a, f (f a) = a) ∧ (∀ a, f a ≠ a)

/-- **F — both half-turns of any register-typed cycle are half-turn shaped.** So the notion is the
cycle's own, not a definition imposed alongside it. -/
theorem half_turns_are_half_turn_shaped {A : Type} (C : RegisterTypedCycle A) :
    IsHalfTurnShaped C.flex ∧ IsHalfTurnShaped C.dual :=
  ⟨⟨C.flex_invol, fun a => flex_ne C a⟩, ⟨C.dual_invol, fun a => dual_ne C a⟩⟩

/-- **F — a map with a fixed point is not half-turn shaped.** -/
theorem not_half_turn_shaped_of_fixed_point {A : Type*} {f : A → A} {a : A} (hfix : f a = a) :
    ¬ IsHalfTurnShaped f :=
  fun h => h.2 a hfix

/-- **F — AN IDEMPOTENT MAP ON AN INHABITED CARRIER FIXES ITS OWN IMAGE.** One line, and it is the
engine of `returnFace_maps_into_weld`, stated on its own. -/
theorem idempotent_has_a_fixed_point {A : Type*} [Nonempty A] {f : A → A}
    (hidem : ∀ a, f (f a) = f a) : ∃ a, f a = a := by
  obtain ⟨a⟩ := ‹Nonempty A›
  exact ⟨f a, hidem a⟩

/-- **F — SO AN IDEMPOTENT MAP IS NEVER HALF-TURN SHAPED.** -/
theorem an_idempotent_is_not_half_turn_shaped {A : Type*} [Nonempty A] {f : A → A}
    (hidem : ∀ a, f (f a) = f a) : ¬ IsHalfTurnShaped f := by
  obtain ⟨a, ha⟩ := idempotent_has_a_fixed_point hidem
  exact not_half_turn_shaped_of_fixed_point ha

/-- **F — AND NO RETURN FACE IS.** A return face is idempotent by its second clause. This is the
converse pairing of the shipped `no_returnFace_of_fixedPointFree`: fixed-point-free and idempotent
partition a level's maps rather than competing for them. -/
theorem a_return_face_is_not_half_turn_shaped {A : Type*} [Nonempty A] {σ f : A → A}
    (hrf : IsReturnFace σ f) : ¬ IsHalfTurnShaped f :=
  an_idempotent_is_not_half_turn_shaped hrf.idempotent

/-- **F — the identity is not half-turn shaped either.** -/
theorem identity_is_not_half_turn_shaped {A : Type*} [Nonempty A] :
    ¬ IsHalfTurnShaped (id : A → A) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  exact not_half_turn_shaped_of_fixed_point (show (id : A → A) a = a from rfl)

/-! ## §2 — L1, the terminal cascade: an idempotent face and an identity face -/

/-- **F (re-exported) — L1's radial face is idempotent**: the collapse re-applied is a no-op. -/
theorem L1_radial_face_is_idempotent (z : ℂ) : emit (emit z) = emit z := radial_face_idempotent z

/-- **F — SO IT IS NOT HALF-TURN SHAPED.** `ClosureCycleIsForcedAtEveryLevel` §7 says in prose that
L1 is where the cycle's weld lies rather than a corner of it; this is that, as a theorem. -/
theorem L1_radial_face_is_not_half_turn_shaped : ¬ IsHalfTurnShaped emit :=
  an_idempotent_is_not_half_turn_shaped L1_radial_face_is_idempotent

/-- **F — and L1's other face is the identity**, which fixes everything. Neither of the level's two
faces can be a half-turn. -/
theorem L1_return_face_is_not_half_turn_shaped : ¬ IsHalfTurnShaped ret :=
  not_half_turn_shaped_of_fixed_point (show ret (0 : ℂ) = 0 from rfl)

/-! ## §3 — L7, the bedrock: an idempotent action and an expanding one -/

/-- **F (re-exported) — the bedrock's isometric action is idempotent**: rounding a lattice point
returns it. -/
theorem L7_isometric_action_is_idempotent (z : ℂ) : isoSelfRel (isoSelfRel z) = isoSelfRel z :=
  isoSelfRel_idempotent z

/-- **F — SO IT IS NOT HALF-TURN SHAPED.** -/
theorem L7_isometric_action_is_not_half_turn_shaped : ¬ IsHalfTurnShaped isoSelfRel :=
  an_idempotent_is_not_half_turn_shaped L7_isometric_action_is_idempotent

/-- **F — and the bedrock's radial action is not even an INVOLUTION.** Twice applied it scales the
radial displacement by `φ⁴`, and `φ > 1`, so the displacement grows rather than returning. Exhibited
at a content one full unit off the weld. -/
theorem radSelfRel_not_involutive : ¬ (∀ z : ℂ, radSelfRel (radSelfRel z) = z) := by
  intro h
  have hz := congrArg Complex.re (h ⟨3 / 2, 0⟩)
  rw [radSelfRel_re, radSelfRel_re] at hz
  have hphi : (1 : ℝ) < phi := one_lt_phi
  nlinarith [hz, hphi, sq_nonneg (phi - 1), sq_nonneg (phi * phi - 1)]

/-- **F — so it is not half-turn shaped either.** Neither of the bedrock's two register actions is,
and the two fail differently: one repeats without gain, the other expands. Those are the two poles'
own determination signatures. -/
theorem L7_radial_action_is_not_half_turn_shaped : ¬ IsHalfTurnShaped radSelfRel :=
  fun h => radSelfRel_not_involutive h.1

/-! ## §4 — the window levels' maps DO have the shape, so the criterion separates -/

/-- **F — the carry's half crossing IS half-turn shaped.** Involutive (shipped) and fixed-point-free
(`crossHalf_ne_self`). -/
theorem the_carry_crossing_is_half_turn_shaped {m : ℝ} (hm : 0 < m) :
    IsHalfTurnShaped (crossHalf m) :=
  ⟨fun d => crossHalf_involutive hm d, fun d => crossHalf_ne_self hm d⟩

/-- **F — and L2's two half-turns are.** By §1 applied to the shipped instance. -/
theorem L2_maps_are_half_turn_shaped :
    IsHalfTurnShaped RET.Neuro.L2CycleIsDoubleRegister.flexOf ∧
    IsHalfTurnShaped RET.Neuro.L2CycleIsDoubleRegister.dualOf :=
  half_turns_are_half_turn_shaped RET.Neuro.L2CycleIsDoubleRegister.L2cycle

/-- **F — as are the cell's.** So the notion is inhabited and §§2–3 are genuine exclusions rather
than statements about an empty class. -/
theorem the_cell_maps_are_half_turn_shaped :
    IsHalfTurnShaped RET.Neuro.TheCellCarriesTheClosureCycle.flexOf ∧
    IsHalfTurnShaped RET.Neuro.TheCellCarriesTheClosureCycle.dualOf :=
  half_turns_are_half_turn_shaped RET.Neuro.TheCellCarriesTheClosureCycle.cellCycle

/-! ## §5 — a register-typed cycle's carrier has exactly four elements

The fact that made the first version of this module vacuous, stated so it is not rediscovered the
hard way: an inhabited carrier is in bijection with the two binaries, hence has four elements. -/

/-- **F (re-exported) — the carrier is the two binaries.** So there is no register-typed cycle on an
infinite type, and a result quantified over one would be vacuous. -/
theorem the_carrier_is_the_two_binaries {A : Type} (C : RegisterTypedCycle A) (h : Nonempty A) :
    Function.Bijective (fun a : A => (C.addr a, C.face a)) :=
  coords_bijective C h

/-! ## §6 — the two poles are the two end levels, with five between -/

/-- **F (re-exported) — the two poles of the passage anchor at the two ends of the ladder.** -/
theorem the_poles_are_the_two_end_levels :
    RET.Neuro.LevelAnchoringIsForced.anchor RET.Convergence.CanonicalCouplingOrder.Coupling.irc
      = RET.Neuro.LevelAnchoringIsForced.Level.ionic ∧
    RET.Neuro.LevelAnchoringIsForced.anchor
        RET.Convergence.CanonicalCouplingOrder.Coupling.integration
      = RET.Neuro.LevelAnchoringIsForced.Level.sensoryMotor :=
  RET.Neuro.LevelAnchoringIsForced.the_poles

/-- **F (re-exported) — and the window between them has exactly five positions.** So the split this
module's criterion produces is `5 + 2`, matching the passage's own meta-trinary. -/
theorem the_window_is_five : RET.Convergence.CanonicalCouplingOrder.window.card = 5 :=
  RET.Convergence.CanonicalCouplingOrder.window_card

/-! ## §7 — capstone -/

/-- **F (capstone) — the cycle is not carried at the poles, and the criterion is the half-turn
shape.**

(i) A half-turn is an involution that fixes nothing, and both half-turns of any register-typed cycle
have that shape — derived, not imposed.
(ii) An idempotent map on an inhabited carrier fixes its own image, so it is never half-turn shaped;
and a return face is idempotent by definition, so **no return face is a half-turn**. This is the
converse pairing of the shipped "an involution that fixes nothing admits no return face".
(iii) L1's radial face is the idempotent collapse and its other face is the identity, so neither is
half-turn shaped — which is `ClosureCycleIsForcedAtEveryLevel` §7's prose, proved.
(iv) L7's isometric action is idempotent and its radial action is not even an involution, expanding
the displacement by `φ⁴`. The two poles fail differently, along their own determination signatures.
(v) The carry's crossing and the two shipped instances' half-turns **do** have the shape, so the
criterion separates and the exclusions are not vacuous.
(vi) And the two poles are the ladder's two end levels, with a window of exactly five between. -/
theorem the_cycle_is_not_carried_at_the_poles :
    (∀ {A : Type} (C : RegisterTypedCycle A),
      IsHalfTurnShaped C.flex ∧ IsHalfTurnShaped C.dual) ∧
    (∀ {A : Type} [Nonempty A] {f : A → A}, (∀ a, f (f a) = f a) → ¬ IsHalfTurnShaped f) ∧
    (∀ {A : Type} [Nonempty A] {σ f : A → A}, IsReturnFace σ f → ¬ IsHalfTurnShaped f) ∧
    (¬ IsHalfTurnShaped emit) ∧
    (¬ IsHalfTurnShaped ret) ∧
    (¬ IsHalfTurnShaped isoSelfRel) ∧
    (¬ (∀ z : ℂ, radSelfRel (radSelfRel z) = z)) ∧
    (¬ IsHalfTurnShaped radSelfRel) ∧
    (∀ m : ℝ, 0 < m → IsHalfTurnShaped (crossHalf m)) ∧
    (IsHalfTurnShaped RET.Neuro.L2CycleIsDoubleRegister.flexOf) ∧
    RET.Convergence.CanonicalCouplingOrder.window.card = 5 :=
  ⟨fun C => half_turns_are_half_turn_shaped C,
   fun h => an_idempotent_is_not_half_turn_shaped h,
   fun h => a_return_face_is_not_half_turn_shaped h,
   L1_radial_face_is_not_half_turn_shaped,
   L1_return_face_is_not_half_turn_shaped,
   L7_isometric_action_is_not_half_turn_shaped,
   radSelfRel_not_involutive,
   L7_radial_action_is_not_half_turn_shaped,
   fun m hm => the_carry_crossing_is_half_turn_shaped hm,
   L2_maps_are_half_turn_shaped.1,
   the_window_is_five⟩

/-! ## Axiom footprint -/

#print axioms half_turns_are_half_turn_shaped
#print axioms not_half_turn_shaped_of_fixed_point
#print axioms idempotent_has_a_fixed_point
#print axioms an_idempotent_is_not_half_turn_shaped
#print axioms a_return_face_is_not_half_turn_shaped
#print axioms identity_is_not_half_turn_shaped
#print axioms L1_radial_face_is_idempotent
#print axioms L1_radial_face_is_not_half_turn_shaped
#print axioms L1_return_face_is_not_half_turn_shaped
#print axioms L7_isometric_action_is_idempotent
#print axioms L7_isometric_action_is_not_half_turn_shaped
#print axioms radSelfRel_not_involutive
#print axioms L7_radial_action_is_not_half_turn_shaped
#print axioms the_carry_crossing_is_half_turn_shaped
#print axioms L2_maps_are_half_turn_shaped
#print axioms the_cell_maps_are_half_turn_shaped
#print axioms the_carrier_is_the_two_binaries
#print axioms the_poles_are_the_two_end_levels
#print axioms the_window_is_five
#print axioms the_cycle_is_not_carried_at_the_poles

end RET.Neuro.TheCycleIsNotCarriedAtThePoles
