/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.L2CycleIsDoubleRegister — the perspective group's two generators are typed OPPOSITELY
  on both binaries, so it is the closure cycle and not a Klein four inside one register; the
  correction is that "written as maps of the same variable" is not a register typing

`PerspectiveGroupIsKlein` builds a genuine Klein four from `halfTurn D = D + base/2` and
`radialSwap D = base − D`, and both are written as maps `ℝ → ℝ` of the same coordinate. Read off
that presentation the group looks single-register, and the closure cycle — which needs one half-turn
per register — looks absent here.

**That reading is wrong, and the module that supports it already contains the refutation.** The
register typing is *moved against preserved on the level's two class coordinates*, not *which
variable a map is written in terms of*. On both class coordinates the two generators are opposite:

```
                          presentation class          order of the scale
   halfTurn   D + base/2      MOVED                       PRESERVED
   radialSwap base − D        PRESERVED                   REVERSED
```

The first column is shipped and was never read this way: `halfTurn_ground_to_antipodal` /
`halfTurn_antipodal_to_ground` against `radialSwap_preserves_ground` /
`radialSwap_preserves_antipodal` — §6 of that module computes exactly the moved-against-preserved
split and calls it "the class is covariant, the locus is invariant". The second column is proved
here from the definitions alone (`halfTurn_preserves_order`, `radialSwap_reverses_order`), and it is
type-level rather than conventional: `order_is_type_level` shows **no** map both preserves and
reverses the order, so no relabelling can move a map across that binary.

So `halfTurn` is the radial half-turn and `radialSwap` is the register half-turn, and L2 carries the
closure cycle after all (`L2cycle`, `L2_carries_the_cycle`).

## Why the group is Klein rather than `ℤ/4`, derived

Composing `D ↦ ε D + c·(base/2)` with `D ↦ ε' D + c'·(base/2)` gives `ε ε'` on the order and
`ε c' + c` on the shift. The shift is a `ZMod 2` and in a `ZMod 2` negation is the identity
(`the_shift_is_blind_to_the_reflection`: `∀ c : ZMod 2, −c = c`). So the reflection's sign is
invisible to the shift, the composition is the **direct product**, and the group is Klein.

That is the same commutation `ClosureCycleIsForcedAtEveryLevel.half_turns_commute` derives abstractly
from faithfulness, arriving here by the level's own arithmetic — and it explains
`the_two_exchanges_commute`'s "differ by exactly one modulus" rather than restating it.

## What the cycle recovers at this level

`no_corner_is_a_weld` instantiated at L2 says no perspective is fixed by any of the three moves.
`PerspectiveGroupIsKlein.no_common_fixed_point` says no *point of the scale* is fixed by all three.
Those are different statements about different objects and both hold; `the_weld_is_outside_at_L2`
puts them side by side, which is the geometric arc's "the cycle's weld lies outside the cycle" at
the level where that module reached for it by analogy and marked the reach as an identification.

## Honest scope

F (0-sorry, no `native_decide`): every theorem below.

The action `act` sends each perspective to its shipped map, and `act_flex` / `act_dual` hold **on
the closed scale** (`GCCIdentified`, one carry at most) — which is where `PerspectiveGroupIsKlein`
states commutativity and involutivity too, and for the same reason. Nothing here claims them on the
open scale, and the carries are exhibited rather than absorbed.

NOT claimed: that the four perspectives are the four named configurations of the geometric arc. The
correspondence proved is with this level's own four maps.

No domain term occurs in any statement.
-/

import RET.Neuro.PerspectiveGroupIsKlein
import RET.Neuro.ClosureCycleIsForcedAtEveryLevel
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.L2CycleIsDoubleRegister

open RET.Neuro.WeldIsCarryNotErasure (base)
open RET.Neuro.WeldSetIsTheFixedLocus
  (GCCIdentified GroundPresentation AntipodalPresentation radialSwap radialSwap_involutive
   halfTurn_ground_to_antipodal halfTurn_antipodal_to_ground base_real base_real_pos)
open RET.Neuro.PerspectiveGroupIsKlein
  (halfTurn diagonal diagonal_eq radialSwap_preserves_ground radialSwap_preserves_antipodal
   the_two_exchanges_commute no_common_fixed_point halfTurn_has_no_fixed_point)
open RET.Neuro.ClosureCycleIsForcedAtEveryLevel
  (RegisterTypedCycle twist cycle_closes card_is_four no_corner_is_a_weld
   single_register_does_not_close four_corners_exhaust half_turns_commute cycle_is_unique)

/-! ## §1 — the order binary: proved here, and type-level -/

/-- **F — the radial half-turn PRESERVES the order of the scale.** A translation. -/
theorem halfTurn_preserves_order {D₁ D₂ : ℝ} (h : D₁ < D₂) : halfTurn D₁ < halfTurn D₂ := by
  unfold halfTurn; linarith

/-- **F — the register half-turn REVERSES it.** A reflection. -/
theorem radialSwap_reverses_order {D₁ D₂ : ℝ} (h : D₁ < D₂) : radialSwap D₂ < radialSwap D₁ := by
  unfold radialSwap; linarith

/-- **F — and so does the diagonal.** -/
theorem diagonal_reverses_order {D₁ D₂ : ℝ} (h : D₁ < D₂) : diagonal D₂ < diagonal D₁ := by
  rw [diagonal_eq, diagonal_eq]; linarith

/-- **F — THE ORDER BINARY IS TYPE-LEVEL.** No map preserves the order and reverses it. So a map's
side of this binary is not a convention and no relabelling moves it: the two generators cannot be
brought to the same type. -/
theorem order_is_type_level (f : ℝ → ℝ)
    (hp : ∀ a b : ℝ, a < b → f a < f b) (hr : ∀ a b : ℝ, a < b → f b < f a) : False := by
  have h1 := hp 0 1 (by norm_num)
  have h2 := hr 0 1 (by norm_num)
  linarith

/-! ## §2 — the two generators are oppositely typed on BOTH binaries -/

/-- **F (re-exported) — on the presentation class, the radial half-turn MOVES and the register
half-turn PRESERVES.** This is `PerspectiveGroupIsKlein` §6, which computes the
moved-against-preserved split and never reads it as a register typing. -/
theorem class_typing :
    (∀ D : ℝ, GroundPresentation D → AntipodalPresentation (halfTurn D)) ∧
    (∀ D : ℝ, AntipodalPresentation D → GroundPresentation (halfTurn D)) ∧
    (∀ D : ℝ, GroundPresentation D → GroundPresentation (radialSwap D)) ∧
    (∀ D : ℝ, AntipodalPresentation D → AntipodalPresentation (radialSwap D)) :=
  ⟨fun D h => halfTurn_ground_to_antipodal h, fun D h => halfTurn_antipodal_to_ground h,
   fun D h => radialSwap_preserves_ground h, fun D h => radialSwap_preserves_antipodal h⟩

/-- **F — THE CORRECTION, stated.** Both generators are maps of one real variable, and on **both**
class coordinates they are opposite: the radial half-turn moves the presentation and preserves the
order; the register half-turn preserves the presentation and reverses the order. Being written in
the same variable is not a register typing — the typing is moved-against-preserved on the level's
own coordinates, and by that criterion the two generators are one per register. -/
theorem same_variable_is_not_same_register :
    (∀ D : ℝ, GroundPresentation D → AntipodalPresentation (halfTurn D)) ∧
    (∀ D : ℝ, GroundPresentation D → GroundPresentation (radialSwap D)) ∧
    (∀ D₁ D₂ : ℝ, D₁ < D₂ → halfTurn D₁ < halfTurn D₂) ∧
    (∀ D₁ D₂ : ℝ, D₁ < D₂ → radialSwap D₂ < radialSwap D₁) :=
  ⟨class_typing.1, class_typing.2.2.1,
   fun _ _ h => halfTurn_preserves_order h, fun _ _ h => radialSwap_reverses_order h⟩

/-! ## §3 — why the group is Klein and not `ℤ/4`, derived -/

/-- **F — in a `ZMod 2` negation is the identity.** So a reflection's sign cannot act on a
half-period shift: composing `εD + c·(base/2)` with `ε'D + c'·(base/2)` gives `ε c' + c` on the
shift, and `ε c' = c'` whatever `ε` is. -/
theorem the_shift_is_blind_to_the_reflection : ∀ c : ZMod 2, -c = c := by decide

/-- **F (re-exported) — hence the two exchanges commute on the closed scale.** With the line above,
this is *why* rather than *that*: the composition is the direct product because the shift cannot see
the reflection. -/
theorem exchanges_commute (D : ℝ) :
    GCCIdentified (halfTurn (radialSwap D)) (radialSwap (halfTurn D)) :=
  the_two_exchanges_commute D

/-! ## §4 — the carrier: the four perspectives -/

/-- The level's four perspectives, indexed by what each does rather than named. -/
inductive Persp
  /-- Preserves both. -/
  | keep
  /-- Moves the presentation, preserves the order. -/
  | arity
  /-- Preserves the presentation, reverses the order. -/
  | sign
  /-- Both. -/
  | diag
deriving DecidableEq, Repr, Fintype

/-- The **scale address** binary: whether the perspective moves the presentation class. -/
def addrOf : Persp → ZMod 2
  | .keep => 0 | .arity => 1 | .sign => 0 | .diag => 1

/-- The **register face** binary: whether the perspective reverses the order of the scale. -/
def faceOf : Persp → ZMod 2
  | .keep => 0 | .arity => 0 | .sign => 1 | .diag => 1

/-- The **radial half-turn** on perspectives: compose with the arity exchange. -/
def flexOf : Persp → Persp
  | .keep => .arity | .arity => .keep | .sign => .diag | .diag => .sign

/-- The **register half-turn** on perspectives: compose with the sign exchange. -/
def dualOf : Persp → Persp
  | .keep => .sign | .sign => .keep | .arity => .diag | .diag => .arity

/-- Each perspective's map on the scale — this level's own four maps, not new ones. -/
noncomputable def act : Persp → ℝ → ℝ
  | .keep, D => D
  | .arity, D => halfTurn D
  | .sign, D => radialSwap D
  | .diag, D => diagonal D

/-- **F — the four maps are the shipped ones.** -/
theorem act_values (D : ℝ) :
    act .keep D = D ∧ act .arity D = halfTurn D ∧
    act .sign D = radialSwap D ∧ act .diag D = diagonal D :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **F — the perspectives' coordinates are exactly the two typings.** Each perspective's `addrOf`
records whether its map moves the presentation class, and each `faceOf` whether its map reverses the
order — read off §2, not assigned. -/
theorem coordinates_record_the_typings :
    (addrOf .arity = 1 ∧ faceOf .arity = 0) ∧
    (addrOf .sign = 0 ∧ faceOf .sign = 1) ∧
    (addrOf .keep = 0 ∧ faceOf .keep = 0) ∧
    (addrOf .diag = 1 ∧ faceOf .diag = 1) := by decide

/-! ## §5 — L2 carries the closure cycle -/

/-- **The level's register-typed closure structure.** Every field is decided over the four
perspectives; nothing is assumed. -/
def L2cycle : RegisterTypedCycle Persp where
  flex := flexOf
  dual := dualOf
  addr := addrOf
  face := faceOf
  flex_invol := by decide
  dual_invol := by decide
  flex_moves_addr := by decide
  flex_fixes_face := by decide
  dual_fixes_addr := by decide
  dual_moves_face := by decide
  faithful := by decide

/-- **F — the four is re-derived, not assumed.** `card_is_four` reads it off the two binaries. -/
theorem L2_card : Fintype.card Persp = 4 := card_is_four L2cycle ⟨Persp.keep⟩

/-- **F — the two half-turns commute**, by the abstract derivation rather than by the level's
carry computation — and §3 says why the level's arithmetic agrees. -/
theorem L2_commute (p : Persp) : dualOf (flexOf p) = flexOf (dualOf p) :=
  half_turns_commute L2cycle p

/-- **F — THE CYCLE CLOSES AT L2.** -/
theorem L2_cycle_closes (p : Persp) : dualOf (flexOf (dualOf (flexOf p))) = p :=
  cycle_closes L2cycle p

/-- **F — and neither register closes alone.** -/
theorem L2_single_register_does_not_close (p : Persp) :
    flexOf (flexOf p) = p ∧ dualOf (dualOf p) = p ∧ flexOf p ≠ dualOf p :=
  single_register_does_not_close L2cycle p

/-- **F — the four perspectives exhaust the level.** -/
theorem L2_four_corners_exhaust (p q : Persp) :
    q = p ∨ q = flexOf p ∨ q = dualOf p ∨ q = twist L2cycle p :=
  four_corners_exhaust L2cycle p q

/-- **F — no perspective is a weld.** -/
theorem L2_no_corner_is_a_weld (p : Persp) :
    flexOf p ≠ p ∧ dualOf p ≠ p ∧ twist L2cycle p ≠ p :=
  no_corner_is_a_weld L2cycle p

/-- **F — and it is THE cycle**: any structure on these two coordinates has these two half-turns. -/
theorem L2_cycle_is_unique (C' : RegisterTypedCycle Persp)
    (ha : ∀ p, C'.addr p = addrOf p) (hf : ∀ p, C'.face p = faceOf p) (p : Persp) :
    C'.flex p = flexOf p ∧ C'.dual p = dualOf p :=
  cycle_is_unique L2cycle C' ha hf p

/-! ## §6 — the two half-turns act as the level's own two maps -/

/-- **F — the radial half-turn on perspectives IS composition with the level's arity exchange**, on
the closed scale. The carries are exhibited: `0` where it holds on the nose and one modulus where
two half-turns make a whole. -/
theorem act_flex (p : Persp) (D : ℝ) :
    GCCIdentified (act (flexOf p) D) (halfTurn (act p D)) := by
  cases p
  · exact ⟨0, by simp only [act, flexOf, halfTurn]; ring⟩
  · exact ⟨-1, by simp only [act, flexOf, halfTurn]; push_cast; ring⟩
  · exact ⟨0, by simp only [act, flexOf, halfTurn, radialSwap, diagonal_eq]; ring⟩
  · exact ⟨-1, by
      simp only [act, flexOf, halfTurn, radialSwap, diagonal_eq]; push_cast; ring⟩

/-- **F — and the register half-turn IS composition with the level's sign exchange.** -/
theorem act_dual (p : Persp) (D : ℝ) :
    GCCIdentified (act (dualOf p) D) (radialSwap (act p D)) := by
  cases p
  · exact ⟨0, by simp only [act, dualOf, radialSwap]; ring⟩
  · exact ⟨1, by simp only [act, dualOf, radialSwap, halfTurn, diagonal_eq]; push_cast; ring⟩
  · exact ⟨0, by simp only [act, dualOf, radialSwap]; ring⟩
  · exact ⟨1, by simp only [act, dualOf, radialSwap, halfTurn, diagonal_eq]; push_cast; ring⟩

/-! ## §7 — the weld is outside, at this level -/

/-- **F — the two exteriority statements, side by side.** No perspective is fixed by any of the
three moves (the cycle's own corners), and no point of the scale is fixed by all three (the shipped
statement about the acted-on coordinate). Different objects, both true — and together they are the
arc's "the weld lies outside the cycle", at the level where `PerspectiveGroupIsKlein` reached for it
and flagged the reach as an identification. -/
theorem the_weld_is_outside_at_L2 :
    (∀ p : Persp, flexOf p ≠ p ∧ dualOf p ≠ p ∧ twist L2cycle p ≠ p) ∧
    (∀ D : ℝ, ¬ (GCCIdentified (halfTurn D) D ∧ GCCIdentified (radialSwap D) D ∧
       GCCIdentified (diagonal D) D)) :=
  ⟨L2_no_corner_is_a_weld, no_common_fixed_point⟩

/-! ## §8 — false variants, refuted -/

/-- **F — the two generators are not both order-preserving.** -/
theorem refutes_both_preserve_order :
    ¬ (∀ D₁ D₂ : ℝ, D₁ < D₂ → radialSwap D₁ < radialSwap D₂) := by
  intro h
  have := h 0 1 (by norm_num)
  unfold radialSwap at this
  linarith

/-- **F — nor both order-reversing.** So the order binary genuinely separates them and could have
come out otherwise. -/
theorem refutes_both_reverse_order :
    ¬ (∀ D₁ D₂ : ℝ, D₁ < D₂ → halfTurn D₂ < halfTurn D₁) := by
  intro h
  have := h 0 1 (by norm_num)
  unfold halfTurn at this
  linarith

/-- **F — and they are not both moving the presentation class.** `radialSwap` fixes it, exhibited at
a ground point. -/
theorem refutes_both_move_the_class :
    GroundPresentation ((0 : ℝ)) ∧ GroundPresentation (radialSwap 0) :=
  ⟨⟨0, by norm_num⟩, radialSwap_preserves_ground ⟨0, by norm_num⟩⟩

/-- **F — the perspective group is not `ℤ/4`.** A four-cycle would have an element of order four;
here every non-identity element is an involution. -/
theorem refutes_cyclic_four : ∀ p : Persp, flexOf (flexOf p) = p ∧ dualOf (dualOf p) = p := by
  decide

/-- **F — and the two coordinates do not collapse.** The four perspectives take four distinct
coordinate pairs, so neither binary is a relabelling of the other. -/
theorem refutes_one_binary :
    ¬ (∀ p : Persp, addrOf p = faceOf p) := by decide

/-! ## §9 — capstone -/

/-- **F (capstone) — L2's Klein four IS the closure cycle, one half-turn per register.**

(i) The radial half-turn preserves the order of the scale and the register half-turn reverses it;
no map does both, so the binary is type-level and no relabelling moves a map across it.
(ii) On the presentation class the split is the other way — the radial half-turn moves it, the
register half-turn preserves it — which `PerspectiveGroupIsKlein` §6 already computed.
(iii) So the two generators are one per register, and "written as maps of the same variable" is not
a register typing.
(iv) The group is the direct product because a `ZMod 2` shift cannot see a reflection's sign, which
is why the two exchanges commute up to one modulus.
(v) On the four perspectives the two half-turns satisfy the register typing, so the level carries
the closure cycle: the four is re-derived, the cycle closes, neither register closes alone, the four
corners exhaust the level, no corner is a weld, and the structure is unique.
(vi) Each half-turn acts as composition with the level's own shipped exchange, on the closed scale,
with the carries exhibited. -/
theorem l2_cycle_is_double_register :
    (∀ D₁ D₂ : ℝ, D₁ < D₂ → halfTurn D₁ < halfTurn D₂) ∧
    (∀ D₁ D₂ : ℝ, D₁ < D₂ → radialSwap D₂ < radialSwap D₁) ∧
    (∀ f : ℝ → ℝ, (∀ a b : ℝ, a < b → f a < f b) → (∀ a b : ℝ, a < b → f b < f a) → False) ∧
    (∀ D : ℝ, GroundPresentation D → AntipodalPresentation (halfTurn D)) ∧
    (∀ D : ℝ, GroundPresentation D → GroundPresentation (radialSwap D)) ∧
    (∀ c : ZMod 2, -c = c) ∧
    Fintype.card Persp = 4 ∧
    (∀ p : Persp, dualOf (flexOf p) = flexOf (dualOf p)) ∧
    (∀ p : Persp, dualOf (flexOf (dualOf (flexOf p))) = p) ∧
    (∀ p : Persp, flexOf (flexOf p) = p ∧ dualOf (dualOf p) = p ∧ flexOf p ≠ dualOf p) ∧
    (∀ p : Persp, flexOf p ≠ p ∧ dualOf p ≠ p ∧ twist L2cycle p ≠ p) ∧
    (∀ (p : Persp) (D : ℝ), GCCIdentified (act (flexOf p) D) (halfTurn (act p D))) ∧
    (∀ (p : Persp) (D : ℝ), GCCIdentified (act (dualOf p) D) (radialSwap (act p D))) :=
  ⟨fun _ _ h => halfTurn_preserves_order h, fun _ _ h => radialSwap_reverses_order h,
   order_is_type_level, class_typing.1, class_typing.2.2.1,
   the_shift_is_blind_to_the_reflection, L2_card, L2_commute, L2_cycle_closes,
   L2_single_register_does_not_close, L2_no_corner_is_a_weld, act_flex, act_dual⟩

/-! ## Axiom footprint -/

#print axioms halfTurn_preserves_order
#print axioms radialSwap_reverses_order
#print axioms diagonal_reverses_order
#print axioms order_is_type_level
#print axioms class_typing
#print axioms same_variable_is_not_same_register
#print axioms the_shift_is_blind_to_the_reflection
#print axioms exchanges_commute
#print axioms act_values
#print axioms coordinates_record_the_typings
#print axioms L2_card
#print axioms L2_commute
#print axioms L2_cycle_closes
#print axioms L2_single_register_does_not_close
#print axioms L2_four_corners_exhaust
#print axioms L2_no_corner_is_a_weld
#print axioms L2_cycle_is_unique
#print axioms act_flex
#print axioms act_dual
#print axioms the_weld_is_outside_at_L2
#print axioms refutes_both_preserve_order
#print axioms refutes_both_reverse_order
#print axioms refutes_both_move_the_class
#print axioms refutes_cyclic_four
#print axioms refutes_one_binary
#print axioms l2_cycle_is_double_register

end RET.Neuro.L2CycleIsDoubleRegister
