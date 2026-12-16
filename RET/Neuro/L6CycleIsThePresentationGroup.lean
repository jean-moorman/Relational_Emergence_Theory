/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.L6CycleIsThePresentationGroup — at every modulus `m > 0` the four presentation exchanges
  of the span `[0, m]` carry the closure cycle: the two half-turns are composition with the order
  exchange (exactly) and with the presentation half-turn (modulo the closure)

`PresentationExchangeAtEveryModulus` builds, at a modulus `m`, the order exchange `swapAt m D = m − D`
and the presentation half-turn `halfTurnAt m D = D + m/2`, and shows that on the line neither is
half-turn shaped. Their composite is the diagonal `diagonalAt m D = m/2 − D` (`diagonalAt_eq`), an
involution (`diagonalAt_involutive`) whose fixed point on the line is the quarter
(`diagonalAt_fixed_is_the_quarter`), and the quarter is off the presentation lattice at every positive
modulus (`quarter_is_off_the_presentation_lattice`).

**The carrier.** `Exch` is the four exchanges — the identity, the presentation half-turn, the order
exchange and the diagonal — coordinatised by two binaries: whether the exchange moves the presentation
class (`addrOf`) and whether it reverses the order (`faceOf`), faithful together
(`coordinates_are_faithful`). Composition with the two generators gives `flexOf` and `dualOf`, and
`presentationCycle` is a `ClosureCycleIsForcedAtEveryLevel.RegisterTypedCycle` on `Exch`; so its
consequences hold — four elements, commuting half-turns, closure, no single register closing, the four
exhausting, no exchange a weld, uniqueness (`presentation_card` … `presentation_cycle_is_unique`). None
of these mentions a modulus.

**The action.** `act m` sends each exchange to its map at modulus `m`. The register half-turn is
composition with the order exchange exactly (`act_dual`); the radial half-turn is composition with the
presentation half-turn modulo the closure, with the carries exhibited (`act_flex`). At every modulus the
half-turn exchanges the two presentation classes (`the_half_turn_exchanges_the_classes`).

Among moduli that count closures, the modulus whose carry pattern on the rungs is derived is one
rung
(`TheCarryBetweenLevelsHasModulusOneRung.derivedOnRungs_carryFires_iff`); every statement here holds at
every positive modulus.

No domain term occurs in any statement.
-/

import RET.Neuro.PresentationExchangeAtEveryModulus
import RET.Neuro.ClosureCycleIsForcedAtEveryLevel
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.L6CycleIsThePresentationGroup

open RET.Neuro.PresentationExchangeAtEveryModulus
  (GCCIdentifiedAt swapAt halfTurnAt swapAt_involutive GroundPresentationAt AntipodalPresentationAt
   halfTurnAt_ground_to_antipodal halfTurnAt_antipodal_to_ground)
open RET.Neuro.ClosureCycleIsForcedAtEveryLevel
  (RegisterTypedCycle twist cycle_closes card_is_four no_corner_is_a_weld
   single_register_does_not_close four_corners_exhaust half_turns_commute cycle_is_unique)

/-! ## §2 — the diagonal, and the quarter it fixes -/

/-- The **diagonal exchange** at modulus `m`: the composite of the two generators. -/
noncomputable def diagonalAt (m D : ℝ) : ℝ := m / 2 - D

/-- **F — it IS the composite**, not a third map written down. -/
theorem diagonalAt_eq (m D : ℝ) : diagonalAt m D = swapAt m (halfTurnAt m D) := by
  unfold diagonalAt swapAt halfTurnAt; ring

/-- **F — and it is an involution, exactly.** -/
theorem diagonalAt_involutive (m D : ℝ) : diagonalAt m (diagonalAt m D) = D := by
  unfold diagonalAt; ring

/-- **F — its fixed point on the line is the quarter.** -/
theorem diagonalAt_fixed_is_the_quarter (m D : ℝ) : diagonalAt m D = D ↔ D = m / 4 := by
  unfold diagonalAt
  constructor <;> intro h <;> linarith

/-- **F — and the quarter is OFF the presentation lattice**, at every positive modulus. So the
diagonal's fixed point is not a presentation. -/
theorem quarter_is_off_the_presentation_lattice {m : ℝ} (hm : 0 < m) :
    ¬ ∃ n : ℤ, m / 4 = m * (n : ℝ) / 2 := by
  rintro ⟨n, hn⟩
  have hm' : m ≠ 0 := ne_of_gt hm
  have h : m * (2 * (n : ℝ)) = m * 1 := by linear_combination -4 * hn
  have h1 : (2 : ℝ) * (n : ℝ) = 1 := mul_left_cancel₀ hm' h
  have hz : (2 : ℤ) * n = 1 := by exact_mod_cast h1
  omega

/-! ## §3 — the carrier: the four exchanges -/

/-- The four presentation exchanges of a span, indexed by what each does. -/
inductive Exch
  /-- Moves neither coordinate. -/
  | keep
  /-- Moves the presentation class, preserves the order. -/
  | pres
  /-- Preserves the presentation class, reverses the order. -/
  | sign
  /-- Both. -/
  | both
deriving DecidableEq, Repr, Fintype

/-- The **scale address** binary: whether the exchange moves the presentation class. -/
def addrOf : Exch → ZMod 2
  | .keep => 0 | .pres => 1 | .sign => 0 | .both => 1

/-- The **register face** binary: whether the exchange reverses the order. -/
def faceOf : Exch → ZMod 2
  | .keep => 0 | .pres => 0 | .sign => 1 | .both => 1

/-- The **radial half-turn**: compose with the presentation exchange. -/
def flexOf : Exch → Exch
  | .keep => .pres | .pres => .keep | .sign => .both | .both => .sign

/-- The **register half-turn**: compose with the order exchange. -/
def dualOf : Exch → Exch
  | .keep => .sign | .sign => .keep | .pres => .both | .both => .pres

/-- **F — the four exchanges take four distinct coordinate pairs.** -/
theorem coordinates_are_faithful (p q : Exch) (ha : addrOf p = addrOf q) (hf : faceOf p = faceOf q) :
    p = q := by
  revert ha hf; revert p q; decide

/-! ## §4 — the four exchanges carry the closure cycle -/

/-- **The register-typed closure structure on the four exchanges.** Every field decided over them. -/
def presentationCycle : RegisterTypedCycle Exch where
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

/-- **F — the four is RE-DERIVED**, read off the two binaries rather than assumed. -/
theorem presentation_card : Fintype.card Exch = 4 := card_is_four presentationCycle ⟨Exch.keep⟩

/-- **F — the two half-turns commute**, by the abstract derivation from faithfulness. -/
theorem presentation_commute (p : Exch) : dualOf (flexOf p) = flexOf (dualOf p) :=
  half_turns_commute presentationCycle p

/-- **F — THE CYCLE CLOSES AT THIS LEVEL.** -/
theorem presentation_cycle_closes (p : Exch) : dualOf (flexOf (dualOf (flexOf p))) = p :=
  cycle_closes presentationCycle p

/-- **F — and neither register closes alone.** -/
theorem presentation_single_register_does_not_close (p : Exch) :
    flexOf (flexOf p) = p ∧ dualOf (dualOf p) = p ∧ flexOf p ≠ dualOf p :=
  single_register_does_not_close presentationCycle p

/-- **F — the four exchanges exhaust the carrier.** -/
theorem presentation_four_corners_exhaust (p q : Exch) :
    q = p ∨ q = flexOf p ∨ q = dualOf p ∨ q = twist presentationCycle p :=
  four_corners_exhaust presentationCycle p q

/-- **F — no exchange is a weld.** Each of the three moves shifts every element, which is exactly
what the generators fail to do on the line. -/
theorem presentation_no_corner_is_a_weld (p : Exch) :
    flexOf p ≠ p ∧ dualOf p ≠ p ∧ twist presentationCycle p ≠ p :=
  no_corner_is_a_weld presentationCycle p

/-- **F — and it is THE cycle**: any structure on these two coordinates has these two half-turns. -/
theorem presentation_cycle_is_unique (C' : RegisterTypedCycle Exch)
    (ha : ∀ p, C'.addr p = addrOf p) (hf : ∀ p, C'.face p = faceOf p) (p : Exch) :
    C'.flex p = flexOf p ∧ C'.dual p = dualOf p :=
  cycle_is_unique presentationCycle C' ha hf p

/-! ## §5 — the action: each exchange is a map of the span -/

/-- Each exchange's map on the coordinate, at modulus `m`. These are the span's own four
maps, not new ones. -/
noncomputable def act (m : ℝ) : Exch → ℝ → ℝ
  | .keep, D => D
  | .pres, D => halfTurnAt m D
  | .sign, D => swapAt m D
  | .both, D => diagonalAt m D

/-- **F — the four maps, read off.** -/
theorem act_values (m D : ℝ) :
    act m .keep D = D ∧ act m .pres D = halfTurnAt m D ∧
    act m .sign D = swapAt m D ∧ act m .both D = diagonalAt m D :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **F — THE REGISTER HALF-TURN IS COMPOSITION WITH THE ORDER EXCHANGE, exactly.** All four
elements, on the nose — no carry, because the order exchange is an involution exactly. -/
theorem act_dual (m : ℝ) (p : Exch) (D : ℝ) :
    act m (dualOf p) D = swapAt m (act m p D) := by
  cases p <;> simp only [act, dualOf, swapAt, halfTurnAt, diagonalAt] <;> ring

/-- **F — AND THE RADIAL HALF-TURN IS COMPOSITION WITH THE PRESENTATION EXCHANGE**, modulo the
closure, with the carries exhibited: `0` where it holds on the nose and one modulus where two
half-turns make a whole. -/
theorem act_flex (m : ℝ) (p : Exch) (D : ℝ) :
    GCCIdentifiedAt m (act m (flexOf p) D) (halfTurnAt m (act m p D)) := by
  cases p
  · exact ⟨0, by simp only [act, flexOf, halfTurnAt]; ring⟩
  · exact ⟨-1, by simp only [act, flexOf, halfTurnAt]; push_cast; ring⟩
  · exact ⟨-1, by simp only [act, flexOf, halfTurnAt, swapAt, diagonalAt]; push_cast; ring⟩
  · exact ⟨0, by simp only [act, flexOf, halfTurnAt, swapAt, diagonalAt]; ring⟩

/-- **F — the values of the two coordinate tables** `addrOf` and `faceOf` at the four exchanges, read off
by `decide`. That they record whether each exchange's map moves the presentation class and reverses
the order is the reading of `act`'s four cases, not proved here. -/
theorem coordinates_record_the_typings :
    (addrOf .pres = 1 ∧ faceOf .pres = 0) ∧
    (addrOf .sign = 0 ∧ faceOf .sign = 1) ∧
    (addrOf .keep = 0 ∧ faceOf .keep = 0) ∧
    (addrOf .both = 1 ∧ faceOf .both = 1) := by decide

/-! ## §6 — the presentation classes -/

/-- **F — at every modulus the half-turn exchanges the two presentation classes.** -/
theorem the_half_turn_exchanges_the_classes {m D : ℝ} :
    (GroundPresentationAt m D → AntipodalPresentationAt m (halfTurnAt m D)) ∧
    (AntipodalPresentationAt m D → GroundPresentationAt m (halfTurnAt m D)) :=
  ⟨fun h => halfTurnAt_ground_to_antipodal h, fun h => halfTurnAt_antipodal_to_ground h⟩

/-! ## §7 — false variants, refuted -/

/-- **F — the two coordinates do not collapse.** -/
theorem refutes_one_binary : ¬ (∀ p : Exch, addrOf p = faceOf p) := by decide

/-- **F — the group is not `ℤ/4`.** Every non-identity element is an involution, so there is no
element of order four. -/
theorem refutes_cyclic_four : ∀ p : Exch, flexOf (flexOf p) = p ∧ dualOf (dualOf p) = p := by
  decide

/-- **F — and the two half-turns are not the same move.** -/
theorem refutes_one_half_turn : ¬ (∀ p : Exch, flexOf p = dualOf p) := by decide

/-! ## §8 — capstone -/

/-- **F (capstone) — at every positive modulus the presentation exchanges carry the closure cycle.**

(i) The diagonal is the composite of the two generators and an involution; its fixed point, the
quarter, is off the presentation lattice.
(ii) On the four exchanges the two induced moves satisfy the register typing, so the four carry the
cycle: the four is re-derived, the half-turns commute, the cycle closes, neither register closes alone,
and no exchange is a weld.
(iii) The action intertwines with the span's own maps — exactly for the order exchange, and modulo the
closure for the presentation half-turn. -/
theorem l6_cycle_is_the_presentation_group {m : ℝ} (hm : 0 < m) :
    (∀ D : ℝ, diagonalAt m D = swapAt m (halfTurnAt m D)) ∧
    (∀ D : ℝ, diagonalAt m (diagonalAt m D) = D) ∧
    (¬ ∃ n : ℤ, m / 4 = m * (n : ℝ) / 2) ∧
    Fintype.card Exch = 4 ∧
    (∀ p : Exch, dualOf (flexOf p) = flexOf (dualOf p)) ∧
    (∀ p : Exch, dualOf (flexOf (dualOf (flexOf p))) = p) ∧
    (∀ p : Exch, flexOf (flexOf p) = p ∧ dualOf (dualOf p) = p ∧ flexOf p ≠ dualOf p) ∧
    (∀ p : Exch, flexOf p ≠ p ∧ dualOf p ≠ p ∧ twist presentationCycle p ≠ p) ∧
    (∀ (p : Exch) (D : ℝ), act m (dualOf p) D = swapAt m (act m p D)) ∧
    (∀ (p : Exch) (D : ℝ),
      GCCIdentifiedAt m (act m (flexOf p) D) (halfTurnAt m (act m p D))) :=
  ⟨fun D => diagonalAt_eq m D, fun D => diagonalAt_involutive m D,
   quarter_is_off_the_presentation_lattice hm,
   presentation_card, presentation_commute, presentation_cycle_closes, presentation_single_register_does_not_close,
   presentation_no_corner_is_a_weld,
   fun p D => act_dual m p D, fun p D => act_flex m p D⟩

/-! ## Axiom footprint -/

#print axioms diagonalAt_eq
#print axioms diagonalAt_involutive
#print axioms diagonalAt_fixed_is_the_quarter
#print axioms quarter_is_off_the_presentation_lattice
#print axioms coordinates_are_faithful
#print axioms presentation_card
#print axioms presentation_commute
#print axioms presentation_cycle_closes
#print axioms presentation_single_register_does_not_close
#print axioms presentation_four_corners_exhaust
#print axioms presentation_no_corner_is_a_weld
#print axioms presentation_cycle_is_unique
#print axioms act_values
#print axioms act_dual
#print axioms act_flex
#print axioms coordinates_record_the_typings
#print axioms the_half_turn_exchanges_the_classes
#print axioms refutes_one_binary
#print axioms refutes_cyclic_four
#print axioms refutes_one_half_turn
#print axioms l6_cycle_is_the_presentation_group

end RET.Neuro.L6CycleIsThePresentationGroup
