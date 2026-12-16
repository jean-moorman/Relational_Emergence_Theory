/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.PairedSpiralTension — the tension register is the gap between two spirals, its closure
  points are the deck, and its quarter-point is the mediator

A cell is a **pair** of closure coordinates, not a scalar. Each coordinate is a spiral — a radial
(magnitude) part and an isometric (phase) part — and the cell's tension is their *gap*. Because the
bridge reading is a homomorphism (`BridgeCompositionIsProduct`), the gap is read by the same
reading applied to the difference (`tension_is_a_spiral`): the tension is not a third register but
the bridge's own content on a difference.

Three consequences, each a statement the scalar presentation could not make:

* **Closure needs both registers to agree.** The pair is welded exactly when the two spirals differ
  by a whole number of windings (`welded_iff_deck`), which forces the radial parts to *coincide*
  (`weld_forces_radial_agreement`) as well as the windings to differ by an integer
  (`weld_forces_integer_deck`). A single real coordinate can express the second condition but not
  the first.
* **The mirror is the half-deck point** (`mirror_at_half_deck`): the gap reads as `−1` — departed
  and not returned, maximal tension — exactly halfway between closures.
* **The mediator is the quarter-deck point** (`mediator_at_quarter_deck`): the gap reads as `i`,
  the shipped radial mediator (`MutualForcingNoSelfMediation.radial_mediator_is_quarter_turn`),
  whose square is the mirror (`mediator_sq_is_mirror`).

The last one has an independent group-side route. In `2T` the elements squaring to the mirror are
*exactly* the order-4 class, which is *exactly* the class the mirror involution fixes
(`sq_negOne_iff_order_four`, `sq_negOne_iff_re_zero`, both decided over the constructed group), and
`TwoTGateWidths.gate_width_cos` gives that class gate width `1/4`. So the quarter-point of the
tension and the mirror-fixed class of the modulation group are one object reached two ways: the
class is the **mediator**, not a second way of preventing closure.

Statable without the domain word throughout: every theorem is about a pair of complex closure
coordinates and about the constructed group `2T`.
-/

import RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
import RET.Convergence.MutualForcingNoSelfMediation
import RET.Neuro.MirrorClassInvolution
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.PairedSpiralTension

open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (spiralRead spiralRead_zero spiralRead_add spiralRead_eq_one_iff pitch pitch_weld pitch_pos)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter (systole)
open RET.Convergence.MutualForcingNoSelfMediation
  (radial_mediator_is_quarter_turn quarter_sq_is_half_turn)
open RET.Neuro.BinaryTetrahedralUnits
open RET.Neuro.TwoTGateWidths (order)

/-! ## §1 — the pair, and its tension -/

/-- A **paired cell**: two closure coordinates, each a spiral (radial part `re`, isometric part
`im`). The cell's content is the relation between them, not either one alone. -/
structure Pair where
  /-- One spiral. -/
  hi : ℂ
  /-- The other. -/
  lo : ℂ

/-- The **tension**: the gap between the two spirals. -/
def tension (P : Pair) : ℂ := P.hi - P.lo

theorem spiralRead_ne_zero (z : ℂ) : spiralRead z ≠ 0 := Complex.exp_ne_zero _

/-- **The gap between two spirals is read by the same reading.** The tension is not a third
register: the bridge reading carries the difference of coordinates to the ratio of readings, so
tension content is bridge content on a difference. This is the composition role used
contravariantly, and it fails for any reading that is not a homomorphism. -/
theorem tension_is_a_spiral (P : Pair) :
    spiralRead (tension P) = spiralRead P.hi / spiralRead P.lo := by
  unfold tension spiralRead
  rw [mul_sub, Complex.exp_sub]

/-! ## §2 — closure: the deck, and what a scalar coordinate cannot say -/

/-- A pair is **welded** when its tension reads as the unit — the two spirals coincide. -/
def Welded (P : Pair) : Prop := spiralRead (tension P) = 1

/-- **The pair is welded exactly on the deck**: the two spirals differ by a whole number of
windings. This is the all-or-none closure condition, and it is the kernel theorem of the bridge
reading applied to the gap. -/
theorem welded_iff_deck (P : Pair) :
    Welded P ↔ ∃ n : ℤ, tension P = (n : ℂ) * ((pitch : ℂ) * Complex.I) :=
  spiralRead_eq_one_iff (tension P)

/-- **Closure forces the two radial parts to coincide.** A deck point is purely isometric, so at a
weld the magnitudes agree exactly — not merely their difference's phase. A single real deck
coordinate cannot express this condition, which is what merging the two coordinates loses. -/
theorem weld_forces_radial_agreement (P : Pair) (h : Welded P) : P.hi.re = P.lo.re := by
  obtain ⟨n, hn⟩ := (welded_iff_deck P).mp h
  have : (P.hi - P.lo).re = 0 := by
    rw [show P.hi - P.lo = tension P from rfl, hn]
    simp
  simpa [Complex.sub_re, sub_eq_zero] using this

/-- **Closure forces the winding gap to be a whole number of pitches.** The isometric half of the
weld condition — the deck coordinate landing on an integer. -/
theorem weld_forces_integer_deck (P : Pair) (h : Welded P) :
    ∃ n : ℤ, P.hi.im - P.lo.im = (n : ℝ) * pitch := by
  obtain ⟨n, hn⟩ := (welded_iff_deck P).mp h
  refine ⟨n, ?_⟩
  have : (P.hi - P.lo).im = ((n : ℂ) * ((pitch : ℂ) * Complex.I)).im := by
    rw [show P.hi - P.lo = tension P from rfl, hn]
  simpa [Complex.sub_im, Complex.mul_im, Complex.mul_re] using this

/-- **Both halves at once**: a weld is radial agreement together with an integer winding gap. -/
theorem weld_is_both_registers (P : Pair) (h : Welded P) :
    P.hi.re = P.lo.re ∧ ∃ n : ℤ, P.hi.im - P.lo.im = (n : ℝ) * pitch :=
  ⟨weld_forces_radial_agreement P h, weld_forces_integer_deck P h⟩

/-! ## §3 — the half-deck is the mirror, the quarter-deck is the mediator -/

private theorem systole_mul_pitch : systole * pitch = 2 * Real.pi := by
  rw [mul_comm]; exact pitch_weld

/-- **The half-deck point reads as the mirror.** Exactly halfway between two closures the gap
reads `−1`: departed and not returned, the point of maximal tension. -/
theorem mirror_at_half_deck :
    spiralRead (((pitch / 2 : ℝ) : ℂ) * Complex.I) = -1 := by
  have h : (systole : ℂ) * (((pitch / 2 : ℝ) : ℂ) * Complex.I)
      = ((Real.pi : ℝ) : ℂ) * Complex.I := by
    have hw : ((systole * pitch : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
      exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) systole_mul_pitch
    push_cast at hw ⊢
    linear_combination (Complex.I / 2) * hw
  unfold spiralRead
  rw [h, Complex.exp_pi_mul_I]

/-- **The quarter-deck point reads as the mediator.** The gap reads `i` — the shipped mediator of
the radial binary (`radial_mediator_is_quarter_turn`), which lives in the isometric register
because the radial register provably cannot host it. -/
theorem mediator_at_quarter_deck :
    spiralRead (((pitch / 4 : ℝ) : ℂ) * Complex.I) = Complex.I := by
  have h : (systole : ℂ) * (((pitch / 4 : ℝ) : ℂ) * Complex.I)
      = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    have hw : ((systole * pitch : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
      exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) systole_mul_pitch
    push_cast at hw ⊢
    linear_combination (Complex.I / 4) * hw
  unfold spiralRead
  rw [h, radial_mediator_is_quarter_turn]

/-- **The mediator squares to the mirror.** Two quarter-turns make the half-turn: the mediator is
the square root of the non-reinforcing pole, which is why it sits between closure and mirror rather
than beside them. -/
theorem mediator_sq_is_mirror : Complex.I ^ 2 = -1 := Complex.I_sq

/-! ## §4 — the group-side route: the mirror-fixed class IS the mediator -/

/-- **In `2T` the elements squaring to the mirror are exactly the vanishing-real-part class.**
Decided over the constructed group, not over a definition named to encode it. -/
theorem sq_negOne_iff_re_zero : ∀ x ∈ units, (mul x x = negOne ↔ x.a = 0) := by decide

/-- **They are exactly the order-4 class.** With `MirrorClassInvolution.mirror_fixes_iff_re_zero`
(a class is mirror-fixed iff its real part vanishes) this identifies three descriptions: the
mirror-fixed class, the square roots of the mirror, and the order-4 elements. -/
theorem sq_negOne_iff_order_four : ∀ x ∈ units, (mul x x = negOne ↔ order x = 4) := by decide

/-- **The class has six elements** — the tetrahedron's six edges, the three coordinate axes with
both signs. -/
theorem sq_negOne_card : (units.filter (fun x => decide (mul x x = negOne))).length = 6 := by
  decide

/-- **The mirror-fixed class is the mediator class.** Composing the group-side characterizations:
an element is fixed by the mirror involution on classes exactly when it squares to the mirror,
i.e. exactly when it is a quarter-turn. Together with `mediator_at_quarter_deck` this is the same
object by two routes — the spiral's quarter-deck point and the group's mirror-fixed class. -/
theorem mirror_fixed_class_is_mediator :
    ∀ x ∈ units,
      (RET.Neuro.MirrorClassInvolution.classOf (mul negOne x)
        = RET.Neuro.MirrorClassInvolution.classOf x ↔ mul x x = negOne) := by
  intro x hx
  rw [RET.Neuro.MirrorClassInvolution.mirror_fixes_iff_re_zero x hx,
    sq_negOne_iff_re_zero x hx]

/-! ## §5 — capstone -/

/-- **The tension is the gap between two spirals; its deck points are closures, its half-points the
mirror, its quarter-points the mediator.**
(i) The gap is read by the bridge reading itself (`tension_is_a_spiral`).
(ii) A weld is a whole number of windings apart, which forces the radial parts to agree *and* the
winding gap to be an integer multiple of the pitch — two conditions a single real coordinate
cannot separate.
(iii) The half-deck point reads as the mirror, the quarter-deck point as the mediator `i`, and the
mediator squares to the mirror.
(iv) In `2T` the elements squaring to the mirror are exactly the order-4 elements and exactly the
mirror-fixed class — so that class is the mediator, reached independently of the spiral. -/
theorem paired_spiral_tension :
    (∀ P : Pair, spiralRead (tension P) = spiralRead P.hi / spiralRead P.lo) ∧
    (∀ P : Pair, Welded P → P.hi.re = P.lo.re ∧
      ∃ n : ℤ, P.hi.im - P.lo.im = (n : ℝ) * pitch) ∧
    spiralRead (((pitch / 2 : ℝ) : ℂ) * Complex.I) = -1 ∧
    spiralRead (((pitch / 4 : ℝ) : ℂ) * Complex.I) = Complex.I ∧
    Complex.I ^ 2 = -1 ∧
    (∀ x ∈ units, (mul x x = negOne ↔ order x = 4)) ∧
    (units.filter (fun x => decide (mul x x = negOne))).length = 6 :=
  ⟨tension_is_a_spiral, weld_is_both_registers, mirror_at_half_deck, mediator_at_quarter_deck,
   mediator_sq_is_mirror, sq_negOne_iff_order_four, sq_negOne_card⟩

/-! ## Axiom footprint -/

#print axioms tension_is_a_spiral
#print axioms welded_iff_deck
#print axioms weld_forces_radial_agreement
#print axioms weld_forces_integer_deck
#print axioms mirror_at_half_deck
#print axioms mediator_at_quarter_deck
#print axioms sq_negOne_iff_re_zero
#print axioms sq_negOne_iff_order_four
#print axioms sq_negOne_card
#print axioms mirror_fixed_class_is_mediator
#print axioms paired_spiral_tension

end RET.Neuro.PairedSpiralTension
