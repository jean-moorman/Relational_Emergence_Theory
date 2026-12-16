/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TwoRegisterBlockade — a weld has two conjuncts, so there are two independent ways to
  hold it open, and a winding modulation can clear only one of them

`PairedSpiralTension.weld_is_both_registers` says a weld is **two** conditions: the radial parts
coincide *and* the winding gap is a whole number of pitches. Two conjuncts, so two negations:

  * **radial blockade** — the two spirals sit at different scales (`P.hi.re ≠ P.lo.re`);
  * **isometric blockade** — the winding gap is off the deck.

They are independent (`radial_only`, `isometric_only`: each is realised with the other clear), and
together they exhaust the ways not to weld (`not_welded_iff_blocked`). That much is bookkeeping on
the conjunction. The content is what happens when something acts:

A modulation moves the **deck coordinate**, which is the isometric register — that is what
`TwoTGateWidths.gate_width_cos` says a group element does, and what `ReturnLegConfinement` bounds.
Modelled as `windingShift`, a displacement of one spiral along the imaginary axis:

  > **a winding shift cannot change the radial gap at all** (`windingShift_preserves_radial_gap`),
  > so a radial blockade **survives every modulation whatsoever**
  > (`radial_blockade_survives_every_shift`) — while an isometric blockade is always cleared by
  > exactly one shift (`isometric_blockade_always_clearable`).

So the two blockades are not two strengths of one thing. One is defeasible by drive and one is not,
and the asymmetry is forced by which register each occupies — not by a parameter, and not by a
choice of mechanism. This is the subtractive / divisive distinction, derived: subtractive inhibition
displaces a winding and more winding undoes it; divisive inhibition breaks the scale agreement and
no amount of winding touches it.

A corollary worth stating separately: because a shift of the *sum* is invisible to the gap
(`common_shift_invisible`), a blockade is a relation between the two spirals and never a property of
either one. There is no "inhibited coordinate" — only an inhibited pair.

## What is proved (0-sorry, no `native_decide`)

  * `welded_iff_registers_clear` — the weld as the conjunction, both directions;
  * `not_welded_iff_blocked` — the two blockades exhaust;
  * `radial_only` / `isometric_only` — independence, by explicit witnesses;
  * `mirror_is_isometric_blockade` — the half-deck point is an isometric blockade with the radial
    register clear, so the mirror is one of the two and not both;
  * `windingShift_preserves_radial_gap`, `radial_blockade_survives_every_shift`,
    `isometric_blockade_always_clearable` — the asymmetry;
  * `common_shift_invisible` — a blockade is a relation, not a coordinate.

Statable without the domain word throughout: every statement is about a pair of complex closure
coordinates.
-/

import RET.Neuro.PairedSpiralTension
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TwoRegisterBlockade

open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (pitch pitch_pos)
open RET.Neuro.PairedSpiralTension
  (Pair tension Welded welded_iff_deck weld_is_both_registers)

/-! ## §1 — the two blockades -/

/-- The **radial blockade**: the two spirals sit at different scales. A weld forces their radial
parts to coincide (`weld_forces_radial_agreement`), so this alone prevents closure. -/
def RadialBlocked (P : Pair) : Prop := P.hi.re ≠ P.lo.re

/-- The **isometric blockade**: the winding gap is off the deck. -/
def IsometricBlocked (P : Pair) : Prop :=
  ¬ ∃ n : ℤ, P.hi.im - P.lo.im = (n : ℝ) * pitch

/-! ## §2 — the weld is exactly both registers clear -/

/-- **REAL — clear in both registers is sufficient for a weld.** The converse direction of
`weld_is_both_registers`: a purely-isometric gap that is a whole number of pitches *is* a deck point,
so the two conditions are not merely necessary. -/
theorem welded_of_registers_clear (P : Pair) (hr : P.hi.re = P.lo.re)
    (hiso : ∃ n : ℤ, P.hi.im - P.lo.im = (n : ℝ) * pitch) : Welded P := by
  obtain ⟨n, hn⟩ := hiso
  refine (welded_iff_deck P).mpr ⟨n, ?_⟩
  have hre : (tension P).re = ((n : ℂ) * ((pitch : ℂ) * Complex.I)).re := by
    simp [tension, Complex.sub_re, hr]
  have him : (tension P).im = ((n : ℂ) * ((pitch : ℂ) * Complex.I)).im := by
    simp [tension, Complex.sub_im, hn]
  exact Complex.ext hre him

/-- **REAL — a weld is exactly both registers clear.** -/
theorem welded_iff_registers_clear (P : Pair) :
    Welded P ↔ (P.hi.re = P.lo.re ∧ ∃ n : ℤ, P.hi.im - P.lo.im = (n : ℝ) * pitch) := by
  constructor
  · exact weld_is_both_registers P
  · rintro ⟨hr, hiso⟩
    exact welded_of_registers_clear P hr hiso

/-- **REAL — the two blockades exhaust the ways not to weld.** There is no third obstruction, and
no obstruction that is neither: the weld condition is a conjunction of exactly two registers. -/
theorem not_welded_iff_blocked (P : Pair) :
    ¬ Welded P ↔ RadialBlocked P ∨ IsometricBlocked P := by
  rw [welded_iff_registers_clear, not_and_or]
  rfl

/-! ## §3 — the two are independent -/

/-- A pair blocked in the radial register only: the spirals differ by one unit of scale. -/
def radialOnlyPair : Pair := ⟨1, 0⟩

/-- A pair blocked in the isometric register only: the half-deck point, `mirror_at_half_deck`. -/
noncomputable def isometricOnlyPair : Pair := ⟨((pitch / 2 : ℝ) : ℂ) * Complex.I, 0⟩

/-- **REAL — the radial register can be blocked with the isometric register clear.** -/
theorem radial_only : RadialBlocked radialOnlyPair ∧ ¬ IsometricBlocked radialOnlyPair := by
  constructor
  · unfold RadialBlocked radialOnlyPair; norm_num
  · unfold IsometricBlocked radialOnlyPair
    push_neg
    exact ⟨0, by norm_num⟩

/-- **REAL — the isometric register can be blocked with the radial register clear.** This is the
mirror: at the half-deck the two spirals agree exactly in scale and differ by half a pitch. -/
theorem isometric_only :
    IsometricBlocked isometricOnlyPair ∧ ¬ RadialBlocked isometricOnlyPair := by
  constructor
  · unfold IsometricBlocked isometricOnlyPair
    rintro ⟨n, hn⟩
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.ofReal_im, Complex.I_re] at hn
    norm_num at hn
    have hp : pitch ≠ 0 := pitch_pos.ne'
    have h2 : (2 : ℝ) * (n : ℝ) = 1 := by
      field_simp at hn
      nlinarith [hn, pitch_pos]
    have h3 : (2 * n : ℤ) = 1 := by exact_mod_cast h2
    omega
  · unfold RadialBlocked isometricOnlyPair
    push_neg
    simp

/-- **REAL — the mirror is an isometric blockade, and only that.** The maximal-tension state has its
radial register clear: the two spirals agree in scale and are half a pitch apart in winding. So the
mirror is one of the two blockades, not both, and a description that has only one register cannot
distinguish it from the other kind. -/
theorem mirror_is_isometric_blockade :
    IsometricBlocked isometricOnlyPair ∧ ¬ RadialBlocked isometricOnlyPair := isometric_only

/-! ## §4 — a modulation acts on the winding, and the asymmetry that follows -/

/-- A **winding shift**: displace one spiral by `w` rungs along the isometric axis. This is what a
modulation does — `TwoTGateWidths.gate_width_cos` gives an order-`n` element the deck shift `1/n`,
and the deck is the isometric coordinate. -/
noncomputable def windingShift (w : ℝ) (P : Pair) : Pair :=
  ⟨P.hi + ((w * pitch : ℝ) : ℂ) * Complex.I, P.lo⟩

/-- **REAL — a winding shift leaves the radial gap exactly where it was.** The displacement is
purely imaginary, so it cannot reach the register the radial agreement lives in. -/
theorem windingShift_preserves_radial_gap (w : ℝ) (P : Pair) :
    (windingShift w P).hi.re - (windingShift w P).lo.re = P.hi.re - P.lo.re := by
  unfold windingShift
  simp

/-- **REAL — a radial blockade survives every modulation whatsoever.** No winding shift, of any size,
composed in any order, can clear it. This is the divisive case: closure is barred by a scale
disagreement, and drive is a winding. -/
theorem radial_blockade_survives_every_shift (P : Pair) (h : RadialBlocked P) (w : ℝ) :
    RadialBlocked (windingShift w P) := by
  unfold RadialBlocked at h ⊢
  have := windingShift_preserves_radial_gap w P
  intro hc
  apply h
  have h1 : (windingShift w P).hi.re - (windingShift w P).lo.re = 0 := by rw [hc]; ring
  rw [this] at h1
  linarith

/-- **REAL — an isometric blockade is always cleared, by exactly one shift.** The subtractive case:
the winding gap is a real number, and one displacement takes it onto the deck. So subtractive
inhibition is defeasible by drive and divisive inhibition is not — an asymmetry forced by which
register each occupies. -/
theorem isometric_blockade_always_clearable (P : Pair) :
    ∃ w : ℝ, ¬ IsometricBlocked (windingShift w P) := by
  refine ⟨-(P.hi.im - P.lo.im) / pitch, ?_⟩
  unfold IsometricBlocked windingShift
  push_neg
  refine ⟨0, ?_⟩
  have hp : pitch ≠ 0 := pitch_pos.ne'
  have hw : (-(P.hi.im - P.lo.im) / pitch) * pitch = -(P.hi.im - P.lo.im) := by
    field_simp
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    Complex.ofReal_im, Complex.I_re, Int.cast_zero, zero_mul, mul_one, mul_zero, add_zero]
  rw [hw]
  ring

/-! ## §5 — a blockade is a relation, never a coordinate -/

/-- Displace **both** spirals by the same amount. -/
noncomputable def commonShift (z : ℂ) (P : Pair) : Pair := ⟨P.hi + z, P.lo + z⟩

/-- **REAL — a common displacement is invisible to both registers.** The tension is unchanged, so
neither blockade is created or removed by moving the pair as a whole: a blockade is a relation
between the two spirals and never a property of either one. There is no inhibited coordinate; there
is only an inhibited pair. -/
theorem common_shift_invisible (z : ℂ) (P : Pair) : tension (commonShift z P) = tension P := by
  unfold tension commonShift
  ring

theorem common_shift_preserves_weld (z : ℂ) (P : Pair) : Welded (commonShift z P) ↔ Welded P := by
  unfold Welded
  rw [common_shift_invisible]

/-! ## §6 — capstone -/

/-- **REAL (assembled) — two registers, two blockades, one of them defeasible.**
(i) A weld is exactly both registers clear, so the two blockades exhaust the ways not to weld.
(ii) They are independent: each is realised with the other clear, and the mirror (the half-deck) is
the isometric one with the radial register clear.
(iii) A winding shift preserves the radial gap exactly, so a radial blockade survives every
modulation whatsoever, while an isometric blockade is always cleared by one shift.
(iv) A common displacement changes neither: a blockade is a relation between the two spirals. -/
theorem two_register_blockade :
    (∀ P : Pair, Welded P ↔
      (P.hi.re = P.lo.re ∧ ∃ n : ℤ, P.hi.im - P.lo.im = (n : ℝ) * pitch)) ∧
    (∀ P : Pair, ¬ Welded P ↔ RadialBlocked P ∨ IsometricBlocked P) ∧
    (RadialBlocked radialOnlyPair ∧ ¬ IsometricBlocked radialOnlyPair) ∧
    (IsometricBlocked isometricOnlyPair ∧ ¬ RadialBlocked isometricOnlyPair) ∧
    (∀ (w : ℝ) (P : Pair), (windingShift w P).hi.re - (windingShift w P).lo.re
      = P.hi.re - P.lo.re) ∧
    (∀ P : Pair, RadialBlocked P → ∀ w : ℝ, RadialBlocked (windingShift w P)) ∧
    (∀ P : Pair, ∃ w : ℝ, ¬ IsometricBlocked (windingShift w P)) ∧
    (∀ (z : ℂ) (P : Pair), tension (commonShift z P) = tension P) :=
  ⟨welded_iff_registers_clear, not_welded_iff_blocked, radial_only, isometric_only,
   windingShift_preserves_radial_gap, radial_blockade_survives_every_shift,
   isometric_blockade_always_clearable, common_shift_invisible⟩

/-! ## Axiom footprint -/

#print axioms welded_of_registers_clear
#print axioms welded_iff_registers_clear
#print axioms not_welded_iff_blocked
#print axioms radial_only
#print axioms isometric_only
#print axioms windingShift_preserves_radial_gap
#print axioms radial_blockade_survives_every_shift
#print axioms isometric_blockade_always_clearable
#print axioms common_shift_invisible
#print axioms two_register_blockade

end RET.Neuro.TwoRegisterBlockade
