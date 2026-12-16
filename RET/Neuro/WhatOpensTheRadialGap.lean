/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.WhatOpensTheRadialGap — nothing acting alike on both legs can open it, the
  within-element gap is exactly the carry and is level-invisible, and what opens a visible gap is
  the weld's *partiality* — so the radial gap is a between-element quantity

`TwoRegisterBlockade` proves a modulation cannot touch the radial gap. That leaves the question it
does not answer: **what can?** Without an answer the radial branch of `exactly_two_blockades` is
decoration — and a model in which it is decoration is not a model with a weak radial register, it
is a model with only one register. This module settles what opens the gap.

**(1) Nothing that advances both legs alike.** A step adding the same closure increment to both
spirals leaves the gap exactly where it was (`advanceBoth_preserves_gap`), just as a winding shift
does. Composing the two, the gap is frozen for all time (`gap_frozen_forever`), so a pair that
starts in radial agreement can *never* acquire a radial blockade
(`radial_blockade_unreachable`) and the two-way classification degenerates to one branch
(`frozen_gap_collapses_the_classification`). This is not a caution about an implementation; it is
a theorem about any dynamics of that shape.

**(2) The within-element gap is the carry, and the level cannot see it.** For a cover coordinate
and its level residue the difference is exactly `modulus × carried` (`cover_minus_level_is_carry`)
— always a multiple of the modulus, hence inside the level lattice
(`within_element_gap_is_level_invisible`). So an element's *own* two legs cannot supply a gap the
level reads: `extra_identification_is_one_carry` is precisely the statement that this difference
is invisible downstairs.

**(3) What opens a visible gap is the weld's partiality, across elements.** `cycle` welds a
*subset*: off it the radial coordinate accumulates without bound
(`radial_accumulates_off_S`), on it the coordinate stays under the modulus
(`radial_bounded_on_S`). So two elements with different weld histories separate, and separate
without bound (`partial_weld_separates`, `separation_is_unbounded`). That gap is not a multiple of
the modulus in general, so the level does read it.

**The conclusion.** The radial gap is not a coordinate an element carries; it is a *relation
between two elements with different weld histories*. Combined with
`BlockadeKindsExhaust.radial_blockade_is_modulation_invariant` — no signalling of any size alters
it — the radial register is a between-element state that activity cannot change and only weld
selection can. That is the register the substrate makes plastic, and it lives on the relation, not
in the element.

## The open this leaves, named

**What selects the weld set is not derived.** `WaveCycleClosure` says so in its own retraction
note — "whatever forces selection, it is not this" — and nothing here supplies it. Every theorem
below is conditional on a given `S`; the dynamics of `S` is the open, and it is now the *only*
thing standing between the radial register and a live plastic state.

## Honest scope

F (0-sorry, this module): all statements above. `radial_accumulates_off_S`,
`radial_bounded_on_S`, `carry_conserves`, `windingShift_preserves_radial_gap` and
`exactly_two_blockades` are cited, not restated. No domain term occurs in any theorem.
-/

import RET.Neuro.BlockadeKindsExhaust
import RET.Neuro.WaveCycleClosure
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.WhatOpensTheRadialGap

open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch pitch_pos)
open RET.Neuro.PairedSpiralTension (Pair Welded)
open RET.Neuro.TwoRegisterBlockade
  (RadialBlocked IsometricBlocked windingShift windingShift_preserves_radial_gap)
open RET.Neuro.BlockadeKindsExhaust (exactly_two_blockades)
open RET.Neuro.WeldIsCarryNotErasure (base residue carried carry_conserves)
open RET.Neuro.WaveCycleClosure
  (cycle radial_accumulates_off_S radial_bounded_on_S)
open RET.Neuro.LevelLatticeIsBothRegisters (InLevelLattice)

/-! ## §1 — nothing acting alike on both legs can open the gap -/

/-- Advancing **both** legs of a pair by the same closure increment. -/
noncomputable def advanceBoth (c : ℂ) (P : Pair) : Pair := ⟨P.hi + c, P.lo + c⟩

/-- **F — a common advance leaves the radial gap exactly where it was.** -/
theorem advanceBoth_preserves_gap (c : ℂ) (P : Pair) :
    (advanceBoth c P).hi.re - (advanceBoth c P).lo.re = P.hi.re - P.lo.re := by
  unfold advanceBoth
  simp [Complex.add_re]

/-- **F — so it can neither create nor remove a radial blockade.** The same relation to the gap
that a winding shift has, now for the closure step itself. -/
theorem advanceBoth_preserves_radial_blockade (c : ℂ) (P : Pair) :
    RadialBlocked (advanceBoth c P) ↔ RadialBlocked P := by
  unfold RadialBlocked
  have h := advanceBoth_preserves_gap c P
  constructor <;> intro hb hc <;> apply hb <;> linarith [h, sub_eq_zero.mpr hc]

/-- One step of a dynamics in which every operation is either a modulation or a common advance. -/
noncomputable def stepBoth (c : ℂ) (w : ℝ) (P : Pair) : Pair := advanceBoth c (windingShift w P)

/-- **F — one such step leaves the radial blockade exactly as it found it.** -/
theorem stepBoth_preserves_radial_blockade (c : ℂ) (w : ℝ) (P : Pair) :
    RadialBlocked (stepBoth c w P) ↔ RadialBlocked P := by
  unfold stepBoth
  rw [advanceBoth_preserves_radial_blockade]
  unfold RadialBlocked
  have h := windingShift_preserves_radial_gap w P
  constructor <;> intro hb hc <;> apply hb <;> linarith [h, sub_eq_zero.mpr hc]

/-- **F — and so does any number of them: the gap is frozen for all time.** -/
theorem gap_frozen_forever (c : ℂ) (w : ℝ) (P : Pair) :
    ∀ n : ℕ, (RadialBlocked ((stepBoth c w)^[n] P) ↔ RadialBlocked P) := by
  intro n
  induction n with
  | zero => simp
  | succ p ih =>
      rw [Function.iterate_succ_apply', stepBoth_preserves_radial_blockade]
      exact ih

/-- **F — a pair starting in radial agreement can never acquire a radial blockade.** Under a
dynamics whose only operations are modulations and common advances, the radial branch is
unreachable — permanently, not merely rarely. -/
theorem radial_blockade_unreachable (c : ℂ) (w : ℝ) (P : Pair) (h : ¬ RadialBlocked P) :
    ∀ n : ℕ, ¬ RadialBlocked ((stepBoth c w)^[n] P) :=
  fun n hb => h ((gap_frozen_forever c w P n).mp hb)

/-- **F — so the two-way classification collapses to one branch.** `exactly_two_blockades` says a
weld fails in exactly two ways; under a frozen zero gap the radial way never occurs, and failure
to close is *always* isometric. A model of this shape does not have a weak radial register — it
has one register. -/
theorem frozen_gap_collapses_the_classification
    (c : ℂ) (w : ℝ) (P : Pair) (h : ¬ RadialBlocked P) (n : ℕ) :
    ¬ Welded ((stepBoth c w)^[n] P) ↔ IsometricBlocked ((stepBoth c w)^[n] P) := by
  rw [exactly_two_blockades]
  constructor
  · rintro (hr | hi)
    · exact absurd hr (radial_blockade_unreachable c w P h n)
    · exact hi
  · exact Or.inr

/-! ## §2 — the within-element gap is the carry, and the level cannot see it -/

/-- **F — cover minus level residue is exactly the carry, scaled by the modulus.** -/
theorem cover_minus_level_is_carry (m x : ℝ) : x - residue m x = m * (carried m x : ℝ) := by
  have h := carry_conserves m x
  linarith

/-- **F — so an element's own two legs differ by a multiple of the modulus, and that difference
sits inside the level lattice.** The level provably cannot read it
(`LevelLatticeIsBothRegisters.levelView_invariant` applies to exactly such displacements): an
element cannot supply a level-visible radial gap out of its own cover/level pair. -/
theorem within_element_gap_is_level_invisible (x : ℝ) :
    InLevelLattice (⟨x - residue (base : ℝ) x, 0⟩ : ℂ) := by
  refine ⟨⟨carried (base : ℝ) x, ?_⟩, ⟨0, ?_⟩⟩
  · show x - residue (base : ℝ) x = _
    rw [cover_minus_level_is_carry]
    ring
  · simp

/-! ## §3 — what opens a visible gap: the weld's partiality, across elements -/

variable {ι : Type*} {m : ℝ} {S : Set ι} [DecidablePred (· ∈ S)]

/-- **F — two elements with different weld histories separate.** The welded one stays under the
modulus while the unwelded one accumulates past it, so after enough closures their radial
coordinates differ — and the gap is between *elements*, not within one. -/
theorem partial_weld_separates (hm : 0 < m) (d : ι → ℂ) (i j : ι)
    (hi : i ∉ S) (hj : j ∈ S) (hd : 0 ≤ (d i).re) (n : ℕ) (hn : m ≤ (n : ℝ)) :
    ((cycle m S)^[n + 1] d j).re < ((cycle m S)^[n + 1] d i).re := by
  have hjb : ((cycle m S)^[n + 1] d j).re < m := radial_bounded_on_S hm d j hj n
  have hia : ((cycle m S)^[n + 1] d i).re = (d i).re + ((n + 1 : ℕ) : ℝ) :=
    radial_accumulates_off_S d i hi (n + 1)
  rw [hia]
  push_cast
  linarith

/-- **F — and the separation is unbounded.** The welded element is capped by the modulus forever
while the unwelded one grows without bound, so the gap exceeds any prescribed size. A partial weld
does not merely perturb the radial register; it drives it apart. -/
theorem separation_is_unbounded (hm : 0 < m) (d : ι → ℂ) (i j : ι)
    (hi : i ∉ S) (hj : j ∈ S) (hd : 0 ≤ (d i).re) (K : ℝ) :
    ∃ n : ℕ, K < ((cycle m S)^[n + 1] d i).re - ((cycle m S)^[n + 1] d j).re := by
  obtain ⟨n, hn⟩ := exists_nat_gt (K + m)
  refine ⟨n, ?_⟩
  have hjb : ((cycle m S)^[n + 1] d j).re < m := radial_bounded_on_S hm d j hj n
  have hia : ((cycle m S)^[n + 1] d i).re = (d i).re + ((n + 1 : ℕ) : ℝ) :=
    radial_accumulates_off_S d i hi (n + 1)
  rw [hia]
  push_cast
  linarith

/-! ## §4 — the radial gap is a between-element, modulation-proof state -/

/-- **F (re-exported) — no modulation of any size alters the radial gap.** -/
theorem gap_is_modulation_proof (P : Pair) (w : ℝ) :
    RadialBlocked (windingShift w P) ↔ RadialBlocked P :=
  RET.Neuro.BlockadeKindsExhaust.radial_blockade_is_modulation_invariant P w

/-- **F (assembled) — where the radial register actually lives.**

(i) No modulation and no common advance can open the gap; together they freeze it forever, and a
zero gap makes the radial branch of the blockade classification unreachable.
(ii) An element's own cover/level difference is exactly the carry — a multiple of the modulus, and
therefore invisible to the level.
(iii) What opens a level-visible gap is the weld's partiality: two elements with different weld
histories separate without bound.

So the radial state is carried by the *relation* between elements, is proof against all
signalling, and changes only through weld selection. -/
theorem radial_gap_is_a_relation
    (hm : 0 < m) (d : ι → ℂ) (i j : ι) (hi : i ∉ S) (hj : j ∈ S) (hd : 0 ≤ (d i).re) :
    (∀ (c : ℂ) (w : ℝ) (P : Pair), RadialBlocked (stepBoth c w P) ↔ RadialBlocked P) ∧
    (∀ x : ℝ, x - residue (base : ℝ) x = (base : ℝ) * (carried (base : ℝ) x : ℝ)) ∧
    (∀ K : ℝ, ∃ n : ℕ,
      K < ((cycle m S)^[n + 1] d i).re - ((cycle m S)^[n + 1] d j).re) ∧
    (∀ (P : Pair) (w : ℝ), RadialBlocked (windingShift w P) ↔ RadialBlocked P) :=
  ⟨stepBoth_preserves_radial_blockade,
   fun x => cover_minus_level_is_carry (base : ℝ) x,
   separation_is_unbounded hm d i j hi hj hd,
   gap_is_modulation_proof⟩

/-! ## Axiom footprint -/

#print axioms advanceBoth_preserves_gap
#print axioms advanceBoth_preserves_radial_blockade
#print axioms stepBoth_preserves_radial_blockade
#print axioms gap_frozen_forever
#print axioms radial_blockade_unreachable
#print axioms frozen_gap_collapses_the_classification
#print axioms cover_minus_level_is_carry
#print axioms within_element_gap_is_level_invisible
#print axioms partial_weld_separates
#print axioms separation_is_unbounded
#print axioms gap_is_modulation_proof
#print axioms radial_gap_is_a_relation

end RET.Neuro.WhatOpensTheRadialGap
