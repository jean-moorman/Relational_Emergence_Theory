/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.LocusDrivenCycle — the cycle rebuilt on the locus: partiality is produced rather than
  supplied, an element welds every `base` closures or never, and the between-element radial gap is
  the closure count mod `base`

`WaveCycleClosure.cycle m S` takes its weld set as a subset of *indices*.
`WeldSetIsTheFixedLocus.weld_membership_is_not_a_fixed_subset` shows that is the wrong type:
membership is a condition on the coordinate, so the same element welds at one depth and not at
another. This module rebuilds the cycle with the locus as its argument and reads off what follows.

**The cycle needs no weld set.** `cycleAt` advances and then welds exactly when the advanced depth
lands on the fixed locus of the closed exchange. Nothing is chosen: the isometric register
advances unconditionally (`cycleAt_im`, matching `winding_survives_weld`), and the radial register
welds or not according to where it is.

**The dichotomy, forced.** Since one closure advances the radial coordinate by exactly `1`
(`closureStep_re`) while the locus is the half-modulus lattice, an element's whole future is fixed
by where it starts relative to that lattice:

  * **integer depth ⟹ welds exactly every `base` closures** (`integer_depth_welds_iff_multiple`) —
    which is `WaveCycleClosure.the_modulus_closures_carry_once` at `m = base`, recovered from the locus rather than assumed
    as a cycle length;
  * **depth off the half-integer lattice ⟹ never welds at all**
    (`off_half_lattice_never_welds`), so its depth accumulates without bound.

**Partiality is produced.** At any moment a population spread across depths has some elements on the
locus and some off it (`partiality_is_produced`: depth `base` is on the locus and `base + 1` is
not). That is exactly the partial weld `WhatOpensTheRadialGap` needs — and nobody supplied it. The
subset that module had to assume is the shadow of a condition the coordinate was already carrying.

**The between-element gap is the closure count mod `base`.** Two elements differ radially by their
closure counts, and the level can see that difference exactly when it is *not* a whole number of
periods (`gap_invisible_iff_counts_agree`). So the radial relation between two units is
`ℤ/base`-valued — the relative carry phase — and it vanishes precisely when their counts agree mod
`base`. Combined with `radial_blockade_is_modulation_invariant` (no signalling of any size alters
it) this is a between-element state, proof against activity, taking `base` values.

## Honest scope

F (0-sorry, this module): the locus-driven cycle and its isometric invariance; both halves of the
dichotomy; the production of partiality; and the `ℤ/base` characterisation of the between-element
gap via the shipped level lattice.

IDENTIFIED (not proved here): that a unit's radial depth is its closure count — which is what
`advance` makes it, given the cycle starts at the level ground. No domain term occurs in any
theorem.

**The modulus.** Statements here are at the modulus `base` (or its powers), the per-rung count of
non-reinforcing cells. Among moduli that count closures, the carry whose firing on the rungs is derived
is the one-rung carry (`TheCarryBetweenLevelsHasModulusOneRung.derivedOnRungs_carryFires_iff`).
-/

import RET.Neuro.WeldSetIsTheFixedLocus
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.LocusDrivenCycle

open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch pitch_pos)
open RET.Neuro.WeldIsCarryNotErasure (base base_eq_three residue)
open RET.Neuro.WaveCycleClosure (advance weldRadial closureStep_re closureStep_im weldRadial_im)
open RET.Neuro.WeldSetIsTheFixedLocus (base_real base_real_pos radialSwap GCCIdentified)
open RET.Neuro.LevelLatticeIsBothRegisters (InLevelLattice)
open RET.Neuro.PairedSpiralTension (Pair)
open RET.Neuro.TwoRegisterBlockade (RadialBlocked windingShift)

/-! ## §1 — the locus, and the cycle that reads it -/

/-- **The weld locus**: the fixed set of the closed exchange — the half-modulus lattice
(`WeldSetIsTheFixedLocus.closed_fixed_iff_presentation`). A condition on the coordinate, which is
what makes it an argument the cycle can take. -/
def OnLocus (D : ℝ) : Prop := ∃ n : ℤ, D = ((base : ℕ) : ℝ) * (n : ℝ) / 2

/-- **F — the locus is exactly the fixed set of the closed exchange.** -/
theorem onLocus_iff_fixed (D : ℝ) : OnLocus D ↔ GCCIdentified (radialSwap D) D :=
  (RET.Neuro.WeldSetIsTheFixedLocus.closed_fixed_iff_presentation D).symm

open Classical in
/-- **The locus-driven cycle.** Advance, then weld exactly when the advanced depth lands on the
locus. No weld set: the condition is on the coordinate. -/
noncomputable def cycleAt (z : ℂ) : ℂ :=
  if OnLocus (advance z).re then weldRadial ((base : ℕ) : ℝ) (advance z) else advance z

theorem cycleAt_welds (z : ℂ) (h : OnLocus (advance z).re) :
    cycleAt z = weldRadial ((base : ℕ) : ℝ) (advance z) := by
  unfold cycleAt; rw [if_pos h]

theorem cycleAt_advances (z : ℂ) (h : ¬ OnLocus (advance z).re) : cycleAt z = advance z := by
  unfold cycleAt; rw [if_neg h]

/-- **F — the isometric register advances unconditionally.** Welded or not, the winding gains one
pitch: `winding_survives_weld`, now for a cycle that welds by the locus. -/
theorem cycleAt_im (z : ℂ) : (cycleAt z).im = z.im + pitch := by
  unfold cycleAt
  by_cases h : OnLocus (advance z).re
  · rw [if_pos h, weldRadial_im]
    unfold advance
    simp [Complex.add_im, closureStep_im]
  · rw [if_neg h]
    unfold advance
    simp [Complex.add_im, closureStep_im]

/-- **F — one closure advances the radial coordinate by exactly one rung.** -/
theorem advance_re (z : ℂ) : (advance z).re = z.re + 1 := by
  unfold advance; simp [Complex.add_re, closureStep_re]

/-! ## §2 — the dichotomy: every `base` closures, or never -/

/-- **F — an integer depth is on the locus exactly at multiples of the modulus.** So an element
starting at the level ground welds every `base` closures and at no other time — this is
`WaveCycleClosure.the_modulus_closures_carry_once`'s period at `m = base`, recovered from the locus. -/
theorem integer_depth_welds_iff_multiple (a : ℤ) :
    OnLocus ((a : ℝ)) ↔ ∃ k : ℤ, a = ((base : ℕ) : ℤ) * k := by
  unfold OnLocus
  rw [base_real]
  constructor
  · rintro ⟨n, h⟩
    have h2 : (2 : ℝ) * (a : ℝ) = 3 * (n : ℝ) := by linarith
    have h3 : (2 : ℤ) * a = 3 * n := by exact_mod_cast h2
    -- from `2a = 3n`, the witness is `a − n`: `3(a − n) = 3a − 2a = a`
    refine ⟨a - n, ?_⟩
    have hb : ((base : ℕ) : ℤ) = 3 := by rw [base_eq_three]; norm_num
    rw [hb]
    omega
  · rintro ⟨k, hk⟩
    refine ⟨2 * k, ?_⟩
    have hb : ((base : ℕ) : ℤ) = 3 := by rw [base_eq_three]; norm_num
    rw [hb] at hk
    have : (a : ℝ) = 3 * (k : ℝ) := by exact_mod_cast hk
    rw [this]; push_cast; ring

/-- **F — a depth off the half-integer lattice never reaches the locus, at any number of
closures.** Its radial coordinate accumulates without bound: the element is permanently unwelded,
and nothing chose that. -/
theorem off_half_lattice_never_welds {D : ℝ} (h : ¬ ∃ k : ℤ, 2 * D = (k : ℝ)) (n : ℤ) :
    ¬ OnLocus (D + (n : ℝ)) := by
  unfold OnLocus
  rw [base_real]
  rintro ⟨m, hm⟩
  apply h
  refine ⟨3 * m - 2 * n, ?_⟩
  push_cast
  linarith

/-- **F — the two halves are genuinely different regimes.** The level ground welds; a quarter-period
off it never does, however long it runs. -/
theorem dichotomy_is_real :
    OnLocus 0 ∧ (∀ n : ℤ, ¬ OnLocus (((base : ℕ) : ℝ) / 4 + (n : ℝ))) := by
  constructor
  · exact ⟨0, by simp⟩
  · intro n
    refine off_half_lattice_never_welds ?_ n
    rintro ⟨k, hk⟩
    rw [base_real] at hk
    have h2 : (3 : ℝ) / 2 = (k : ℝ) := by linarith
    have h3 : (3 : ℤ) = 2 * k := by
      have : (3 : ℝ) = 2 * (k : ℝ) := by linarith
      exact_mod_cast this
    omega

/-! ## §3 — partiality is produced, not supplied -/

/-- **F — adjacent depths differ in weld status.** The modulus is on the locus and one rung past it
is not, so a population spread over depths is *partially* welded at every step, with no subset
chosen. This is precisely the hypothesis `WhatOpensTheRadialGap.partial_weld_separates` requires,
now discharged by the coordinate rather than assumed. -/
theorem partiality_is_produced :
    OnLocus ((base : ℕ) : ℝ) ∧ ¬ OnLocus (((base : ℕ) : ℝ) + 1) := by
  constructor
  · exact ⟨2, by rw [base_real]; push_cast; ring⟩
  · rintro ⟨n, hn⟩
    rw [base_real] at hn
    have h3 : (8 : ℤ) = 3 * n := by
      have : (8 : ℝ) = 3 * (n : ℝ) := by linarith
      exact_mod_cast this
    omega

/-! ## §4 — the between-element gap is the closure count mod the modulus -/

/-- **F — the level sees a radial gap exactly when the closure counts differ by a non-multiple of
the modulus.** Two elements' radial difference is invisible downstairs precisely when it is a whole
number of periods, so the between-element radial relation takes `base` values — the relative carry
phase. -/
theorem gap_invisible_iff_counts_agree (a b : ℤ) :
    InLevelLattice (⟨(a : ℝ) - (b : ℝ), 0⟩ : ℂ) ↔ ∃ n : ℤ, a - b = ((base : ℕ) : ℤ) * n := by
  unfold InLevelLattice
  constructor
  · rintro ⟨⟨n, hn⟩, -⟩
    refine ⟨n, ?_⟩
    have : (a : ℝ) - (b : ℝ) = (n : ℝ) * ((base : ℕ) : ℝ) := hn
    have h2 : ((a - b : ℤ) : ℝ) = ((((base : ℕ) : ℤ) * n : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  · rintro ⟨n, hn⟩
    refine ⟨⟨n, ?_⟩, ⟨0, by simp⟩⟩
    show (a : ℝ) - (b : ℝ) = (n : ℝ) * ((base : ℕ) : ℝ)
    have : ((a - b : ℤ) : ℝ) = ((((base : ℕ) : ℤ) * n : ℤ) : ℝ) := by exact_mod_cast hn
    push_cast at this
    linarith

/-- **F — and that relation is proof against every modulation.** No winding shift of any size
alters it, so the relative carry phase is a state activity cannot touch — the plastic,
between-element register. -/
theorem gap_is_modulation_proof (P : Pair) (w : ℝ) :
    RadialBlocked (windingShift w P) ↔ RadialBlocked P :=
  RET.Neuro.BlockadeKindsExhaust.radial_blockade_is_modulation_invariant P w

/-! ## §5 — capstone -/

/-- **F (capstone) — the cycle on the locus.**

(i) The cycle takes the locus, not a weld set: it advances and welds according to where the
advanced depth lands, and the isometric register advances regardless.
(ii) An element at integer depth welds exactly every `base` closures; one off the half-integer
lattice never welds at all, at any number of closures.
(iii) So a population spread over depths is partially welded at every step, with nothing chosen —
the partiality `WhatOpensTheRadialGap` required is discharged by the coordinate.
(iv) The between-element radial gap is invisible to the level exactly when the closure counts agree
modulo the modulus, so the relation is `ℤ/base`-valued, and no modulation can alter it. -/
theorem locus_driven_cycle :
    (∀ z : ℂ, (cycleAt z).im = z.im + pitch) ∧
    (∀ a : ℤ, OnLocus ((a : ℝ)) ↔ ∃ k : ℤ, a = ((base : ℕ) : ℤ) * k) ∧
    (∀ D : ℝ, (¬ ∃ k : ℤ, 2 * D = (k : ℝ)) → ∀ n : ℤ, ¬ OnLocus (D + (n : ℝ))) ∧
    (OnLocus ((base : ℕ) : ℝ) ∧ ¬ OnLocus (((base : ℕ) : ℝ) + 1)) ∧
    (∀ a b : ℤ, InLevelLattice (⟨(a : ℝ) - (b : ℝ), 0⟩ : ℂ) ↔
      ∃ n : ℤ, a - b = ((base : ℕ) : ℤ) * n) ∧
    (∀ (P : Pair) (w : ℝ), RadialBlocked (windingShift w P) ↔ RadialBlocked P) :=
  ⟨cycleAt_im, integer_depth_welds_iff_multiple,
   fun D h n => off_half_lattice_never_welds h n,
   partiality_is_produced, gap_invisible_iff_counts_agree, gap_is_modulation_proof⟩

/-! ## Axiom footprint -/

#print axioms onLocus_iff_fixed
#print axioms cycleAt_welds
#print axioms cycleAt_advances
#print axioms cycleAt_im
#print axioms advance_re
#print axioms integer_depth_welds_iff_multiple
#print axioms off_half_lattice_never_welds
#print axioms dichotomy_is_real
#print axioms partiality_is_produced
#print axioms gap_invisible_iff_counts_agree
#print axioms gap_is_modulation_proof
#print axioms locus_driven_cycle

end RET.Neuro.LocusDrivenCycle
