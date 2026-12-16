/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.LevelLatticeIsBothRegisters — the level's weld lattice is a lattice in BOTH registers,
  and the cover's is its purely-isometric sublattice

## ⚠ AUDIT 2026-10-01 — base-3 carry between levels, awaiting re-founding

The native carry has modulus **one rung**: each completed passage carries exactly one rung and
rebases (`TheLegsForceTheDoubling.completion_carries_and_rebases`). Within a rung and across rungs are
that carry's two outputs, and the `3` is the per-rung count of non-reinforcing cells, not a modulus
between rungs (`TheThreeLivesWithinTheRung`). The coupling passage's order is a forcing order, not a
timescale ladder. Declarations here that use `base` (or its powers) as a carry modulus, level ratio,
tick, period, resolution or eligibility modulus between levels are not derived and await re-founding
on the native carry and the within-rung positions; inventory and import order in
`drafts/2026-10-01_base3-carry-audit/INVENTORY.md`.

In this module: `InLevelLattice` (`base·ℤ ⊕ pitch·ℤ i`) quotients the radial register by three rungs, contrary to the radial register identifying nothing; the native lattice is `ArenaIsTheTwoRegisterLattice`'s rung ⊕ winding. Affected: `InLevelLattice`, `level_strictly_larger`, `level_weld_not_cover_weld`, `extra_identification_is_one_carry`, `levelView` and its lemmas, the capstone. The generic residue lemmas (`residue_add_int_mul`, `carried_add_int_mul`, `residue_eq_zero_iff`) are native.

`PairedSpiralTension.welded_iff_deck` puts the weld locus at `ℤ · (pitch · i)`, whose generator has
zero real part — so on the cover the radial parts must agree *exactly*
(`weld_forces_radial_agreement`). But a level does not see the cover. `WaveCycleClosure.weld_bounded`
says the level's radial coordinate is the residue against the modulus, so the level has already
quotiented the radial by `base`.

This module proves the two statements are the cover and base views of one locus rather than a
conflict:

* the **level lattice** is `base·ℤ ⊕ pitch·ℤ i` — a lattice in both registers (`InLevelLattice`);
* the **cover lattice** `ℤ · (pitch · i)` sits inside it (`deck_subset_level`), so every cover-weld
  is a level-weld;
* the inclusion is **strict** (`level_strictly_larger`): the level identifies more, and
* the extra identifications are **exactly the carries** — `z` and `z + base` have the same level
  register and differ by one carried digit (`extra_identification_is_one_carry`);
* the level's view is constant on level-lattice cosets (`levelView_invariant`), which is what "the
  level sees a quotient" means, and it is trivial exactly on the lattice (`levelView_eq_zero_iff`).

So "the radial parts coincide" is exact upstairs and modulo the modulus downstairs, and the
difference between the two readings is precisely the carried content. The multiple moduli in the
substrate are views, not competitors: the cover reads one, the level reads another, and the
inclusion says how they compose.
-/

import RET.Neuro.WaveCycleClosure
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.LevelLatticeIsBothRegisters

open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch pitch_pos)
open RET.Neuro.WeldIsCarryNotErasure (base residue carried base_eq_three base_pos)
open RET.Neuro.PairedSpiralTension (Pair tension Welded welded_iff_deck)

theorem base_real_pos : (0 : ℝ) < (base : ℝ) := by rw [base_eq_three]; norm_num

theorem base_real_ne : ((base : ℝ)) ≠ 0 := base_real_pos.ne'

/-! ## §1 — residue arithmetic: shifting by a whole modulus is invisible -/

/-- **Shifting by an integer multiple of the modulus leaves the residue unchanged.** -/
theorem residue_add_int_mul {m : ℝ} (hm : m ≠ 0) (x : ℝ) (n : ℤ) :
    residue m (x + (n : ℝ) * m) = residue m x := by
  unfold residue
  have h : (x + (n : ℝ) * m) / m = x / m + (n : ℝ) := by field_simp
  rw [h, Int.floor_add_intCast]
  push_cast
  ring

/-- **…and advances the carried digit by exactly that integer.** -/
theorem carried_add_int_mul {m : ℝ} (hm : m ≠ 0) (x : ℝ) (n : ℤ) :
    carried m (x + (n : ℝ) * m) = carried m x + n := by
  unfold carried
  have h : (x + (n : ℝ) * m) / m = x / m + (n : ℝ) := by field_simp
  rw [h, Int.floor_add_intCast]

/-- **The residue vanishes exactly on the integer multiples of the modulus.** -/
theorem residue_eq_zero_iff {m : ℝ} (hm : m ≠ 0) (x : ℝ) :
    residue m x = 0 ↔ ∃ n : ℤ, x = (n : ℝ) * m := by
  constructor
  · intro h
    refine ⟨⌊x / m⌋, ?_⟩
    unfold residue at h
    linarith
  · rintro ⟨n, rfl⟩
    unfold residue
    rw [mul_div_assoc, div_self hm, mul_one, Int.floor_intCast]
    ring

/-! ## §2 — the two lattices -/

/-- The **level lattice**: whole modulus steps in the radial register, whole pitch steps in the
isometric one. A lattice in both registers. -/
def InLevelLattice (z : ℂ) : Prop :=
  (∃ n : ℤ, z.re = (n : ℝ) * (base : ℝ)) ∧ (∃ k : ℤ, z.im = (k : ℝ) * pitch)

/-- The **cover lattice**: the deck of `PairedSpiralTension.welded_iff_deck`, purely isometric. -/
def InDeckLattice (z : ℂ) : Prop := ∃ k : ℤ, z = (k : ℂ) * ((pitch : ℂ) * Complex.I)

/-- **Every cover-weld is a level-weld.** The deck lattice sits inside the level lattice: its
radial part is `0`, which is the zeroth modulus step. -/
theorem deck_subset_level {z : ℂ} (h : InDeckLattice z) : InLevelLattice z := by
  obtain ⟨k, rfl⟩ := h
  constructor
  · exact ⟨0, by simp⟩
  · exact ⟨k, by simp⟩

/-- **The inclusion is strict.** One modulus step in the radial register is a level-weld and not a
cover-weld — the level identifies content the cover keeps apart. -/
theorem level_strictly_larger :
    InLevelLattice ((base : ℝ) : ℂ) ∧ ¬ InDeckLattice ((base : ℝ) : ℂ) := by
  constructor
  · refine ⟨⟨1, ?_⟩, ⟨0, ?_⟩⟩ <;> simp
  · rintro ⟨k, hk⟩
    have hre : ((base : ℝ) : ℂ).re = ((k : ℂ) * ((pitch : ℂ) * Complex.I)).re := by rw [hk]
    simp [base_eq_three] at hre

/-- **There are level-welds that are not cover-welds.** -/
theorem level_weld_not_cover_weld : ∃ z : ℂ, InLevelLattice z ∧ ¬ InDeckLattice z :=
  ⟨((base : ℝ) : ℂ), level_strictly_larger.1, level_strictly_larger.2⟩

/-! ## §3 — the extra identifications are exactly the carries -/

/-- **What the level identifies beyond the cover is one carry.** Displacing the radial coordinate
by a whole modulus leaves the level's register unchanged while advancing the carried digit by
one: the level cannot see the difference, and the difference is precisely the content that
ascended. -/
theorem extra_identification_is_one_carry (x : ℝ) :
    residue (base : ℝ) (x + (base : ℝ)) = residue (base : ℝ) x ∧
    carried (base : ℝ) (x + (base : ℝ)) = carried (base : ℝ) x + 1 := by
  have h1 := residue_add_int_mul base_real_ne x 1
  have h2 := carried_add_int_mul base_real_ne x 1
  simp only [Int.cast_one, one_mul] at h1 h2
  exact ⟨h1, h2⟩

/-! ## §4 — the level's view, and its invariance -/

/-- What a level sees: its own bounded registers, radial against the modulus and isometric against
the pitch. -/
noncomputable def levelView (z : ℂ) : ℝ × ℝ :=
  (residue (base : ℝ) z.re, residue pitch z.im)

/-- **The level's view is constant on level-lattice cosets.** This is "the level sees a quotient",
stated: displacing by any lattice element is invisible downstairs. -/
theorem levelView_invariant (z l : ℂ) (hl : InLevelLattice l) :
    levelView (z + l) = levelView z := by
  obtain ⟨⟨n, hn⟩, ⟨k, hk⟩⟩ := hl
  unfold levelView
  rw [Complex.add_re, Complex.add_im, hn, hk,
    residue_add_int_mul base_real_ne z.re n,
    residue_add_int_mul pitch_pos.ne' z.im k]

/-- **The level's view is trivial exactly on the level lattice.** -/
theorem levelView_eq_zero_iff (z : ℂ) : levelView z = (0, 0) ↔ InLevelLattice z := by
  unfold levelView InLevelLattice
  rw [Prod.mk.injEq, residue_eq_zero_iff base_real_ne, residue_eq_zero_iff pitch_pos.ne']

/-! ## §5 — the reconciliation -/

/-- **A cover-weld is a level-weld.** `welded_iff_deck` is the cover statement; composing it with
the inclusion gives the level statement, so the exact radial agreement upstairs and the
modulo-the-modulus agreement downstairs are the two views of one locus. -/
theorem cover_weld_implies_level_weld (P : Pair) (h : Welded P) :
    InLevelLattice (tension P) := by
  obtain ⟨k, hk⟩ := (welded_iff_deck P).mp h
  exact deck_subset_level ⟨k, hk⟩

/-! ## §6 — capstone -/

/-- **The level's weld lattice is a lattice in both registers, and the cover's is its
purely-isometric sublattice.**
(i) Every cover-weld is a level-weld, and the inclusion is strict.
(ii) What the level identifies beyond the cover is exactly one carry per modulus step.
(iii) The level's view is constant on lattice cosets and trivial exactly on the lattice.
(iv) So `welded_iff_deck`'s exact radial agreement is the cover reading, and the level reads it
modulo the modulus; the two are not competitors but a quotient and its cover. -/
theorem level_lattice_is_both_registers :
    (∀ z : ℂ, InDeckLattice z → InLevelLattice z) ∧
    (∃ z : ℂ, InLevelLattice z ∧ ¬ InDeckLattice z) ∧
    (∀ x : ℝ, residue (base : ℝ) (x + (base : ℝ)) = residue (base : ℝ) x ∧
      carried (base : ℝ) (x + (base : ℝ)) = carried (base : ℝ) x + 1) ∧
    (∀ z l : ℂ, InLevelLattice l → levelView (z + l) = levelView z) ∧
    (∀ z : ℂ, levelView z = (0, 0) ↔ InLevelLattice z) ∧
    (∀ P : Pair, Welded P → InLevelLattice (tension P)) :=
  ⟨fun z h => deck_subset_level h, level_weld_not_cover_weld,
   extra_identification_is_one_carry, levelView_invariant, levelView_eq_zero_iff,
   cover_weld_implies_level_weld⟩

/-! ## Axiom footprint -/

#print axioms residue_add_int_mul
#print axioms residue_eq_zero_iff
#print axioms deck_subset_level
#print axioms level_strictly_larger
#print axioms extra_identification_is_one_carry
#print axioms levelView_invariant
#print axioms levelView_eq_zero_iff
#print axioms cover_weld_implies_level_weld
#print axioms level_lattice_is_both_registers

end RET.Neuro.LevelLatticeIsBothRegisters
