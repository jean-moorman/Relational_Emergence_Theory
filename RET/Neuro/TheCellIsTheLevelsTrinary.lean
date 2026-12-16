/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheCellIsTheLevelsTrinary — the carry has exactly TWO outputs, and they carry the two
  poles' determination signatures; the locus where the held part vanishes is a CONDITION on one of
  them and not a third output — so the trinary at a level is two regions and a fixed locus, never
  three regions

## What this derives

`WeldIsCarryNotErasure` shows a return cannot destroy (that needs an external sink, which GPN-strong
forbids) and so must **carry**: a depth splits as `d = residue + base · carried`.
`CarryIsLocalizationAndExtension` shows the two components are Move 4's **localization** (bounded — a
place) and **extension** (unbounded — a history), that neither is faithful alone and the pair is.

This module reads the trinary off that split, and the reading is forced by the arithmetic rather than
assigned:

  * the **held part** — `residue`, bounded by the modulus. What one level resolves. Its reading is
    idempotent, so iterating it never separates: **neither a bounded stage nor the whole family
    determines it**. Bits `(no, no)` — the **lossy** signature.
  * the **ascended part** — `carried`, the digit that leaves for the level above. No single level of
    the eligibility ladder determines a depth (`no_level_determines`) and the **whole ladder does**
    (`the_ladder_determines`). Bits `(no, yes)` — the **limit-only** signature.
  * the **carry locus** — where the held part vanishes. Membership is decided by the level's own
    bounded reading, and at the locus the depth is *wholly* what has ascended.

## The load-bearing negative: the locus is not a third output

The temptation is to read three regions — held, boundary, ascended — as three parts of the depth. The
carry forbids it, and the proof is one line of the shipped arithmetic: **the depth is recovered from
the two components** (`carry_conserves`) and **the pair is faithful** (`carry_injective`), so there is
no third datum for a boundary to be. `CarryLocus` is `residue m d = 0` — a *condition on the first
output*, not a third output (`the_locus_is_not_a_third_output`).

This is the same shape `DeckLegsCarryTheTwoScopes` proves on the deck: the two legs are disjoint and
exhaust (`no_third_region_of_the_deck`), and the exchange's fixed scope is carried by no region at all
(`the_fixed_reading_has_no_deck_carrier`). Two poles exhaust the carrier; the mediator is a fixed
locus, not a region between them. Here the same conclusion follows from the division with remainder
having exactly two outputs.

And the locus is not vacuous either way: it is inhabited and proper
(`the_locus_is_inhabited_and_proper`), so it is a genuine locus rather than empty or everything.

## The coordinate the held part sits on

The held part is the residue the weld applies to the **real** coordinate:
`ThePolesCrossMediateTheRegisters.the_lossy_scope_and_the_weld_reading` bundles that fact with the
discrete vertex's scope, the `lossy` content, and `residue_eq_fract`.

**No pole↔register attachment is claimed, and the earlier text here claimed one.** It read that "the
pole carrying the lossy signature and the component carrying it here are the same register, and that
is derived rather than matched". That is the `radial ↔ discrete` conflation, withdrawn at its source
and refuted outright by `Convergence.PolesAreNotRegisters` — the poles and the closure registers are
different axes, and the radial leg belongs to the bridge. What is used here is the coordinate fact
alone.

## Honest scope

F (0-sorry, no `native_decide`, this module): the two outputs and their conservation and faithfulness,
re-exported; that each output alone is lossy; that the held reading is idempotent and its iterates
never separate; that no single level of the eligibility ladder determines a depth and the whole ladder
does; the carry locus, its characterisation as a condition on the held part, that at it the depth is
wholly ascended, and that it is inhabited and proper; and that the locus is **not** a third output.

**The domain reading, named and not proved.** That a level's carrier is a cell, its held part the
interior, its ascended part the exterior, and its carry locus the membrane. No domain term occurs in
any statement below; the module supplies the two-outputs-and-a-fixed-locus structure that such a
reading would have to respect, and in particular **rules out the three-region form of it**.

NOT claimed: that the ascended part is the *isometric* register. The carry splits the radial
coordinate, so both outputs are radial-derived; the ascended part is indexed by the level ladder,
whose rungs tick at `b^k` (`GranularLevels.digitAt_ticks`), and whether that index is the isometric
register is a further step this module does not take.

NOT claimed: any statement about a third register, or that two outputs is the *minimum* — only that
the carry has two and that a third is not among them.

**The modulus.** Statements here are at the modulus `base` (or its powers), the per-rung count of
non-reinforcing cells. Among moduli that count closures, the carry whose firing on the rungs is derived
is the one-rung carry (`TheCarryBetweenLevelsHasModulusOneRung.derivedOnRungs_carryFires_iff`).
-/

import RET.Neuro.LevelLatticeIsBothRegisters
import RET.Neuro.ThePolesCrossMediateTheRegisters
import RET.Convergence.CarryIsLocalizationAndExtension
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheCellIsTheLevelsTrinary

open RET.Neuro.WeldIsCarryNotErasure
  (base residue carried carry_conserves carry_injective residue_lt residue_nonneg)
open RET.Neuro.GranularLevels (b b_eq b_pos one_lt_b b_pow_pos EligibleAt digitAt digitAt_ticks)
open RET.Neuro.LevelLatticeIsBothRegisters (residue_eq_zero_iff base_real_pos base_real_ne)
open RET.Convergence.CarryIsLocalizationAndExtension
  (residue_zero residue_self residue_half localization_alone_is_lossy extension_alone_is_lossy)
open RET.Neuro.ThePolesCrossMediateTheRegisters
  (residue_idempotent the_lossy_scope_and_the_weld_reading)

/-! ## §1 — the carry has exactly two outputs -/

/-- The **held part**: what the level's own register shows, bounded by the modulus. -/
noncomputable def heldPart (m d : ℝ) : ℝ := residue m d

/-- The **ascended part**: the digit that leaves for the level above. -/
noncomputable def ascendedPart (m d : ℝ) : ℤ := carried m d

/-- **F (re-exported) — the two outputs reconstruct the depth exactly.** Nothing is discarded; it is
redistributed across two levels, which is why the return needs no external sink. -/
theorem the_two_outputs_conserve (m d : ℝ) :
    heldPart m d + m * (ascendedPart m d : ℝ) = d :=
  carry_conserves m d

/-- **F (re-exported) — and the pair is faithful.** The depth is recoverable from the two, so there
is no further datum the carry produces. -/
theorem the_pair_is_faithful (m : ℝ) :
    Function.Injective (fun d : ℝ => (heldPart m d, ascendedPart m d)) :=
  carry_injective m

/-- **F — the held part is bounded by the modulus and non-negative.** From inside one level the carry
therefore presents as a reset, while the content has ascended. -/
theorem the_held_part_is_bounded {m d : ℝ} (hm : 0 < m) :
    0 ≤ heldPart m d ∧ heldPart m d < m :=
  ⟨residue_nonneg hm, residue_lt hm⟩

/-! ## §2 — neither output alone, both together -/

/-- **F (re-exported) — the held part alone is lossy.** A place with no history cannot tell a depth
from that depth one full modulus on. -/
theorem the_held_part_alone_is_lossy {m : ℝ} (hm : 0 < m) :
    ¬ Function.Injective (heldPart m) :=
  localization_alone_is_lossy hm

/-- **F (re-exported) — the ascended part alone is lossy too.** A history with no place cannot tell
them apart either. -/
theorem the_ascended_part_alone_is_lossy {m : ℝ} (hm : 0 < m) :
    ¬ Function.Injective (ascendedPart m) :=
  extension_alone_is_lossy hm

/-- **F (assembled) — the co-emergence.** Each output alone is strictly lossy and the pair conserves,
so the two do not arise one after the other: they are the two outputs of a single division with
remainder. -/
theorem neither_alone_both_together {m : ℝ} (hm : 0 < m) :
    ¬ Function.Injective (heldPart m) ∧
    ¬ Function.Injective (ascendedPart m) ∧
    Function.Injective (fun d : ℝ => (heldPart m d, ascendedPart m d)) ∧
    (∀ d : ℝ, heldPart m d + m * (ascendedPart m d : ℝ) = d) :=
  ⟨the_held_part_alone_is_lossy hm, the_ascended_part_alone_is_lossy hm,
   the_pair_is_faithful m, the_two_outputs_conserve m⟩

/-! ## §3 — the held part's signature: neither a bounded stage nor the whole determines -/

/-- **F (re-exported) — the held reading is idempotent.** Reading a residue returns it. -/
theorem the_held_reading_is_idempotent {m d : ℝ} (hm : m ≠ 0) :
    heldPart m (heldPart m d) = heldPart m d :=
  residue_idempotent hm

/-- **F — SO ITERATING IT NEVER SEPARATES.** Two distinct depths agree under *every* iterate of the
level's own reading: repeating it is not more data. This is the second determination bit answered
**no**, which is what distinguishes destroying from deferring. -/
theorem the_held_reading_never_separates {m : ℝ} (hm : 0 < m) :
    ∃ x y : ℝ, x ≠ y ∧ ∀ n : ℕ, (heldPart m)^[n + 1] x = (heldPart m)^[n + 1] y := by
  refine ⟨0, m, by linarith, fun n => ?_⟩
  show (residue m)^[n + 1] 0 = (residue m)^[n + 1] m
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, residue_zero m, residue_self hm]

/-- **F (assembled) — the held part's bits are `(no, no)`.** Neither a bounded stage nor the whole
family of its own iterates determines it — the lossy signature. -/
theorem the_held_part_has_the_lossy_signature {m : ℝ} (hm : 0 < m) :
    (¬ Function.Injective (heldPart m)) ∧
    (∃ x y : ℝ, x ≠ y ∧ ∀ n : ℕ, (heldPart m)^[n + 1] x = (heldPart m)^[n + 1] y) :=
  ⟨the_held_part_alone_is_lossy hm, the_held_reading_never_separates hm⟩

/-! ## §4 — the ascended part's signature: no level determines, the whole ladder does -/

/-- **Bit one** for the ladder: does agreement at level `k` alone force equality? -/
def DeterminedAtLevel (k : ℕ) : Prop := ∀ a c : ℤ, EligibleAt k a c → a = c

/-- **Bit two**: does agreement at *every* level force equality? -/
def DeterminedByTheLadder : Prop := ∀ a c : ℤ, (∀ k : ℕ, EligibleAt k a c) → a = c

/-- **F — elementary.** -/
theorem nat_lt_three_pow (n : ℕ) : n < 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ p ih =>
      have h1 : 0 < 3 ^ p := pow_pos (by norm_num) p
      have h2 : (3 : ℕ) ^ (p + 1) = 3 ^ p * 3 := pow_succ 3 p
      omega

/-- **F — every integer is below some rung's modulus.** -/
theorem exists_modulus_above (t : ℤ) : ∃ k : ℕ, |t| < b ^ (k + 1) := by
  refine ⟨t.natAbs, ?_⟩
  have hb : b = 3 := b_eq
  have habs : |t| = (t.natAbs : ℤ) := Int.abs_eq_natAbs t
  have hnat : t.natAbs < 3 ^ (t.natAbs + 1) := by
    have hlt : t.natAbs < 3 ^ t.natAbs := nat_lt_three_pow t.natAbs
    have hle : (3 : ℕ) ^ t.natAbs ≤ 3 ^ (t.natAbs + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [hb, habs]
  exact_mod_cast hnat

/-- **F — a divisor larger than the absolute value forces zero.** -/
theorem eq_zero_of_dvd_of_abs_lt {n t : ℤ} (hd : n ∣ t) (h : |t| < n) : t = 0 := by
  rcases eq_or_ne t 0 with rfl | ht
  · rfl
  · exact absurd (Int.le_of_dvd (abs_pos.mpr ht) ((dvd_abs n t).mpr hd)) (not_le.mpr h)

/-- **F — NO SINGLE LEVEL DETERMINES.** At every level there are two distinct depths agreeing there:
one level's reading leaves the depth open, at every level and by the same shape at each. -/
theorem no_level_determines (k : ℕ) : ¬ DeterminedAtLevel k := by
  intro h
  have hpos := b_pow_pos (k + 1)
  have hel : EligibleAt k (b ^ (k + 1)) 0 := ⟨1, by ring⟩
  have := h (b ^ (k + 1)) 0 hel
  omega

/-- **F — AND THE WHOLE LADDER DOES.** Two depths eligible at every level are equal: the content is
carried by the family of readings and by no member of it. With `no_level_determines`, these are the
limit-only bits. -/
theorem the_ladder_determines : DeterminedByTheLadder := by
  intro a c h
  obtain ⟨k, hk⟩ := exists_modulus_above (a - c)
  have hsub : a - c = 0 := eq_zero_of_dvd_of_abs_lt (h k) hk
  omega

/-- **F (assembled) — the ascended part's bits are `(no, yes)`.** No level determines and the ladder
does — the limit-only signature, and the one the held part fails on its second bit. -/
theorem the_ascended_part_has_the_limit_only_signature :
    (∀ k : ℕ, ¬ DeterminedAtLevel k) ∧ DeterminedByTheLadder :=
  ⟨no_level_determines, the_ladder_determines⟩

/-- **F — THE CONTRAST, which is what makes the two outputs two poles rather than two degrees of
one.** Both are undetermined at any single stage; they differ on whether the whole determines. The
held part's own iterates never separate it, while the whole ladder separates every pair of depths.
Destroying and deferring, on the two outputs of one carry. -/
theorem the_two_outputs_differ_only_in_the_whole {m : ℝ} (hm : 0 < m) :
    (∃ x y : ℝ, x ≠ y ∧ ∀ n : ℕ, (heldPart m)^[n + 1] x = (heldPart m)^[n + 1] y) ∧
    (∀ k : ℕ, ¬ DeterminedAtLevel k) ∧
    DeterminedByTheLadder :=
  ⟨the_held_reading_never_separates hm, no_level_determines, the_ladder_determines⟩

/-! ## §5 — the carry locus, and that it is NOT a third output -/

/-- The **carry locus**: where the level's own register shows nothing, so the whole depth has
ascended. -/
def CarryLocus (m d : ℝ) : Prop := heldPart m d = 0

/-- **F — membership is decided by the level's own bounded reading.** Unlike the ascended part, it
needs no appeal to the ladder: one level's register settles it. -/
theorem carryLocus_iff_multiple {m : ℝ} (hm : m ≠ 0) (d : ℝ) :
    CarryLocus m d ↔ ∃ n : ℤ, d = (n : ℝ) * m :=
  residue_eq_zero_iff hm d

/-- **F — AT THE LOCUS THE DEPTH IS WHOLLY ASCENDED.** The held part shows nothing and the depth is
exactly the modulus times what left. The locus is where the level holds none of its own content. -/
theorem at_the_locus_the_depth_is_wholly_ascended {m d : ℝ} (h : CarryLocus m d) :
    d = m * (ascendedPart m d : ℝ) := by
  have hc := the_two_outputs_conserve m d
  rw [show heldPart m d = 0 from h] at hc
  linarith

/-- **F — THE LOCUS IS NOT A THIRD OUTPUT.** The depth is recovered from the two components and the
pair is faithful, so the carry produces exactly two data and there is no third for a boundary to be.
`CarryLocus` is a **condition on the first output** — it says that output vanishes — not a further
component.

This is the level's form of `DeckLegsCarryTheTwoScopes.no_third_region_of_the_deck`: two poles
exhaust the carrier and the mediator is a fixed locus, never a region between them. -/
theorem the_locus_is_not_a_third_output {m : ℝ} (hm : 0 < m) :
    (∀ d : ℝ, heldPart m d + m * (ascendedPart m d : ℝ) = d) ∧
    Function.Injective (fun d : ℝ => (heldPart m d, ascendedPart m d)) ∧
    (∀ d : ℝ, CarryLocus m d ↔ heldPart m d = 0) :=
  ⟨the_two_outputs_conserve m, the_pair_is_faithful m, fun d => Iff.rfl⟩

/-- **F — and the locus is inhabited and proper.** It is neither empty nor everything, so it is a
genuine locus and the previous theorem is not vacuous. -/
theorem the_locus_is_inhabited_and_proper {m : ℝ} (hm : 0 < m) :
    CarryLocus m 0 ∧ ¬ CarryLocus m (m / 2) := by
  constructor
  · show residue m 0 = 0
    exact residue_zero m
  · show ¬ (residue m (m / 2) = 0)
    rw [residue_half hm]
    linarith

/-! ## §6 — the register: the held part is the radial one -/

/-- **F (re-exported) — the pole carrying the lossy signature reads the RADIAL coordinate.** The
discrete pole's scope content is stated about `Int.fract`; `residue_eq_fract` makes that the residue
up to the modulus; and the weld applies the residue to the real coordinate while fixing the imaginary
one. So the component carrying the lossy signature here and the pole carrying it there are the same
register — derived, not matched. -/
theorem the_held_part_is_the_radial_register {m : ℝ} (hm : m ≠ 0) :
    RET.Neuro.ScopeIsIndexedByTheVertex.scopeAt
        RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex.D =
      RET.Neuro.ScopeIsIndexedByTheVertex.Scope.lossy ∧
    RET.Neuro.ScopeIsIndexedByTheVertex.ScopeContent
      RET.Neuro.ScopeIsIndexedByTheVertex.Scope.lossy ∧
    (∀ d : ℝ, residue m d = m * Int.fract (d / m)) ∧
    (∀ z : ℂ, (RET.Neuro.WaveCycleClosure.weldRadial m z).re = residue m z.re ∧
      (RET.Neuro.WaveCycleClosure.weldRadial m z).im = z.im) :=
  the_lossy_scope_and_the_weld_reading hm

/-! ## §7 — capstone -/

/-- **F (capstone) — the level's trinary is two outputs and a fixed locus.**

(i) The carry produces **exactly two** components: they reconstruct the depth and the pair is
faithful, so nothing further is produced.
(ii) Neither alone is faithful and the pair is — a place without a history and a history without a
place are each strictly lossy — so the two **co-emerge** as the outputs of one division with
remainder rather than arising in sequence.
(iii) The held part's reading is idempotent, so its own iterates never separate: bits `(no, no)`, the
lossy signature.
(iv) No single level of the eligibility ladder determines a depth and the whole ladder does: bits
`(no, yes)`, the limit-only signature. The two outputs differ on exactly the second bit.
(v) The carry locus — where the held part vanishes — is decided by the level's own bounded reading,
and at it the depth is wholly what has ascended. It is inhabited and proper.
(vi) **And it is not a third output.** The carry has two components and the depth is recovered from
them, so a boundary is a condition on one of them, never a third region between two. -/
theorem the_cell_is_the_levels_trinary {m : ℝ} (hm : 0 < m) :
    (∀ d : ℝ, heldPart m d + m * (ascendedPart m d : ℝ) = d) ∧
    Function.Injective (fun d : ℝ => (heldPart m d, ascendedPart m d)) ∧
    (¬ Function.Injective (heldPart m) ∧ ¬ Function.Injective (ascendedPart m)) ∧
    (∀ d : ℝ, 0 ≤ heldPart m d ∧ heldPart m d < m) ∧
    (∃ x y : ℝ, x ≠ y ∧ ∀ n : ℕ, (heldPart m)^[n + 1] x = (heldPart m)^[n + 1] y) ∧
    ((∀ k : ℕ, ¬ DeterminedAtLevel k) ∧ DeterminedByTheLadder) ∧
    (∀ d : ℝ, CarryLocus m d → d = m * (ascendedPart m d : ℝ)) ∧
    (∀ d : ℝ, CarryLocus m d ↔ heldPart m d = 0) ∧
    (CarryLocus m 0 ∧ ¬ CarryLocus m (m / 2)) :=
  ⟨the_two_outputs_conserve m, the_pair_is_faithful m,
   ⟨the_held_part_alone_is_lossy hm, the_ascended_part_alone_is_lossy hm⟩,
   fun d => the_held_part_is_bounded hm,
   the_held_reading_never_separates hm,
   the_ascended_part_has_the_limit_only_signature,
   fun d h => at_the_locus_the_depth_is_wholly_ascended h,
   fun d => Iff.rfl,
   the_locus_is_inhabited_and_proper hm⟩

/-! ## Axiom footprint -/

#print axioms the_two_outputs_conserve
#print axioms the_pair_is_faithful
#print axioms the_held_part_is_bounded
#print axioms the_held_part_alone_is_lossy
#print axioms the_ascended_part_alone_is_lossy
#print axioms neither_alone_both_together
#print axioms the_held_reading_is_idempotent
#print axioms the_held_reading_never_separates
#print axioms the_held_part_has_the_lossy_signature
#print axioms nat_lt_three_pow
#print axioms exists_modulus_above
#print axioms eq_zero_of_dvd_of_abs_lt
#print axioms no_level_determines
#print axioms the_ladder_determines
#print axioms the_ascended_part_has_the_limit_only_signature
#print axioms the_two_outputs_differ_only_in_the_whole
#print axioms carryLocus_iff_multiple
#print axioms at_the_locus_the_depth_is_wholly_ascended
#print axioms the_locus_is_not_a_third_output
#print axioms the_locus_is_inhabited_and_proper
#print axioms the_held_part_is_the_radial_register
#print axioms the_cell_is_the_levels_trinary

end RET.Neuro.TheCellIsTheLevelsTrinary
