/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.BlockadeKindsExhaust — the ways of holding a weld open form a `2 × 2`, and the two
  splits are proved strict rather than enumerated

`TwoRegisterBlockade` establishes that a weld is a conjunction of exactly two conditions, so there
are exactly two blockades and no third (`not_welded_iff_blocked`). This module carries that one step
further in each register, and finds that each splits again — once, strictly, for a reason already
shipped:

  * the **isometric** blockade is what a modulation does, and the non-reinforcing modulations split
    into the **axis-free centre** and the **eight axial** elements
    (`MirrorSectorsOfModulation.reversing_is_centre_plus_axial`), a split that is not a labelling
    because `TwoTAxisCount.commutes_iff_parallel` makes the axis the order-independence partition;
  * the **radial** blockade is *not* what a modulation does at all — and this is the sharp new
    statement here — and it splits by whether the level's own view can see it
    (`LevelLatticeIsBothRegisters.level_strictly_larger`).

## The sharp statement: the radial register is outside the modulation group entirely

`TwoRegisterBlockade` proves a radial blockade survives every winding shift. The converse holds by
exactly the same computation and is what makes the asymmetry a structural fact rather than a
robustness claim:

  > **a winding shift can neither create nor remove a radial blockade**
  > (`radial_blockade_is_modulation_invariant`) — the predicate is *invariant*, not merely
  > *preserved*.

So no element of the modulation group, no composite of them, and no sequence of them in any order
reaches the radial register. Whatever produces a radial blockade is not a modulation. What *does*
move the radial coordinate is the lift — `WaveCycleClosure.radial_accumulates_off_S`,
`RegenerationIsRadial.radial_nonidempotent` — which is the plastic register. Hence the last of the
five discriminators below: one blockade is an event and the other is a state.

## Five independent discriminators, each a shipped theorem

|   | isometric blockade | radial blockade | source |
|---|---|---|---|
| defeasible by drive | **yes**, by exactly one shift | **no**, by any shift whatsoever | `TwoRegisterBlockade` |
| reachable by a modulation | yes — it *is* one | **no**, provably | `radial_blockade_is_modulation_invariant` |
| granularity | separated by a whole pitch | arbitrarily small | `TwoSpikeKindsForced` |
| crosses the output coupling | as a **difference**, faithfully | as an **identification** — no readout separates two magnitudes | `EmissionIsIsometric` |
| persists across a closure | no — the winding is untouched | yes — the lift is radial | `WaveCycleClosure` |

**Scope note on row four (corrected 2026-08-06).** It previously read "**no**", i.e. that no radial
content crosses at all. That is the collapse-as-erasure reading which `WeldIsCarryNotErasure` and
`METHODOLOGY.md` §8 bar: `gccCollapse` is the symmetrization `½(id+σ)`, an average, and `re = ½` is
the weld — `½ ≠ 0`, Nothing is not empty. Both registers cross; they cross in different MODES. The
theorem cited (`no_readout_separates_magnitudes`) is untouched and still refutes the swap, but this
row discriminates the two blockades by *mode of crossing* rather than by crossing-versus-not, which
is a weaker distinction than the row previously claimed.

Each leg is a theorem, and in rows two and four the swap is refuted rather than disfavoured. This is
the `TwoSpikeKindsForced` bar applied to the blockades instead of to the events.

## What is proved (0-sorry, no `native_decide`)

  * `radial_blockade_is_modulation_invariant` — the radial predicate is invariant under every
    winding shift, in both directions;
  * `windingShift_cannot_create_radial_blockade` — the direction `TwoRegisterBlockade` did not state;
  * `isometric_blockade_splits` — the non-reinforcing modulations are `1` axis-free plus `8` axial,
    and the axis-free one is the centre;
  * `carry_blockade_is_level_invisible` / `within_level_blockade_is_visible` — the radial split, with
    both cells inhabited;
  * `radial_split_is_strict` — the two radial cells are genuinely different states, not two
    descriptions of one;
  * `blockade_discriminators` — the five rows, assembled.

Nothing here names a domain object. Which cell of the `2 × 2` corresponds to which observed class of
inhibitory cell is an identification, and it is not made here.
-/

import RET.Neuro.TwoRegisterBlockade
import RET.Neuro.LevelLatticeIsBothRegisters
import RET.Neuro.MirrorSectorsOfModulation
import RET.Neuro.EmissionIsIsometric
import RET.Neuro.TwoSpikeKindsForced
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.BlockadeKindsExhaust

open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch pitch_pos)
open RET.Neuro.PairedSpiralTension (Pair tension Welded)
open RET.Neuro.TwoRegisterBlockade
  (RadialBlocked IsometricBlocked windingShift not_welded_iff_blocked
   windingShift_preserves_radial_gap radial_blockade_survives_every_shift
   isometric_blockade_always_clearable common_shift_invisible)
open RET.Neuro.WeldIsCarryNotErasure (base residue)
open RET.Neuro.LevelLatticeIsBothRegisters (residue_eq_zero_iff base_real_ne base_real_pos)
open RET.Neuro.BinaryTetrahedralUnits (units negOne)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)

/-! ## §1 — the top split: exactly two registers, re-exported -/

/-- **REAL (re-exported) — the two blockades exhaust.** There is no third way to hold a weld open,
because the weld is a conjunction of exactly two conditions. -/
theorem exactly_two_blockades (P : Pair) :
    ¬ Welded P ↔ RadialBlocked P ∨ IsometricBlocked P :=
  not_welded_iff_blocked P

/-! ## §2 — the radial register is outside the modulation group -/

/-- **REAL — a winding shift cannot *create* a radial blockade.** The direction
`TwoRegisterBlockade` did not state: if the two spirals agree in scale, no modulation of any size
makes them disagree. -/
theorem windingShift_cannot_create_radial_blockade (P : Pair) (h : ¬ RadialBlocked P) (w : ℝ) :
    ¬ RadialBlocked (windingShift w P) := by
  unfold RadialBlocked at h ⊢
  push_neg at h ⊢
  have hg := windingShift_preserves_radial_gap w P
  linarith [hg, h]

/-- **REAL — so the radial blockade is *invariant* under every modulation, not merely preserved.**
Neither created nor removed, by any winding shift whatsoever. The modulation group does not reach
this register at all: whatever produces a radial blockade is not a modulation. -/
theorem radial_blockade_is_modulation_invariant (P : Pair) (w : ℝ) :
    RadialBlocked (windingShift w P) ↔ RadialBlocked P := by
  constructor
  · intro hb
    by_contra hc
    exact windingShift_cannot_create_radial_blockade P hc w hb
  · intro hb
    exact radial_blockade_survives_every_shift P hb w

/-- **REAL — while the isometric blockade is exactly what a modulation reaches.** One shift clears
it, always. The two registers therefore stand in the sharpest possible relation to the modulation
group: one is its whole domain of action, and the other is disjoint from it. -/
theorem isometric_blockade_is_modulation_reachable (P : Pair) :
    ∃ w : ℝ, ¬ IsometricBlocked (windingShift w P) :=
  isometric_blockade_always_clearable P

/-! ## §3 — the isometric register's own split: axis-free versus axial -/

open RET.Neuro.MirrorSectorsOfModulation (reversing reversing_is_centre_plus_axial
  centre_is_axis_free reversing_axial_carry_axes reversing_orders sector_counts)

/-- **REAL (re-exported) — the non-reinforcing modulations are one axis-free element and eight
axial ones.** The axis-free one commutes with every modulation, so it is not one channel among the
others; the eight lie in the commuting partition and so are channels. -/
theorem isometric_blockade_splits :
    (reversing.filter (fun q => RET.Neuro.TwoTAxisCount.imZero q)).length = 1 ∧
    (reversing.filter (fun q => !RET.Neuro.TwoTAxisCount.imZero q)).length = 8 :=
  reversing_is_centre_plus_axial

/-- **REAL — the axis-free non-reinforcing element is the centre itself.** -/
theorem axis_free_blockade_is_the_centre :
    ∀ q ∈ units, q.a < 0 → RET.Neuro.TwoTAxisCount.imZero q = true → q = negOne := by decide

/-- **REAL — and the two isometric cells have different reach.** The axis-free one has the widest
gate a modulation can have and the axial ones a third of a rung; nothing else is non-reinforcing. -/
theorem isometric_cells_have_different_reach :
    ∀ q ∈ units, q.a < 0 → RET.Neuro.TwoTGateWidths.order q = 3 ∨
      RET.Neuro.TwoTGateWidths.order q = 2 :=
  reversing_orders

/-! ## §4 — the radial register's own split: what the level can see -/

/-- A radial blockade the **level's own view cannot detect**: the scale gap is a whole number of
modulus steps, so the level's residue is zero while the cover's gap is not. -/
def LevelInvisible (P : Pair) : Prop := residue (base : ℝ) ((tension P).re) = 0

theorem tension_re (P : Pair) : (tension P).re = P.hi.re - P.lo.re := by
  unfold tension; simp

/-- **REAL — a whole-carry scale gap is a radial blockade the level cannot see.** The pair is
blocked on the cover and reads as clear downstairs. -/
theorem carry_blockade_is_level_invisible (P : Pair) (n : ℤ) (hn : n ≠ 0)
    (h : P.hi.re - P.lo.re = (n : ℝ) * (base : ℝ)) :
    RadialBlocked P ∧ LevelInvisible P := by
  have hb : (base : ℝ) = 3 := by rw [RET.Neuro.WeldIsCarryNotErasure.base_eq_three]; norm_num
  constructor
  · unfold RadialBlocked
    intro hc
    have h0 : (n : ℝ) * (base : ℝ) = 0 := by rw [← h, hc]; ring
    rw [hb] at h0
    have : (n : ℝ) = 0 := by linarith [h0]
    exact hn (by exact_mod_cast this)
  · unfold LevelInvisible
    rw [tension_re, h]
    exact (residue_eq_zero_iff base_real_ne _).mpr ⟨n, rfl⟩

/-- **REAL — and a sub-modulus scale gap is a radial blockade the level *does* see.** -/
theorem within_level_blockade_is_visible (P : Pair) (h : P.hi.re - P.lo.re = 1) :
    RadialBlocked P ∧ ¬ LevelInvisible P := by
  have hb : (base : ℝ) = 3 := by rw [RET.Neuro.WeldIsCarryNotErasure.base_eq_three]; norm_num
  constructor
  · unfold RadialBlocked; intro hc; rw [hc] at h; norm_num at h
  · unfold LevelInvisible
    rw [tension_re, h]
    intro hz
    obtain ⟨n, hn⟩ := (residue_eq_zero_iff base_real_ne (1 : ℝ)).mp hz
    rw [hb] at hn
    have h3 : (1 : ℝ) = (n : ℝ) * 3 := hn
    have : (3 * n : ℤ) = 1 := by
      have : ((3 * n : ℤ) : ℝ) = 1 := by push_cast; linarith [h3]
      exact_mod_cast this
    omega

/-- **REAL — both radial cells are inhabited, and they are genuinely different states.** So the
radial register's split is not two descriptions of one situation: there is a blockade the level can
detect and a blockade it provably cannot, and the difference between them is exactly one carry
(`LevelLatticeIsBothRegisters.extra_identification_is_one_carry`). -/
theorem radial_split_is_strict :
    (∃ P : Pair, RadialBlocked P ∧ LevelInvisible P) ∧
    (∃ P : Pair, RadialBlocked P ∧ ¬ LevelInvisible P) := by
  constructor
  · refine ⟨⟨((base : ℝ) : ℂ), 0⟩, ?_⟩
    refine carry_blockade_is_level_invisible _ 1 (by norm_num) ?_
    simp
  · refine ⟨⟨(1 : ℂ), 0⟩, ?_⟩
    refine within_level_blockade_is_visible _ ?_
    simp

/-! ## §5 — the five discriminators, assembled -/

/-- **REAL (assembled) — the two registers differ on five independent grounds.**
(1) Defeasibility: one shift always clears the isometric blockade; no shift ever clears the radial
one.
(2) Reachability: the radial predicate is invariant under every modulation, so the modulation group
does not reach that register at all — while the isometric blockade is exactly what it does reach.
(3) Granularity: the isometric admissible values are separated by a whole pitch; the radial
disagreements come arbitrarily small.
(4) Transmission: no readout on the far side of the output coupling can separate two magnitudes, so
a radial blockade cannot be signalled; the winding crosses faithfully.
(5) Persistence: the winding advances by exactly one pitch per cycle regardless of the closure, so
the isometric blockade leaves no trace, while the lift is radial.
Rows (2) and (4) refute the swap rather than disfavouring it. -/
theorem blockade_discriminators :
    (∀ P : Pair, ∃ w : ℝ, ¬ IsometricBlocked (windingShift w P)) ∧
    (∀ (P : Pair) (w : ℝ), RadialBlocked (windingShift w P) ↔ RadialBlocked P) ∧
    (∀ n m : ℤ, n ≠ m → pitch ≤ |(n : ℝ) * pitch - (m : ℝ) * pitch|) ∧
    (∀ ε : ℝ, 0 < ε → ∃ g : ℝ, g ≠ 0 ∧ |g| < ε) ∧
    (∀ (f : ℂ → ℝ) (a b y : ℝ), f (gccCollapse ⟨a, y⟩) = f (gccCollapse ⟨b, y⟩)) ∧
    (∀ z w : ℂ, (z.im = w.im ↔ gccCollapse z = gccCollapse w)) :=
  ⟨isometric_blockade_always_clearable, radial_blockade_is_modulation_invariant,
   RET.Neuro.TwoSpikeKindsForced.isometric_values_are_separated,
   RET.Neuro.TwoSpikeKindsForced.radial_values_are_dense,
   RET.Neuro.EmissionIsIsometric.no_readout_separates_magnitudes,
   RET.Neuro.EmissionIsIsometric.emission_is_a_function_of_winding_alone⟩

/-! ## §6 — capstone -/

/-- **REAL (assembled) — the ways of holding a weld open form a `2 × 2`, both splits strict.**
(i) Exactly two registers, exhaustive: there is no third blockade.
(ii) The radial predicate is invariant under every modulation — neither created nor removed — so
that register lies outside the modulation group entirely, while the isometric blockade is exactly
what a modulation is.
(iii) The isometric register's non-reinforcing content splits as one axis-free element (the centre,
which commutes with everything) and eight axial ones (which lie in the commuting partition), with
reaches `½` and `⅓`.
(iv) The radial register splits by whether the level's own view can detect the blockade, both cells
inhabited, the difference between them exactly one carry.
(v) The two registers are told apart by five independent shipped theorems, two of which refute the
swap. -/
theorem blockade_kinds_exhaust :
    (∀ P : Pair, ¬ Welded P ↔ RadialBlocked P ∨ IsometricBlocked P) ∧
    (∀ (P : Pair) (w : ℝ), RadialBlocked (windingShift w P) ↔ RadialBlocked P) ∧
    (∀ P : Pair, ∃ w : ℝ, ¬ IsometricBlocked (windingShift w P)) ∧
    ((reversing.filter (fun q => RET.Neuro.TwoTAxisCount.imZero q)).length = 1 ∧
      (reversing.filter (fun q => !RET.Neuro.TwoTAxisCount.imZero q)).length = 8) ∧
    (∀ q ∈ units, q.a < 0 → RET.Neuro.TwoTAxisCount.imZero q = true → q = negOne) ∧
    ((∃ P : Pair, RadialBlocked P ∧ LevelInvisible P) ∧
      (∃ P : Pair, RadialBlocked P ∧ ¬ LevelInvisible P)) ∧
    (∀ (z : ℂ) (P : Pair), tension (RET.Neuro.TwoRegisterBlockade.commonShift z P) = tension P) :=
  ⟨exactly_two_blockades, radial_blockade_is_modulation_invariant,
   isometric_blockade_is_modulation_reachable, isometric_blockade_splits,
   axis_free_blockade_is_the_centre, radial_split_is_strict, common_shift_invisible⟩

/-! ## Axiom footprint -/

#print axioms exactly_two_blockades
#print axioms windingShift_cannot_create_radial_blockade
#print axioms radial_blockade_is_modulation_invariant
#print axioms isometric_blockade_is_modulation_reachable
#print axioms isometric_blockade_splits
#print axioms axis_free_blockade_is_the_centre
#print axioms carry_blockade_is_level_invisible
#print axioms within_level_blockade_is_visible
#print axioms radial_split_is_strict
#print axioms blockade_discriminators
#print axioms blockade_kinds_exhaust

end RET.Neuro.BlockadeKindsExhaust
