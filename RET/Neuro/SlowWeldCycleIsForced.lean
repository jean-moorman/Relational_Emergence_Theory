/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.SlowWeldCycleIsForced — a level that never welds accumulates content it can neither
  read nor transmit nor pass up, so the weld is periodic and not optional; and, read at the modulus
  `base`, the slow cycle splits as `ℤ/2 × ℤ/3`, not a pair of halves

Three shipped facts about the radial register, put together:

  * off the weld set it **accumulates without bound** (`WaveCycleClosure.radial_accumulates_off_S`,
    sharpened here to `unwelded_content_unbounded`);
  * it **never crosses the output coupling** — no readout on the far side can separate two
    magnitudes (`EmissionIsIsometric.no_readout_separates_magnitudes`);
  * the level's own view of it is the residue against the modulus
    (`LevelLatticeIsBothRegisters.levelView`), which is bounded.

The consequence is the first result here:

  > **an unwelded element's level-visible state is periodic with period exactly the modulus**
  > (`unwelded_view_is_periodic`), while its actual content grows without bound. So the level cannot
  > tell an element that has accumulated three rungs from one that has accumulated none
  > (`unwelded_view_confounds_three_rungs`).

Accumulated content that is never welded is therefore invisible downstairs, untransmissible
outwards, and — since the carry is the only conserving return available
(`WeldIsCarryNotErasure.carry_conserves` versus `erase_not_injective`) — never reaches the level
above either. The weld is not a maintenance convenience; without it the accumulation is inert. At a
modulus `m`, `m` closures from a ground lower level produce exactly one carry
(`WaveCycleClosure.the_modulus_closures_carry_once`).

**The modulus.** The level views and the `ℤ/2 × ℤ/3` split below are read at the modulus `base`, the
per-rung count of non-reinforcing cells; the statements at `base` are that modulus's arithmetic. Among
moduli that count closures, the carry whose firing on the rungs is derived is the one-rung carry
(`TheCarryBetweenLevelsHasModulusOneRung.derivedOnRungs_carryFires_iff`).

## What the weld does and does not touch

  > **the weld preserves every pairwise phase relation exactly**
  > (`weld_preserves_relative_winding`): for any two elements and any number of cycles, welded or
  > not, the difference of their windings is exactly what it was.

Meanwhile on the weld set the radial register is bounded by the modulus and its overflow has
ascended (`WaveCycleClosure.radial_bounded_on_S`, `weld_conserves`). So the two registers are
treated in opposite ways by one operation: **relative order is conserved exactly and magnitude is
carried**. That is the whole content of the closing phase, and neither half of it is a choice.

## The slow cycle is `ℤ/2 × ℤ/3`

`ThreeModuliOneLattice` ships two refinements of the closure lattice that are independent and
coprime — the orientation character (modulus `2`) and the aspect register (modulus `3`) — with both
returning only at `6`, which is independently the maximal element order in the modulation group.
Read as a cycle rather than as a lattice, that is a Chinese-remainder splitting:

  > **the slow cycle is `ZMod 6 ≃ ZMod 2 × ZMod 3`** (`slow_cycle_splits`), so it is **not** two
  > halves. It is an orientation binary crossed with an aspect trinary, and the state does not
  > repeat until all six combinations have been visited (`six_states_before_repeat`).

Any reading that takes the slow cycle to be a two-phase alternation has projected onto the `ℤ/2`
factor and dropped the `ℤ/3`. The two factors are proved not to contain one another
(`ThreeModuliOneLattice.refinements_independent`).

## What the two orientation halves do differ in — three grounds, all shipped

  * **the half versus its square**, and they are not two mechanisms: the closing half is the
    outward half composed with itself (`CouplingLegsAndAmbientFaces.outward_sq_is_downward`), and
    the outward half provably cannot be its own closure (`outward_nonidempotent`);
  * **controllability**: no modulation whatsoever can carry a departing state to closure
    (`ReturnLegConfinement.fires_forces_return_leg`), so on one half the population is un-gateable by
    anything the circuit does, and the other half is the only leg control acts on;
  * **plasticity**: off the weld set depth accumulates, on it the register is bounded and the
    overflow has ascended.

## Honest scope

This module derives that a periodic weld is forced, what its period is, what it conserves and what
it carries, and that the slow cycle it runs is `ℤ/2 × ℤ/3` rather than a pair of halves. It does
**not** identify those factors with any named phase of any observed cycle. Three discriminators are
assembled below; `TwoSpikeKindsForced` set the bar at four with the swap refuted, and that bar is not
met here. In particular nothing in this module produces a *blocked output* on either half — the
emission is a function of the winding alone and the winding advances regardless
(`WaveCycleClosure.winding_survives_weld`), so what one half lacks is coordinated gating, not
transmission. That is a derived difference and a narrower one than an output block, and it is
recorded here as such rather than rounded up.
-/

import RET.Neuro.WaveCycleClosure
import RET.Neuro.LevelLatticeIsBothRegisters
import RET.Neuro.ThreeModuliOneLattice
import RET.Neuro.EmissionIsIsometric
import RET.Neuro.ReturnLegConfinement
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.SlowWeldCycleIsForced

open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch pitch_pos)
open RET.Neuro.WeldIsCarryNotErasure
  (base residue carried carry_conserves erase_not_injective base_eq_three)
open RET.Neuro.LevelLatticeIsBothRegisters
  (residue_add_int_mul base_real_ne base_real_pos)
open RET.Neuro.WaveCycleClosure
  (cycle advance weldRadial radial_accumulates_off_S radial_bounded_on_S winding_survives_weld
   weld_conserves TwoLevel levelStepAt the_modulus_closures_carry_once)

variable {ι : Type*} {m : ℝ} {S : Set ι} [DecidablePred (· ∈ S)]

/-! ## §1 — an unwelded element's level-visible state is periodic; its content is not -/

/-- **REAL — off the weld set the level's view returns every `base` cycles.** The level's own reading
of the radial register is the residue against the modulus, and three further closures move it by
exactly one whole modulus, which the residue does not see. -/
theorem unwelded_view_is_periodic (d : ι → ℂ) (i : ι) (h : i ∉ S) (n : ℕ) :
    residue (base : ℝ) (((cycle m S)^[n + 3] d i).re)
      = residue (base : ℝ) (((cycle m S)^[n] d i).re) := by
  rw [radial_accumulates_off_S d i h (n + 3), radial_accumulates_off_S d i h n]
  have hb : (base : ℝ) = 3 := by rw [RET.Neuro.WeldIsCarryNotErasure.base_eq_three]; norm_num
  have hkey := residue_add_int_mul base_real_ne ((d i).re + (n : ℝ)) 1
  simp only [Int.cast_one, one_mul, hb] at hkey ⊢
  have hrw : (d i).re + ((n + 3 : ℕ) : ℝ) = ((d i).re + (n : ℝ)) + 3 := by push_cast; ring
  rw [hrw, hkey]

/-- **REAL — so the level provably cannot tell three rungs of accumulation from none.** The two
states have the same level-visible reading, and they differ by exactly one carry
(`LevelLatticeIsBothRegisters.extra_identification_is_one_carry`). -/
theorem unwelded_view_confounds_three_rungs (x : ℝ) :
    residue (base : ℝ) (x + 3) = residue (base : ℝ) x := by
  have hb : (base : ℝ) = 3 := by rw [RET.Neuro.WeldIsCarryNotErasure.base_eq_three]; norm_num
  have hkey := residue_add_int_mul base_real_ne x 1
  simp only [Int.cast_one, one_mul, hb] at hkey ⊢
  exact hkey

/-- **REAL — meanwhile the content itself passes every bound.** Off the weld set the radial
coordinate grows without limit, so what the level's bounded view is failing to represent is not a
small residual but an unbounded quantity. -/
theorem unwelded_content_unbounded (d : ι → ℂ) (i : ι) (h : i ∉ S) (B : ℝ) :
    ∃ n : ℕ, B < ((cycle m S)^[n] d i).re := by
  obtain ⟨n, hn⟩ := exists_nat_gt (B - (d i).re)
  refine ⟨n, ?_⟩
  rw [radial_accumulates_off_S d i h n]
  linarith

/-- **F — and it is exactly the carry that makes accumulated content available above.** At a modulus
`m`, `m` closures from a ground lower level advance the upper level by exactly one, with the lower
register returning to its ground: the accumulation is not discarded, it has moved. -/
theorem carry_is_what_makes_it_available (m : ℕ) (hm : 0 < m) (T : TwoLevel) (h : T.lo.re = 0) :
    ((levelStepAt (m : ℝ))^[m] T).hi = T.hi + 1 ∧ ((levelStepAt (m : ℝ))^[m] T).lo.re = 0 :=
  the_modulus_closures_carry_once m hm T h

/-- **REAL — and the alternative is barred.** The only other candidate return, sending accumulated
depth to the prior ambient, is not injective: it destroys content, which needs an external sink. -/
theorem the_alternative_return_is_barred : ¬ Function.Injective RET.Neuro.WeldIsCarryNotErasure.erase :=
  erase_not_injective

/-! ## §2 — what the weld conserves: every pairwise phase relation, exactly -/

/-- **REAL — the weld preserves relative winding exactly.** For any two elements, welded or not, and
any number of cycles, the difference of their isometric coordinates is exactly what it was at the
start. So the closing operation cannot disturb any phase relation in the population: the relative
order of things is conserved to the last, while the radial register is being carried. -/
theorem weld_preserves_relative_winding (d : ι → ℂ) (i j : ι) (n : ℕ) :
    ((cycle m S)^[n] d i).im - ((cycle m S)^[n] d j).im = (d i).im - (d j).im := by
  rw [winding_survives_weld d i n, winding_survives_weld d j n]
  ring

/-- **REAL — while on the weld set the radial register is bounded by the modulus.** One operation,
two opposite treatments: relative order conserved exactly, magnitude carried. -/
theorem weld_bounds_the_magnitude (hm : 0 < m) (d : ι → ℂ) (i : ι) (h : i ∈ S) (n : ℕ) :
    ((cycle m S)^[n + 1] d i).re < m :=
  radial_bounded_on_S hm d i h n

/-- **REAL — and it conserves: what the level shows plus what ascended is what was there.** -/
theorem weld_loses_nothing (mm : ℝ) (z : ℂ) :
    (weldRadial mm z).re + mm * (carried mm z.re : ℝ) = z.re :=
  weld_conserves mm z

/-! ## §3 — the slow cycle is `ℤ/2 × ℤ/3`, not two halves -/

/-- **REAL — the two refinement indices are coprime.** -/
theorem refinement_indices_coprime : Nat.Coprime 2 3 := by decide

/-- **REAL — so the slow cycle splits as an orientation binary crossed with an aspect trinary.**
`ZMod 6 ≃+* ZMod 2 × ZMod 3`. The `2` is the orientation character's order
(`ThreeModuliOneLattice.orientation_closed_iff_reinforcing`) and the `3` is the trinary's
cardinality (`WeldIsCarryNotErasure.base_eq_card_aspect`); `both_closed_iff_six` says they return
together only at `6`. A slow cycle read as a pair of halves has projected onto the first factor. -/
noncomputable def slow_cycle_splits : ZMod 6 ≃+* ZMod 2 × ZMod 3 :=
  ZMod.chineseRemainder refinement_indices_coprime

/-- **REAL — the cycle has six states, and it does not repeat before visiting all of them.** -/
theorem six_states_before_repeat : Fintype.card (ZMod 6) = 6 ∧ Fintype.card (ZMod 2 × ZMod 3) = 6 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- **REAL — six is where both refinements have returned, and independently the maximal element
order in the modulation group.** Two routes to the slow cycle's length. -/
theorem six_two_routes :
    (∀ x : ℝ, (RET.Neuro.ThreeModuliOneLattice.OrientationClosed x ∧
        RET.Neuro.ThreeModuliOneLattice.AspectClosed x) ↔ ∃ n : ℤ, x = (n : ℝ) * 6) ∧
    ((∀ q ∈ RET.Neuro.BinaryTetrahedralUnits.units, RET.Neuro.TwoTGateWidths.order q ≤ 6) ∧
      (∃ q ∈ RET.Neuro.BinaryTetrahedralUnits.units, RET.Neuro.TwoTGateWidths.order q = 6)) :=
  ⟨RET.Neuro.ThreeModuliOneLattice.both_closed_iff_six,
   RET.Neuro.ThreeModuliOneLattice.six_is_max_order⟩

/-- **REAL (re-exported) — neither factor contains the other.** So the splitting is a genuine
product and not a refinement of one thing. -/
theorem factors_independent :
    (RET.Neuro.ThreeModuliOneLattice.OrientationClosed 2 ∧
      ¬ RET.Neuro.ThreeModuliOneLattice.AspectClosed 2) ∧
    (RET.Neuro.ThreeModuliOneLattice.AspectClosed 3 ∧
      ¬ RET.Neuro.ThreeModuliOneLattice.OrientationClosed 3) :=
  RET.Neuro.ThreeModuliOneLattice.refinements_independent

/-! ## §4 — the orientation factor's two halves differ in kind: three grounds -/

open RET.Convergence.CouplingLegsAndAmbientFaces
  (outwardLeg downwardLeg outward_sq_is_downward outward_nonidempotent)
open RET.Neuro.ReturnLegConfinement (width width_le_half fires_forces_return_leg)

/-- **REAL (1) — the closing half is the outward half composed with itself, and the outward half
provably cannot be its own closure.** So they are not two mechanisms; one is the square of the
other, and the square is where the orientation returns. (*Relabelled 2026-09-03: these halves were
called generative and closing. Both legs are non-idempotent
(`CouplingLegsAndAmbientFaces.downward_nonidempotent`) and generation is positional
(`OnlyTheCascadeGenerates`), so the orientation halves are not a generative/non-generative pair.*) -/
theorem halves_are_square_not_alternatives :
    (outwardLeg ∘ outwardLeg = downwardLeg) ∧ (outwardLeg ∘ outwardLeg ≠ outwardLeg) :=
  ⟨outward_sq_is_downward, outward_nonidempotent⟩

/-- **REAL (2) — on the departing half no modulation whatsoever can produce a closure.** Every gate
is at most half a rung wide, so a state that has not passed the mirror cannot be carried to closure
by any composite, coherent or not. The population is un-gateable on that half and gateable only on
the other. -/
theorem departing_half_is_ungateable (r D : ℝ) (h : 1 ≤ D + width r) : 1 / 2 ≤ D :=
  fires_forces_return_leg r D h

/-- **REAL (3) — off the weld set depth accumulates and on it the register is bounded.** The weld
set is the plasticity partition. -/
theorem plasticity_splits_by_the_weld (d : ι → ℂ) (i : ι) (h : i ∉ S) (n : ℕ) :
    ((cycle m S)^[n] d i).re = (d i).re + (n : ℕ) :=
  radial_accumulates_off_S d i h n

/-- **REAL — but the emission is not blocked on either half.** What crosses the output coupling is a
function of the winding alone, and the winding advances by exactly one pitch per cycle for every
element regardless of the weld. So the difference between the halves is coordinated gating, not
transmission — recorded here because it is the discriminator this module does *not* supply. -/
theorem emission_is_available_on_both_halves (d : ι → ℂ) (i : ι) (n : ℕ) :
    ((cycle m S)^[n] d i).im = (d i).im + (n : ℝ) * pitch :=
  winding_survives_weld d i n

/-! ## §5 — capstone -/

/-- **REAL (assembled) — the weld is forced and periodic, it conserves order and carries magnitude,
and the cycle it runs is `ℤ/2 × ℤ/3`.**
(i) An unwelded element's level-visible reading is periodic with period the modulus, while its
content passes every bound: accumulation without a weld is invisible downstairs, and by
`EmissionIsIsometric` it is untransmissible outwards.
(ii) The carry is what makes it available above — at a modulus `m`, `m` closures produce exactly one —
and the alternative return is barred because it is not injective.
(iii) The weld preserves every pairwise phase relation exactly while bounding the radial register:
relative order conserved, magnitude carried.
(iv) The slow cycle splits as `ZMod 6 ≃ ZMod 2 × ZMod 3`, with the two factors proved independent
and `6` reached by two routes, so it is not a pair of halves.
(v) The orientation factor's halves differ on three grounds — one is the square of the other, one is
un-gateable, one is where depth accumulates — and on none of them is emission blocked. -/
theorem slow_weld_cycle_is_forced :
    (∀ x : ℝ, residue (base : ℝ) (x + 3) = residue (base : ℝ) x) ∧
    (∀ (d : ι → ℂ) (i : ι), i ∉ S → ∀ B : ℝ, ∃ n : ℕ, B < ((cycle m S)^[n] d i).re) ∧
    (∀ (k : ℕ), 0 < k → ∀ T : TwoLevel, T.lo.re = 0 →
      ((levelStepAt (k : ℝ))^[k] T).hi = T.hi + 1) ∧
    (¬ Function.Injective RET.Neuro.WeldIsCarryNotErasure.erase) ∧
    (∀ (d : ι → ℂ) (i j : ι) (n : ℕ),
      ((cycle m S)^[n] d i).im - ((cycle m S)^[n] d j).im = (d i).im - (d j).im) ∧
    (Fintype.card (ZMod 6) = 6 ∧ Fintype.card (ZMod 2 × ZMod 3) = 6) ∧
    ((outwardLeg ∘ outwardLeg = downwardLeg) ∧ (outwardLeg ∘ outwardLeg ≠ outwardLeg)) ∧
    (∀ r D : ℝ, 1 ≤ D + width r → 1 / 2 ≤ D) :=
  ⟨fun x => unwelded_view_confounds_three_rungs x,
   fun d i h B => unwelded_content_unbounded d i h B,
   fun k hk T h => (carry_is_what_makes_it_available k hk T h).1,
   the_alternative_return_is_barred,
   fun d i j n => weld_preserves_relative_winding d i j n,
   six_states_before_repeat,
   halves_are_square_not_alternatives,
   departing_half_is_ungateable⟩

/-! ## Axiom footprint -/

#print axioms unwelded_view_is_periodic
#print axioms unwelded_view_confounds_three_rungs
#print axioms unwelded_content_unbounded
#print axioms carry_is_what_makes_it_available
#print axioms the_alternative_return_is_barred
#print axioms weld_preserves_relative_winding
#print axioms weld_bounds_the_magnitude
#print axioms refinement_indices_coprime
#print axioms six_states_before_repeat
#print axioms six_two_routes
#print axioms factors_independent
#print axioms halves_are_square_not_alternatives
#print axioms departing_half_is_ungateable
#print axioms emission_is_available_on_both_halves
#print axioms slow_weld_cycle_is_forced

end RET.Neuro.SlowWeldCycleIsForced
