/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.DivergenceNeedsNoWeldSet — the locus-driven cycle RUN: the ground orbit returns with
  period exactly `base`, an off-lattice orbit accumulates past every bound, and the two separate
  past every bound — so the divergence that forces a split is produced by the coordinate and needs
  no weld set

`LocusDrivenCycle` rebuilt the cycle so that the weld condition is a condition on the coordinate
(`cycleAt`), discharging `WeldSetIsTheFixedLocus.weld_membership_is_not_a_fixed_subset`. But
`cycleAt` was never **iterated**: every dynamical statement in the tree — the accumulation, the
bound, the separation, the daughters — is still stated over `WaveCycleClosure.cycle m S`, whose weld
set is a subset of *indices* supplied from outside. So the branching account rested on a carrier the
substrate had already superseded. This module runs the derived cycle and recovers each of those
statements with nothing handed in.

**The two orbits, both forced by where the coordinate starts.**

  · **The ground orbit returns with period `base`.** From depth `0` the cycle advances to `1` and to
    `2` — neither on the locus (`not_onLocus_one`, `not_onLocus_two`) — and at `3` the locus is
    reached (`onLocus_base`) and the weld carries the residue back to `0` (`residue_base_base`).
    So `ground_orbit` gives `0 → 1 → 2 → 0`, and `ground_period` iterates it. **This is
    `WaveCycleClosure.the_modulus_closures_carry_once` at `m = base`, recovered as a consequence of the locus** rather
    than as a cycle length the model supplies: the period is `base` because the locus is the
    half-modulus lattice and one closure advances the coordinate by exactly one rung.

  · **An off-lattice orbit never welds and accumulates.** Being off the half lattice is preserved by
    every integer advance (`offHalfLattice_translate`), so `off_half_lattice_never_welds` applies at
    every step and the coordinate is `z.re + n` for all `n` (`offLattice_accumulates`).

**Hence the separation, with no subset anywhere.** `ground_bounded` caps the ground orbit at `2`
while the off-lattice orbit passes every bound, so `daughters_separate` exceeds any prescribed gap
and `daughters_are_bounded_versus_accumulating` holds with the hypotheses `i ∉ S` / `j ∈ S`
replaced by conditions on the two coordinates. Feeding that into
`BifurcationFromRadialDivergence.no_single_closure_serves_divergent` gives
`the_split_is_forced_without_a_weld_set`: a stage after which no single closure can serve both.

## What this changes

`WhatOpensTheRadialGap.partial_weld_separates` / `separation_is_unbounded` and
`BifurcationFromRadialDivergence.daughters_are_bounded_versus_accumulating` are true as proved, but
each quantifies over a `S : Set ι` and takes `i ∉ S`, `j ∈ S` as hypotheses. The versions here take
no `S`, and their hypotheses are decided by the coordinates: one starts on the level ground, the
other off the half lattice.

## Honest scope

F (0-sorry, no `native_decide`, this module): the translate lemma; the off-lattice step and its
iterate; the three ground steps, the ground orbit, its period and its bound; the two separation
statements; and the forced split assembled from the shipped divergence theorem.

IDENTIFIED (carried, not proved here): that the ground start `z.re = 0` is the level's own zero —
this is `WeldSetIsTheFixedLocus.GroundPresentation` at `p = 0`, and the antipodal class at
`base/2` runs the same three-step orbit displaced by half a period; that orbit is not proved here.
No domain term occurs in any theorem.

**The modulus.** Statements here are at the modulus `base` (or its powers), the per-rung count of
non-reinforcing cells. Among moduli that count closures, the carry whose firing on the rungs is derived
is the one-rung carry (`TheCarryBetweenLevelsHasModulusOneRung.derivedOnRungs_carryFires_iff`).
-/

import RET.Neuro.LocusDrivenCycle
import RET.Neuro.BifurcationFromRadialDivergence
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.DivergenceNeedsNoWeldSet

open RET.Neuro.WeldIsCarryNotErasure (base base_eq_three residue)
open RET.Neuro.WaveCycleClosure (advance weldRadial weldRadial_re)
open RET.Neuro.WeldSetIsTheFixedLocus (base_real)
open RET.Neuro.LocusDrivenCycle
  (OnLocus cycleAt cycleAt_welds cycleAt_advances cycleAt_im advance_re
   off_half_lattice_never_welds)

/-! ## §1 — the off-lattice class: never welds, accumulates -/

/-- A depth is **off the half lattice** when twice it is not an integer. This is the hypothesis
`LocusDrivenCycle.off_half_lattice_never_welds` takes, named so that it can be carried along an
orbit. -/
def OffHalfLattice (D : ℝ) : Prop := ¬ ∃ k : ℤ, 2 * D = (k : ℝ)

/-- **F — being off the half lattice survives every integer advance.** This is what lets the
never-welds property be carried along the orbit rather than re-assumed at each step. -/
theorem offHalfLattice_translate {D : ℝ} (h : OffHalfLattice D) (n : ℤ) :
    OffHalfLattice (D + (n : ℝ)) := by
  rintro ⟨k, hk⟩
  exact h ⟨k - 2 * n, by push_cast; linarith⟩

/-- **F — one step of an off-lattice element is a pure advance.** The advanced depth is still off
the lattice, hence not on the locus, so the cycle does not weld. -/
theorem cycleAt_re_off {z : ℂ} (h : OffHalfLattice z.re) :
    (cycleAt z).re = z.re + 1 := by
  have hoff : ¬ OnLocus (advance z).re := by
    rw [advance_re]
    simpa using off_half_lattice_never_welds h 1
  rw [cycleAt_advances z hoff, advance_re]

/-- **F — so an off-lattice element's depth accumulates without bound.** After `n` closures the
coordinate is `z.re + n`, for every `n`: the element is permanently unwelded and nothing chose
that. -/
theorem offLattice_accumulates {z : ℂ} (h : OffHalfLattice z.re) :
    ∀ n : ℕ, (cycleAt^[n] z).re = z.re + (n : ℝ) := by
  intro n
  induction n with
  | zero => simp
  | succ p ih =>
      have hp : OffHalfLattice ((cycleAt^[p] z).re) := by
        rw [ih]
        simpa using offHalfLattice_translate h (p : ℤ)
      rw [Function.iterate_succ_apply', cycleAt_re_off hp, ih]
      push_cast; ring

/-! ## §2 — the ground orbit: `0 → 1 → 2 → 0`, period exactly `base` -/

/-- **F — depth `1` is not on the locus.** `1 = base·n/2` would need `2 = 3n`. -/
theorem not_onLocus_one : ¬ OnLocus 1 := by
  rintro ⟨n, hn⟩
  rw [base_real] at hn
  have h : (2 : ℤ) = 3 * n := by
    have h' : (2 : ℝ) = 3 * (n : ℝ) := by linarith
    exact_mod_cast h'
  omega

/-- **F — nor is depth `2`.** `2 = base·n/2` would need `4 = 3n`. -/
theorem not_onLocus_two : ¬ OnLocus 2 := by
  rintro ⟨n, hn⟩
  rw [base_real] at hn
  have h : (4 : ℤ) = 3 * n := by
    have h' : (4 : ℝ) = 3 * (n : ℝ) := by linarith
    exact_mod_cast h'
  omega

/-- **F — depth `base` is on the locus**, at `n = 2`. -/
theorem onLocus_base : OnLocus ((base : ℕ) : ℝ) := ⟨2, by push_cast; ring⟩

/-- **F — and the weld there carries the coordinate back to the level's zero.** -/
theorem residue_base_base : residue ((base : ℕ) : ℝ) ((base : ℕ) : ℝ) = 0 := by
  unfold residue
  rw [base_real]
  have h : ((3 : ℝ) / 3) = 1 := by norm_num
  rw [h, Int.floor_one]
  norm_num

/-- **F — first ground step: `0 → 1`.** -/
theorem ground_step_one {z : ℂ} (h : z.re = 0) : (cycleAt z).re = 1 := by
  have hadv : (advance z).re = 1 := by rw [advance_re, h]; ring
  have hoff : ¬ OnLocus (advance z).re := by rw [hadv]; exact not_onLocus_one
  rw [cycleAt_advances z hoff, hadv]

/-- **F — second ground step: `1 → 2`.** -/
theorem ground_step_two {z : ℂ} (h : z.re = 1) : (cycleAt z).re = 2 := by
  have hadv : (advance z).re = 2 := by rw [advance_re, h]; norm_num
  have hoff : ¬ OnLocus (advance z).re := by rw [hadv]; exact not_onLocus_two
  rw [cycleAt_advances z hoff, hadv]

/-- **F — third ground step: `2 → 0`, and this one welds.** The advanced depth is `base`, which is
on the locus, and the residue there is the level's zero. -/
theorem ground_step_three {z : ℂ} (h : z.re = 2) : (cycleAt z).re = 0 := by
  have hadv : (advance z).re = ((base : ℕ) : ℝ) := by
    rw [advance_re, h, base_real]; norm_num
  have hon : OnLocus (advance z).re := by rw [hadv]; exact onLocus_base
  rw [cycleAt_welds z hon, weldRadial_re, hadv, residue_base_base]

/-- **F — THE GROUND ORBIT.** From the level's zero the cycle runs `0 → 1 → 2 → 0`: it welds on
exactly the third closure and returns the register to the ground. This is
`WaveCycleClosure.the_modulus_closures_carry_once`'s period at `m = base`, recovered *from the locus* — the weld fires
every `base` closures because the locus is the half-modulus lattice and one closure advances the
coordinate by one rung. No weld set is consulted. -/
theorem ground_orbit {z : ℂ} (h : z.re = 0) :
    (cycleAt z).re = 1 ∧ (cycleAt^[2] z).re = 2 ∧ (cycleAt^[3] z).re = 0 := by
  have h1 : (cycleAt z).re = 1 := ground_step_one h
  have h1' : (cycleAt^[1] z).re = 1 := by simpa using h1
  have h2 : (cycleAt^[2] z).re = 2 := by
    rw [Function.iterate_succ_apply']
    exact ground_step_two h1'
  have h3 : (cycleAt^[3] z).re = 0 := by
    rw [Function.iterate_succ_apply']
    exact ground_step_three h2
  exact ⟨h1, h2, h3⟩

/-- **F — the ground orbit is periodic with period `base`.** Every multiple of `base` closures
returns the coordinate to the level's zero. -/
theorem ground_period {z : ℂ} (h : z.re = 0) : ∀ q : ℕ, (cycleAt^[3 * q] z).re = 0 := by
  intro q
  induction q with
  | zero => simpa using h
  | succ p ih =>
      have hq : 3 * (p + 1) = 3 + 3 * p := by ring
      rw [hq, Function.iterate_add_apply]
      exact (ground_orbit ih).2.2

/-- **F — hence the ground orbit is bounded, at every number of closures.** The coordinate never
exceeds `2`: the level's own register stays under the modulus forever, because the weld keeps
returning it. -/
theorem ground_bounded {z : ℂ} (h : z.re = 0) : ∀ n : ℕ, (cycleAt^[n] z).re ≤ 2 := by
  intro n
  obtain ⟨q, r, hr, hn⟩ : ∃ q r : ℕ, r < 3 ∧ n = r + 3 * q :=
    ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  have hg : (cycleAt^[3 * q] z).re = 0 := ground_period h q
  rw [hn, Function.iterate_add_apply]
  interval_cases r
  · simp only [Function.iterate_zero_apply]
    rw [hg]; norm_num
  · rw [Function.iterate_one, ground_step_one hg]; norm_num
  · rw [(ground_orbit hg).2.1]

/-! ## §3 — the separation, with no weld set -/

/-- **F — the two daughters: one bounded forever, the other past every bound.** This is
`BifurcationFromRadialDivergence.daughters_are_bounded_versus_accumulating` with the hypotheses
`j ∈ S` and `i ∉ S` replaced by conditions the coordinates decide: one starts at the level ground,
the other off the half lattice. Nothing is supplied from outside. -/
theorem daughters_are_bounded_versus_accumulating {y w : ℂ}
    (hy : OffHalfLattice y.re) (hw : w.re = 0) :
    (∀ n : ℕ, (cycleAt^[n] w).re ≤ 2) ∧ (∀ K : ℝ, ∃ n : ℕ, K < (cycleAt^[n] y).re) := by
  refine ⟨ground_bounded hw, fun K => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (K - y.re)
  exact ⟨n, by rw [offLattice_accumulates hy n]; linarith⟩

/-- **F — and their separation is unbounded.** For any prescribed gap there is a number of closures
after which the two coordinates differ by more: `WhatOpensTheRadialGap.separation_is_unbounded`
without a `S`. -/
theorem daughters_separate {y w : ℂ} (hy : OffHalfLattice y.re) (hw : w.re = 0) (K : ℝ) :
    ∃ n : ℕ, K < (cycleAt^[n] y).re - (cycleAt^[n] w).re := by
  obtain ⟨n, hn⟩ := exists_nat_gt (K + 2 - y.re)
  refine ⟨n, ?_⟩
  have hacc : (cycleAt^[n] y).re = y.re + (n : ℝ) := offLattice_accumulates hy n
  have hbd : (cycleAt^[n] w).re ≤ 2 := ground_bounded hw n
  rw [hacc]
  linarith

/-! ## §4 — so the split is forced, from the coordinate alone -/

/-- **F — a stage after which no single closure can serve both.** Once the two coordinates have
separated, `BifurcationFromRadialDivergence.no_single_closure_serves_divergent` applies: there is
no closure event both portions can participate in, at any winding. The whole chain from the weld
locus to the forced split now runs without a weld set. -/
theorem the_split_is_forced_without_a_weld_set {y w : ℂ}
    (hy : OffHalfLattice y.re) (hw : w.re = 0) :
    ∃ n : ℕ, ∀ v : ℝ,
      ¬ ∃ c : ℂ,
        RET.Neuro.PairedSpiralTension.Welded ⟨c, ⟨(cycleAt^[n] y).re, v⟩⟩ ∧
        RET.Neuro.PairedSpiralTension.Welded ⟨c, ⟨(cycleAt^[n] w).re, v⟩⟩ := by
  obtain ⟨n, hn⟩ := daughters_separate hy hw 0
  refine ⟨n, fun v => ?_⟩
  have hlt : (cycleAt^[n] w).re < (cycleAt^[n] y).re := by linarith
  exact RET.Neuro.BifurcationFromRadialDivergence.no_single_closure_serves_divergent
    _ _ v hlt.ne'

/-- **F — the isometric register is untouched by any of this.** Both orbits advance one pitch per
closure whether or not they weld, so the separation above is purely radial. -/
theorem winding_advances_on_both (z : ℂ) : (cycleAt z).im = z.im + RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct.pitch :=
  cycleAt_im z

/-! ## §5 — capstone -/

/-- **F (capstone) — divergence needs no weld set.**

(i) Off the half lattice the property is preserved by every advance, so such an element never welds
and its depth is `z.re + n` after `n` closures.
(ii) From the level's zero the orbit runs `0 → 1 → 2 → 0`: `1` and `2` are off the locus, `base` is
on it, and the residue there is `0`. So the weld fires every `base` closures — the carry period
recovered from the locus rather than assumed.
(iii) That orbit is periodic at every multiple of `base` and bounded by `2` at every number of
closures.
(iv) Hence a ground element and an off-lattice element are bounded-versus-accumulating and separate
past every bound, with no subset of indices anywhere in the statement.
(v) And once separated, no single closure serves both — the split is forced from the coordinate
alone. -/
theorem divergence_needs_no_weld_set :
    (∀ z : ℂ, OffHalfLattice z.re → ∀ n : ℕ, (cycleAt^[n] z).re = z.re + (n : ℝ)) ∧
    (∀ z : ℂ, z.re = 0 →
      (cycleAt z).re = 1 ∧ (cycleAt^[2] z).re = 2 ∧ (cycleAt^[3] z).re = 0) ∧
    (∀ z : ℂ, z.re = 0 → ∀ q : ℕ, (cycleAt^[3 * q] z).re = 0) ∧
    (∀ z : ℂ, z.re = 0 → ∀ n : ℕ, (cycleAt^[n] z).re ≤ 2) ∧
    (∀ y w : ℂ, OffHalfLattice y.re → w.re = 0 →
      ∀ K : ℝ, ∃ n : ℕ, K < (cycleAt^[n] y).re - (cycleAt^[n] w).re) :=
  ⟨fun z h n => offLattice_accumulates h n,
   fun z h => ground_orbit h,
   fun z h q => ground_period h q,
   fun z h n => ground_bounded h n,
   fun y w hy hw K => daughters_separate hy hw K⟩

/-! ## Axiom footprint -/

#print axioms offHalfLattice_translate
#print axioms cycleAt_re_off
#print axioms offLattice_accumulates
#print axioms not_onLocus_one
#print axioms not_onLocus_two
#print axioms onLocus_base
#print axioms residue_base_base
#print axioms ground_step_one
#print axioms ground_step_two
#print axioms ground_step_three
#print axioms ground_orbit
#print axioms ground_period
#print axioms ground_bounded
#print axioms daughters_are_bounded_versus_accumulating
#print axioms daughters_separate
#print axioms the_split_is_forced_without_a_weld_set
#print axioms winding_advances_on_both
#print axioms divergence_needs_no_weld_set

end RET.Neuro.DivergenceNeedsNoWeldSet
