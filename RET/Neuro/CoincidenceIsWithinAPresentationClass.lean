/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.CoincidenceIsWithinAPresentationClass — the antipodal orbit runs the same three-step
  cycle displaced by half a period, the two classes stay exactly half a period apart FOREVER, and
  the radial coordinate's evolution depends on the radial coordinate alone — so radial coincidence
  is available within a class and barred across classes at every closure

`DivergenceNeedsNoWeldSet` ran the locus-driven cycle from the level's ground and left the antipodal
class unproved. `WeldSetIsTheFixedLocus.presentations_split` says the locus is exactly those two
classes, so the picture is incomplete without it. This module runs the second orbit and reads off
what the pair of them settles.

**The antipodal orbit.** From `base/2` the cycle runs `3/2 → 5/2 → 7/2 → 3/2`: the intermediate
depths are off the locus (`not_onLocus_five_halves`, `not_onLocus_seven_halves`), `9/2` is on it
(`onLocus_nine_halves`), and the residue there is `3/2` (`residue_base_nine_halves`). So the
antipodal class welds every `base` closures exactly as the ground class does
(`antipodal_orbit`, `antipodal_period`), and its register is bounded too
(`antipodal_values`, `antipodal_bounded`) — by `7/2` rather than by `2`, which is the half-period
displacement showing up in the bound.

**The two classes never meet.** `joint_orbit` runs both at once and finds only three joint states;
`classes_stay_half_apart` reads off that the difference is `base/2` at *every* closure, and
`cross_class_never_coincides` that it is therefore never zero. This is stronger than a phase
relation that is unfavourable some of the time: the offset is **constant**, so the two classes are
never in radial coincidence at any closure whatsoever.

**And the radial evolution is autonomous.** `cycleAt_re_congr` — the advanced depth, the locus test
and both branches all depend on `re` alone, so two contents agreeing radially agree radially forever
(`re_orbit_congr`). Coincidence, once held, is held permanently; it is not maintained by anything.

**What the pair settles.** `weld_forces_radial_agreement` makes radial coincidence a *necessary*
conjunct of any weld, and `RegenerationIsRadial` proves that the radial register is the only one
that can host a regenerative event (the isometric action is idempotent, the radial one provably is
not). Putting those against the orbits:

  > `cross_class_never_welds` — two contents in different presentation classes admit **no** weld at
  > any closure; and `same_phase_stays_clear` — two contents agreeing radially have the radial
  > conjunct clear at every closure.

So a radial event between two contents is available exactly on the diagonal of a presentation class
and is barred across classes, permanently and with no parameter anywhere.

## A correction to the phrasing this module was built to test

The reading this was built against said the cross-class failure was *"a window of half a level
period"*. That is wrong, and the orbits say so: the offset does not oscillate, it is the constant
`base/2` (`classes_stay_half_apart`). There is no window — cross-class coincidence never occurs.
The corrected statement is the stronger one.

## Honest scope

F (0-sorry, no `native_decide`, this module): the three antipodal step lemmas and the orbit, its
period and its bound; the joint orbit and the constant half-period offset; the radial autonomy of
the evolution and its iterate; and the two weld statements assembled from the shipped
`divergent_cannot_close`.

IDENTIFIED (carried, not proved here): that the two contents are two parts of one object and that
the radial coincidence is a regenerative event — the first is the reading `BifurcationFromRadialDivergence`
already carries for its two portions, the second is `RegenerationIsRadial`'s, and both are inherited
at their own grade rather than improved on. No domain term occurs in any theorem.
-/

import RET.Neuro.DivergenceNeedsNoWeldSet
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.CoincidenceIsWithinAPresentationClass

open RET.Neuro.WeldIsCarryNotErasure (base residue)
open RET.Neuro.WaveCycleClosure (advance weldRadial weldRadial_re)
open RET.Neuro.WeldSetIsTheFixedLocus (base_real)
open RET.Neuro.PairedSpiralTension (Pair Welded weld_forces_radial_agreement)
open RET.Neuro.TwoRegisterBlockade (RadialBlocked)
open RET.Neuro.LocusDrivenCycle
  (OnLocus cycleAt cycleAt_welds cycleAt_advances advance_re)
open RET.Neuro.DivergenceNeedsNoWeldSet
  (ground_step_one ground_step_two ground_step_three
   not_onLocus_one not_onLocus_two onLocus_base)

/-! ## §1 — the antipodal orbit -/

/-- **F — depth `5/2` is not on the locus.** `5/2 = base·n/2` would need `5 = 3n`. -/
theorem not_onLocus_five_halves : ¬ OnLocus (5 / 2 : ℝ) := by
  rintro ⟨n, hn⟩
  rw [base_real] at hn
  have h : (5 : ℤ) = 3 * n := by
    have h' : (5 : ℝ) = 3 * (n : ℝ) := by linarith
    exact_mod_cast h'
  omega

/-- **F — nor is depth `7/2`.** It would need `7 = 3n`. -/
theorem not_onLocus_seven_halves : ¬ OnLocus (7 / 2 : ℝ) := by
  rintro ⟨n, hn⟩
  rw [base_real] at hn
  have h : (7 : ℤ) = 3 * n := by
    have h' : (7 : ℝ) = 3 * (n : ℝ) := by linarith
    exact_mod_cast h'
  omega

/-- **F — depth `9/2` is on the locus**, at `n = 3`. -/
theorem onLocus_nine_halves : OnLocus (9 / 2 : ℝ) := by
  refine ⟨3, ?_⟩
  rw [base_real]
  push_cast
  norm_num

/-- **F — and the weld there returns the coordinate to `base/2`**, not to the ground. The antipodal
class carries its own residue. -/
theorem residue_base_nine_halves : residue ((base : ℕ) : ℝ) (9 / 2 : ℝ) = 3 / 2 := by
  unfold residue
  rw [base_real]
  have h : ((9 : ℝ) / 2) / 3 = 3 / 2 := by norm_num
  rw [h]
  have hf : (⌊(3 : ℝ) / 2⌋ : ℤ) = 1 := by rw [Int.floor_eq_iff] <;> norm_num
  rw [hf]
  norm_num

/-- **F — first antipodal step: `3/2 → 5/2`.** -/
theorem antipodal_step_one {z : ℂ} (h : z.re = 3 / 2) : (cycleAt z).re = 5 / 2 := by
  have hadv : (advance z).re = 5 / 2 := by rw [advance_re, h]; norm_num
  have hoff : ¬ OnLocus (advance z).re := by rw [hadv]; exact not_onLocus_five_halves
  rw [cycleAt_advances z hoff, hadv]

/-- **F — second antipodal step: `5/2 → 7/2`.** -/
theorem antipodal_step_two {z : ℂ} (h : z.re = 5 / 2) : (cycleAt z).re = 7 / 2 := by
  have hadv : (advance z).re = 7 / 2 := by rw [advance_re, h]; norm_num
  have hoff : ¬ OnLocus (advance z).re := by rw [hadv]; exact not_onLocus_seven_halves
  rw [cycleAt_advances z hoff, hadv]

/-- **F — third antipodal step: `7/2 → 3/2`, and this one welds.** -/
theorem antipodal_step_three {z : ℂ} (h : z.re = 7 / 2) : (cycleAt z).re = 3 / 2 := by
  have hadv : (advance z).re = 9 / 2 := by rw [advance_re, h]; norm_num
  have hon : OnLocus (advance z).re := by rw [hadv]; exact onLocus_nine_halves
  rw [cycleAt_welds z hon, weldRadial_re, hadv, residue_base_nine_halves]

/-- **F — THE ANTIPODAL ORBIT.** From `base/2` the cycle runs `3/2 → 5/2 → 7/2 → 3/2`: the same
three-step return the ground class runs, welding on exactly the third closure, displaced by half a
period. -/
theorem antipodal_orbit {z : ℂ} (h : z.re = 3 / 2) :
    (cycleAt z).re = 5 / 2 ∧ (cycleAt^[2] z).re = 7 / 2 ∧ (cycleAt^[3] z).re = 3 / 2 := by
  have h1 : (cycleAt z).re = 5 / 2 := antipodal_step_one h
  have h1' : (cycleAt^[1] z).re = 5 / 2 := by simpa using h1
  have h2 : (cycleAt^[2] z).re = 7 / 2 := by
    rw [Function.iterate_succ_apply']
    exact antipodal_step_two h1'
  have h3 : (cycleAt^[3] z).re = 3 / 2 := by
    rw [Function.iterate_succ_apply']
    exact antipodal_step_three h2
  exact ⟨h1, h2, h3⟩

/-- **F — the antipodal orbit is periodic with period `base`.** -/
theorem antipodal_period {z : ℂ} (h : z.re = 3 / 2) :
    ∀ q : ℕ, (cycleAt^[3 * q] z).re = 3 / 2 := by
  intro q
  induction q with
  | zero => simpa using h
  | succ p ih =>
      have hq : 3 * (p + 1) = 3 + 3 * p := by ring
      rw [hq, Function.iterate_add_apply]
      exact (antipodal_orbit ih).2.2

/-- **F — the antipodal orbit takes exactly three values.** -/
theorem antipodal_values {z : ℂ} (h : z.re = 3 / 2) :
    ∀ n : ℕ, (cycleAt^[n] z).re = 3 / 2 ∨ (cycleAt^[n] z).re = 5 / 2 ∨
      (cycleAt^[n] z).re = 7 / 2 := by
  intro n
  induction n with
  | zero => exact Or.inl (by simpa using h)
  | succ p ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h0 | h1 | h2
      · exact Or.inr (Or.inl (antipodal_step_one h0))
      · exact Or.inr (Or.inr (antipodal_step_two h1))
      · exact Or.inl (antipodal_step_three h2)

/-- **F — so it is bounded, at every number of closures.** The bound is `7/2`, where the ground
class's is `2`: the half-period displacement is visible in the bound. -/
theorem antipodal_bounded {z : ℂ} (h : z.re = 3 / 2) :
    ∀ n : ℕ, (cycleAt^[n] z).re ≤ 7 / 2 := by
  intro n
  rcases antipodal_values h n with h0 | h0 | h0 <;> rw [h0] <;> norm_num

/-! ## §2 — the two classes stay half a period apart, forever -/

/-- **F — the joint orbit has exactly three states.** Running the ground and antipodal orbits
together, the pair of coordinates is always one of `(0, 3/2)`, `(1, 5/2)`, `(2, 7/2)`. -/
theorem joint_orbit {y w : ℂ} (hy : y.re = 0) (hw : w.re = 3 / 2) :
    ∀ n : ℕ,
      ((cycleAt^[n] y).re = 0 ∧ (cycleAt^[n] w).re = 3 / 2) ∨
      ((cycleAt^[n] y).re = 1 ∧ (cycleAt^[n] w).re = 5 / 2) ∨
      ((cycleAt^[n] y).re = 2 ∧ (cycleAt^[n] w).re = 7 / 2) := by
  intro n
  induction n with
  | zero => exact Or.inl ⟨by simpa using hy, by simpa using hw⟩
  | succ p ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rcases ih with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inr (Or.inl ⟨ground_step_one a, antipodal_step_one b⟩)
      · exact Or.inr (Or.inr ⟨ground_step_two a, antipodal_step_two b⟩)
      · exact Or.inl ⟨ground_step_three a, antipodal_step_three b⟩

/-- **F — THE OFFSET IS CONSTANT.** At every closure the two classes' radial coordinates differ by
exactly `base/2`. Not a phase relation that is unfavourable part of the time — the displacement
never changes. -/
theorem classes_stay_half_apart {y w : ℂ} (hy : y.re = 0) (hw : w.re = 3 / 2) :
    ∀ n : ℕ, (cycleAt^[n] w).re - (cycleAt^[n] y).re = 3 / 2 := by
  intro n
  rcases joint_orbit hy hw n with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> norm_num

/-- **F — hence they are never in radial coincidence, at any closure.** -/
theorem cross_class_never_coincides {y w : ℂ} (hy : y.re = 0) (hw : w.re = 3 / 2) :
    ∀ n : ℕ, (cycleAt^[n] w).re ≠ (cycleAt^[n] y).re := by
  intro n hc
  have h := classes_stay_half_apart hy hw n
  rw [hc] at h
  norm_num at h

/-- **F — THE TWO CLASSES WELD ON THE SAME CLOSURES.** At every step the ground orbit's advanced
depth is on the locus exactly when the antipodal orbit's is: the three joint states advance to
`(1, 5/2)`, `(2, 7/2)` and `(3, 9/2)`, and the locus test agrees on all three. So the two classes are
not out of phase in *when* they weld. -/
theorem weld_synchrony {y w : ℂ} (hy : y.re = 0) (hw : w.re = 3 / 2) :
    ∀ n : ℕ, (OnLocus (advance (cycleAt^[n] y)).re ↔ OnLocus (advance (cycleAt^[n] w)).re) := by
  intro n
  rcases joint_orbit hy hw n with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · have h1 : (0 : ℝ) + 1 = 1 := by norm_num
    have h2 : (3 / 2 : ℝ) + 1 = 5 / 2 := by norm_num
    rw [advance_re, advance_re, a, b, h1, h2]
    exact ⟨fun h => absurd h not_onLocus_one, fun h => absurd h not_onLocus_five_halves⟩
  · have h1 : (1 : ℝ) + 1 = 2 := by norm_num
    have h2 : (5 / 2 : ℝ) + 1 = 7 / 2 := by norm_num
    rw [advance_re, advance_re, a, b, h1, h2]
    exact ⟨fun h => absurd h not_onLocus_two, fun h => absurd h not_onLocus_seven_halves⟩
  · have h1 : (2 : ℝ) + 1 = ((base : ℕ) : ℝ) := by rw [base_real]; norm_num
    have h2 : (7 / 2 : ℝ) + 1 = 9 / 2 := by norm_num
    rw [advance_re, advance_re, a, b, h1, h2]
    exact ⟨fun _ => onLocus_nine_halves, fun _ => onLocus_base⟩

/-- **F (assembled) — THE BARRIER BETWEEN THE CLASSES IS NOT TEMPORAL.** They weld on the same
closures, are never in radial coincidence, and their offset is the constant `base/2` rather than an
oscillating one. So waiting does not bring them together: there is no phase at which the two classes
meet, and the failure is not a timing mismatch. -/
theorem the_barrier_is_not_temporal {y w : ℂ} (hy : y.re = 0) (hw : w.re = 3 / 2) :
    (∀ n : ℕ, (OnLocus (advance (cycleAt^[n] y)).re ↔ OnLocus (advance (cycleAt^[n] w)).re)) ∧
    (∀ n : ℕ, (cycleAt^[n] w).re ≠ (cycleAt^[n] y).re) ∧
    (∀ n : ℕ, (cycleAt^[n] w).re - (cycleAt^[n] y).re = 3 / 2) :=
  ⟨weld_synchrony hy hw, cross_class_never_coincides hy hw, classes_stay_half_apart hy hw⟩

/-! ## §3 — the radial evolution is autonomous -/

/-- **F — one step's radial coordinate depends on the radial coordinate alone.** The advance, the
locus test and both branches are functions of `re`, so nothing else in the content can affect it. -/
theorem cycleAt_re_congr {z z' : ℂ} (h : z.re = z'.re) :
    (cycleAt z).re = (cycleAt z').re := by
  have hadv : (advance z).re = (advance z').re := by rw [advance_re, advance_re, h]
  by_cases hc : OnLocus (advance z).re
  · have hc' : OnLocus (advance z').re := by rw [← hadv]; exact hc
    rw [cycleAt_welds z hc, cycleAt_welds z' hc', weldRadial_re, weldRadial_re, hadv]
  · have hc' : ¬ OnLocus (advance z').re := by rw [← hadv]; exact hc
    rw [cycleAt_advances z hc, cycleAt_advances z' hc', hadv]

/-- **F — so radial agreement, once held, is held at every closure.** Coincidence is not maintained
by anything: it is preserved because the evolution cannot see anything else. -/
theorem re_orbit_congr {z z' : ℂ} (h : z.re = z'.re) :
    ∀ n : ℕ, (cycleAt^[n] z).re = (cycleAt^[n] z').re := by
  intro n
  induction n with
  | zero => simpa using h
  | succ p ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact cycleAt_re_congr ih

/-! ## §4 — what the pair settles about a radial event -/

/-- **F — two contents in different presentation classes admit NO weld, at any closure.** Radial
agreement is a necessary conjunct of a weld, and the two classes never agree radially. -/
theorem cross_class_never_welds {y w : ℂ} (hy : y.re = 0) (hw : w.re = 3 / 2) :
    ∀ n : ℕ, ¬ Welded ⟨cycleAt^[n] w, cycleAt^[n] y⟩ := by
  intro n
  refine RET.Neuro.BifurcationFromRadialDivergence.divergent_cannot_close _ ?_
  exact cross_class_never_coincides hy hw n

/-- **F — while two contents agreeing radially have that conjunct clear at every closure.** The
radial blockade never arises between them, so whatever bars a weld there is the other register's. -/
theorem same_phase_stays_clear {z z' : ℂ} (h : z.re = z'.re) :
    ∀ n : ℕ, ¬ RadialBlocked ⟨cycleAt^[n] z, cycleAt^[n] z'⟩ := by
  intro n hb
  exact hb (re_orbit_congr h n)

/-- **F (assembled) — a radial event is available on the diagonal of a class and nowhere across
classes.** Necessary for a weld is radial agreement; agreement holds permanently between radially
equal contents and never between the two presentation classes. No parameter enters either
statement. -/
theorem coincidence_is_within_a_class {y w z z' : ℂ}
    (hy : y.re = 0) (hw : w.re = 3 / 2) (h : z.re = z'.re) :
    (∀ n : ℕ, ¬ Welded ⟨cycleAt^[n] w, cycleAt^[n] y⟩) ∧
    (∀ n : ℕ, ¬ RadialBlocked ⟨cycleAt^[n] z, cycleAt^[n] z'⟩) :=
  ⟨cross_class_never_welds hy hw, same_phase_stays_clear h⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — coincidence is within a presentation class.**

(i) From `base/2` the cycle runs `3/2 → 5/2 → 7/2 → 3/2`: the antipodal class welds every `base`
closures exactly as the ground class does, and its register is bounded by `7/2`.
(ii) Run together, the two classes occupy only three joint states, and their radial difference is
the constant `base/2` at every closure — so they are never in radial coincidence.
(iii) The radial evolution depends on the radial coordinate alone, so radial agreement once held is
held forever.
(iv) Hence two contents in different classes admit no weld at any closure, while two radially equal
contents have the radial conjunct clear at every closure. -/
theorem coincidence_is_within_a_presentation_class :
    (∀ z : ℂ, z.re = 3 / 2 →
      (cycleAt z).re = 5 / 2 ∧ (cycleAt^[2] z).re = 7 / 2 ∧ (cycleAt^[3] z).re = 3 / 2) ∧
    (∀ z : ℂ, z.re = 3 / 2 → ∀ q : ℕ, (cycleAt^[3 * q] z).re = 3 / 2) ∧
    (∀ z : ℂ, z.re = 3 / 2 → ∀ n : ℕ, (cycleAt^[n] z).re ≤ 7 / 2) ∧
    (∀ y w : ℂ, y.re = 0 → w.re = 3 / 2 →
      ∀ n : ℕ, (cycleAt^[n] w).re - (cycleAt^[n] y).re = 3 / 2) ∧
    (∀ z z' : ℂ, z.re = z'.re → ∀ n : ℕ, (cycleAt^[n] z).re = (cycleAt^[n] z').re) ∧
    (∀ y w : ℂ, y.re = 0 → w.re = 3 / 2 →
      ∀ n : ℕ, ¬ Welded ⟨cycleAt^[n] w, cycleAt^[n] y⟩) :=
  ⟨fun z h => antipodal_orbit h,
   fun z h q => antipodal_period h q,
   fun z h n => antipodal_bounded h n,
   fun y w hy hw n => classes_stay_half_apart hy hw n,
   fun z z' h n => re_orbit_congr h n,
   fun y w hy hw n => cross_class_never_welds hy hw n⟩

/-! ## Axiom footprint -/

#print axioms not_onLocus_five_halves
#print axioms not_onLocus_seven_halves
#print axioms onLocus_nine_halves
#print axioms residue_base_nine_halves
#print axioms antipodal_step_one
#print axioms antipodal_step_two
#print axioms antipodal_step_three
#print axioms antipodal_orbit
#print axioms antipodal_period
#print axioms antipodal_values
#print axioms antipodal_bounded
#print axioms joint_orbit
#print axioms classes_stay_half_apart
#print axioms cross_class_never_coincides
#print axioms weld_synchrony
#print axioms the_barrier_is_not_temporal
#print axioms cycleAt_re_congr
#print axioms re_orbit_congr
#print axioms cross_class_never_welds
#print axioms same_phase_stays_clear
#print axioms coincidence_is_within_a_class
#print axioms coincidence_is_within_a_presentation_class

end RET.Neuro.CoincidenceIsWithinAPresentationClass
