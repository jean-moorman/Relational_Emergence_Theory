/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.PeriodIsSpectral — iterate the closure and the two coordinates part company: the
  winding is invariant at every depth and the scale is multiplied by `φ²` at each one, so a
  quantity carrying a `φ^{2d}` factor is a radial magnitude and not a period

This is Tier **T2**, derived in prose across two handoffs and unformalised until now.

**The question.** An interval law of the form `T = T₀ · φ^{2d}` has been carried by this tree, and
the simulator retracted its implementation as a typing error (`PERIOD_IS_SPECTRAL`) without the
argument ever being written down. The argument is short and it is decided by iterating one shipped
map.

**The two coordinates under one closure** are already shipped, and they behave differently:

```
closure_scales_radial      (outC z).re - ½ = φsq * (z.re - ½)     the LOCATION is scaled
closure_preserves_spectral (outC z).im = z.im                     the WINDING is preserved
spacing_is_closure_winding gapScale * systole = 2π                the rate IS the winding
```

**Iterating is the whole derivation.** After `d` closures the winding is *exactly* where it started
(`spectral_invariant_in_depth`) while the scale has been multiplied by `φsq^d`
(`radial_scales_in_depth`). So depth moves one coordinate and provably not the other, and there is
no third coordinate for a period to hide in — `TwoRegisterBlockade.welded_iff_registers_clear`
makes the closure condition exactly two conjuncts, one per register.

**Hence the typing statement**, which is the module's point:

> `interval_law_tracks_the_radial_coordinate` — the factor `φ^{2d}` in the interval law is, for
> every `z`, *the radial coordinate's own multiplier after `d` closures*. The interval law is
> tracking the location.
>
> `winding_has_no_such_factor` — and the winding carries no such factor at any depth.

**The swap is refuted, not merely disfavoured.** `spectral_does_not_scale` shows there is no depth
at which the winding picks up the multiplier: a single witness (`z = i`, `d = 1`) forces `φsq = 1`,
which `one_lt_φsq` denies. So this is a derivation with a false variant excluded, not a restatement.

**What it retires.** `systoleTime ∝ φ^d` *as a claim about the clock* — the winding rate is
invariant in depth and the thing that scales is the location. `TwoRhythmFamilies`'s own docstring
still cites that law in its §"radial register" paragraph; its *theorems* are untouched, because they
are about `φ^k` as a **ratio** and never about a period being scaled.

**What it does NOT settle, and this is deliberate.** Which of the interval-law readings an
instrument would record is not decided here, because a closure needs BOTH conjuncts and the observed
interval is set by whichever is rate-limiting. What this module supplies is the half that is a
theorem: the isometric side has a bounded slowest period (`six_is_max_order`, orders stop at 6)
while the radial side passes every bound (`radial_scale_unbounded`), so the two conjuncts are
bounded and unbounded respectively and cannot be the same quantity. The ruling on which the
instrument sees is the maintainer's and is not taken here.

## What is proved (0-sorry, no `native_decide`)

`spectral_invariant_in_depth`, `radial_scales_in_depth`, `depth_factor_is_the_radial_multiplier`,
`interval_law_tracks_the_radial_coordinate`, `winding_has_no_such_factor`, `spectral_does_not_scale`,
`radial_scale_unbounded`, `isometric_period_bounded`, `conjuncts_are_bounded_and_unbounded`,
`period_is_spectral`.

No domain term occurs in any statement: everything is about the shipped closure map on `ℂ`, about
`φ`, and about the admissible orders of `2T`.
-/

import RET.Convergence.YangMillsGapAsSpacing
import RET.Neuro.IsolatedUnitSpikeTrain
import RET.Neuro.ThreeModuliOneLattice
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.PeriodIsSpectral

open RET.Convergence.GPNStrongSpectralReturnRealization (φsq outC outRadial one_lt_φsq φsq_pos)
open RET.Convergence.YangMillsGapAsSpacing (closure_scales_radial closure_preserves_spectral)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter (phi)
open RET.Neuro.BinaryTetrahedralUnits (units)
open RET.Neuro.TwoTGateWidths (order)

/-! ## §1 — iterate the closure: one coordinate moves, the other provably does not -/

/-- **F — the winding is invariant at EVERY depth.** `d` closures leave the imaginary coordinate
exactly where it started. Not "approximately", not "up to a phase": equal. -/
theorem spectral_invariant_in_depth (d : ℕ) (z : ℂ) : (outC^[d] z).im = z.im := by
  induction d generalizing z with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply, ih (outC z), closure_preserves_spectral z]

/-- **F — the scale is multiplied by `φsq` at every depth.** The radial displacement from the weld
picks up exactly one factor per closure, so after `d` it carries `φsq ^ d`. -/
theorem radial_scales_in_depth (d : ℕ) (z : ℂ) :
    (outC^[d] z).re - 1 / 2 = φsq ^ d * (z.re - 1 / 2) := by
  induction d generalizing z with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply, ih (outC z), closure_scales_radial z]
      ring

/-! ## §2 — the typing statement -/

/-- The interval law read on the **cover** rather than on the residue: `T₀ · φ^{2d}` at depth `d`.
This is `IsolatedUnitSpikeTrain.isi` with the level's residue replaced by the depth itself, which is
the form the claim `systoleTime ∝ φ^d` asserts. -/
noncomputable def intervalOnTheCover (T₀ : ℝ) (d : ℕ) : ℝ := T₀ * phi ^ (2 * d)

/-- **F — the interval law's depth factor IS the radial multiplier.** `φ^{2d} = φsq^d`, by
`pow_mul` and `φ = goldenRatio`. The two names denote one number. -/
theorem depth_factor_is_the_radial_multiplier (d : ℕ) : phi ^ (2 * d) = φsq ^ d := by
  rw [pow_mul]
  rfl

/-- **F — THE TYPING STATEMENT. The interval law tracks the radial coordinate.** For every content
`z` and every depth `d`, the interval law's factor carries the radial displacement exactly as `d`
closures do. Stated multiplicatively, so it needs no non-vanishing hypothesis anywhere. -/
theorem interval_law_tracks_the_radial_coordinate (T₀ : ℝ) (d : ℕ) (z : ℂ) :
    intervalOnTheCover T₀ d * (z.re - 1 / 2) = T₀ * ((outC^[d] z).re - 1 / 2) := by
  unfold intervalOnTheCover
  rw [radial_scales_in_depth d z, depth_factor_is_the_radial_multiplier d]
  ring

/-- **F — and the winding carries no such factor, at any depth.** The other half of the typing
statement: what the interval law scales is not what the closure preserves. -/
theorem winding_has_no_such_factor (d : ℕ) (z : ℂ) : (outC^[d] z).im = z.im :=
  spectral_invariant_in_depth d z

/-- **F — THE SWAP IS REFUTED.** There is no depth at which the winding picks up the multiplier.
One witness suffices: at `z = i` and `d = 1` the claim forces `φsq = 1`, which `one_lt_φsq` denies.
This is what makes the assignment a derivation rather than a naming — the opposite reading is not
unmotivated, it is false. -/
theorem spectral_does_not_scale :
    ¬ (∀ (d : ℕ) (z : ℂ), (outC^[d] z).im = φsq ^ d * z.im) := by
  intro h
  have hw := h 1 ⟨0, 1⟩
  rw [Function.iterate_one] at hw
  have him : (outC (⟨0, 1⟩ : ℂ)).im = (1 : ℝ) := closure_preserves_spectral ⟨0, 1⟩
  rw [him] at hw
  simp only [pow_one] at hw
  have : φsq = 1 := by linarith [hw]
  linarith [one_lt_φsq, this]

/-! ## §3 — bounded against unbounded: the two conjuncts cannot be one quantity -/

/-- **F — the radial scale passes every bound.** Proved by Bernoulli rather than by a limit, so the
depth is exhibited: for any `B` there is a depth whose multiplier exceeds it. -/
theorem radial_scale_unbounded (B : ℝ) : ∃ d : ℕ, B < φsq ^ d := by
  have h1 : (1 : ℝ) < φsq := one_lt_φsq
  have hpos : (0 : ℝ) < φsq - 1 := by linarith
  obtain ⟨d, hd⟩ := exists_nat_gt ((B - 1) / (φsq - 1))
  refine ⟨d, ?_⟩
  have hb : 1 + (d : ℝ) * (φsq - 1) ≤ (1 + (φsq - 1)) ^ d :=
    one_add_mul_le_pow (by linarith) d
  have hsimp : (1 : ℝ) + (φsq - 1) = φsq := by ring
  rw [hsimp] at hb
  have hlt : (B - 1) < (d : ℝ) * (φsq - 1) := by
    rw [div_lt_iff₀ hpos] at hd; linarith
  linarith

/-- **F (re-exported) — the isometric periods stop at 6.** There is a slowest winding rhythm and
nothing below it, so the isometric conjunct has a floor the radial one provably lacks. -/
theorem isometric_period_bounded : (∀ q ∈ units, order q ≤ 6) ∧ (∃ q ∈ units, order q = 6) :=
  RET.Neuro.ThreeModuliOneLattice.six_is_max_order

/-- **F — so the two conjuncts are bounded and unbounded respectively.** They cannot be two readings
of one quantity, which is why a single collapsed timescale was a conflation and not a
simplification. -/
theorem conjuncts_are_bounded_and_unbounded :
    (∀ q ∈ units, order q ≤ 6) ∧ (∀ B : ℝ, ∃ d : ℕ, B < φsq ^ d) :=
  ⟨isometric_period_bounded.1, radial_scale_unbounded⟩

/-! ## §4 — capstone -/

/-- **F (capstone) — the period is spectral.**

(i) Iterating the shipped closure `d` times leaves the winding exactly invariant and multiplies the
radial displacement by `φsq ^ d`. Depth moves one coordinate and provably not the other.
(ii) The interval law's factor `φ^{2d}` *is* that radial multiplier, for every content — so a law of
that form is tracking the location, not the rate.
(iii) The swap is refuted: there is no depth at which the winding acquires the factor, because a
single witness forces `φsq = 1`.
(iv) The isometric side has a bounded slowest period and the radial side passes every bound, so the
two conjuncts of a closure are not one quantity under two names. -/
theorem period_is_spectral :
    (∀ (d : ℕ) (z : ℂ), (outC^[d] z).im = z.im) ∧
    (∀ (d : ℕ) (z : ℂ), (outC^[d] z).re - 1 / 2 = φsq ^ d * (z.re - 1 / 2)) ∧
    (∀ (T₀ : ℝ) (d : ℕ) (z : ℂ),
      intervalOnTheCover T₀ d * (z.re - 1 / 2) = T₀ * ((outC^[d] z).re - 1 / 2)) ∧
    (¬ (∀ (d : ℕ) (z : ℂ), (outC^[d] z).im = φsq ^ d * z.im)) ∧
    (∀ q ∈ units, order q ≤ 6) ∧
    (∀ B : ℝ, ∃ d : ℕ, B < φsq ^ d) :=
  ⟨spectral_invariant_in_depth, radial_scales_in_depth,
   interval_law_tracks_the_radial_coordinate, spectral_does_not_scale,
   isometric_period_bounded.1, radial_scale_unbounded⟩

/-! ## Axiom footprint -/

#print axioms spectral_invariant_in_depth
#print axioms radial_scales_in_depth
#print axioms depth_factor_is_the_radial_multiplier
#print axioms interval_law_tracks_the_radial_coordinate
#print axioms winding_has_no_such_factor
#print axioms spectral_does_not_scale
#print axioms radial_scale_unbounded
#print axioms isometric_period_bounded
#print axioms conjuncts_are_bounded_and_unbounded
#print axioms period_is_spectral

end RET.Neuro.PeriodIsSpectral
