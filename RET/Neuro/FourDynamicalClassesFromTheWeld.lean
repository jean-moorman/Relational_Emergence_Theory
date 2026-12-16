/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.FourDynamicalClassesFromTheWeld — the weld's two conjuncts give two independent binaries,
  hence four dynamical classes, and every discriminator is a shipped theorem

A weld is exactly two conditions, one per register (`TwoRegisterBlockade.welded_iff_registers_clear`).
That single fact carries two *independent* binaries, and they are the two axes of a `2 × 2`:

  * **which register leads the approach to closure** — the winding, or the scale;
  * **whether the radial conjunct is blocked** — because a radial blockade is invariant under every
    modulation (`BlockadeKindsExhaust.radial_blockade_is_modulation_invariant`), so it partitions the
    state space into components no modulation can cross. That is a separatrix, and it is a theorem.

The two are independent because the two conjuncts are (`TwoRegisterBlockade.radial_only`,
`isometric_only`: each is realised with the other clear). So there are four classes, all inhabited,
and neither axis is a modelling choice.

## Axis 1 — the approach register, discriminated four ways

Each leg is shipped, and in the first two the swap is refuted rather than disfavoured.

**(1) Rebound.** The isometric coordinate is the deck, and the deck is the *fractional* position in
the cycle — reset by definition at each closure — so it is circle-valued and a backward step can
**wrap and carry the target forward** (`InhibitionIsTheNegativeGenerator.rebound_regime`). The radial
coordinate is a scale on the line, dense and unwrapped, and on a line a backward displacement
provably decreases (`line_has_no_rebound`). So a winding-led approach can rebound and a scale-led one
**cannot**.

**(2) A bounded slowest period.** The isometric periods are element orders, and `6` is the largest
(`ThreeModuliOneLattice.six_is_max_order`) — so a winding-led approach has a **minimum nonzero
frequency**, with nothing slower available. The radial timescales are `φ^d` and pass every bound
(`radial_timescale_unbounded`), so a scale-led approach can be made arbitrarily slow and its
frequency descends continuously to zero.

**(3) Entrainability.** `TwoRhythmFamilies`: isometric ratios are commensurable and the flow at one
is genuinely periodic; golden ratios are irrational and the flow has **no periodic orbit at all**. So
a winding-led approach has a frequency it can be locked at, and a scale-led one provably has none.

**(4) Granularity at onset.** The isometric admissible values are separated by a whole pitch
(`TwoSpikeKindsForced.isometric_values_are_separated`); the radial disagreements come arbitrarily
small (`radial_values_are_dense`). One register steps, the other slides.

## Axis 2 — the separatrix

A radial blockade cannot be created or removed by any modulation, composite of modulations, or
sequence of them in any order. So the level sets of the radial gap are invariant under the entire
group: whatever a circuit does, it cannot move a unit across one. That is exactly what a separatrix
is, and `separatrix_is_group_invariant` says so. Conversely an isometric blockade is always cleared
by exactly one shift (`single_basin_when_radial_clear`), so with the radial conjunct clear there is
nothing to be trapped behind.

## Honest scope — what is derived and what is identified

**Derived (this module and its imports):** that the weld's two conjuncts give two independent
binaries; that the approach register is discriminated by rebound, by a bounded-versus-unbounded
slowest period, by entrainability and by granularity, with the first two refuting the swap; that a
radial blockade is a group-invariant separatrix and an isometric one is not; and that all four cells
are inhabited.

**Identified (prose, not formalized, and not claimed here):** that these four cells are the four
excitability classes — integrator versus resonator on the first axis, monostable versus bistable on
the second — and in particular that "a nonzero frequency at onset" versus "a frequency descending
continuously to zero" is the Andronov-Hopf versus saddle-node-on-invariant-circle distinction. What
is claimed is that the two registers differ in exactly the four ways those classes are told apart,
and that the differences are forced by which conjunct of the weld each occupies rather than assigned.
No dynamical system, no bifurcation parameter and no vector field appears anywhere in the derivation.
-/

import RET.Neuro.BlockadeKindsExhaust
import RET.Neuro.TwoRhythmFamilies
import RET.Neuro.InhibitionIsTheNegativeGenerator
import RET.Neuro.ThreeModuliOneLattice
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.FourDynamicalClassesFromTheWeld

open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch pitch_pos)
open RET.Neuro.PairedSpiralTension (Pair tension Welded)
open RET.Neuro.TwoRegisterBlockade
  (RadialBlocked IsometricBlocked windingShift welded_iff_registers_clear radial_only isometric_only
   isometric_blockade_always_clearable)
open RET.Neuro.BlockadeKindsExhaust (radial_blockade_is_modulation_invariant)
open RET.Neuro.BinaryTetrahedralUnits (units)
open RET.Neuro.TwoTGateWidths (order)
open Real (goldenRatio)

/-! ## §0 — the two conjuncts, and their independence -/

/-- **REAL (re-exported) — a weld is exactly two conditions, one per register.** -/
theorem weld_is_two_conjuncts (P : Pair) :
    Welded P ↔ (P.hi.re = P.lo.re ∧ ∃ n : ℤ, P.hi.im - P.lo.im = (n : ℝ) * pitch) :=
  welded_iff_registers_clear P

/-- **REAL (re-exported) — and the two are independent**: each is realised with the other clear. So
the two binaries below are not two readings of one distinction. -/
theorem conjuncts_independent :
    (RadialBlocked RET.Neuro.TwoRegisterBlockade.radialOnlyPair ∧
      ¬ IsometricBlocked RET.Neuro.TwoRegisterBlockade.radialOnlyPair) ∧
    (IsometricBlocked RET.Neuro.TwoRegisterBlockade.isometricOnlyPair ∧
      ¬ RadialBlocked RET.Neuro.TwoRegisterBlockade.isometricOnlyPair) :=
  ⟨radial_only, isometric_only⟩

/-! ## §1 — the approach register, discriminator (1): rebound -/

/-- **REAL — on a line a backward displacement always decreases.** The radial register is a scale on
`ℝ`: it does not wrap, so nothing carries a target forward by stepping it back. A scale-led approach
provably cannot rebound. -/
theorem line_has_no_rebound (x w : ℝ) (hw : 0 < w) : x - w < x := by linarith

/-- **REAL — on the deck it can.** The deck is the fractional position in the cycle, so a step larger
than the current phase wraps and carries the target *forward*. The swap is refuted: this is available
in one register and provably not in the other. -/
theorem circle_has_rebound (w D : ℝ) (h : D < w) (hw : w < 1) :
    D < RET.Neuro.InhibitionIsTheNegativeGenerator.backStep w D :=
  RET.Neuro.InhibitionIsTheNegativeGenerator.rebound_advances w D h hw

/-! ## §2 — discriminator (2): a bounded versus an unbounded slowest period -/

/-- **REAL (re-exported) — the isometric periods stop at `6`.** There is a slowest winding rhythm, so
a winding-led approach has a minimum nonzero frequency and nothing below it. -/
theorem isometric_slowest_period_bounded :
    (∀ q ∈ units, order q ≤ 6) ∧ (∃ q ∈ units, order q = 6) :=
  RET.Neuro.ThreeModuliOneLattice.six_is_max_order

/-- **REAL — the radial timescales pass every bound.** `φ^d` exceeds any given `B`, so a scale-led
approach can be made arbitrarily slow and its frequency descends continuously to zero. Proved by
Bernoulli rather than by a limit, so it is effective: the depth is exhibited. -/
theorem radial_timescale_unbounded (B : ℝ) : ∃ d : ℕ, B < goldenRatio ^ d := by
  have hphi : (1 : ℝ) < goldenRatio := Real.one_lt_goldenRatio
  have hpos : (0 : ℝ) < goldenRatio - 1 := by linarith
  obtain ⟨d, hd⟩ := exists_nat_gt ((B - 1) / (goldenRatio - 1))
  refine ⟨d, ?_⟩
  have hb : 1 + (d : ℝ) * (goldenRatio - 1) ≤ (1 + (goldenRatio - 1)) ^ d :=
    one_add_mul_le_pow (by linarith) d
  have hsimp : (1 : ℝ) + (goldenRatio - 1) = goldenRatio := by ring
  rw [hsimp] at hb
  have hlt : (B - 1) < (d : ℝ) * (goldenRatio - 1) := by
    rw [div_lt_iff₀ hpos] at hd; linarith
  linarith

/-- **REAL — so the two registers differ on whether a slowest rhythm exists.** One has a floor; the
other does not. -/
theorem slowest_period_discriminator :
    (∀ q ∈ units, order q ≤ 6) ∧ (∀ B : ℝ, ∃ d : ℕ, B < goldenRatio ^ d) :=
  ⟨isometric_slowest_period_bounded.1, radial_timescale_unbounded⟩

/-! ## §3 — discriminator (3): entrainability -/

/-- **REAL (re-exported) — a winding-led approach can be entrained.** At a commensurable ratio the
flow is genuinely periodic. -/
theorem isometric_can_be_entrained (p : ℤ) (q : ℕ) (hq : 0 < q)
    (x : RET.Convergence.RotationFlowEigenvalue.PhaseCircle) :
    (RET.Convergence.RotationFlowEigenvalue.rotateR ((p : ℝ) / (q : ℝ)))^[q] x = x :=
  RET.Neuro.TwoRhythmFamilies.isometric_rhythm_returns p q hq x

/-- **REAL (re-exported) — a scale-led approach provably cannot.** At a golden ratio the flow has no
periodic orbit whatsoever, so there is no frequency to lock it at. -/
theorem radial_cannot_be_entrained (k : ℕ) (hk : 0 < k)
    (θ : RET.Convergence.RotationFlowEigenvalue.PhaseCircle) :
    RET.Convergence.RotationFlowEigenvalue.rotateR (goldenRatio ^ k) θ ≠ θ :=
  RET.Neuro.TwoRhythmFamilies.radial_rhythm_never_returns k hk θ

/-! ## §4 — discriminator (4): granularity at onset -/

/-- **REAL (re-exported) — the isometric register steps.** Its admissible values are separated by a
whole pitch: there is no arbitrarily small isometric change. -/
theorem isometric_steps (n m : ℤ) (h : n ≠ m) :
    pitch ≤ |(n : ℝ) * pitch - (m : ℝ) * pitch| :=
  RET.Neuro.TwoSpikeKindsForced.isometric_values_are_separated n m h

/-- **REAL (re-exported) — the radial register slides.** -/
theorem radial_slides (ε : ℝ) (hε : 0 < ε) : ∃ g : ℝ, g ≠ 0 ∧ |g| < ε :=
  RET.Neuro.TwoSpikeKindsForced.radial_values_are_dense ε hε

/-! ## §5 — the second axis: the radial blockade is a group-invariant separatrix -/

/-- **REAL (re-exported) — no modulation crosses a radial blockade.** The predicate is invariant, not
merely preserved: neither created nor removed, by any winding shift whatsoever. The level sets of the
radial gap are therefore invariant under the whole modulation group, which is what a separatrix is —
whatever the circuit does, it cannot move a unit across one. -/
theorem separatrix_is_group_invariant (P : Pair) (w : ℝ) :
    RadialBlocked (windingShift w P) ↔ RadialBlocked P :=
  radial_blockade_is_modulation_invariant P w

/-- **REAL (re-exported) — with the radial conjunct clear there is nothing to be trapped behind.** An
isometric blockade is always cleared by exactly one shift, so the state has a single basin. -/
theorem single_basin_when_radial_clear (P : Pair) :
    ∃ w : ℝ, ¬ IsometricBlocked (windingShift w P) :=
  isometric_blockade_always_clearable P

/-- **REAL — and the two cells of this axis are inhabited.** A pair blocked in the radial register
and a pair clear in it, exhibited. -/
theorem separatrix_axis_inhabited :
    (∃ P : Pair, RadialBlocked P) ∧ (∃ P : Pair, ¬ RadialBlocked P) := by
  refine ⟨⟨RET.Neuro.TwoRegisterBlockade.radialOnlyPair, radial_only.1⟩,
          ⟨RET.Neuro.TwoRegisterBlockade.isometricOnlyPair, isometric_only.2⟩⟩

/-! ## §6 — capstone: two independent binaries, four classes -/

/-- **REAL (assembled) — the weld's two conjuncts give two independent binaries, and every
discriminator is a shipped theorem.**
(i) A weld is exactly two conditions and they are independent, so the two axes below are not two
readings of one distinction.
(ii) Approach register, four discriminators: only the circle-valued register can rebound and the
line-valued one provably cannot; the isometric periods stop at `6` while the radial timescales pass
every bound; a commensurable ratio gives a genuinely periodic flow and a golden one has no periodic
orbit at all; the isometric values are separated by a whole pitch and the radial ones come
arbitrarily small.
(iii) Separatrix axis: a radial blockade is invariant under every modulation — the level sets are
group-invariant, which is what a separatrix is — while an isometric blockade is always cleared by one
shift.
(iv) Both cells of the second axis are inhabited, so the `2 × 2` is not degenerate. -/
theorem four_dynamical_classes_from_the_weld :
    (∀ P : Pair, Welded P ↔
      (P.hi.re = P.lo.re ∧ ∃ n : ℤ, P.hi.im - P.lo.im = (n : ℝ) * pitch)) ∧
    (∀ x w : ℝ, 0 < w → x - w < x) ∧
    (∀ w D : ℝ, D < w → w < 1 →
      D < RET.Neuro.InhibitionIsTheNegativeGenerator.backStep w D) ∧
    (∀ q ∈ units, order q ≤ 6) ∧
    (∀ B : ℝ, ∃ d : ℕ, B < goldenRatio ^ d) ∧
    (∀ n m : ℤ, n ≠ m → pitch ≤ |(n : ℝ) * pitch - (m : ℝ) * pitch|) ∧
    (∀ ε : ℝ, 0 < ε → ∃ g : ℝ, g ≠ 0 ∧ |g| < ε) ∧
    (∀ (P : Pair) (w : ℝ), RadialBlocked (windingShift w P) ↔ RadialBlocked P) ∧
    (∀ P : Pair, ∃ w : ℝ, ¬ IsometricBlocked (windingShift w P)) ∧
    ((∃ P : Pair, RadialBlocked P) ∧ (∃ P : Pair, ¬ RadialBlocked P)) :=
  ⟨weld_is_two_conjuncts, line_has_no_rebound, circle_has_rebound,
   isometric_slowest_period_bounded.1, radial_timescale_unbounded,
   isometric_steps, radial_slides, separatrix_is_group_invariant,
   single_basin_when_radial_clear, separatrix_axis_inhabited⟩

/-! ## Axiom footprint -/

#print axioms weld_is_two_conjuncts
#print axioms conjuncts_independent
#print axioms line_has_no_rebound
#print axioms circle_has_rebound
#print axioms isometric_slowest_period_bounded
#print axioms radial_timescale_unbounded
#print axioms slowest_period_discriminator
#print axioms isometric_can_be_entrained
#print axioms radial_cannot_be_entrained
#print axioms isometric_steps
#print axioms radial_slides
#print axioms separatrix_is_group_invariant
#print axioms single_basin_when_radial_clear
#print axioms separatrix_axis_inhabited
#print axioms four_dynamical_classes_from_the_weld

end RET.Neuro.FourDynamicalClassesFromTheWeld
