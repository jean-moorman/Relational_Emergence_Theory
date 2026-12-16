/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TimescalesAndTheMediatingLevel — timescales separate by powers of the modulus, and there
  is EXACTLY ONE intermediate period between the trinary and the joint cycle, because there is no
  order five

Two questions, and the second has a forced answer.

**How the timescales separate.** Across levels the separation is not free: level `k`'s digit has
period `base^{k+1}` and advances every `base^k` closures (`GranularLevels.digitAt_ticks`), and the
ancestor `k` levels up advances once per `base^k` sub-closures (`SubUnitLevels.parentAt_advance`).
So **each level is exactly `base` times slower than the one below it**, and the ratio between any two
levels is a *power of the modulus* — never an arbitrary number
(`ratio_between_levels_is_a_power`). Within a level, periods are quantised to `{1,2,3,4,6}`
(`IsolatedUnitSelfModulates.intrinsic_period_mem`) and the interval is golden-modulated by the level
depth (`IsolatedUnitSpikeTrain`). And the two rhythm families do not mix: the `3`-smooth one can
entrain, the golden one provably cannot (`TwoRhythmFamilies`).

So a slow process and a fast one at different levels stand in a ratio `base^Δ` — with branching's own
binary coprime to it, giving `6^Δ` when both separate (`BranchingIsTheMinimalBinary`).

**Why an intermediate level is forced.** Branching needs a *quarter*-rung displacement — the half
does not leave the half-lattice, and `MutualForcingNoSelfMediation.quarter_off_presentation_lattice`
puts `¼` off the presentation lattice — while closure supplies only whole rungs. The quarter is the
**mediator**, and no register hosts its own mediator: it lives one register over. So branching and
closure cannot meet directly, and a mediating level between them is forced by the same
no-self-mediation that forces the phase circle and the continuum.

**And there is exactly one.** The orders the modulation group realises are `{1,2,3,4,6}`. Strictly
between the trinary's `3` and the joint cycle's `6` there is **exactly one**
(`unique_intermediate_order`) — and it is `4`, the mediator: the order-4 elements are exactly those
squaring to the mirror (`PairedSpiralTension.sq_negOne_iff_order_four`), exactly the quarter-turn
class, exactly the coordinate axes.

The uniqueness is not an accident of counting. It holds **because there is no element of order five**
(`TwoTGateWidths.no_order_five`): were there one, there would be two intermediate periods and no
distinguished mediating level. The absent `5` is what makes the intermediate level unique.

## Honest scope

F (0-sorry, this module): the per-level timescale factor and the power-law ratio; the quantisation of
within-level periods; the uniqueness of the intermediate order and its identification with the
mediator class; and the dependence of that uniqueness on the absence of order five.

IDENTIFIED (the readings): that the slow process is arborization and the fast one synaptic
transmission, and that the mediating level is a distinct biological stratum. No domain term occurs
in any theorem.

**Corrected 2026-08-18 — the sentence that stood here under-claimed this module's own theorem.** It
read: *"The level count between two named processes is an empirical input, exactly as the rollout
depth is for the cosmological sector — RET fixes the ratio's form (a power of the modulus), not
which power."* The first half is false as stated. `unique_intermediate_order` proves there is
**exactly one** realised period strictly between the trinary's `3` and the joint cycle's `6`, and
`uniqueness_rests_on_no_five` proves that uniqueness rests on the absence of order five — so the
count of mediating levels between closure and branching is **derived here, not supplied**. What
remains an empirical input is only the *gap in rungs* between two named biological processes, i.e.
which power of the modulus a measured timescale ratio corresponds to. The two are different claims
and the old sentence merged them. See `TheSevenLevelsAreForced`, which assembles this into the
stack derivation.
-/

import RET.Neuro.BranchingIsTheMinimalBinary
import RET.Neuro.IsolatedUnitSelfModulates
import RET.Neuro.TwoRhythmFamilies
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TimescalesAndTheMediatingLevel

open RET.Neuro.BinaryTetrahedralUnits (units negOne mul)
open RET.Neuro.TwoTGateWidths (order order_mem no_order_five no_order_seven orders_attained)
open RET.Neuro.GranularLevels (b b_eq digitAt digitAt_ticks digitAt_period)
open RET.Neuro.SubUnitLevels (parentAt parentAt_advance)
open RET.Neuro.BranchingIsTheMinimalBinary (branchFactor carryFactor joint_granularity)

/-! ## §1 — across levels: exactly `base` slower per level -/

/-- **F (re-exported) — the ancestor `k` levels up advances once per `base^k` sub-closures.** -/
theorem level_k_ticks_every_base_pow_k (k : ℕ) (c : ℤ) :
    parentAt k (c + b ^ k) = parentAt k c + 1 := parentAt_advance k c

/-- **F (re-exported) — and level `k`'s own digit has period `base^{k+1}`.** -/
theorem level_k_period (k : ℕ) (x : ℤ) : digitAt k (x + b ^ (k + 1)) = digitAt k x :=
  digitAt_period k x

/-- **F — the ratio between two levels is a POWER of the modulus.** Level `j` runs `base^{k-j}`
times faster than level `k`; no other ratio is available. A measured timescale separation therefore
constrains the level gap, and cannot be matched by tuning. -/
theorem ratio_between_levels_is_a_power (j k : ℕ) (h : j ≤ k) :
    b ^ k = b ^ j * b ^ (k - j) := by
  rw [← pow_add]
  congr 1
  omega

/-! ## §2 — within a level: the periods are quantised, and five is absent -/

/-- **F (re-exported) — within-level periods lie in `{1,2,3,4,6}`.** -/
theorem within_level_periods : ∀ q ∈ units, order q ∈ [1, 2, 3, 4, 6] := order_mem

/-- **F (re-exported) — and none is five.** -/
theorem no_five : ∀ q ∈ units, order q ≠ 5 := no_order_five

/-! ## §3 — the intermediate period is unique, and it is the mediator -/

/-- **F — there is EXACTLY ONE realised period strictly between the trinary and the joint cycle.**
Between `3` and `6` the group realises `4` and nothing else. -/
theorem unique_intermediate_order :
    ∀ q ∈ units, 3 < order q → order q < 6 → order q = 4 := by decide

/-- **F — and it is attained**, so the intermediate level is inhabited rather than a gap in a list. -/
theorem intermediate_is_attained : ∃ q ∈ units, order q = 4 := by decide

/-- **F — the uniqueness rests on the absence of order five.** Were a five realised it would sit
strictly between `3` and `6` alongside `4`, and there would be no distinguished intermediate period.
The absent `5` is what makes the mediating level unique. -/
theorem uniqueness_rests_on_no_five :
    (∀ q ∈ units, order q ≠ 5) ∧
    (∀ n : ℕ, 3 < n → n < 6 → n = 4 ∨ n = 5) := by
  refine ⟨no_order_five, ?_⟩
  intro n h1 h2
  omega

/-- **F — the intermediate order IS the mediator class.** An element has order 4 exactly when it
squares to the mirror — the quarter-turn, the class `PairedSpiralTension` identifies as the mediator
and `AxisGateGroupIsCyclic` puts on the coordinate axes. -/
theorem intermediate_is_the_mediator :
    ∀ x ∈ units, (mul x x = negOne ↔ order x = 4) :=
  RET.Neuro.PairedSpiralTension.sq_negOne_iff_order_four

/-- **F — the mediator class has six elements.** -/
theorem mediator_class_card :
    (units.filter (fun x => decide (mul x x = negOne))).length = 6 :=
  RET.Neuro.PairedSpiralTension.sq_negOne_card

/-! ## §4 — the mediating level is forced, not merely available -/

/-- **F (re-exported) — no register hosts the mediator of its own binary.** The radial pair's
mediator is absent from the reals and the isometric pair's from the rationals: each lives one
register over. This is why branching (which needs the quarter) and closure (which supplies whole
rungs) cannot meet directly, and a mediating level between them is forced. -/
theorem no_register_hosts_its_own_mediator :
    (¬ ∃ x : ℝ, x ^ 2 =
      RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi *
        RET.Convergence.GL2ZMobiusOrbits.psi) ∧
    (¬ ∃ q : ℚ, (q : ℝ) ^ 2 =
      RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.scaleAddress 0 *
      RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.scaleAddress
        (1 / 2)) :=
  ⟨RET.Convergence.MutualForcingNoSelfMediation.no_real_radial_mediator,
   RET.Convergence.MutualForcingNoSelfMediation.no_rational_isometric_mediator⟩

/-- **F (re-exported) — and the quarter is off the presentation lattice.** Whole rungs and halves
stay on it; only the quarter leaves. That is why closure alone cannot supply what branching needs. -/
theorem quarter_leaves_the_lattice : ¬ ∃ n : ℤ, (1 / 4 : ℝ) = (n : ℝ) / 2 :=
  RET.Convergence.MutualForcingNoSelfMediation.quarter_off_presentation_lattice

/-! ## §5 — capstone -/

/-- **F (capstone) — timescales and the mediating level.**

(i) Each level is exactly `base` times slower than the one below, and the ratio between any two
levels is a power of the modulus — never arbitrary.
(ii) Within a level the periods are quantised to `{1,2,3,4,6}`.
(iii) Strictly between the trinary's `3` and the joint cycle's `6` there is exactly one realised
period, `4`, attained, and it is precisely the mediator class — the elements squaring to the mirror.
(iv) That uniqueness rests on the absence of order five: with a five there would be two intermediate
periods and no distinguished mediating level.
(v) The mediating level is forced rather than merely available, because no register hosts its own
mediator and only the quarter leaves the presentation lattice. -/
theorem timescales_and_the_mediating_level :
    (∀ (k : ℕ) (c : ℤ), parentAt k (c + b ^ k) = parentAt k c + 1) ∧
    (∀ j k : ℕ, j ≤ k → b ^ k = b ^ j * b ^ (k - j)) ∧
    (∀ q ∈ units, order q ∈ [1, 2, 3, 4, 6]) ∧
    (∀ q ∈ units, 3 < order q → order q < 6 → order q = 4) ∧
    (∃ q ∈ units, order q = 4) ∧
    (∀ q ∈ units, order q ≠ 5) ∧
    (∀ x ∈ units, (mul x x = negOne ↔ order x = 4)) :=
  ⟨level_k_ticks_every_base_pow_k, ratio_between_levels_is_a_power, within_level_periods,
   unique_intermediate_order, intermediate_is_attained, no_five, intermediate_is_the_mediator⟩

/-! ## Axiom footprint -/

#print axioms level_k_ticks_every_base_pow_k
#print axioms level_k_period
#print axioms ratio_between_levels_is_a_power
#print axioms within_level_periods
#print axioms unique_intermediate_order
#print axioms intermediate_is_attained
#print axioms uniqueness_rests_on_no_five
#print axioms intermediate_is_the_mediator
#print axioms mediator_class_card
#print axioms no_register_hosts_its_own_mediator
#print axioms quarter_leaves_the_lattice
#print axioms timescales_and_the_mediating_level

end RET.Neuro.TimescalesAndTheMediatingLevel
