/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.RegenerationIsRadial — only one of the two registers can carry a regenerative event,
  and which one is forced by its multiplier

A regenerative event is one that amplifies itself: all-or-none, self-sustaining, not undone by the
step that produced it. The closure acts on two coordinates and acts on them differently — it
**scales** the radial and **preserves** the isometric — so the question "which register can host a
regenerative event" has an answer, and it is not a modelling choice.

  radial      multiplier `φ²`, and `φ² > 1`   — expansive
  isometric   multiplier `1`                   — preserved

`OrientationExcludesIdempotence.idempotent_multiplier` says an idempotent action has multiplier `0`
or `1`. So:

  > **the isometric action is idempotent** (`isometric_idempotent`) — applying it twice is applying
  > it once, so it cannot build on itself;
  > **the radial action is not** (`radial_nonidempotent`) — its multiplier exceeds `1`, so it
  > provably cannot be idempotent, and `outward_sq_is_downward` shows it is exactly two outward
  > half-turns composed.

That is the whole content: **regeneration is radial, and the isometric register cannot regenerate
at all.** Not "does not in this model" — cannot, because idempotence is forced by the multiplier.

## The build-up, and why it is multiplicative

Regeneration accumulates by the **carry**. At a modulus `m` the first `m − 1` closures carry nothing and
the `m`-th carries once (`WaveCycleClosure.the_modulus_closures_carry_once`). Among moduli that count
closures, modulus one is the one whose firing on the rungs is derived
(`TheCarryBetweenLevelsHasModulusOneRung.derivedOnRungs_carryFires_iff`), and there every closure carries
one rung. And the
composition is the bridge's, which is `End(X)` under **composition** and non-commutative at ν
(`BinaryTetrahedralUnits.not_commutative`), so a branch's integration is a group **product** of its
synapses' contributions and not a sum. The non-linearity of dendritic integration is the bridge's
composition law, not an added mechanism.

## The coincidence condition is the weld's second conjunct

`PairedSpiralTension.weld_forces_radial_agreement`: a weld forces the two spirals' radial parts to
**coincide**. So a radial (regenerative) event requires the two compartments to be at the same
scale — a coincidence condition on the scale register, sitting alongside the isometric condition
`weld_forces_integer_deck`. Two conjuncts, two registers, and only one of them regenerates.

## Honest scope

F (this module): the two multipliers, the idempotence of the one and the provable non-idempotence
of the other, the composition identity, and the carry quantum re-exported. IDENTIFIED, and stated
in prose only: that the isometric all-or-none event is the sodium spike and the radial regenerative
event is the calcium spike. That identification is not formalized and is not claimed here; what is
claimed is that the two registers differ in exactly the way a regenerative and a non-regenerative
event differ, and that the difference is forced by the multipliers rather than assigned.
-/

import RET.Convergence.CouplingLegsAndAmbientFaces
import RET.Neuro.WaveCycleClosure
import Mathlib.Tactic

namespace RET.Neuro.RegenerationIsRadial

open RET.Convergence.CouplingLegsAndAmbientFaces
  (outwardLeg downwardLeg downward_actsBy outward_sq_is_downward outward_nonidempotent)
open RET.Convergence.OrientationExcludesIdempotence (ActsBy idempotent_multiplier)

/-! ## §1 — the two register actions -/

/-- The **radial** action of one closure: scaling by `φ²`. This is `downwardLeg`, the full turn. -/
noncomputable def radialAction : ℂ → ℂ := downwardLeg

/-- The **isometric** action of one closure: the winding is preserved — multiplier `1`. -/
def isometricAction : ℂ → ℂ := id

theorem isometric_actsBy : ActsBy isometricAction (1 : ℂ) := fun z => (one_mul z).symm

theorem radial_actsBy : ActsBy radialAction ((Real.goldenRatio ^ 2 : ℝ) : ℂ) := downward_actsBy

/-! ## §2 — the isometric register cannot regenerate -/

/-- **REAL — the isometric action is idempotent.** Applying it twice is applying it once, so it
cannot build on itself: there is no accumulation available in this register. -/
theorem isometric_idempotent : isometricAction ∘ isometricAction = isometricAction := rfl

/-- **REAL — an idempotent action has multiplier `0` or `1`.** Re-exported: this is what makes the
classification exhaustive rather than a pair of examples. -/
theorem idempotent_forces_trivial_multiplier {f : ℂ → ℂ} {mu : ℂ}
    (ha : ActsBy f mu) (hi : f ∘ f = f) : mu = 0 ∨ mu = 1 :=
  idempotent_multiplier ha hi

/-! ## §3 — the radial register must regenerate -/

theorem phi_sq_gt_one : (1 : ℝ) < Real.goldenRatio ^ 2 := by
  have h : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio
  nlinarith

/-- **REAL — the radial action is NOT idempotent.** Its multiplier is `φ² > 1`, and an idempotent
action's multiplier is `0` or `1`. So the radial register cannot fail to build on itself: applying
the closure twice is strictly more than applying it once. Regeneration is not a mechanism added to
this register — it is what the register's multiplier already is. -/
theorem radial_nonidempotent : radialAction ∘ radialAction ≠ radialAction := by
  intro hi
  have h := idempotent_multiplier radial_actsBy hi
  have hg := phi_sq_gt_one
  rcases h with h | h
  · have : (Real.goldenRatio ^ 2 : ℝ) = 0 := Complex.ofReal_eq_zero.mp h
    linarith
  · have : (Real.goldenRatio ^ 2 : ℝ) = 1 := by exact_mod_cast h
    linarith

/-- **REAL — the two registers are genuinely different in this respect.** One is idempotent and the
other provably is not, so "which register hosts a regenerative event" is answered by the
multipliers and not by a modelling choice. -/
theorem registers_differ :
    (isometricAction ∘ isometricAction = isometricAction) ∧
    (radialAction ∘ radialAction ≠ radialAction) :=
  ⟨isometric_idempotent, radial_nonidempotent⟩

/-- **REAL — the regenerative event is exactly two outward half-turns.** `outward ∘ outward =
downward`: the radial action is not a primitive but the composition of the outward leg with
itself, which is why `minimal_closing_return` puts the minimal genuine return at `k = 2`. -/
theorem regeneration_is_two_half_turns : outwardLeg ∘ outwardLeg = radialAction :=
  outward_sq_is_downward

/-- **REAL — and the outward leg itself is non-idempotent**, so neither the half nor the full
turn can be a passive face. (*"Regenerative" here is this module's own notion — a self-amplifying
event — and is unrelated to the positional sense of generation decided at
`OnlyTheCascadeGenerates`; the leg is named "outward" rather than "generative" since 2026-09-03.*) -/
theorem outward_also_regenerates : outwardLeg ∘ outwardLeg ≠ outwardLeg := outward_nonidempotent

/-! ## §4 — the build-up quantum -/

open RET.Neuro.WaveCycleClosure (TwoLevel levelStepAt the_modulus_closures_carry_once)

/-- **F (re-exported) — the build-up closes at the modulus.** At a modulus `m`, from a ground lower
level, `m` closures carry exactly one into the upper level and return the lower register to its
ground. -/
theorem buildup_closes_at_the_modulus (m : ℕ) (hm : 0 < m) (T : TwoLevel) (h : T.lo.re = 0) :
    ((levelStepAt (m : ℝ))^[m] T).hi = T.hi + 1 ∧ ((levelStepAt (m : ℝ))^[m] T).lo.re = 0 :=
  the_modulus_closures_carry_once m hm T h

/-- **REAL (re-exported) — integration is a PRODUCT, not a sum.** The bridge is `End(X)` under
composition and the modulation group is non-commutative, so a branch composing its inputs composes
them: the non-linearity of dendritic integration is the composition law, not an added mechanism. -/
theorem integration_is_noncommutative_composition :
    RET.Neuro.BinaryTetrahedralUnits.mul RET.Neuro.BinaryTetrahedralUnits.iU
        RET.Neuro.BinaryTetrahedralUnits.jU
      ≠ RET.Neuro.BinaryTetrahedralUnits.mul RET.Neuro.BinaryTetrahedralUnits.jU
        RET.Neuro.BinaryTetrahedralUnits.iU :=
  RET.Neuro.BinaryTetrahedralUnits.not_commutative

/-! ## §5 — capstone -/

/-- **REAL (assembled) — regeneration is radial, and the isometric register cannot host it.**
(i) The isometric action is idempotent; the radial action provably is not, because its multiplier
`φ²` exceeds `1` while an idempotent's multiplier is `0` or `1`.
(ii) The radial action is exactly two outward half-turns composed, and the outward leg is itself
non-idempotent.
(iii) At a modulus `m`, `m` closures from a ground lower level carry exactly one into the upper level.
(iv) Integration composes rather than adds, and the composition is non-commutative. -/
theorem regeneration_is_radial :
    (isometricAction ∘ isometricAction = isometricAction) ∧
    (radialAction ∘ radialAction ≠ radialAction) ∧
    (∀ {f : ℂ → ℂ} {mu : ℂ}, ActsBy f mu → f ∘ f = f → mu = 0 ∨ mu = 1) ∧
    (outwardLeg ∘ outwardLeg = radialAction) ∧
    (outwardLeg ∘ outwardLeg ≠ outwardLeg) ∧
    (∀ (m : ℕ), 0 < m → ∀ T : TwoLevel, T.lo.re = 0 →
      ((levelStepAt (m : ℝ))^[m] T).hi = T.hi + 1) :=
  ⟨isometric_idempotent, radial_nonidempotent,
   fun ha hi => idempotent_multiplier ha hi,
   regeneration_is_two_half_turns, outward_also_regenerates,
   fun m hm T h => (buildup_closes_at_the_modulus m hm T h).1⟩

/-! ## Axiom footprint -/

#print axioms isometric_idempotent
#print axioms phi_sq_gt_one
#print axioms radial_nonidempotent
#print axioms registers_differ
#print axioms regeneration_is_two_half_turns
#print axioms buildup_closes_at_the_modulus
#print axioms integration_is_noncommutative_composition
#print axioms regeneration_is_radial

end RET.Neuro.RegenerationIsRadial
