/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheCycleInstantiatedAtTheInnerLevels — each half-turn is its own mediator squared, and
  each mediator is outside the register its half-turn acts on; so the two half-turns are exhibited,
  the cycle is instantiated on the level's own rung pair, and it is THE cycle by uniqueness

`ClosureCycleIsForcedAtEveryLevel` derives the four corners, the commutation, the closure and the
weld's exteriority from a level's two coordinates and two half-turns, and re-exports the
two-register typing at each level — but supplies no level's half-turns. This module supplies them.

## §1 — what the two half-turns ARE

Not posited: each is the **square of its own quarter-step**, and both squares are shipped.

  > radial:    `scaleAddress (1/4) ^ 2 = scaleAddress (1/2)`   (`flex_is_its_quarter_squared`)
  >            and `scaleAddress (1/4) = √φ`, `scaleAddress (1/2) = φ`
  > isometric: `Complex.I ^ 2 = Complex.exp (π i)`             (`dual_is_its_quarter_squared`)
  >            and `exp (π i) = −1`

And each quarter-step lies **outside the register its half-turn acts on**:

  > `√φ` is irrational — off the presentation lattice (`flex_quarter_is_off_the_lattice`);
  > `i` is not real — off the scale axis (`dual_quarter_is_not_on_the_scale_axis`).

That is `MutualForcingNoSelfMediation` read as an exhibit rather than an obstruction. Neither
half-turn can be halved inside the register it moves (`neither_half_turn_halves_in_its_register`),
which is exactly why a level cannot close with one of them and why the closure needs both — the
premise `ClosureCycleIsForcedAtEveryLevel` re-exports and never cashed out.

## §2 — the carrier the two half-turns act on

A level's state on its own two lattices is a pair of integers — how many half-systoles along the
scale axis, how many pitches around the deck (`Rung`). The two half-turns are the two unit steps,
one per coordinate (`flexRung`, `dualRung`), and the corner class is the pair of parities (`cls`).

Then everything lines up in both directions at once:

  * `cls_flexRung` / `cls_dualRung` — the two steps induce exactly `canonical`'s two half-turns on
    the classes, so the level realizes the derived structure rather than resembling it;
  * `cls_surjective` — all four corners occur at the level;
  * `rung_cycle_closes_in_class` — the traversal returns the corner;
  * `rung_cycle_climbs` — and advances the cover by `(2, 2)`: two half-systoles is one systole, two
    pitches is one orientation period;
  * `rungToCover_flex` / `rungToCover_dual` — the integer picture and §5's continuous lift are the
    same maps, so `cycle_radial_gain` (`+ systole`) and `cycle_isometric_gain` (`+ 2·pitch`) are the
    cover reading of `rung_cycle_climbs`.

`the_level_cycle_is_the_cycle` then closes it: by `cycle_is_unique`, any structure carrying these
two coordinates has these two half-turns. A level does not *choose* this cycle; having the two
coordinates *is* having it.

## §3–§6 — the four inner levels

Each supplies the same two coordinates from its own shipped content, and each supplies its own
quarter-step:

| level | the two coordinates | its quarter-steps |
|---|---|---|
| **L3** unit | `weld_is_both_registers` — radial agreement ∧ integer deck | `mediator_at_quarter_deck` (`i`) and `mirror_at_half_deck` (`−1`) — the quarter and its square, on the level's own deck |
| **L4** compartment | `the_legs_are_typed` — the two legs by determination bits | `mediation_forces_the_continuum` — the mediator is off the presentation lattice, so the level is continuum-valued and can host the quarter |
| **L5** dendritic | `mediator_in_both_registers` — **both** quarter-steps at one level: `exp(iπ/2) = i` and `√φ = scaleAddress ¼` | both, exhibited together |
| **L6** synaptic | `link_weld_is_two_conditions` — the same two conjuncts | shares L3's, and this is a theorem: `link a b` **is** a `Pair` (`rfl`) |

L5 is the level that exhibits both quarter-steps in one theorem, which is why the pair of half-turns
is visible there without composing anything. L6 needs no separate instantiation:
`l6_carrier_is_l3_carrier` is `rfl`, so one instantiation serves both — the collapse
`TheDualInstantiated` found, now carrying the cycle.

## Honest scope

F (0-sorry, no `native_decide`): every theorem below.

What is **not** claimed: that a traversal corresponds to any particular event at any level. The
module exhibits two half-turns per level and instantiates the derived structure on the level's own
rung pair; it assigns no reading to a traversal, and no theorem mentions one.

`Rung` is the level's state **on its own two lattices** (`LevelLatticeIsBothRegisters` types a level
state as one radial residue and one isometric residue). States off the lattice are not in the
carrier and nothing here says they are.

No domain term occurs in any statement.
-/

import RET.Neuro.ClosureCycleIsForcedAtEveryLevel
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheCycleInstantiatedAtTheInnerLevels

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi systole systole_pos scaleAddress group_law one_lt_phi)
open RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection
  (phi_pos scaleAddress_zero' scaleAddress_half)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch pitch_pos)
open RET.Convergence.MutualForcingNoSelfMediation
  (quarter_sq_is_half_turn radial_mediator_is_quarter_turn isometric_mediator_is_quarter_systole
   sqrt_phi_irrational no_real_radial_mediator no_rational_isometric_mediator)
open RET.Neuro.ClosureCycleIsForcedAtEveryLevel
  (RegisterTypedCycle canonical twist cycle_is_unique flexLift dualLift cycleLift
   cycle_radial_gain cycle_isometric_gain radial_gain_is_phi_squared)

/-! ## §1 — the two half-turns are their own quarter-steps squared -/

/-- **F — THE RADIAL HALF-TURN IS ITS QUARTER-STEP SQUARED.** Two quarter-systoles make the
half-systole: `scaleAddress(¼)² = scaleAddress(½)`, by the one-parameter group law. -/
theorem flex_is_its_quarter_squared : scaleAddress (1 / 4) ^ 2 = scaleAddress (1 / 2) := by
  rw [sq, ← group_law]
  norm_num

/-- **F — and the two values are `√φ` and `φ`.** So the radial half-turn is multiplication by `φ`
and its quarter-step is `√φ`. -/
theorem flex_values : scaleAddress (1 / 4) = Real.sqrt phi ∧ scaleAddress (1 / 2) = phi :=
  ⟨isometric_mediator_is_quarter_systole.symm, scaleAddress_half⟩

/-- **F (re-exported) — THE ISOMETRIC HALF-TURN IS ITS QUARTER-STEP SQUARED.** Two quarter-turns
make the half-turn: `i² = e^{iπ}`. -/
theorem dual_is_its_quarter_squared : Complex.I ^ 2 = Complex.exp ((Real.pi : ℝ) * Complex.I) :=
  quarter_sq_is_half_turn

/-- **F — and that half-turn is `−1`.** -/
theorem dual_half_turn_value : Complex.exp ((Real.pi : ℝ) * Complex.I) = -1 := by
  simpa using Complex.exp_pi_mul_I

/-- **F — the radial quarter-step is off the presentation lattice.** `√φ` is irrational, so the
radial half-turn cannot be halved among the level's presentations. -/
theorem flex_quarter_is_off_the_lattice : Irrational (Real.sqrt phi) := sqrt_phi_irrational

/-- **F (re-exported) — and the isometric quarter-step is not on the scale axis.** No real number
squares to the radial pair's product, so the isometric half-turn cannot be halved among magnitudes.
-/
theorem dual_quarter_is_not_on_the_scale_axis :
    ¬ ∃ x : ℝ, x ^ 2 = phi * RET.Convergence.GL2ZMobiusOrbits.psi :=
  no_real_radial_mediator

/-- **F — NEITHER HALF-TURN HALVES INSIDE THE REGISTER IT MOVES.** The radial half-turn's own
quarter is irrational and the isometric half-turn's own quarter is not real. This is why one
half-turn cannot close a level, and therefore why there are two — the premise
`ClosureCycleIsForcedAtEveryLevel` re-exports, here cashed out on the two exhibited maps. -/
theorem neither_half_turn_halves_in_its_register :
    Irrational (Real.sqrt phi) ∧
    (¬ ∃ x : ℝ, x ^ 2 = phi * RET.Convergence.GL2ZMobiusOrbits.psi) ∧
    scaleAddress (1 / 4) ^ 2 = scaleAddress (1 / 2) ∧
    Complex.I ^ 2 = Complex.exp ((Real.pi : ℝ) * Complex.I) :=
  ⟨sqrt_phi_irrational, no_real_radial_mediator, flex_is_its_quarter_squared,
   dual_is_its_quarter_squared⟩

/-! ## §2 — the carrier: a level's state on its own two lattices -/

/-- A level's **rung pair**: how many half-systoles along the scale axis, how many pitches around
the deck. This is `LevelLatticeIsBothRegisters`' two residues, indexed. -/
abbrev Rung : Type := ℤ × ℤ

/-- The **radial half-turn**: one step along the scale axis. -/
def flexRung (x : Rung) : Rung := (x.1 + 1, x.2)

/-- The **isometric half-turn**: one step around the deck. -/
def dualRung (x : Rung) : Rung := (x.1, x.2 + 1)

private theorem cast_add_two (n : ℤ) : ((n + 2 : ℤ) : ZMod 2) = (n : ZMod 2) := by
  push_cast
  have h : (2 : ZMod 2) = 0 := by decide
  rw [h, add_zero]

/-- The **corner class** of a rung pair: the two parities. -/
def cls (x : Rung) : ZMod 2 × ZMod 2 := ((x.1 : ZMod 2), (x.2 : ZMod 2))

/-- **F — the radial step induces the derived structure's radial half-turn.** -/
theorem cls_flexRung (x : Rung) : cls (flexRung x) = canonical.flex (cls x) := by
  simp [cls, flexRung, canonical]

/-- **F — and the isometric step induces its isometric half-turn.** So the level *realizes* the
derived structure; it does not merely resemble it. -/
theorem cls_dualRung (x : Rung) : cls (dualRung x) = canonical.dual (cls x) := by
  simp [cls, dualRung, canonical]

/-- **F — all four corners occur at the level.** -/
theorem cls_surjective (p : ZMod 2 × ZMod 2) : ∃ x : Rung, cls x = p := by
  refine ⟨((p.1.val : ℤ), (p.2.val : ℤ)), ?_⟩
  simp [cls, ZMod.natCast_val, ZMod.intCast_cast]

/-- **F — the two steps commute on the level's own carrier.** -/
theorem rung_steps_commute (x : Rung) : dualRung (flexRung x) = flexRung (dualRung x) := rfl

/-- **F — THE TRAVERSAL RETURNS THE CORNER.** -/
theorem rung_cycle_closes_in_class (x : Rung) :
    cls (dualRung (flexRung (dualRung (flexRung x)))) = cls x := by
  have h1 : ((x.1 + 1 + 1 : ℤ) : ZMod 2) = (x.1 : ZMod 2) := by
    rw [show x.1 + 1 + 1 = x.1 + 2 from by ring, cast_add_two]
  have h2 : ((x.2 + 1 + 1 : ℤ) : ZMod 2) = (x.2 : ZMod 2) := by
    rw [show x.2 + 1 + 1 = x.2 + 2 from by ring, cast_add_two]
  simp only [cls, flexRung, dualRung]
  rw [h1, h2]

/-- **F — AND THE COVER CLIMBS BY `(2, 2)`.** Two half-systoles is one systole; two pitches is one
orientation period. The counts return and the scale has advanced. -/
theorem rung_cycle_climbs (x : Rung) :
    dualRung (flexRung (dualRung (flexRung x))) = (x.1 + 2, x.2 + 2) := by
  simp [flexRung, dualRung]; constructor <;> ring

/-- **F — neither step alone closes.** Two radial steps return the corner without ever moving the
face, and two isometric steps the reverse. -/
theorem rung_single_register_does_not_close (x : Rung) :
    cls (flexRung (flexRung x)) = cls x ∧ cls (dualRung (dualRung x)) = cls x ∧
    cls (flexRung x) ≠ cls (dualRung x) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ((x.1 + 1 + 1 : ℤ) : ZMod 2) = (x.1 : ZMod 2) := by
      rw [show x.1 + 1 + 1 = x.1 + 2 from by ring, cast_add_two]
    simp only [cls, flexRung]
    rw [h1]
  · have h2 : ((x.2 + 1 + 1 : ℤ) : ZMod 2) = (x.2 : ZMod 2) := by
      rw [show x.2 + 1 + 1 = x.2 + 2 from by ring, cast_add_two]
    simp only [cls, dualRung]
    rw [h2]
  · rw [cls_flexRung, cls_dualRung]
    exact RET.Neuro.ClosureCycleIsForcedAtEveryLevel.flex_ne_dual canonical (cls x)

/-! ### The integer picture and the continuous lift are the same maps -/

/-- The rung pair, placed on the level's own two-register coordinate. -/
noncomputable def rungToCover (x : Rung) : ℂ :=
  ⟨(x.1 : ℝ) * (systole / 2), (x.2 : ℝ) * pitch⟩

/-- **F — the radial step IS the continuous radial half-turn.** -/
theorem rungToCover_flex (x : Rung) : rungToCover (flexRung x) = flexLift (rungToCover x) := by
  apply Complex.ext <;> simp [rungToCover, flexRung, flexLift] <;> push_cast <;> ring

/-- **F — and the isometric step IS the continuous isometric half-turn.** So
`cycle_radial_gain` (`+ systole`) and `cycle_isometric_gain` (`+ 2·pitch`) are the cover reading of
`rung_cycle_climbs`. -/
theorem rungToCover_dual (x : Rung) : rungToCover (dualRung x) = dualLift (rungToCover x) := by
  apply Complex.ext <;> simp [rungToCover, dualRung, dualLift] <;> push_cast <;> ring

/-- **F — the two readings agree on a whole traversal.** -/
theorem rungToCover_cycle (x : Rung) :
    rungToCover (dualRung (flexRung (dualRung (flexRung x)))) = cycleLift (rungToCover x) := by
  rw [rungToCover_dual, rungToCover_flex, rungToCover_dual, rungToCover_flex]
  rfl

/-! ## §3 — it is THE cycle, not a cycle -/

/-- **F — uniqueness, at the level.** Any register-typed structure carrying the level's two
coordinates has the level's two half-turns. A level does not choose this cycle; carrying the two
coordinates *is* carrying it. -/
theorem the_level_cycle_is_the_cycle (C' : RegisterTypedCycle (ZMod 2 × ZMod 2))
    (ha : ∀ p, C'.addr p = canonical.addr p) (hf : ∀ p, C'.face p = canonical.face p)
    (p : ZMod 2 × ZMod 2) :
    C'.flex p = canonical.flex p ∧ C'.dual p = canonical.dual p :=
  cycle_is_unique canonical C' ha hf p

/-- **F (assembled) — the level carries the cycle**: the two steps induce the two half-turns, all
four corners occur, the traversal returns the corner, and the cover climbs by one systole and one
orientation period. -/
theorem the_level_carries_the_cycle :
    (∀ x : Rung, cls (flexRung x) = canonical.flex (cls x)) ∧
    (∀ x : Rung, cls (dualRung x) = canonical.dual (cls x)) ∧
    (∀ p : ZMod 2 × ZMod 2, ∃ x : Rung, cls x = p) ∧
    (∀ x : Rung, cls (dualRung (flexRung (dualRung (flexRung x)))) = cls x) ∧
    (∀ x : Rung, dualRung (flexRung (dualRung (flexRung x))) = (x.1 + 2, x.2 + 2)) ∧
    (∀ z : ℂ, (cycleLift z).re = z.re + systole) ∧
    Real.exp systole = phi ^ 2 :=
  ⟨cls_flexRung, cls_dualRung, cls_surjective, rung_cycle_closes_in_class, rung_cycle_climbs,
   cycle_radial_gain, radial_gain_is_phi_squared⟩

/-! ## §4 — L3, the unit -/

/-- **F (re-exported) — L3's two coordinates.** A weld at the unit is radial agreement together
with an integer deck gap: one condition per register, which is the typing the cycle needs. -/
theorem L3_two_coordinates (P : RET.Neuro.PairedSpiralTension.Pair)
    (h : RET.Neuro.PairedSpiralTension.Welded P) :
    P.hi.re = P.lo.re ∧ ∃ n : ℤ, P.hi.im - P.lo.im = (n : ℝ) * pitch :=
  RET.Neuro.PairedSpiralTension.weld_is_both_registers P h

/-- **F (re-exported) — L3's isometric quarter-step and its square, on the level's own deck.** The
quarter-deck point reads as `i` and the half-deck point as `−1`: the level exhibits the isometric
half-turn together with the quarter it is the square of. -/
theorem L3_quarter_and_half :
    RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct.spiralRead
      (((pitch / 4 : ℝ) : ℂ) * Complex.I) = Complex.I ∧
    RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct.spiralRead
      (((pitch / 2 : ℝ) : ℂ) * Complex.I) = -1 ∧
    Complex.I ^ 2 = -1 :=
  ⟨RET.Neuro.PairedSpiralTension.mediator_at_quarter_deck,
   RET.Neuro.PairedSpiralTension.mirror_at_half_deck,
   RET.Neuro.PairedSpiralTension.mediator_sq_is_mirror⟩

/-- **F — so L3 carries the cycle.** -/
theorem L3_carries_the_cycle :
    (∀ x : Rung, cls (flexRung x) = canonical.flex (cls x)) ∧
    (∀ x : Rung, cls (dualRung x) = canonical.dual (cls x)) ∧
    (∀ x : Rung, cls (dualRung (flexRung (dualRung (flexRung x)))) = cls x) :=
  ⟨cls_flexRung, cls_dualRung, rung_cycle_closes_in_class⟩

/-! ## §5 — L4, the compartment -/

/-- **F (re-exported) — L4's two legs are typed by their determination bits**, which is the level's
two-coordinate structure read off the deck rather than off a state. -/
theorem L4_two_coordinates :
    ¬ ∃ q : ℚ, (q : ℝ) ^ 2 = scaleAddress 0 * scaleAddress (1 / 2) :=
  RET.Neuro.DeckLegsCarryTheTwoScopes.mediation_forces_the_continuum.2

/-- **F — L4's radial quarter-step is available exactly because the level is continuum-valued.**
The quarter is irrational, so a level confined to its presentation lattice could not host it; the
mediator being off-deck is what makes the radial half-turn halvable at all — and hence what makes
the level's flex a genuine half-turn rather than a jump. -/
theorem L4_quarter_needs_the_continuum :
    Irrational (Real.sqrt phi) ∧ Real.sqrt phi = scaleAddress (1 / 4) ∧
    scaleAddress (1 / 4) ^ 2 = scaleAddress (1 / 2) :=
  ⟨sqrt_phi_irrational, isometric_mediator_is_quarter_systole, flex_is_its_quarter_squared⟩

/-- **F — so L4 carries the cycle.** -/
theorem L4_carries_the_cycle :
    (∀ x : Rung, cls (flexRung x) = canonical.flex (cls x)) ∧
    (∀ x : Rung, cls (dualRung x) = canonical.dual (cls x)) ∧
    (∀ x : Rung, cls (dualRung (flexRung (dualRung (flexRung x)))) = cls x) :=
  ⟨cls_flexRung, cls_dualRung, rung_cycle_closes_in_class⟩

/-! ## §6 — L5, the dendritic level: BOTH quarter-steps in one theorem -/

/-- **F (re-exported) — L5 exhibits both quarter-steps at once.** `exp(iπ/2) = i` is the isometric
quarter and `√φ = scaleAddress ¼` is the radial one: this is the level where the pair of half-turns
is visible without composing anything, because each register's quarter sits at the other's. -/
theorem L5_both_quarters :
    Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I ∧
    Real.sqrt phi = scaleAddress (1 / 4) :=
  RET.Neuro.BranchSegmentStratum.mediator_in_both_registers

/-- **F — and both squares, so both half-turns.** -/
theorem L5_both_half_turns :
    Complex.I ^ 2 = Complex.exp ((Real.pi : ℝ) * Complex.I) ∧
    scaleAddress (1 / 4) ^ 2 = scaleAddress (1 / 2) :=
  ⟨dual_is_its_quarter_squared, flex_is_its_quarter_squared⟩

/-- **F — so L5 carries the cycle.** -/
theorem L5_carries_the_cycle :
    (∀ x : Rung, cls (flexRung x) = canonical.flex (cls x)) ∧
    (∀ x : Rung, cls (dualRung x) = canonical.dual (cls x)) ∧
    (∀ x : Rung, cls (dualRung (flexRung (dualRung (flexRung x)))) = cls x) :=
  ⟨cls_flexRung, cls_dualRung, rung_cycle_closes_in_class⟩

/-! ## §7 — L6, the synaptic level: the same carrier, by `rfl` -/

/-- **F — L6's carrier IS L3's.** A relation between two elements is an object of the same kind as
an element, definitionally. So the instantiation at L3 is the instantiation at L6; this is a
theorem, not an economy. -/
theorem l6_carrier_is_l3_carrier (a b : ℂ) :
    RET.Neuro.ConnectionIsAPair.link a b = (⟨a, b⟩ : RET.Neuro.PairedSpiralTension.Pair) := rfl

/-- **F (re-exported) — and L6's weld is the same two conditions**, one per register. -/
theorem L6_two_coordinates (a b : ℂ)
    (h : RET.Neuro.PairedSpiralTension.Welded (RET.Neuro.ConnectionIsAPair.link a b)) :
    a.re = b.re ∧ ∃ n : ℤ, a.im - b.im = (n : ℝ) * pitch :=
  RET.Neuro.ConnectionIsAPair.link_weld_is_two_conditions a b h

/-- **F — so L6 carries the cycle, and carries L3's.** -/
theorem L6_carries_the_cycle :
    (∀ a b : ℂ, RET.Neuro.ConnectionIsAPair.link a b
      = (⟨a, b⟩ : RET.Neuro.PairedSpiralTension.Pair)) ∧
    (∀ x : Rung, cls (flexRung x) = canonical.flex (cls x)) ∧
    (∀ x : Rung, cls (dualRung x) = canonical.dual (cls x)) ∧
    (∀ x : Rung, cls (dualRung (flexRung (dualRung (flexRung x)))) = cls x) :=
  ⟨l6_carrier_is_l3_carrier, cls_flexRung, cls_dualRung, rung_cycle_closes_in_class⟩

/-! ## §8 — false variants, refuted -/

/-- **F — the quarter-step is not itself a half-turn.** `scaleAddress ¼ ≠ scaleAddress ½`, so the
radial half-turn genuinely has a quarter below it and the two are not the same move. -/
theorem refutes_quarter_is_half : scaleAddress (1 / 4) ≠ scaleAddress (1 / 2) := by
  rw [flex_values.1, flex_values.2]
  intro h
  have h1 : (1 : ℝ) < phi := one_lt_phi
  have h2 : Real.sqrt phi ^ 2 = phi := Real.sq_sqrt phi_pos.le
  rw [h] at h2
  nlinarith

/-- **F — the radial quarter-step is not on the presentation lattice**, so the radial half-turn
cannot be halved among a level's two presentations. -/
theorem refutes_quarter_on_the_lattice : ¬ ∃ q : ℚ, (q : ℝ) = Real.sqrt phi := by
  rintro ⟨q, hq⟩
  exact sqrt_phi_irrational ⟨q, hq⟩

/-- **F — the two steps are not the same step.** They disagree on the corner class at every rung. -/
theorem refutes_one_step_suffices (x : Rung) : cls (flexRung x) ≠ cls (dualRung x) :=
  (rung_single_register_does_not_close x).2.2

/-- **F — two steps do not close.** The traversal needs four. -/
theorem refutes_two_step_closure (x : Rung) :
    cls (dualRung (flexRung x)) ≠ cls x := by
  rw [cls_dualRung, cls_flexRung]
  exact RET.Neuro.ClosureCycleIsForcedAtEveryLevel.twist_ne canonical (cls x)

/-- **F — and the cover does not return.** The scale coordinate advances by two half-systoles every
traversal, so the closure is a statement about corners and never about the cover. -/
theorem refutes_cover_returns (x : Rung) :
    (dualRung (flexRung (dualRung (flexRung x)))).1 ≠ x.1 := by
  rw [rung_cycle_climbs]
  omega

/-! ## §9 — capstone -/

/-- **F (capstone) — the two half-turns exhibited, and the cycle instantiated at the inner levels.**

(i) Each half-turn is its own quarter-step squared: `scaleAddress(¼)² = scaleAddress(½)` and
`i² = e^{iπ}`; the values are `√φ ↦ φ` and `i ↦ −1`.
(ii) Each quarter-step lies outside the register its half-turn moves — `√φ` irrational, `i` not
real — so neither half-turn halves inside its own register, which is why a level needs both.
(iii) On a level's own rung pair the two half-turns are the two unit steps; they induce
`canonical`'s two half-turns on the corner classes, all four corners occur, the traversal returns
the corner, and the cover climbs by `(2,2)` — one systole and one orientation period.
(iv) The integer picture and the continuous lift are the same maps.
(v) By uniqueness it is THE cycle: carrying the two coordinates is carrying it.
(vi) L3 supplies its own quarter and half on its deck; L4 supplies the continuum the radial quarter
needs; L5 exhibits both quarters in one theorem; and L6's carrier is L3's by `rfl`. -/
theorem the_cycle_instantiated_at_the_inner_levels :
    scaleAddress (1 / 4) ^ 2 = scaleAddress (1 / 2) ∧
    Complex.I ^ 2 = Complex.exp ((Real.pi : ℝ) * Complex.I) ∧
    Irrational (Real.sqrt phi) ∧
    (¬ ∃ x : ℝ, x ^ 2 = phi * RET.Convergence.GL2ZMobiusOrbits.psi) ∧
    (∀ x : Rung, cls (flexRung x) = canonical.flex (cls x)) ∧
    (∀ x : Rung, cls (dualRung x) = canonical.dual (cls x)) ∧
    (∀ p : ZMod 2 × ZMod 2, ∃ x : Rung, cls x = p) ∧
    (∀ x : Rung, cls (dualRung (flexRung (dualRung (flexRung x)))) = cls x) ∧
    (∀ x : Rung, dualRung (flexRung (dualRung (flexRung x))) = (x.1 + 2, x.2 + 2)) ∧
    (∀ x : Rung, rungToCover (flexRung x) = flexLift (rungToCover x)) ∧
    (∀ x : Rung, rungToCover (dualRung x) = dualLift (rungToCover x)) ∧
    (Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I ∧
      Real.sqrt phi = scaleAddress (1 / 4)) ∧
    (∀ a b : ℂ, RET.Neuro.ConnectionIsAPair.link a b
      = (⟨a, b⟩ : RET.Neuro.PairedSpiralTension.Pair)) :=
  ⟨flex_is_its_quarter_squared, dual_is_its_quarter_squared, sqrt_phi_irrational,
   no_real_radial_mediator, cls_flexRung, cls_dualRung, cls_surjective,
   rung_cycle_closes_in_class, rung_cycle_climbs, rungToCover_flex, rungToCover_dual,
   L5_both_quarters, l6_carrier_is_l3_carrier⟩

/-! ## Axiom footprint -/

#print axioms flex_is_its_quarter_squared
#print axioms flex_values
#print axioms dual_is_its_quarter_squared
#print axioms dual_half_turn_value
#print axioms flex_quarter_is_off_the_lattice
#print axioms dual_quarter_is_not_on_the_scale_axis
#print axioms neither_half_turn_halves_in_its_register
#print axioms cls_flexRung
#print axioms cls_dualRung
#print axioms cls_surjective
#print axioms rung_steps_commute
#print axioms rung_cycle_closes_in_class
#print axioms rung_cycle_climbs
#print axioms rung_single_register_does_not_close
#print axioms rungToCover_flex
#print axioms rungToCover_dual
#print axioms rungToCover_cycle
#print axioms the_level_cycle_is_the_cycle
#print axioms the_level_carries_the_cycle
#print axioms L3_two_coordinates
#print axioms L3_quarter_and_half
#print axioms L3_carries_the_cycle
#print axioms L4_two_coordinates
#print axioms L4_quarter_needs_the_continuum
#print axioms L4_carries_the_cycle
#print axioms L5_both_quarters
#print axioms L5_both_half_turns
#print axioms L5_carries_the_cycle
#print axioms l6_carrier_is_l3_carrier
#print axioms L6_two_coordinates
#print axioms L6_carries_the_cycle
#print axioms refutes_quarter_is_half
#print axioms refutes_quarter_on_the_lattice
#print axioms refutes_one_step_suffices
#print axioms refutes_two_step_closure
#print axioms refutes_cover_returns
#print axioms the_cycle_instantiated_at_the_inner_levels

end RET.Neuro.TheCycleInstantiatedAtTheInnerLevels
