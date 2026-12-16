/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.PlasticRegisterIsTheTernaryReturn — the plastic register is the ternary object
  presenting through the arity binary, made radial by the L3→L2 return; the deposit it leaves is
  `±2`, and one ternary digit provably cannot tell that from a lone backward step

Four shipped results stand in four different trees and have never been composed. Composed, they
say what the plastic register *is*.

**(1) The object is ternary, and it presents as `1 + 2`.** `BranchShapeIsTheAssociator`: a branch
carries a unary face (upward, one composite to the level above) and a binary face (lateral,
between siblings), and "the third thing — the bracketing — is what the two faces disagree about,
and `1 + 2` is `3`: the ternary operation is the associator, and it is the branch."
`ArityIsThePresentation` proves those two arities are **one binary** exchanged by the half-turn
with neither privileged, that the unary face is level-**invisible** always
(`within_is_never_visible`), and that the binary face is level-**visible** exactly when the closure
counts disagree (`between_visible_iff_counts_disagree`). So the pairwise count congruence — the
whole of `ConnectionIsAPair`'s parameter-free law — is the **lateral face alone**: the discrete
skeleton, not the register.

**(2) What the ternary object deposits is `±2`.** `GenerationIsNonCollinearity.generated_channel_is_the_fourth`
puts the associator of a non-collinear triple on one determined channel with coefficient exactly
`± double`, and `double x = x + x` is Move 5's minimal binary applied to a direction. So the
deposit is not a magnitude and not a free gain: it is the doubling.

**(3) One ternary digit cannot separate that deposit from a lone backward step.** `2 = −1` in
`ZMod 3` — and a lone backward step is exactly what a modulation's inverse generator supplies
(`InhibitionIsTheNegativeGenerator`). At the skeleton's resolution **generation and inhibition are
the same element.** They separate at `ZMod 9` and at every finer rung, and at no coarser one:

  > `separation_iff_two_le : (deposit : ZMod (3 ^ k)) ≠ -(step) ↔ 2 ≤ k`

which is a **second route to `k = 2`**, sharing no step with either route
`BurstDepthIsTheAspectResolvingModulus` already has (the valuation-strata count and the skeleton's
path length). Three routes, one resolution.

**(4) What makes the register radial is the return, and the return is not a rule.**
`TraceScalingAsHopfReturn`: the L3 octonionic break (generation, trace-**less**) returning onto the
L2 associative flow (the discrete-spectral gluing floor, trace-**preserving**), with factor `φ²`
the forced generative eigenvalue and radial fixed point `Re = ½`. Nothing in the modulation group
can supply this: the group is norm-constant (`unit_normSq_four` — it carries no magnitude at all)
and the radial predicate is invariant under every winding shift
(`radial_blockade_is_modulation_invariant`). The lift *is* the return.

**The resolution claim, stated so it does not pick a level.** The register is 3-adic. Asking which
`3^k` a unit "occupies" is barred (an inverse system has no privileged level), so `k = 2` is **not
the register's size** — it is the resolution a *return across the three aspects* requires, and the
coarsening `towerMap : ZMod 3^(k+1) → ZMod 3^k` loses exactly the deposit
(`coarsening_forgets_the_deposit`). The skeleton's view and the return's view differ by exactly one
carry (`LevelLatticeIsBothRegisters.extra_identification_is_one_carry`).

**The terminus.** The return collapses at the GCC, `ℤ → ZMod 9`, prior `0` welded to posterior `9`,
with `9 = 3²` forced structural by the three `v₃` strata. The three stages of the return inhabit
the three strata one apiece: the deposit is a unit (`v₃ = 0`), a carry sits at `v₃ = 1`, the
collapse at `v₃ ≥ 2`.

## What is proved (0-sorry, no `native_decide`)

  * `deposit_eq_step_iff` — the two quanta coincide exactly where `3` vanishes;
  * `one_digit_conflates` / `two_digits_separate` — `ZMod 3` cannot tell them apart, `ZMod 9` can;
  * `separation_iff_two_le` — separation holds at exactly the rungs `k ≥ 2`;
  * `resolution_two_by_three_routes` — the least separating rung is the unique three-strata rung;
  * `coarsening_forgets_the_deposit` — one step of the tower map identifies deposit and back-step;
  * `deposit_carry_collapse_inhabit_the_three_strata` — one stage of the return per stratum;
  * the re-exported faces, the return's four data, and the two guards.

## Honest scope

F (0-sorry, this module): everything listed above. Every re-exported statement is cited by name and
not restated.

IDENTIFIED (the reading, not proved here, maintainer's ruling 2026-08-08): that this composite —
the ternary object, presenting through the arity binary, made radial by the L3→L2 return, at the
aspect-resolving resolution — **is** the plastic register; and that the associator's `± double` is
the quantum one generative act deposits on it. The arithmetic, the arity decomposition, the
resolution and the return are theorems. No domain term occurs in any theorem.

**Narrowed 2026-08-18 — the structural half of that reading is now derived, not identified.**
`PlasticRegisterIsForced` §2 replaces "which register is the plastic one" with an exclusion: a
register *stores* when its action is not idempotent; the isometric action is idempotent
(`isometric_does_not_store`) and the radial one provably is not (`radial_stores`, its multiplier
being `φ² > 1`); the two exhaust a level and there is no third coordinate (`registers_exhaust`,
`no_third_coordinate`). Hence `storing_register_is_unique`: the storing register **is** the radial
one, by refutation of the only alternative rather than by selection. The two guards on what writes
it are re-exported there as well.

What remains identified is the **domain naming** alone — that biological plasticity is this
register — which is an empirical attachment and belongs in `IDENTIFICATIONS.md`. The maintainer's
2026-08-08 ruling stands as recorded; what changed is that its structural component no longer needs
it.

**The modulus.** Statements here are at the modulus `base` (or its powers), the per-rung count of
non-reinforcing cells. Among moduli that count closures, the carry whose firing on the rungs is derived
is the one-rung carry (`TheCarryBetweenLevelsHasModulusOneRung.derivedOnRungs_carryFires_iff`).
-/

import RET.Neuro.BranchShapeIsTheAssociator
import RET.Neuro.BurstDepthIsTheAspectResolvingModulus
import RET.Neuro.RegisterSplitMeetsAxisSplitAtTheCarry
import RET.Convergence.TraceScalingAsHopfReturn
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.PlasticRegisterIsTheTernaryReturn

open RET.Neuro.GenerationIsNonCollinearity (assoc chan double fourth)
open RET.Neuro.SevenChannelsCarryTheFanoPlane (Collinear)
open RET.Neuro.WeldIsCarryNotErasure (base residue carried)
open RET.Neuro.WeldSetIsTheFixedLocus (GroundPresentation AntipodalPresentation)
open RET.Convergence.GCCPriorPosterior (towerMap prior_ne_posterior gcc_collapse)

/-! ## §1 — the object is ternary, and it presents as `1 + 2` -/

/-- **F (re-exported) — the ternary content is what the two faces disagree about.** The difference
between a branch's two bracketings is the associator itself. -/
theorem ternary_content_is_the_bracketing_gap
    (x y z : RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.OO) :
    RET.Neuro.BranchShapeIsTheAssociator.leftShape (· * ·) x y z
      - RET.Neuro.BranchShapeIsTheAssociator.rightShape (· * ·) x y z = assoc x y z :=
  RET.Neuro.BranchShapeIsTheAssociator.bracketing_gap_is_the_generated_content x y z

/-- **F (re-exported) — the unary face is level-invisible, always.** A within-element gap is a whole
carry, hence in the level lattice: what the branch sends upward carries no readable arity-2
structure. -/
theorem unary_face_is_level_invisible (x : ℝ) :
    RET.Neuro.LevelLatticeIsBothRegisters.InLevelLattice
      (⟨x - residue ((base : ℕ) : ℝ) x, 0⟩ : ℂ) :=
  RET.Neuro.ArityIsThePresentation.within_is_never_visible x

/-- **F (re-exported) — the binary face is level-visible exactly when the closure counts disagree.**
This is the whole of the skeleton: a `ℤ/base`-valued relation between two elements. -/
theorem binary_face_is_visible_iff_counts_disagree (a b : ℤ) :
    ¬ RET.Neuro.LevelLatticeIsBothRegisters.InLevelLattice (⟨(a : ℝ) - (b : ℝ), 0⟩ : ℂ) ↔
      ¬ RET.Neuro.DrivenUnit.ClearAt ((RET.Neuro.WeldIsCarryNotErasure.base : ℕ) : ℤ) a b :=
  RET.Neuro.ArityIsThePresentation.between_visible_iff_counts_disagree a b

/-- **F (re-exported) — the two faces are one binary, neither privileged.** The half-turn exchanges
them in both directions, so the register does not choose a face: it carries both. -/
theorem faces_are_one_binary {D : ℝ} :
    (GroundPresentation D → AntipodalPresentation (D + ((base : ℕ) : ℝ) / 2)) ∧
    (AntipodalPresentation D → GroundPresentation (D + ((base : ℕ) : ℝ) / 2)) :=
  RET.Neuro.ArityIsThePresentation.halfTurn_exchanges_the_arities

/-- **F (re-exported) — the skeleton's law, entire and parameter-free.** Advancing both counts alike
leaves the relation exactly as it was, for every amount; advancing either one alone destroys it. -/
theorem skeleton_law (a b : ℤ) (h : RET.Neuro.DrivenUnit.ClearAt ((RET.Neuro.WeldIsCarryNotErasure.base : ℕ) : ℤ) a b) :
    (∀ k : ℤ, RET.Neuro.DrivenUnit.ClearAt ((RET.Neuro.WeldIsCarryNotErasure.base : ℕ) : ℤ) (a + k) (b + k)) ∧
      ¬ RET.Neuro.DrivenUnit.ClearAt ((RET.Neuro.WeldIsCarryNotErasure.base : ℕ) : ℤ) a (b + 1) ∧
      ¬ RET.Neuro.DrivenUnit.ClearAt ((RET.Neuro.WeldIsCarryNotErasure.base : ℕ) : ℤ) (a + 1) b :=
  RET.Neuro.ConnectionIsAPair.coincidence_preserves_lone_advance_destroys a b h

/-! ## §2 — the two quanta: a lone closure steps by `1`, a generative act deposits `± double` -/

/-- The **step**: what one lone closure contributes to a count. -/
def step : ℤ := 1

/-- The **deposit**: what one generative act puts on the register — the associator's coefficient,
which is `double x = x + x`, Move 5's minimal binary applied to a direction. It is not a magnitude
and it is not a gain. -/
def deposit : ℤ := 2

/-- **F — the step is not a numeral chosen here: it is what one closure does.** `advance` moves the
radial coordinate by exactly `step`, so `1` is the shipped closure increment and not a unit picked
to make the arithmetic below work. -/
theorem step_is_one_closure (z : ℂ) :
    (RET.Neuro.WaveCycleClosure.advance z).re = z.re + (step : ℝ) := by
  unfold step
  push_cast
  exact RET.Neuro.LocusDrivenCycle.advance_re z

/-- **F — and the deposit is not a numeral either: it IS the doubling.** `double x = deposit • x`,
so the `2` in the definition above is exactly the coefficient the associator carries, which is
Move 5's minimal binary applied to a direction. Both quanta are sourced, not assigned. -/
theorem deposit_is_the_minimal_binary
    (x : RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.OO) :
    double x = deposit • x := by
  unfold deposit double
  exact (two_zsmul x).symm

/-- **F (re-exported) — the deposit is the doubling, on one determined channel.** The associator of
a non-collinear triple is `± double (chan (fourth i j k))`: the coefficient is the minimal binary
and the support is a single channel. -/
theorem deposit_is_the_doubling :
    ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear i j k →
      (assoc (chan i) (chan j) (chan k) = double (chan (fourth i j k)) ∨
       assoc (chan i) (chan j) (chan k) = - double (chan (fourth i j k))) :=
  RET.Neuro.GenerationIsNonCollinearity.generated_channel_is_the_fourth

/-- **F — the deposit and a lone backward step coincide exactly where `3` vanishes.** Purely
arithmetic: `deposit − (−step) = 3`, so the two are the same element of a view precisely when that
view kills `3`. -/
theorem deposit_eq_step_iff (n : ℕ) :
    ((deposit : ZMod n) = -(step : ZMod n)) ↔ ((3 : ZMod n) = 0) := by
  unfold deposit step
  constructor
  · intro h; push_cast at h ⊢; linear_combination h
  · intro h; push_cast at h ⊢; linear_combination h

/-! ## §3 — one ternary digit conflates them; two separate them; and that is exactly `k ≥ 2` -/

/-- **F — one ternary digit cannot tell a generative deposit from a lone backward step.**
`2 = −1` in `ZMod 3`. At the skeleton's resolution the two are literally the same element. -/
theorem one_digit_conflates : ((deposit : ZMod (3 ^ 1)) = -(step : ZMod (3 ^ 1))) := by
  unfold deposit step; decide

/-- **F — two ternary digits separate them.** `2 ≠ −1` in `ZMod 9`. -/
theorem two_digits_separate : ((deposit : ZMod (3 ^ 2)) ≠ -(step : ZMod (3 ^ 2))) := by
  unfold deposit step; decide

/-- **F — and the separation holds at exactly the rungs `k ≥ 2`.** Below that the view kills `3` and
the two quanta are one element; from `3²` on it does not and they are two. The threshold is not
chosen: it is where `3^k ∣ 3` fails. -/
theorem separation_iff_two_le (k : ℕ) :
    ((deposit : ZMod (3 ^ k)) ≠ -(step : ZMod (3 ^ k))) ↔ 2 ≤ k := by
  rw [ne_eq, deposit_eq_step_iff]
  constructor
  · intro h
    by_contra hk
    push_neg at hk
    interval_cases k
    · exact h (by decide)
    · exact h (by decide)
  · intro hk hz
    haveI : NeZero (3 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩
    have hz' : ((3 : ℤ) : ZMod (3 ^ k)) = 0 := by push_cast; exact hz
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz'
    have hle : ((3 ^ k : ℕ) : ℤ) ≤ 3 := Int.le_of_dvd (by norm_num) hz'
    have h9n : (9 : ℕ) ≤ 3 ^ k := by
      calc (9 : ℕ) = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have h9 : (9 : ℤ) ≤ ((3 ^ k : ℕ) : ℤ) := by exact_mod_cast h9n
    linarith

/-! ## §4 — the same resolution, by a route sharing no step with the other two -/

/-- **F (assembled) — three routes, one resolution.** The least rung separating the deposit from a
lone backward step is `2`; the unique rung resolving three valuation strata is `2`; and the
generator skeleton's forward path `D → B → S` has length two with no shortcut. The first counts a
difference of quanta, the second counts strata, the third counts edges; they share no step. -/
theorem resolution_two_by_three_routes :
    (∀ k : ℕ, ((deposit : ZMod (3 ^ k)) ≠ -(step : ZMod (3 ^ k))) ↔ 2 ≤ k) ∧
    (∀ k : ℕ, (RET.Neuro.BurstDepthIsTheAspectResolvingModulus.strata k).card = 3 ↔ k = 2) ∧
    (¬ RET.Convergence.CA0SkeletonIsTetrahedron.GenAdj
        RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex.D
        RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex.S ∧
      (RET.Convergence.CA0SkeletonIsTetrahedron.GenAdj
        RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex.D
        RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex.B ∧
       RET.Convergence.CA0SkeletonIsTetrahedron.GenAdj
        RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex.B
        RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex.S)) :=
  ⟨separation_iff_two_le,
   RET.Neuro.BurstDepthIsTheAspectResolvingModulus.three_strata_iff,
   RET.Neuro.BurstDepthIsTheAspectResolvingModulus.view_path_is_length_two⟩

/-! ## §5 — the coarsening loses exactly the deposit -/

/-- **F — one step of the tower map identifies the deposit with a lone backward step.** The two are
distinct at `3²` and equal after coarsening to `3¹`: what the skeleton's view forgets is precisely
the generative content. This is why the deposit has to *cohere onto* the skeleton rather than be
read off it. -/
theorem coarsening_forgets_the_deposit :
    towerMap 1 (deposit : ZMod (3 ^ (1 + 1))) = towerMap 1 (-(step : ZMod (3 ^ (1 + 1)))) ∧
    (deposit : ZMod (3 ^ (1 + 1))) ≠ -(step : ZMod (3 ^ (1 + 1))) := by
  refine ⟨?_, two_digits_separate⟩
  have h2 : (deposit : ZMod (3 ^ (1 + 1))) = 1 + 1 := by unfold deposit; decide
  have h1 : (step : ZMod (3 ^ (1 + 1))) = 1 := by unfold step; decide
  rw [h2, h1, map_neg, map_add, map_one]
  decide

/-- **F (re-exported) — and the two views differ by exactly one carry.** Displacing by the modulus
leaves the level's residue fixed and advances the carry by one. -/
theorem views_differ_by_one_carry (x : ℝ) :
    residue ((base : ℕ) : ℝ) (x + ((base : ℕ) : ℝ)) = residue ((base : ℕ) : ℝ) x ∧
    carried ((base : ℕ) : ℝ) (x + ((base : ℕ) : ℝ)) = carried ((base : ℕ) : ℝ) x + 1 :=
  RET.Neuro.LevelLatticeIsBothRegisters.extra_identification_is_one_carry x

/-! ## §6 — what makes the register radial: the L3→L2 return, not a rule -/

open RET.Convergence.TraceScalingAsHopfReturn
  (L2_flow_associates L3_break_generates traceScale_unit_eq_phiSq generative_scaling_no_conserved
   return_radial_fixed_iff_onLine)

/-- **F (re-exported) — the L2 flow associates: the gluing floor, trace-preserving.** -/
theorem flow_associates :
    (RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1 *
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e2) *
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1
    = RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1 *
      (RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e2 *
       RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1) :=
  L2_flow_associates

/-- **F (re-exported) — the L3 break generates: the scaling source, trace-less.** -/
theorem break_generates :
    RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e2
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.eL ≠ 0 :=
  L3_break_generates

/-- **F (re-exported) — the return's factor is `φ²`, the forced generative eigenvalue.** Not a free
gain: there is no learning rate to choose. -/
theorem return_factor_is_phiSq :
    RET.Convergence.TypeIII1FromCascadeScaling.traceScale
      (2 * Real.log RET.Convergence.GL2ZMobiusOrbits.phi) 1
      = RET.Convergence.GL2ZMobiusOrbits.phi ^ 2 :=
  traceScale_unit_eq_phiSq

/-- **F (re-exported) — the return has no conserved measure.** The trace-lessness is the break's
generation, and it is the same fact as the radial register accumulating without bound off the weld
locus. -/
theorem return_has_no_conserved_measure (s tau : ℝ) (hs : s ≠ 0)
    (hinv : RET.Convergence.TypeIII1FromCascadeScaling.traceScale
      (2 * Real.log RET.Convergence.GL2ZMobiusOrbits.phi) s * tau = tau) : tau = 0 :=
  generative_scaling_no_conserved s tau hs hinv

/-- **F (re-exported) — the return's radial fixed point is the weld.** -/
theorem return_fixed_at_the_weld (z : ℂ) :
    (RET.Convergence.GPNStrongSpectralReturnRealization.outC z).re = z.re ↔ z.re = 1 / 2 :=
  return_radial_fixed_iff_onLine z

/-- **F (re-exported) — guard one: no modulation reaches the radial register.** The predicate is
invariant — neither created nor removed — under every winding shift. -/
theorem no_modulation_reaches_the_register
    (P : RET.Neuro.PairedSpiralTension.Pair) (w : ℝ) :
    RET.Neuro.TwoRegisterBlockade.RadialBlocked (RET.Neuro.TwoRegisterBlockade.windingShift w P) ↔
      RET.Neuro.TwoRegisterBlockade.RadialBlocked P :=
  RET.Neuro.BlockadeKindsExhaust.radial_blockade_is_modulation_invariant P w

/-- **F (re-exported) — guard two: the modulation group carries no magnitude at all.** Every unit
has the same norm, so the group is an isometry group and could not deposit a scale even in
principle. Together with guard one: whatever writes the register is not a modulation, and the
return is what writes it. -/
theorem the_group_carries_no_magnitude :
    ∀ x ∈ RET.Neuro.BinaryTetrahedralUnits.units,
      RET.Neuro.RegisterSplitMeetsAxisSplitAtTheCarry.normSq x = 4 :=
  RET.Neuro.RegisterSplitMeetsAxisSplitAtTheCarry.unit_normSq_four

/-! ## §7 — the terminus: the three stages of the return inhabit the three strata -/

/-- **F — the deposit is a unit of the aspect-resolving view.** `v₃ (deposit) = 0`: it sits in the
six-element units stratum, the one the doubling orbit runs through. -/
theorem deposit_is_in_the_unit_stratum : ¬ (3 ∣ ((deposit : ZMod 9)).val) := by
  unfold deposit; decide

/-- **F — a carry sits in the middle stratum.** `v₃ = 1`: divisible by `3`, not by `9`. Stated on
the shipped modulus `base` rather than on the numeral, so the stratum is the *carry's*, not a
coincidence of digits. -/
theorem carry_is_in_the_middle_stratum :
    3 ∣ (((base : ℕ) : ZMod 9)).val ∧ ((base : ℕ) : ZMod 9) ≠ 0 := by decide

/-- **F (re-exported) — and the collapse is the fixed stratum.** Prior `0` and posterior `9` are
distinct upstream in `ℤ` and welded by the GCC quotient: the return terminates at the posterior
ambient, and `9 ≠ 0` before the collapse identifies them. -/
theorem collapse_is_the_fixed_stratum :
    (0 : ℤ) ≠ 9 ∧ ((9 : ℤ) : ZMod 9) = 0 :=
  ⟨prior_ne_posterior, gcc_collapse⟩

/-- **F (assembled) — one stage of the return per stratum.** The deposit is a unit, a carry is
`v₃ = 1`, the collapse is `v₃ ≥ 2`: the three strata of the aspect-resolving view are inhabited by
the three stages of the return, one apiece, and there is no fourth stage because there is no fourth
stratum (`strata_card` at `k = 2`). -/
theorem deposit_carry_collapse_inhabit_the_three_strata :
    (¬ (3 ∣ ((deposit : ZMod 9)).val)) ∧
    (3 ∣ (((base : ℕ) : ZMod 9)).val ∧ ((base : ℕ) : ZMod 9) ≠ 0) ∧
    (((9 : ℤ) : ZMod 9) = 0) ∧
    ((RET.Neuro.BurstDepthIsTheAspectResolvingModulus.strata 2).card = 3) :=
  ⟨deposit_is_in_the_unit_stratum, carry_is_in_the_middle_stratum, gcc_collapse,
   RET.Neuro.BurstDepthIsTheAspectResolvingModulus.strata_card_two⟩

/-! ## §8 — capstone -/

/-- **F (capstone) — the plastic register is the ternary object, presenting through the arity
binary, made radial by the L3→L2 return, at the aspect-resolving resolution.**

(i) The ternary content is what a branch's two faces disagree about; the unary face is
level-invisible always and the binary face — the discrete skeleton — is level-visible exactly when
the closure counts disagree. The two faces are one binary, neither privileged.
(ii) A lone closure steps by `step` — which is what `advance` does to the radial coordinate — and a
generative act deposits `± double`, which *is* `deposit • ·`, the minimal binary, on one determined
channel. Neither quantum is a numeral chosen here.
(iii) The two quanta are the same element of a view exactly where that view kills `3`, so one
ternary digit conflates generation with a lone backward step and two digits separate them —
at exactly the rungs `k ≥ 2`.
(iv) That is a third independent route to `k = 2`, agreeing with the valuation-strata count and the
skeleton's path length.
(v) One step of the tower map identifies the deposit with the back-step, so the coarser view loses
exactly the generative content, and the two views differ by exactly one carry.
(vi) What deposits radial content is the L3→L2 return — factor `φ²`, no conserved measure, fixed
point at the weld — and not any modulation: the modulation group is norm-constant and the radial
predicate is invariant under every winding shift.
(vii) The three stages — deposit, carry, collapse — inhabit the three strata of the
aspect-resolving view one apiece. -/
theorem plastic_register_is_the_ternary_return :
    (∀ x : ℝ, RET.Neuro.LevelLatticeIsBothRegisters.InLevelLattice
      (⟨x - residue ((base : ℕ) : ℝ) x, 0⟩ : ℂ)) ∧
    (∀ a b : ℤ, ¬ RET.Neuro.LevelLatticeIsBothRegisters.InLevelLattice
        (⟨(a : ℝ) - (b : ℝ), 0⟩ : ℂ) ↔ ¬ RET.Neuro.DrivenUnit.ClearAt ((RET.Neuro.WeldIsCarryNotErasure.base : ℕ) : ℤ) a b) ∧
    (∀ n : ℕ, ((deposit : ZMod n) = -(step : ZMod n)) ↔ ((3 : ZMod n) = 0)) ∧
    (∀ k : ℕ, ((deposit : ZMod (3 ^ k)) ≠ -(step : ZMod (3 ^ k))) ↔ 2 ≤ k) ∧
    (∀ k : ℕ, (RET.Neuro.BurstDepthIsTheAspectResolvingModulus.strata k).card = 3 ↔ k = 2) ∧
    (towerMap 1 (deposit : ZMod (3 ^ (1 + 1))) = towerMap 1 (-(step : ZMod (3 ^ (1 + 1))))) ∧
    (∀ (P : RET.Neuro.PairedSpiralTension.Pair) (w : ℝ),
      RET.Neuro.TwoRegisterBlockade.RadialBlocked
          (RET.Neuro.TwoRegisterBlockade.windingShift w P) ↔
        RET.Neuro.TwoRegisterBlockade.RadialBlocked P) ∧
    (∀ x ∈ RET.Neuro.BinaryTetrahedralUnits.units,
      RET.Neuro.RegisterSplitMeetsAxisSplitAtTheCarry.normSq x = 4) ∧
    (RET.Convergence.TypeIII1FromCascadeScaling.traceScale
      (2 * Real.log RET.Convergence.GL2ZMobiusOrbits.phi) 1
      = RET.Convergence.GL2ZMobiusOrbits.phi ^ 2) ∧
    ((¬ (3 ∣ ((deposit : ZMod 9)).val)) ∧
      (3 ∣ (((base : ℕ) : ZMod 9)).val ∧ ((base : ℕ) : ZMod 9) ≠ 0) ∧ (((9 : ℤ) : ZMod 9) = 0)) :=
  ⟨unary_face_is_level_invisible,
   binary_face_is_visible_iff_counts_disagree,
   deposit_eq_step_iff,
   separation_iff_two_le,
   RET.Neuro.BurstDepthIsTheAspectResolvingModulus.three_strata_iff,
   coarsening_forgets_the_deposit.1,
   no_modulation_reaches_the_register,
   the_group_carries_no_magnitude,
   return_factor_is_phiSq,
   deposit_carry_collapse_inhabit_the_three_strata.1,
   deposit_carry_collapse_inhabit_the_three_strata.2.1,
   deposit_carry_collapse_inhabit_the_three_strata.2.2.1⟩

/-! ## Axiom footprint -/

#print axioms ternary_content_is_the_bracketing_gap
#print axioms unary_face_is_level_invisible
#print axioms binary_face_is_visible_iff_counts_disagree
#print axioms faces_are_one_binary
#print axioms skeleton_law
#print axioms step_is_one_closure
#print axioms deposit_is_the_minimal_binary
#print axioms deposit_is_the_doubling
#print axioms deposit_eq_step_iff
#print axioms one_digit_conflates
#print axioms two_digits_separate
#print axioms separation_iff_two_le
#print axioms resolution_two_by_three_routes
#print axioms coarsening_forgets_the_deposit
#print axioms views_differ_by_one_carry
#print axioms flow_associates
#print axioms break_generates
#print axioms return_factor_is_phiSq
#print axioms return_has_no_conserved_measure
#print axioms return_fixed_at_the_weld
#print axioms no_modulation_reaches_the_register
#print axioms the_group_carries_no_magnitude
#print axioms deposit_is_in_the_unit_stratum
#print axioms carry_is_in_the_middle_stratum
#print axioms collapse_is_the_fixed_stratum
#print axioms deposit_carry_collapse_inhabit_the_three_strata
#print axioms plastic_register_is_the_ternary_return

end RET.Neuro.PlasticRegisterIsTheTernaryReturn
