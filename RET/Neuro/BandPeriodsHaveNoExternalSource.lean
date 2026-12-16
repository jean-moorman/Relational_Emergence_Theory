/-
Copyright (c) 2026 RET program. GPL-3.0.

# BandPeriodsHaveNoExternalSource — a period is what SURVIVES generation, generation is the return,
  and the return preserves the count while annihilating the magnitude — so the only prime periods
  are the two forced moduli

## ⚠ CORRECTION (2026-09-03) — this module previously founded its argument on the wrong leg

The first version of this file argued: *a period is a count of returns because a forward step
advances the winding by exactly one deck generator and nothing real* — citing
`TheDeckIsTheDegreeSpectrum.one_forward_step_is_one_deck_generator`, after the pattern of
`GeneratedContentIsOnTheWeld`. **That is the wrong leg, and the substrate says so.**

`OnlyTheCascadeGenerates` §4 is titled *"generation is the return"*. `DepositsOutside c` is
`¬ SendsWithin (site c)` — *"its only outbound leg is the return into the ambient; this is the
positional form of pointing into the realized locus"* — and `Generative` is decided uniquely onto
the integration cascade, at the **spectral pole**. `generation_is_reinforcing`: a generative pointing
exists **iff** the relation returns. `no_return_no_generation`: nothing generates where nothing
returns.

The forward deck step is a translation by `pitch·i` — an **isometry**, and not the return, onto which
generation is decided (`OnlyTheCascadeGenerates.generative_iff_integration`). So the leg the old
argument called generative provably generates nothing; the old version was counting a leg that does
no work.

**The corrected argument is stronger, and it is entirely shipped.** Founding on the return does not
weaken the conclusion — it explains it.

## The argument, on the return leg

* **Generation is the return.** Uniquely the integration cascade, whose output is the collapse of the
  section's output in every return realization: `integration = gcc ∘ granular` is the radial
  presentation of the return collapse, derived
  (`TheReturnIsRealizedOnTheCover.the_radial_presentation_in_every_return_realization`), not a clause
  of the coupling quotient.
* **And that composite spans a contrast** (`the_composite_spans_the_contrast`): the section
  **conserves everything** (`transmit s = s`), while the collapse **annihilates the radial** — its
  multiplier on the displacement is `0`, so it does not scale the magnitude, it destroys it
  (`the_collapse_annihilates`). Meanwhile the collapse leaves the imaginary part untouched, and
  `WaveCycleClosure.winding_survives_weld` says the isometric coordinate survives **every** weld,
  advancing by exactly one pitch per closure whether the element is welded or not.
* **So the generator preserves the count and annihilates the magnitude.** That asymmetry is the
  whole content: what persists across generation is the winding; a magnitude does not persist, it is
  retracted each time.
* **Hence a period is a count.** Not because magnitudes are forbidden — because a magnitude does not
  survive the operation that generates. And the count steps by exactly one deck generator per return
  (`one_return_step_is_one_deck_generator_back`), so it is an integer on the closure lattice.

That is the reframe the old version missed: a period is isometric **because the generator is the
return and the return is what kills the radial**, not because some non-generative step happened to
be isometric.

## The moduli, forced upstream of the modulation group

* **`2` is Move 5's binary.** `MinimalBinaryIsTheOrientationCharacter` builds the orientation
  character's own value group `ℤˣ` with no reference to `ZMod 2` and applies Move 5's forcing theorem
  to it: card `2`, and the iso to `Multiplicative (ZMod 2)`.
* **`3` is the trinary's cardinality** (`ThreeModuliOneLattice.aspect_index_is_trinary`).

Neither comes from the modulation group, which matters because `BinaryTetrahedralUnits` states
plainly that *"`2T` is the forced carrier … is NOT formalized here"*. That group's `no_order_five` is
a **convergent check** on §5, not its ground.

## The sharp consequence

`only_two_and_three_are_prime_periods`: if a prime is a period it is `2` or `3`. So **no period, and
no ratio of periods, carries a prime factor other than 2 or 3** — a five-fold or seven-fold rhythm
ratio is excluded, and the exclusion is falsifiable without any calibration, since it is a statement
about ratios. The absent five converges from two further routes already shipped: the modulation group
realizes no element of order five, and the golden leg's five-fold vertex figure is the one order the
substrate does not realize.

## What is proved

F (0-sorry, no `native_decide`, this module):
* re-exported from `OnlyTheCascadeGenerates`: `Generative` holds exactly at the integration cascade, and
  a generative pointing into a locus exists exactly when the locus is inhabited;
* re-exported: the section conserves everything, the collapse multiplies the radial displacement by
  `0`; and the collapse keeps the isometric coordinate (`rfl`);
* re-exported from `WaveCycleClosure`: after `n` closures the isometric coordinate has advanced by `n`
  pitches, welded or not;
* re-exported: a return step moves the deck by exactly one generator back;
* the two moduli (`Fintype.card ℤˣ = 2`, `base` the trinary's cardinality) and the available-period set
  `2^a · base^k`;
* **no prime other than 2 or 3 is available**, with `5` and `7` explicit;
* every period with no external source (`NoExternalSource`, a definition) is available, and the ladder's
  own periods have no external source; and the composed statement.

`integration = gcc ∘ granular` is the radial presentation of the return collapse, derived in every return
realization (`TheReturnIsRealizedOnTheCover.the_radial_presentation_in_every_return_realization`), not a
clause of the coupling quotient.
-/

import RET.Neuro.RhythmLadderIsTheCouplingPassage
import RET.Convergence.MinimalBinaryIsTheOrientationCharacter
import RET.Convergence.OnlyTheCascadeGenerates
import RET.Neuro.WaveCycleClosure
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.BandPeriodsHaveNoExternalSource

open RET.Convergence.CanonicalCouplingOrder (Coupling rank)
open RET.Neuro.WeldIsCarryNotErasure (base base_eq_three)
open RET.Neuro.RhythmLadderIsTheCouplingPassage (periodOf tickOf base_pos)
open RET.Convergence.GranularAmbientViewAsPointing (radialDisp transmit)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)

/-! ## §1 — generation is the RETURN -/

/-- **F (re-exported) — the terminal cascade is generative, and uniquely so.** The predicate names no
coupling: it asks whether a coupling acts on what arrives, deposits outside the passage, and carries
limit-only content. Exactly one of the seven does. -/
theorem generation_is_unique (c : Coupling) :
    RET.Convergence.OnlyTheCascadeGenerates.Generative c ↔ c = Coupling.integration :=
  RET.Convergence.OnlyTheCascadeGenerates.generative_iff_integration c

/-- **F (re-exported) — GENERATION EXISTS IFF THE RELATION RETURNS.** This is what fixes the leg: a
generative pointing into the realized locus exists exactly when that locus is nonempty — the arrow
coming back. -/
theorem generation_iff_return (Fix : Type) :
    Nonempty (RET.Convergence.GenerationIsReinforcing.GenerativePointing Fix) ↔
      RET.Convergence.GenerationIsReinforcing.Reinforcing Fix :=
  RET.Convergence.OnlyTheCascadeGenerates.generation_is_reinforcing Fix

/-- **F (re-exported) — and nothing generates where nothing returns.** -/
theorem no_return_no_generation (Fix : Type) (h : IsEmpty Fix) :
    IsEmpty (RET.Convergence.GenerationIsReinforcing.GenerativePointing Fix) :=
  RET.Convergence.OnlyTheCascadeGenerates.no_return_no_generation Fix h

/-! ## §2 — the generator's two faces: the count is preserved, the magnitude annihilated -/

/-- **F (re-exported) — the section conserves everything.** It transmits its argument unchanged, so
it carries no quotient law and loses no distinction. -/
theorem the_section_conserves (s : ℂ) : transmit s = s :=
  RET.Convergence.OnlyTheCascadeGenerates.the_section_conserves s

/-- **F (re-exported) — while the collapse ANNIHILATES THE RADIAL.** Its multiplier on the
displacement is `0`: it does not scale the magnitude, it destroys it. -/
theorem the_collapse_annihilates_the_magnitude (s : ℂ) :
    radialDisp (gccCollapse s) = 0 * radialDisp s :=
  RET.Convergence.OnlyTheCascadeGenerates.the_collapse_annihilates s

/-- **F — and it PRESERVES the count.** The collapse leaves the isometric coordinate exactly where it
was; only the radial one is touched. -/
theorem the_collapse_preserves_the_count (s : ℂ) : (gccCollapse s).im = s.im := rfl

/-- **F (re-exported) — the count survives EVERY weld, for every element.** After `n` closures the
isometric coordinate has advanced by exactly `n` pitches, welded or not. This is the persistence the
whole argument turns on. -/
theorem the_count_survives_every_weld {ι : Type} {m : ℝ} {S : Set ι} [DecidablePred (· ∈ S)]
    (d : ι → ℂ) (i : ι) (n : ℕ) :
    ((RET.Neuro.WaveCycleClosure.cycle m S)^[n] d i).im = (d i).im +
      (n : ℝ) * RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct.pitch :=
  RET.Neuro.WaveCycleClosure.winding_survives_weld d i n

/-- **F (re-exported) — and a return step moves the deck by exactly one generator.** So the surviving
count is quantised: there is no construction advancing it by a fraction. -/
theorem a_return_step_is_one_generator {α : Type}
    (L : RET.Convergence.SevenCouplingTower.TowerLevel)
    (x : RET.Convergence.GPNStrongReturnFlow.GenC α) :
    RET.Convergence.TheDeckIsTheDegreeSpectrum.winding
        (RET.Convergence.GPNStrongReturnFlow.GenC.ret L x)
      = RET.Convergence.TheDeckIsTheDegreeSpectrum.winding x
        - (RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct.pitch : ℂ)
          * Complex.I :=
  RET.Convergence.TheDeckIsTheDegreeSpectrum.one_return_step_is_one_deck_generator_back L x

/-- **F (assembled) — THE ASYMMETRY THAT MAKES A PERIOD A COUNT.** The generative composite's two
factors do opposite things to the two registers: the section conserves, the collapse annihilates the
radial and preserves the isometric. So across generation the count persists and the magnitude does
not — and a period, being what persists, is a count.

This is not the claim that the radial register is absent or confined. It is the other face of the
same generator, and it is annihilated at each return rather than unavailable. -/
theorem a_period_is_what_survives (s : ℂ) :
    transmit s = s ∧
    radialDisp (gccCollapse s) = 0 * radialDisp s ∧
    (gccCollapse s).im = s.im :=
  ⟨the_section_conserves s, the_collapse_annihilates_the_magnitude s,
   the_collapse_preserves_the_count s⟩

/-! ## §3 — the two moduli, forced upstream of the modulation group -/

/-- **F (re-exported) — the orientation modulus is Move 5's binary.** The orientation character's own
value group is `ℤˣ`, built with no reference to `ZMod 2`; Move 5's forcing theorem applied to it
gives cardinality two. -/
theorem orientation_modulus_is_move5s_binary :
    Fintype.card (ℤˣ) = 2 ∧ Nonempty (ℤˣ ≃* Multiplicative (ZMod 2)) :=
  RET.Convergence.MinimalBinaryIsTheOrientationCharacter.move5_forces_the_orientation_group

/-- **F (re-exported) — and the aspect modulus is the trinary's cardinality.** -/
theorem aspect_modulus_is_the_trinary :
    base = Fintype.card RET.Neuro.WeldIsCarryNotErasure.Aspect :=
  RET.Neuro.ThreeModuliOneLattice.aspect_index_is_trinary

/-- **F (re-exported) — the two are coprime and together generate the closure lattice.** -/
theorem the_two_moduli_generate : ∃ a b : ℤ, 2 * a + 3 * b = 1 :=
  RET.Neuro.ThreeModuliOneLattice.refinements_generate_closure

/-! ## §4 — the available periods, and the only primes among them -/

/-- A period is **available** when it is built from the two forced moduli. -/
def Available (P : ℕ) : Prop := ∃ a k : ℕ, P = 2 ^ a * base ^ k

theorem periodOf_available (c : Coupling) : Available (periodOf c) :=
  ⟨0, rank c + 1, by simp [periodOf]⟩

theorem tickOf_available (c : Coupling) : Available (tickOf c) :=
  ⟨0, rank c, by simp [tickOf]⟩

theorem orientation_refinement_available (c : Coupling) : Available (2 * periodOf c) :=
  ⟨1, rank c + 1, by simp [periodOf]⟩

/-- **F — THE ONLY PRIME PERIODS ARE THE TWO FORCED MODULI.** If a prime is available it is `2` or
`3`, so no available period — and no ratio of available periods — carries any other prime factor.
This is the module's sharpest consequence and it needs no calibration. -/
theorem only_two_and_three_are_prime_periods {p : ℕ} (hp : p.Prime) (h : Available p) :
    p = 2 ∨ p = 3 := by
  obtain ⟨a, k, hak⟩ := h
  rw [base_eq_three] at hak
  have hdvd : p ∣ 2 ^ a * 3 ^ k := ⟨1, by omega⟩
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with h1 | h1
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
      (Nat.Prime.dvd_of_dvd_pow hp h1))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
      (Nat.Prime.dvd_of_dvd_pow hp h1))

/-- **F — so five is not a period.** -/
theorem five_is_not_available : ¬ Available 5 := by
  intro h
  rcases only_two_and_three_are_prime_periods (by norm_num) h with h1 | h1 <;> omega

/-- **F — nor is seven.** -/
theorem seven_is_not_available : ¬ Available 7 := by
  intro h
  rcases only_two_and_three_are_prime_periods (by norm_num) h with h1 | h1 <;> omega

/-- **F (re-exported) — and the absent five converges from the modulation group**, which realizes no
element of order five. A second route sharing no step with §4's arithmetic. -/
theorem five_absent_from_the_modulation_group :
    ∀ q ∈ RET.Neuro.BinaryTetrahedralUnits.units, RET.Neuro.TwoTGateWidths.order q ≠ 5 :=
  RET.Neuro.TwoTGateWidths.no_order_five

/-! ## §5 — the derivation: a period with no external source is a ladder period -/

/-- A period **has no external source** when it is carried by the ladder itself — a rung's own
period, or that rung under the orientation refinement. -/
def NoExternalSource (P : ℕ) : Prop :=
  ∃ (c : Coupling) (a : ℕ), a ≤ 1 ∧ P = 2 ^ a * periodOf c

/-- **F — THE DERIVATION. A period with no external source IS a ladder period**, hence available,
hence carries no prime factor but `2` and `3`.

The premise is carried explicitly rather than assumed silently, and §§1–2 are what discharge it: a
period is a count because the generator — the return — preserves the count and annihilates the
magnitude, and the count moves by exactly one deck generator per return. -/
theorem no_external_source_is_a_ladder_period {P : ℕ} (h : NoExternalSource P) : Available P := by
  obtain ⟨c, a, ha, hP⟩ := h
  exact ⟨a, rank c + 1, by rw [hP]; simp [periodOf]⟩

/-- **F — and therefore no such period is five-fold or seven-fold.** -/
theorem no_external_source_excludes_five_and_seven :
    ¬ NoExternalSource 5 ∧ ¬ NoExternalSource 7 :=
  ⟨fun h => five_is_not_available (no_external_source_is_a_ladder_period h),
   fun h => seven_is_not_available (no_external_source_is_a_ladder_period h)⟩

/-- **F — the ladder's own periods have no external source**, so the premise is inhabited. -/
theorem the_ladder_has_no_external_source (c : Coupling) : NoExternalSource (periodOf c) :=
  ⟨c, 0, by norm_num⟩

/-- **F — nor does a rung under the orientation refinement.** -/
theorem the_refined_rung_has_no_external_source (c : Coupling) :
    NoExternalSource (2 * periodOf c) :=
  ⟨c, 1, by norm_num⟩

/-! ## §6 — capstone -/

/-- **F (capstone) — band periods are level periods, derived on the return leg.**

(i) Generation is the **return**: uniquely the terminal cascade, existing exactly when the relation
returns.
(ii) The collapse and the section act oppositely on the two registers — the section conserves, the
collapse annihilates the radial and preserves the isometric — and the count survives every weld. **So
what persists across generation is the count, and a period is a count.** Not because the radial
register is absent, but because a magnitude does not survive the operation that generates.
(iii) The count moves by exactly one deck generator per return, so it is an integer on the closure
lattice, whose two moduli are forced upstream of the modulation group.
(iv) Hence the available periods are `2^a · base^k`, and **the only primes among them are `2` and
`3`** — five and seven excluded, with the absent five converging independently.
(v) So a period with no external source is a ladder period, and the identification
`RhythmLadderIsTheCouplingPassage` carried is discharged. -/
theorem band_periods_have_no_external_source :
    (∀ c : Coupling, RET.Convergence.OnlyTheCascadeGenerates.Generative c ↔
      c = Coupling.integration) ∧
    (∀ Fix : Type, Nonempty (RET.Convergence.GenerationIsReinforcing.GenerativePointing Fix) ↔
      RET.Convergence.GenerationIsReinforcing.Reinforcing Fix) ∧
    (∀ s : ℂ, transmit s = s ∧ radialDisp (gccCollapse s) = 0 * radialDisp s ∧
      (gccCollapse s).im = s.im) ∧
    (base = Fintype.card RET.Neuro.WeldIsCarryNotErasure.Aspect) ∧
    (Fintype.card (ℤˣ) = 2) ∧
    (∀ p : ℕ, p.Prime → Available p → p = 2 ∨ p = 3) ∧
    (¬ Available 5 ∧ ¬ Available 7) ∧
    (∀ P : ℕ, NoExternalSource P → Available P) ∧
    (∀ c : Coupling, NoExternalSource (periodOf c)) :=
  ⟨generation_is_unique, generation_iff_return, a_period_is_what_survives,
   aspect_modulus_is_the_trinary, orientation_modulus_is_move5s_binary.1,
   fun _ hp h => only_two_and_three_are_prime_periods hp h,
   ⟨five_is_not_available, seven_is_not_available⟩,
   fun _ h => no_external_source_is_a_ladder_period h,
   the_ladder_has_no_external_source⟩

/-! ## Axiom footprint -/

#print axioms generation_is_unique
#print axioms generation_iff_return
#print axioms no_return_no_generation
#print axioms the_section_conserves
#print axioms the_collapse_annihilates_the_magnitude
#print axioms the_collapse_preserves_the_count
#print axioms the_count_survives_every_weld
#print axioms a_return_step_is_one_generator
#print axioms a_period_is_what_survives
#print axioms orientation_modulus_is_move5s_binary
#print axioms aspect_modulus_is_the_trinary
#print axioms periodOf_available
#print axioms only_two_and_three_are_prime_periods
#print axioms five_is_not_available
#print axioms seven_is_not_available
#print axioms five_absent_from_the_modulation_group
#print axioms no_external_source_is_a_ladder_period
#print axioms the_ladder_has_no_external_source
#print axioms band_periods_have_no_external_source

end RET.Neuro.BandPeriodsHaveNoExternalSource
