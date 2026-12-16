/-
Copyright (c) 2026 RET program. GPL-3.0.

# HarmonicResonanceIsTheReturn — resonance is the return closing, the harmonic ladder is the deck,
  and both are forced: harmonic `n` **is** the loop's ℤ/n, reinforcement is Move 5's binary, and the
  selectivity is a lattice condition with nothing in between

## What this is for

"Harmonic resonance" arrives in physics with a medium, a wave equation, boundary conditions, a length
and a time — every one of which is posterior structure in RET, so importing the classical account and
relabelling it would be the standing failure. This module states the notion natively, from content
already shipped, and records where it **differs** from the classical one. It is the general case; a
domain instance belongs downstream and no domain term occurs here.

## The chain, and where each link lives

* **Resonance is the return closing.** The orientation binary asks whether the `k`-fold return lands
  on itself (`ClosesAt k ↔ Even k`). `MinimalBinaryIsTheOrientationCharacter` proves the return's
  non-reinforcing locus is empty exactly when it closes — on the discrete base
  (`base_reinforces_everywhere_iff_closes`) and on the spectral phase
  (`phase_reinforces_everywhere_iff_closes`), by routes that share no step (`both_registers_agree`) —
  and that the orientation character's own value group is Move 5's group by Move 5's own forcing.
* **It is a self-coincidence, not a driven response.** `ResonanceNoOtherFromUndifferentiation`
  derives from Q2/Q3 that the self-relation's spectral content carries **no external referent** — its
  source/sink role is undifferentiated, source *is* sink. A driver would be a second distinguished
  role, which Q3 forbids. There is nothing for a resonance here to be a response *to*.
* **The harmonic ladder is the deck.** Harmonic `n` carries `deck n = e^{2πi/n}`, and §2 proves that
  deck is a **primitive** `n`-th root of unity: the harmonic index is the *order* of the loop's
  sub-deck, not a label attached to one. The integers indexing harmonics are the return's winding
  numbers — `GPNStrongIntegerBase` constructs ℤ as the return loop's degree and
  `TheDeckIsTheDegreeSpectrum` ties deck to degree generator-for-generator.

## What is proved here that was not

Four statements, none of them assembly:

1. **`deck_is_primitive_root`** — `IsPrimitiveRoot (deck n) n`. The shipped
   `SelfInverseHarmonicEdge` settles the order only at `n ∣ 2`; this gives every `n`, so "harmonic
   `n`" names the ℤ/n and cannot name any other cyclic group.
2. **`nothing_between`** — a modulus is met on its lattice and **strictly nowhere else**: for
   `0 < x < m` the residue is non-zero. Resonance has no partial neighbourhood; there is no
   "nearly closed".
3. **`orient_ne_zero`** and `off_resonance_is_reversal_not_silence` — off the lattice the character
   does not *vanish*, it **reverses**. This is the sharpest departure from the classical picture,
   where off-resonance response decays to zero.
4. **`joint_closure_of_coprime`** — for coprime moduli, joint closure happens exactly on the product
   lattice. `ThreeModuliOneLattice.both_closed_iff_six` is the `(2,3)` instance; the general law is
   here, and it is what any commensurability statement must run through.

## Where RET's resonance is NOT the classical one

* **It is a binary, not a peak.** The character is two-valued (`orient_two_valued`) and never zero.
  So there is no resonance curve, no linewidth, no `Q`. That is a structural prediction of the
  theory, and the absence of a lineshape here should not be read as a missing derivation.
* **It has no driver.** See the no-external-referent link above.
* **And it climbs.** One traversal returns the corner class *exactly*
  (`cycle_returns_the_corner`) while advancing the scale by one systole, `exp systole = φ²`
  (`cycle_radial_gain`). A classical harmonic oscillator returns in **both** registers; RET's returns
  in the isometric one and climbs in the radial one, the two welded by `pitch · systole = 2π`.
  `pure_return_is_refuted` records that the classical variant is false here, with a witness.

`Resonant k` is `ClosesAt k`: the `k`-fold return landing on itself. Only ratios survive a common
rescaling (`TheConversionIsThePitch.interval_is_scale_free`), so a resonance ladder fixes a ratio
spectrum; its scale is the one calibration. 0-sorry, no `native_decide`.
-/

import RET.Convergence.MinimalBinaryIsTheOrientationCharacter
import RET.Convergence.SelfInverseHarmonicEdge
import RET.Convergence.ResonanceNoOtherFromUndifferentiation
import RET.Convergence.TheDeckIsTheDegreeSpectrum
import RET.Neuro.ThreeModuliOneLattice
import RET.Neuro.ClosureCycleIsForcedAtEveryLevel
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.HarmonicResonanceIsTheReturn

open RET.Convergence.MinimalBinaryIsTheOrientationCharacter
  (ClosesAt closesAt_iff_even baseAction phaseAction base_reinforces_everywhere_iff_closes
   phase_reinforces_everywhere_iff_closes both_registers_agree)
open RET.Convergence.TheCollapseReinforcesExactlyOnTheWeld (NonReinforcingLocus)
open RET.Convergence.OrientationBinaryAndSystoleDoubling (orient orient_two_valued orient_eq_neg_one_pow)
open RET.Convergence.SelfInverseHarmonicEdge (deck deck_one deck_two deck_four edge_characterization)
open RET.Neuro.WeldIsCarryNotErasure (residue)
open RET.Neuro.LevelLatticeIsBothRegisters (residue_eq_zero_iff)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter (phi systole)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch)

/-! ## §1 — a resonance is the return closing, and it has no external referent -/

/-- **A resonance at depth `k`**: the `k`-fold return lands on itself rather than on its mirror. This
is the shipped orientation binary, named for what it is. -/
abbrev Resonant (k : ℕ) : Prop := ClosesAt k

/-- **F (re-exported) — RESONANCE IS MOVE 5'S BINARY.** The `k`-fold return acting on the discrete
base reinforces everywhere — its non-reinforcing locus is empty — exactly when it is resonant. -/
theorem resonance_is_move5s_binary (k : ℕ) :
    IsEmpty (NonReinforcingLocus (baseAction k)) ↔ Resonant k :=
  base_reinforces_everywhere_iff_closes k

/-- **F (re-exported) — and both registers return the same verdict**, on the discrete base and on the
spectral phase, by routes that share no step. -/
theorem resonance_is_register_independent (k : ℕ) :
    (IsEmpty (NonReinforcingLocus (baseAction k)) ↔ Resonant k) ∧
    (IsEmpty (NonReinforcingLocus (phaseAction k)) ↔ Resonant k) ∧
    (IsEmpty (NonReinforcingLocus (baseAction k)) ↔
      IsEmpty (NonReinforcingLocus (phaseAction k))) :=
  ⟨base_reinforces_everywhere_iff_closes k, phase_reinforces_everywhere_iff_closes k,
   both_registers_agree k⟩

/-- **F (re-exported) — resonance is closure at even depth.** -/
theorem resonance_iff_even (k : ℕ) : Resonant k ↔ Even k := closesAt_iff_even k

/-- **F (re-exported) — A RESONANCE CARRIES NO EXTERNAL REFERENT.** Its source/sink role is
undifferentiated — source *is* sink — so there is no second, distinguished role for it to be a
response *to*. This is what makes a RET resonance a self-coincidence rather than a driven response,
and it comes from Q2/Q3, not from the spectral coordinate. -/
theorem resonance_has_no_external_referent (ρ : ℂ)
    (h : Subsingleton (RET.Convergence.ResonanceNoOtherFromUndifferentiation.SourceSink ρ)) :
    RET.Convergence.SpectralGPNStrongInstantiation.NoExternalReferent ρ :=
  RET.Convergence.ResonanceNoOtherFromUndifferentiation.undifferentiated_is_noExternalReferent ρ h

/-! ## §2 — the harmonic ladder IS the deck: harmonic `n` is the loop's ℤ/n -/

/-- **F — HARMONIC `n`'s DECK IS A PRIMITIVE `n`-th ROOT OF UNITY.** So the harmonic index is the
**order** of the sub-deck it names, not a label attached to one: harmonic `n` is the loop's ℤ/n and
can be no other cyclic group. `SelfInverseHarmonicEdge` settles the order only at `n ∣ 2`
(`deck_sq_eq_one_iff`); this is every `n`. -/
theorem deck_is_primitive_root (n : ℕ) (hn : n ≠ 0) : IsPrimitiveRoot (deck n) n :=
  Complex.isPrimitiveRoot_exp n hn

/-- **F — so the deck closes at its own index.** -/
theorem deck_pow_self (n : ℕ) (hn : n ≠ 0) : deck n ^ n = 1 :=
  (deck_is_primitive_root n hn).pow_eq_one

/-- **F — and at no smaller one.** The harmonic's period is exactly `n`: this is what makes the
ladder a ladder rather than a list. -/
theorem deck_no_smaller_period (n : ℕ) (hn : n ≠ 0) :
    ∀ j : ℕ, 0 < j → j < n → deck n ^ j ≠ 1 := by
  intro j hj0 hjn h
  have := (deck_is_primitive_root n hn).eq_orderOf
  have hdvd : n ∣ j := (deck_is_primitive_root n hn).dvd_of_pow_eq_one j h
  have := Nat.le_of_dvd hj0 hdvd
  omega

/-- **F (re-exported) — the harmonic index is a WINDING.** A forward step of the return advances the
deck by exactly one generator, so the integer indexing a harmonic is the return loop's own degree,
not an imported index. -/
theorem harmonic_index_is_a_winding {α : Type} (n : ℤ) :
    ∃ g : RET.Convergence.GPNStrongReturnFlow.GenC α,
      RET.Convergence.TheDeckIsTheDegreeSpectrum.winding g =
        RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct.deckHom n :=
  RET.Convergence.TheDeckIsTheDegreeSpectrum.every_deck_point_is_a_winding n

/-- **F (re-exported) — only `n ∣ 2` is register-presentable.** The measured register hosts a
harmonic's deck as a value exactly at `n = 1` and `n = 2`, and the edge `n = 2` is the unique one
whose *mediation* the register cannot host. The ladder above the edge is reached by mediation, which
exits and re-enters one double cover down. -/
theorem register_presentable_harmonics {n : ℕ} (hn : 1 ≤ n) :
    ((∃ r : ℝ, deck n = (r : ℂ)) ∧ ¬ ∃ x : ℝ, ((x : ℂ)) ^ 2 = deck n) ↔ n = 2 :=
  edge_characterization hn

/-! ## §3 — selectivity: exactly on the lattice, and nothing in between -/

/-- **Closure at modulus `m`**: the residue vanishes. -/
def Closed (m x : ℝ) : Prop := residue m x = 0

/-- **F (re-exported) — closure holds exactly on the modulus' lattice.** -/
theorem closed_iff_lattice {m : ℝ} (hm : m ≠ 0) (x : ℝ) :
    Closed m x ↔ ∃ n : ℤ, x = (n : ℝ) * m :=
  residue_eq_zero_iff hm x

/-- **F — NOTHING IN BETWEEN.** Strictly inside a period the residue is non-zero, so closure is met
on the lattice and **strictly nowhere else**. There is no neighbourhood of a resonance in which it
partially holds, and no "nearly closed": the condition is met or it is not. -/
theorem nothing_between {m x : ℝ} (hm : 0 < m) (h0 : 0 < x) (hx : x < m) : ¬ Closed m x := by
  have hfl : (⌊x / m⌋ : ℤ) = 0 := by
    apply Int.floor_eq_zero_iff.mpr
    constructor
    · exact le_of_lt (div_pos h0 hm)
    · rw [div_lt_one hm]; exact hx
  unfold Closed residue
  rw [hfl]
  push_cast
  linarith

/-- **F — the character never vanishes.** -/
theorem orient_ne_zero (k : ℕ) : orient k ≠ 0 := by
  rcases orient_two_valued k with h | h <;> rw [h] <;> decide

/-- **F — OFF RESONANCE IS REVERSAL, NOT SILENCE.** The character takes exactly two values and is
never zero: away from closure the return does not fail to happen, it happens **mirrored**. This is
the sharpest departure from the classical picture, in which off-resonance response decays to zero —
and it is why there is no lineshape to derive. -/
theorem off_resonance_is_reversal_not_silence (k : ℕ) :
    (orient k = 1 ∨ orient k = -1) ∧ orient k ≠ 0 ∧ (¬ Resonant k → orient k = -1) := by
  refine ⟨orient_two_valued k, orient_ne_zero k, ?_⟩
  intro h
  rcases orient_two_valued k with h1 | h1
  · exact absurd h1 h
  · exact h1

/-- **F (assembled) — resonance is a BINARY, not a peak.** Two values, never a third, never zero, and
nothing partial between lattice points. So the theory has no resonance curve, no linewidth and no
`Q` — that is a structural prediction, not an unfinished derivation. -/
theorem resonance_is_binary_not_a_peak (k : ℕ) {m x : ℝ}
    (hm : 0 < m) (h0 : 0 < x) (hx : x < m) :
    (orient k = 1 ∨ orient k = -1) ∧ orient k ≠ 0 ∧ ¬ Closed m x :=
  ⟨orient_two_valued k, orient_ne_zero k, nothing_between hm h0 hx⟩

/-! ## §4 — commensurability: coprime moduli close jointly exactly on the product -/

/-- **F — THE COMMENSURABILITY LAW.** Two coprime moduli are jointly closed exactly on the lattice of
their product. This is what any statement about two resonances re-phasing must run through, and it is
the general form of the shipped `(2,3) ↦ 6` instance. -/
theorem joint_closure_of_coprime {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hcop : Nat.Coprime p q) (x : ℝ) :
    (Closed (p : ℝ) x ∧ Closed (q : ℝ) x) ↔ ∃ n : ℤ, x = (n : ℝ) * ((p : ℝ) * (q : ℝ)) := by
  have hpR : ((p : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hqR : ((q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  rw [Closed, Closed, residue_eq_zero_iff hpR, residue_eq_zero_iff hqR]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hR : (a : ℝ) * (p : ℝ) = (b : ℝ) * (q : ℝ) := by rw [← ha, hb]
    have hZ : a * (p : ℤ) = b * (q : ℤ) := by exact_mod_cast hR
    have hcopZ : IsCoprime ((q : ℕ) : ℤ) ((p : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr hcop.symm
    have hdvd : ((q : ℕ) : ℤ) ∣ a :=
      hcopZ.dvd_of_dvd_mul_right ⟨b, by rw [hZ]; ring⟩
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨c, ?_⟩
    rw [ha, hc]
    push_cast
    ring
  · rintro ⟨n, rfl⟩
    exact ⟨⟨n * q, by push_cast; ring⟩, ⟨n * p, by push_cast; ring⟩⟩

/-- **F — the `(2,3)` case, from the general law.** Two and three are coprime, so their joint closure
is the six-lattice — the shipped instance recovered rather than restated. -/
theorem coprime_two_three_closes_at_six (x : ℝ) :
    (Closed 2 x ∧ Closed 3 x) ↔ ∃ n : ℤ, x = (n : ℝ) * 6 := by
  have h := joint_closure_of_coprime (p := 2) (q := 3) (by norm_num) (by norm_num) (by decide) x
  norm_num at h
  exact h

/-- **F (re-exported) — and the shipped instance itself.** The orientation refinement and the aspect
refinement of the closure lattice have both returned exactly at `6`. -/
theorem the_shipped_two_three_instance (x : ℝ) :
    (RET.Neuro.ThreeModuliOneLattice.OrientationClosed x ∧
      RET.Neuro.ThreeModuliOneLattice.AspectClosed x) ↔ ∃ n : ℤ, x = (n : ℝ) * 6 :=
  RET.Neuro.ThreeModuliOneLattice.both_closed_iff_six x

/-- **F — coprimality is doing the work.** For moduli sharing a factor the joint lattice is *not* the
product: `2` and `4` are jointly closed at `4`, not at `8`. So the law above is a statement about
coprime moduli and not a generic one. -/
theorem coprimality_is_load_bearing :
    Closed 2 (4 : ℝ) ∧ Closed 4 (4 : ℝ) ∧ ¬ ∃ n : ℤ, (4 : ℝ) = (n : ℝ) * 8 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [closed_iff_lattice (by norm_num)]; exact ⟨2, by norm_num⟩
  · rw [closed_iff_lattice (by norm_num)]; exact ⟨1, by norm_num⟩
  · rintro ⟨n, hn⟩
    have h8 : (n : ℝ) * 8 = 4 := hn.symm
    have : (2 * n : ℤ) = 1 := by
      have : ((2 * n : ℤ) : ℝ) = 1 := by push_cast; linarith
      exact_mod_cast this
    omega

/-! ## §5 — RET's resonance climbs: the isometric register returns, the radial advances -/

/-- **F (re-exported) — one traversal returns the corner class exactly.** -/
theorem the_counts_return (z : ℂ) :
    RET.Neuro.ClosureCycleIsForcedAtEveryLevel.SameCorner
      (RET.Neuro.ClosureCycleIsForcedAtEveryLevel.cycleLift z) z :=
  RET.Neuro.ClosureCycleIsForcedAtEveryLevel.cycle_returns_the_corner z

/-- **F (re-exported) — while the scale advances by one systole**, whose exponential is `φ²`. -/
theorem the_scale_climbs (z : ℂ) :
    (RET.Neuro.ClosureCycleIsForcedAtEveryLevel.cycleLift z).re = z.re + systole ∧
    Real.exp systole = phi ^ 2 :=
  ⟨RET.Neuro.ClosureCycleIsForcedAtEveryLevel.cycle_radial_gain z,
   RET.Neuro.ClosureCycleIsForcedAtEveryLevel.radial_gain_is_phi_squared⟩

/-- **F (re-exported) — SO THE PURE-RETURN VARIANT IS FALSE.** A classical harmonic oscillator returns
in both registers; here the radial coordinate strictly increases on every traversal. The classical
picture is not an approximation to this one — it is refuted, with a witness. -/
theorem pure_return_is_refuted (z : ℂ) :
    (RET.Neuro.ClosureCycleIsForcedAtEveryLevel.cycleLift z).re ≠ z.re :=
  RET.Neuro.ClosureCycleIsForcedAtEveryLevel.refutes_cover_returns z

/-- **F (assembled) — resonance-with-climb.** The counts return exactly and the scale has advanced:
the two registers do different things on one traversal, and the classical variant in which both
return is refuted. -/
theorem resonance_climbs (z : ℂ) :
    RET.Neuro.ClosureCycleIsForcedAtEveryLevel.SameCorner
      (RET.Neuro.ClosureCycleIsForcedAtEveryLevel.cycleLift z) z ∧
    (RET.Neuro.ClosureCycleIsForcedAtEveryLevel.cycleLift z).re = z.re + systole ∧
    (RET.Neuro.ClosureCycleIsForcedAtEveryLevel.cycleLift z).re ≠ z.re :=
  ⟨the_counts_return z, (the_scale_climbs z).1, pure_return_is_refuted z⟩

/-! ## §6 — capstone -/

/-- **F (capstone) — harmonic resonance is the return, and it is not the classical notion.**

(i) A resonance is the return closing, which is exactly the return's non-reinforcing locus being
empty — reached independently in both registers.
(ii) It carries no external referent (Q2/Q3): a self-coincidence, not a driven response.
(iii) Harmonic `n`'s deck is a **primitive** `n`-th root of unity, so the index is the order of the
sub-deck it names; and that index is a winding of the return loop. Only `n ∣ 2` is register-
presentable, with the edge's mediation exiting.
(iv) Selectivity is a lattice condition with **nothing in between**, and off the lattice the
character does not vanish but **reverses** — so resonance is a binary, not a peak, and the theory
has no lineshape by construction.
(v) Coprime moduli close jointly exactly on the product lattice, which is the general law behind any
re-phasing statement and recovers the shipped `(2,3) ↦ 6`.
(vi) And one traversal returns the counts exactly while the scale climbs by `φ²` — the classical
pure-return picture is refuted, not approximated. -/
theorem harmonic_resonance_is_the_return :
    (∀ k : ℕ, IsEmpty (NonReinforcingLocus (baseAction k)) ↔ Resonant k) ∧
    (∀ k : ℕ, Resonant k ↔ Even k) ∧
    (∀ n : ℕ, n ≠ 0 → IsPrimitiveRoot (deck n) n) ∧
    (∀ n : ℕ, 1 ≤ n →
      (((∃ r : ℝ, deck n = (r : ℂ)) ∧ ¬ ∃ x : ℝ, ((x : ℂ)) ^ 2 = deck n) ↔ n = 2)) ∧
    (∀ m x : ℝ, 0 < m → 0 < x → x < m → ¬ Closed m x) ∧
    (∀ k : ℕ, (orient k = 1 ∨ orient k = -1) ∧ orient k ≠ 0) ∧
    (∀ p q : ℕ, p ≠ 0 → q ≠ 0 → Nat.Coprime p q → ∀ x : ℝ,
      ((Closed (p : ℝ) x ∧ Closed (q : ℝ) x) ↔ ∃ n : ℤ, x = (n : ℝ) * ((p : ℝ) * (q : ℝ)))) ∧
    (∀ z : ℂ, RET.Neuro.ClosureCycleIsForcedAtEveryLevel.SameCorner
        (RET.Neuro.ClosureCycleIsForcedAtEveryLevel.cycleLift z) z ∧
      (RET.Neuro.ClosureCycleIsForcedAtEveryLevel.cycleLift z).re ≠ z.re) :=
  ⟨resonance_is_move5s_binary, resonance_iff_even,
   deck_is_primitive_root, fun _ hn => register_presentable_harmonics hn,
   fun m x hm h0 hx => nothing_between hm h0 hx,
   fun k => ⟨orient_two_valued k, orient_ne_zero k⟩,
   fun p q hp hq hcop x => joint_closure_of_coprime hp hq hcop x,
   fun z => ⟨the_counts_return z, pure_return_is_refuted z⟩⟩

/-! ## Axiom footprint -/

#print axioms resonance_is_move5s_binary
#print axioms resonance_is_register_independent
#print axioms resonance_iff_even
#print axioms resonance_has_no_external_referent
#print axioms deck_is_primitive_root
#print axioms deck_pow_self
#print axioms deck_no_smaller_period
#print axioms harmonic_index_is_a_winding
#print axioms register_presentable_harmonics
#print axioms closed_iff_lattice
#print axioms nothing_between
#print axioms orient_ne_zero
#print axioms off_resonance_is_reversal_not_silence
#print axioms resonance_is_binary_not_a_peak
#print axioms joint_closure_of_coprime
#print axioms coprime_two_three_closes_at_six
#print axioms the_shipped_two_three_instance
#print axioms coprimality_is_load_bearing
#print axioms the_counts_return
#print axioms the_scale_climbs
#print axioms pure_return_is_refuted
#print axioms resonance_climbs
#print axioms harmonic_resonance_is_the_return

end RET.Convergence.HarmonicResonanceIsTheReturn
