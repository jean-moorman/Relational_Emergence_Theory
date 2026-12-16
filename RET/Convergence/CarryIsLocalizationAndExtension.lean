/-
Copyright (c) 2026 RET program. GPL-3.0.

# CarryIsLocalizationAndExtension — the carry's two components ARE Move 4's localization and its
  extension; they are co-emergent because neither is faithful alone; and the modulus that fixes who
  may couple is the same modulus that fixes how long a level's cycle is

## What was missing

Four results stood in the substrate with nothing joining them:

  · `WeldIsCarryNotErasure.carry_conserves` — a depth splits as `residue + m · carried`;
  · `GranularLevels` — eligibility at level `k` is congruence mod `b^{k+1}`, and level `k`'s digit
    has period `b^{k+1}`;
  · `EscapeRequiresLocalization` — an escaping quantity is not a finite object and can be held only
    by a cutoff, which is a localization;
  · `Move4LocalizationToEverything` — on a *generated* arena localization is not forbidden; only
    **underived** localization is.

Read together they say something none of them says alone: **the carry is the localization that
escape demands, and its two components are Move 4's two modalities.** This module states that.

## The direction of the forcing

The chain runs from the dynamics to the timing, not the other way round.

1. **The floor admits no motion.** Under undeterminedness every level of the endomorphism tower is a
   subsingleton (`IteratedSelfRelation.Subsingleton_IterEndo`) — every self-relation at every order
   is the identity. Not "no time": no possible motion.
2. **Dynamics enters as non-idempotence**, algebraically and with no temporal parameter. The outward
   leg acts by `−φ` and is not idempotent (`outward_nonidempotent`), while an idempotent face can
   only ever be the return leg (`idempotent_is_downward`). **Motion** *is* non-idempotence.
   *(Corrected 2026-09-03: this read "Generation *is* non-idempotence", and generation is not what
   non-idempotence names — both legs are non-idempotent (`downward_nonidempotent`) and generation is
   decided positionally, `OnlyTheCascadeGenerates.generative_iff_integration`. The chain below is
   unaffected: it needs some non-idempotent expanding motion, and has one either way.)*
3. **Non-idempotence forces escape.** Two outward half-turns are one full closure
   (`outward_sq_is_downward`, `(−φ)² = φ²`), so iteration expands and the depth exceeds every bound
   (`depth_unbounded`).
4. **Escape forces localization** — `EscapeRequiresLocalization.eigenmode_bounded_iff_critical`: an
   unbounded mode is admissible only via a cutoff.
5. **But the localization cannot be an erasure**: `erase_not_injective`, and a sink that carries no
   distinction is no sink (`PlasticRegisterIsForced.sink_subsingleton_forces_injective`).
6. **So it is the carry — and the carry is two things at once.** `residue` is bounded by the modulus
   (a *place*); `carried` ascends without bound (a *count*).

## The co-emergence, as a theorem

Neither component is faithful on its own and the pair is:

  > `localization_alone_is_lossy` — `residue m` identifies `0` with `m`;
  > `extension_alone_is_lossy` — `carried m` identifies `0` with `m/2`;
  > `carry_injective` — the pair loses nothing.

That is why they arrive together rather than one after the other. A place without a history and a
history without a place are each strictly lossy; only the pair conserves, and the pair is the output
of a single division with remainder.

## The one modulus

`GranularLevels` fixes locality and timing with the same number, and this module states the
coincidence directly rather than leaving it to be noticed:

  > `colocal_with_its_own_history_exactly_at_the_period` — a depth is eligible with its own state one
  > full period later, and **not** one tick later;
  > `locality_and_history_are_one_modulus` — at the period both the eligibility and the clock have
  > returned; at one tick neither has.

and in its general form, `eligible_shares_every_digit`: co-locality at level `k` entails an identical
clock reading at *every* level down to `k`. Being co-local and having the same history are one
condition, not two that happen to agree.

## Honest scope

F (0-sorry, this module): `depth_unbounded`; `register_bounded_though_content_is_not`;
`residue_zero` / `residue_self` / `residue_half`; `localization_alone_is_lossy`;
`extension_alone_is_lossy`; `neither_alone_both_together`; the constructed `registerFace` and
`residueLocalizes` (the residue exhibited as an `InformativeLocalization` in Move 4's own sense, with
its non-degeneracy witnesses computed);
`colocal_with_its_own_history_exactly_at_the_period`; `eligible_shares_every_digit`;
`locality_and_history_are_one_modulus`; and the capstone. Every other statement is a re-export,
named at its source.

IDENTIFIED, and it is the module's whole point rather than something hidden in it: that `residue` is
Move 4's **localization** and `carried` its **extension**. What is *proved* is that `residue` is an
informative localization in Move 4's defined sense (`residueLocalizes`), that the two are jointly but
not separately faithful, and that one modulus governs both ladders. That the second component is what
Part I means by "extension" is the reading — it is unbounded, additive, and it is what the bounded
component cannot hold, which is what the word is doing there.

Axioms `{propext, Classical.choice, Quot.sound}` or less; no `native_decide`.
-/

import RET.Neuro.GranularLevels
import RET.Neuro.PlasticRegisterIsForced
import RET.Convergence.CouplingLegsAndAmbientFaces
import RET.Convergence.EscapeRequiresLocalization
import RET.Convergence.Move4LocalizationToEverything
import RET.Philosophy.IteratedSelfRelation
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.CarryIsLocalizationAndExtension

open RET.Neuro.WeldIsCarryNotErasure
  (base residue carried erase carry_conserves carry_injective erase_not_injective
   residue_lt residue_nonneg)
open RET.Neuro.GranularLevels
  (b b_eq b_pos one_lt_b b_pow_pos b_pow_ne digitAt EligibleAt digitAt_period digitAt_ticks
   finer_implies_coarser)
open RET.Convergence.CouplingLegsAndAmbientFaces
  (outwardLeg downwardLeg outward_nonidempotent outward_sq_is_downward idempotent_is_downward)
open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped (DistinguishingStructure)
open RET.Philosophy.Move4Localization (InformativeLocalization)

/-! ## §1 — the floor admits no motion -/

/-- **F (re-exported) — under undeterminedness every order of self-relation is a subsingleton.** The
static foundation is not merely without a time parameter; it admits no non-identity endomorphism at
any level of the tower, so nothing whatever can happen on it. -/
theorem the_floor_admits_no_motion {α : Type} [Subsingleton α] (n : ℕ) :
    Subsingleton (RET.Philosophy.IteratedSelfRelation.IterEndo α n) :=
  RET.Philosophy.IteratedSelfRelation.Subsingleton_IterEndo n

/-! ## §2 — dynamics enters as non-idempotence, with no temporal parameter -/

/-- **F (re-exported) — the outward leg is not idempotent.** This is where motion enters, and it
enters algebraically: an operation that is not idempotent cannot be already-done.

*Renamed 2026-09-03 from `generation_is_non_idempotence`.* The statement is unchanged and the
argument below is unaffected — it needs *some* non-idempotent expanding motion, which both legs
supply — but the old name asserted the claim `CouplingLegsAndAmbientFaces` retracted the same day.
Generation is **positional** (`OnlyTheCascadeGenerates.generative_iff_integration`), and both legs
are non-idempotent (`downward_nonidempotent`), so non-idempotence names motion here, not
generation. -/
theorem dynamics_enters_as_non_idempotence : outwardLeg ∘ outwardLeg ≠ outwardLeg :=
  outward_nonidempotent

/-- **F (re-exported) — and an idempotent face can only ever be the return leg.** So the
non-idempotence is not one option among several: within the faces this criterion reaches, the
outward leg is exactly the non-idempotent one. -/
theorem idempotence_is_only_ever_the_return {f : ℂ → ℂ} {mu : ℂ}
    (ha : RET.Convergence.OrientationExcludesIdempotence.ActsBy f mu) (hi : f ∘ f = f) :
    mu ≠ -1 ∧ ‖mu‖ ≤ 1 :=
  idempotent_is_downward ha hi

/-- **F (re-exported) — two generative half-turns are one full closure.** Iterating the generative
leg expands: `(−φ)² = φ²`. -/
theorem two_generations_are_one_closure : outwardLeg ∘ outwardLeg = downwardLeg :=
  outward_sq_is_downward

/-! ## §3 — non-idempotence forces escape -/

/-- The depth after `n` closures, on the level's own additive (log-scale) coordinate: one closure
advances the radial coordinate by one rung (`WaveCycleClosure.closureStep_re`). -/
noncomputable def depth (d₀ : ℝ) (n : ℕ) : ℝ := d₀ + n

/-- **F — the depth exceeds every bound.** Iterating the generative step accumulates without limit;
there is no bound at which the content stops arriving. -/
theorem depth_unbounded (d₀ C : ℝ) : ∃ n : ℕ, C < depth d₀ n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (C - d₀)
  exact ⟨n, by unfold depth; linarith⟩

/-- **F (re-exported) — and an escaping quantity is admissible only via a cutoff.** A globally
bounded mode sits exactly on the weld; off it the mode is unbounded and can be held only by
truncating — which is a localization. This is the step that makes the localization *demanded* by the
dynamics rather than presupposed by them. -/
theorem escape_requires_localization (ρ : ℂ) :
    (∃ C : ℝ, ∀ t : ℝ, ‖RET.Convergence.EscapeRequiresLocalization.eigenmode ρ t‖ ≤ C)
      ↔ ρ.re = 1 / 2 :=
  RET.Convergence.EscapeRequiresLocalization.eigenmode_bounded_iff_critical ρ

/-! ## §4 — the localization cannot be an erasure -/

/-- **F (re-exported) — the erasure loses content.** -/
theorem erasure_is_lossy : ¬ Function.Injective erase := erase_not_injective

/-- **F (re-exported) — and a sink that carries no distinction is no sink at all**, so a lossy
return cannot be rescued by an inert carrier. Whatever receives the content must itself distinguish,
which is what GPN-strong forbids of the ambient. -/
theorem an_inert_sink_is_no_sink {A B : Type} {f : A → B}
    (E : RET.Neuro.PlasticRegisterIsForced.Sink f) (hs : Subsingleton E.Carrier) :
    Function.Injective f :=
  RET.Neuro.PlasticRegisterIsForced.sink_subsingleton_forces_injective E hs

/-! ## §5 — the register stays bounded while the content does not -/

/-- **F — the two facts together, which is what makes the carry the available localization.** Every
level's own reading is bounded by the modulus, and the content it is a reading of is not bounded at
all. A bounded window on an unbounded quantity is exactly the cutoff §3 says the escape demands. -/
theorem register_bounded_though_content_is_not {m : ℝ} (hm : 0 < m) (d₀ : ℝ) :
    (∀ n : ℕ, residue m (depth d₀ n) < m) ∧ (∀ C : ℝ, ∃ n : ℕ, C < depth d₀ n) :=
  ⟨fun n => residue_lt hm, fun C => depth_unbounded d₀ C⟩

/-! ## §6 — THE CO-EMERGENCE: neither component is faithful alone, and the pair is -/

theorem residue_zero (m : ℝ) : residue m 0 = 0 := by
  unfold RET.Neuro.WeldIsCarryNotErasure.residue
  simp

theorem residue_self {m : ℝ} (hm : 0 < m) : residue m m = 0 := by
  unfold RET.Neuro.WeldIsCarryNotErasure.residue
  rw [div_self (ne_of_gt hm)]
  simp

private theorem floor_half : (⌊(1 : ℝ) / 2⌋ : ℤ) = 0 := by
  rw [Int.floor_eq_iff] <;> norm_num

theorem residue_half {m : ℝ} (hm : 0 < m) : residue m (m / 2) = m / 2 := by
  unfold RET.Neuro.WeldIsCarryNotErasure.residue
  rw [show m / 2 / m = 1 / 2 by field_simp]
  rw [floor_half]
  simp

theorem carried_zero (m : ℝ) : carried m 0 = 0 := by
  unfold RET.Neuro.WeldIsCarryNotErasure.carried
  simp

theorem carried_half {m : ℝ} (hm : 0 < m) : carried m (m / 2) = 0 := by
  unfold RET.Neuro.WeldIsCarryNotErasure.carried
  rw [show m / 2 / m = 1 / 2 by field_simp]
  exact floor_half

/-- **F — THE LOCALIZATION ALONE IS LOSSY.** The bounded component identifies a depth with that
depth one full modulus on: a place with no history cannot tell them apart. -/
theorem localization_alone_is_lossy {m : ℝ} (hm : 0 < m) :
    ¬ Function.Injective (residue m) := by
  intro h
  have hz : residue m 0 = residue m m := by rw [residue_zero, residue_self hm]
  have : (0 : ℝ) = m := h hz
  linarith

/-- **F — THE EXTENSION ALONE IS LOSSY.** The ascending component identifies a depth with that depth
half a modulus on: a history with no place cannot tell them apart either. -/
theorem extension_alone_is_lossy {m : ℝ} (hm : 0 < m) :
    ¬ Function.Injective (carried m) := by
  intro h
  have hz : carried m 0 = carried m (m / 2) := by rw [carried_zero, carried_half hm]
  have : (0 : ℝ) = m / 2 := h hz
  linarith

/-- **F — AND THE PAIR IS FAITHFUL.** Depth is recoverable from the two together.

This is the co-emergence, stated: a place without a history is strictly lossy, a history without a
place is strictly lossy, and the pair conserves. They are not two structures that happen to appear
together — they are the two outputs of one division with remainder, and the division is the only
return GPN-strong permits (§4). -/
theorem neither_alone_both_together {m : ℝ} (hm : 0 < m) :
    ¬ Function.Injective (residue m) ∧
    ¬ Function.Injective (carried m) ∧
    Function.Injective (fun d : ℝ => (residue m d, carried m d)) ∧
    (∀ d : ℝ, residue m d + m * (carried m d : ℝ) = d) :=
  ⟨localization_alone_is_lossy hm, extension_alone_is_lossy hm, carry_injective m,
   fun d => carry_conserves m d⟩

/-! ## §7 — the residue IS a localization, in Move 4's own sense -/

/-- The level's own two-valued reading of its bounded register: below the half-modulus or not. A
genuine distinguishing structure on the register, with both witnesses exhibited. -/
noncomputable def registerFace (m : ℝ) (hm : 0 < m) : DistinguishingStructure ℝ where
  predicate := fun x => x < m / 2
  yes_witness := ⟨0, by linarith⟩
  no_witness := ⟨m, by push_neg; linarith⟩

/-- **F — THE RESIDUE IS AN INFORMATIVE LOCALIZATION.** Move 4 defines a localization of `α` into a
modality `M` as a map `α → M` that is non-degenerate against `M`'s distinguishing structure — it must
reach both sides. The residue does: depth `0` lands below the half-modulus and depth `m/2` lands on
it. So the carry's bounded component is a localization in the defined sense, not by analogy to one.

The witnesses are computed (`residue_zero`, `residue_half`), which is what makes this a construction
rather than a claim. -/
noncomputable def residueLocalizes (m : ℝ) (hm : 0 < m) :
    InformativeLocalization ℝ ℝ (registerFace m hm) where
  where_in_M := residue m
  yes_inhabitant := ⟨0, by
    show residue m 0 < m / 2
    rw [residue_zero]; linarith⟩
  no_inhabitant := ⟨m / 2, by
    show ¬ (residue m (m / 2) < m / 2)
    rw [residue_half hm]; linarith⟩

/-- **F (re-exported) — and on a generated arena such a localization is LICENSED.** Move 4 propagated
forbids only *underived* localization; a localization sourced from the arena's own generation is
permitted. So refusing to localize a generated population is not caution — it is declining something
the principle allows. -/
theorem derived_localization_is_licensed {α X M : Type}
    (gen : RET.Convergence.GPNStrongPropagation.GeneratedFrom α X) (hα : α → False)
    {loc : DistinguishingStructure M} :
    ¬ ∃ iloc : InformativeLocalization X M loc,
        ¬ gen.Derived (iloc.toDistinguishingStructure).predicate :=
  RET.Convergence.Move4LocalizationToEverything.no_underived_informative_localization gen hα

/-! ## §8 — ONE MODULUS: locality and history are the same condition -/

/-- **F — a depth is co-local with its own state exactly one full period later, and NOT one tick
later.** The eligibility relation and the level's clock are locked to the same number: `b^{k+1}` is
both the modulus that decides who may couple and the period after which the level's reading returns.

This is the sharpest form of the identity — a thing becomes eligible with its own past precisely when
its clock comes round, and never sooner. -/
theorem colocal_with_its_own_history_exactly_at_the_period (k : ℕ) (x : ℤ) :
    EligibleAt k x (x + b ^ (k + 1)) ∧ ¬ EligibleAt k x (x + b ^ k) := by
  constructor
  · unfold RET.Neuro.GranularLevels.EligibleAt
    rw [show x - (x + b ^ (k + 1)) = -(b ^ (k + 1)) by ring]
    exact dvd_neg.mpr dvd_rfl
  · unfold RET.Neuro.GranularLevels.EligibleAt
    rw [show x - (x + b ^ k) = -(b ^ k) by ring]
    intro hdvd
    have hdvd' : b ^ (k + 1) ∣ b ^ k := dvd_neg.mp hdvd
    have hle : b ^ (k + 1) ≤ b ^ k := Int.le_of_dvd (b_pow_pos k) hdvd'
    have hlt : b ^ k < b ^ (k + 1) := by
      have hp := b_pow_pos k
      have hb := one_lt_b
      rw [show b ^ (k + 1) = b ^ k * b by ring]
      nlinarith
    omega

/-- **F (re-exported) — the clock side of the same two offsets.** At one full period the level's
digit has returned; at one tick it has not. -/
theorem the_clock_at_the_same_two_offsets (k : ℕ) (x : ℤ) :
    digitAt k (x + b ^ (k + 1)) = digitAt k x ∧ digitAt k (x + b ^ k) ≠ digitAt k x :=
  ⟨digitAt_period k x, digitAt_ticks k x⟩

/-- **F — THE JOIN. At one full period both the eligibility and the clock have returned; at one tick
neither has.** The two ladders do not merely share a modulus — they agree offset for offset, so
"co-local" and "same clock reading" are one condition rather than two that happen to coincide. -/
theorem locality_and_history_are_one_modulus (k : ℕ) (x : ℤ) :
    (EligibleAt k x (x + b ^ (k + 1)) ∧ digitAt k (x + b ^ (k + 1)) = digitAt k x) ∧
    (¬ EligibleAt k x (x + b ^ k) ∧ digitAt k (x + b ^ k) ≠ digitAt k x) :=
  ⟨⟨(colocal_with_its_own_history_exactly_at_the_period k x).1, digitAt_period k x⟩,
   ⟨(colocal_with_its_own_history_exactly_at_the_period k x).2, digitAt_ticks k x⟩⟩

/-- **F — the general form: CO-LOCALITY ENTAILS A SHARED HISTORY AT EVERY LEVEL DOWN TO `k`.** If two
depths are eligible at level `k` then their digits agree at *every* level `j ≤ k` — their clocks read
alike all the way down.

So locality is not a separate fact that timing must be reconciled with. Being co-local at a level and
having the same history through that level are the same condition, and the modulus is what makes them
the same. -/
theorem eligible_shares_every_digit (k j : ℕ) (hj : j ≤ k) (x t : ℤ)
    (h : b ^ (k + 1) ∣ t) : digitAt j (x + t) = digitAt j x := by
  have hdj : b ^ (j + 1) ∣ t := dvd_trans (pow_dvd_pow b (by omega)) h
  obtain ⟨c, hc⟩ := hdj
  subst hc
  unfold RET.Neuro.GranularLevels.digitAt
  rw [show b ^ (j + 1) * c = b ^ j * (b * c) by ring,
      Int.add_mul_ediv_left x (b * c) (b_pow_ne j)]
  simp [Int.add_mul_emod_self_left]

/-! ## §9 — capstone -/

/-- **F (capstone) — the carry is the localization escape demands, and its two components are
localization and extension, co-emergent under one modulus.**

(i) The static floor admits no motion at any order of self-relation.
(ii) Motion enters as **non-idempotence** — an algebraic property with no temporal parameter — and
the outward leg is non-idempotent, since idempotence can only ever be the return leg among the faces
that criterion reaches.
(iii) Iterating it expands, so the depth exceeds every bound; and an escaping quantity is admissible
only through a cutoff, which is a localization.
(iv) That localization cannot be an erasure, because an inert sink is no sink; so it is the carry.
(v) The carry's bounded component **is** an informative localization in Move 4's defined sense, with
its non-degeneracy witnesses computed — and on a generated arena that localization is licensed rather
than forbidden.
(vi) **Neither component is faithful alone and the pair is**: a place without a history and a history
without a place are each strictly lossy, and only the pair conserves. That is why they co-emerge.
(vii) And one modulus governs both: a depth is co-local with its own state exactly one period later
and not one tick sooner, the clock returns at exactly those offsets, and co-locality at level `k`
entails an identical reading at every level down to `k`. -/
theorem carry_is_localization_and_extension {m : ℝ} (hm : 0 < m) :
    (outwardLeg ∘ outwardLeg ≠ outwardLeg) ∧
    (outwardLeg ∘ outwardLeg = downwardLeg) ∧
    (∀ d₀ C : ℝ, ∃ n : ℕ, C < depth d₀ n) ∧
    (∀ d : ℝ, residue m d < m) ∧
    (¬ Function.Injective erase) ∧
    (¬ Function.Injective (residue m)) ∧
    (¬ Function.Injective (carried m)) ∧
    (Function.Injective (fun d : ℝ => (residue m d, carried m d))) ∧
    (∀ d : ℝ, residue m d + m * (carried m d : ℝ) = d) ∧
    (∀ (k : ℕ) (x : ℤ),
      (EligibleAt k x (x + b ^ (k + 1)) ∧ digitAt k (x + b ^ (k + 1)) = digitAt k x) ∧
      (¬ EligibleAt k x (x + b ^ k) ∧ digitAt k (x + b ^ k) ≠ digitAt k x)) ∧
    (∀ (k j : ℕ), j ≤ k → ∀ x t : ℤ, b ^ (k + 1) ∣ t → digitAt j (x + t) = digitAt j x) :=
  ⟨dynamics_enters_as_non_idempotence, two_generations_are_one_closure,
   fun d₀ C => depth_unbounded d₀ C,
   fun d => residue_lt hm,
   erasure_is_lossy,
   localization_alone_is_lossy hm, extension_alone_is_lossy hm, carry_injective m,
   fun d => carry_conserves m d,
   locality_and_history_are_one_modulus,
   fun k j hj x t h => eligible_shares_every_digit k j hj x t h⟩

/-! ## Axiom footprint -/

#print axioms the_floor_admits_no_motion
#print axioms dynamics_enters_as_non_idempotence
#print axioms two_generations_are_one_closure
#print axioms depth_unbounded
#print axioms escape_requires_localization
#print axioms erasure_is_lossy
#print axioms an_inert_sink_is_no_sink
#print axioms register_bounded_though_content_is_not
#print axioms residue_zero
#print axioms residue_self
#print axioms residue_half
#print axioms carried_zero
#print axioms carried_half
#print axioms localization_alone_is_lossy
#print axioms extension_alone_is_lossy
#print axioms neither_alone_both_together
#print axioms derived_localization_is_licensed
#print axioms colocal_with_its_own_history_exactly_at_the_period
#print axioms the_clock_at_the_same_two_offsets
#print axioms locality_and_history_are_one_modulus
#print axioms eligible_shares_every_digit
#print axioms carry_is_localization_and_extension

end RET.Convergence.CarryIsLocalizationAndExtension
