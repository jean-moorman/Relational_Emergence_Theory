/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheLadderIsTheAspectCountAndTheRungCount — a ladder on the domain's own aspect carrier: the
  modulus is a cardinality, the ratio law is a theorem, the ladder terminates, it realigns with the
  orientation refinement at a computable place, and its content is a probe family

## The shape

`LadderShape` carries the domain's **aspect carrier**, how many rungs it has, and that the orientation
refinement `2` is coprime to the aspect count. Nothing RET derives is a field:

* **the modulus is a cardinality** — `Fintype.card` of the aspect carrier (`modulus`), which at CA-0 is
  the trinary's, the `base` `WeldIsCarryNotErasure` reaches three ways (`base_eq_card_aspect`);
* **the ratio law is a theorem** — a level is a digit of the depth (`GranularLevels`), so the period
  `m^{k+1}` and the tick `m^k` are definitions and consecutive rungs stand in ratio the modulus by one
  line about exponents (`ratio_law`, `tick_ratio_law`);
* **the ladder terminates** — the rung count is consumed by the span (`span_eq`,
  `top_rung_is_the_span_of_the_bottom`), and the CA-0 instance takes it from the passage's own
  cardinality.

## What follows

* **Calibration-freeness** — every ratio survives a common rescaling (`ratios_are_calibration_free`).
* **The realignment** — with `2` coprime to the modulus it is coprime to `m^k` at every rung
  (`orientation_coprime_at_every_rung`), so the two close jointly exactly on the `2·m^k` lattice
  (`realignment_at_a_rung`, via the shipped `joint_closure_of_coprime`).
* **The ladder's content is a probe family** (§5) — agreement at a rung is congruence modulo its
  period, `GranularLevels.EligibleAt`'s relation; under it a bounded range of depths is finite-exact,
  the whole of `ℤ` limit-only (`everything_limitOnly`, `toIrreducibilityShape_unique_generative`), and **no region is lossy**
  (`no_lossy_region`): the whole family of rungs determines every region. The deck
  (`TheGluingFloorIsBoundedDetermination`) realises the lossy and limit-only profiles and no
  non-degenerate finite-exact one; each carrier lacks one profile, and a different one.

The CA-0 instance (§6) has modulus `3`, rung count the passage's seven, ratio `3` at every rung, span
`729` and realignment at `2·3^k`, as named theorems.

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheGluingFloorIsBoundedDetermination
import RET.Convergence.HarmonicResonanceIsTheReturn
import RET.Neuro.RhythmLadderIsTheCouplingPassage
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheLadderIsTheAspectCountAndTheRungCount

open RET.Convergence.TheGluingFloorIsBoundedDetermination (IrreducibilityShape)
open RET.Neuro.DeterminationBitsMirrorThePositionBits (Determines determines_mono)
open RET.Convergence.HarmonicResonanceIsTheReturn (Closed joint_closure_of_coprime)

/-! ## §1 — the shape: the modulus is a cardinality, not a parameter -/

/-- **A ladder shape.** The domain supplies its **aspect carrier** and how many rungs it has; the
modulus is that carrier's cardinality. Nothing is free that RET derives: there is no `modulus` field
and no `ratio_law` field, because §2–§3 compute both.

The coprimality field is the orientation refinement's independence from the ladder — the condition
`§4`'s realignment needs, and a genuine check on a domain rather than a convenience. -/
structure LadderShape where
  /-- the domain's own aspects. -/
  Asp : Type
  /-- and that they are finitely many. -/
  aspFin : Fintype Asp
  /-- the ladder refines: more than one aspect. -/
  one_lt_aspects : 1 < @Fintype.card Asp aspFin
  /-- the orientation refinement is independent of the ladder's modulus. -/
  coprime_orientation : Nat.Coprime 2 (@Fintype.card Asp aspFin)
  /-- how many rungs the ladder has. It terminates. -/
  rungs : ℕ
  /-- and it has at least one. -/
  rungs_pos : 0 < rungs

namespace LadderShape

variable (L : LadderShape)

/-- **The modulus, derived**: the number of aspects. Not a field. -/
def modulus : ℕ := @Fintype.card L.Asp L.aspFin

theorem one_lt_modulus : 1 < L.modulus := L.one_lt_aspects

theorem modulus_pos : 0 < L.modulus := by have := L.one_lt_modulus; omega

/-- **The period of rung `k`**, defined rather than fielded: how often the rung's own digit
repeats. -/
def period (k : ℕ) : ℕ := L.modulus ^ (k + 1)

/-- **The tick of rung `k`**: how often it changes. -/
def tick (k : ℕ) : ℕ := L.modulus ^ k

theorem period_pos (k : ℕ) : 0 < L.period k := pow_pos L.modulus_pos _

theorem tick_pos (k : ℕ) : 0 < L.tick k := pow_pos L.modulus_pos _

/-! ## §2 — the ratio law, as a theorem -/

/-- **F — THE RATIO LAW, DERIVED.** Consecutive rungs stand in ratio exactly the modulus. In
`LadderShape` it is not a field: it is one line about exponents, and the modulus it names is the
aspect count. -/
theorem ratio_law (k : ℕ) : L.period (k + 1) = L.modulus * L.period k := by
  unfold period; ring

/-- **F — and the same on the tick convention.** Stating both is the point: a ratio spectrum cannot
depend on whether a rung is measured by when it changes or by when it repeats. -/
theorem tick_ratio_law (k : ℕ) : L.tick (k + 1) = L.modulus * L.tick k := by
  unfold tick; ring

/-- **F — the two conventions differ by one common factor**, which is why they give the same
ratios. -/
theorem period_is_modulus_times_tick (k : ℕ) : L.period k = L.modulus * L.tick k := by
  unfold period tick; ring

/-- **F — the spectrum is geometric**, so the whole ladder is fixed by the aspect count. -/
theorem period_is_geometric (k : ℕ) : L.period k = L.modulus ^ k * L.period 0 := by
  unfold period; ring

/-- **The span of the ladder**: the ratio between its top rung and its bottom one. This is what the
rung count is for — `period` is the formula that generates a rung, and `rungs` is how many of them
the ladder has, so the span is where termination becomes content. -/
def span : ℕ := L.modulus ^ (L.rungs - 1)

/-- **F — the span is the modulus to the rung count less one**, and it is finite: an unbounded index
would have no span at all. -/
theorem span_eq : L.span = L.modulus ^ (L.rungs - 1) := rfl

/-- **F — and the top rung's period is the span times the bottom rung's.** -/
theorem top_rung_is_the_span_of_the_bottom :
    L.period (L.rungs - 1) = L.span * L.period 0 := by
  rw [L.period_is_geometric (L.rungs - 1), span_eq]

/-! ## §3 — only ratios: calibration-freeness -/

/-- **F — the ratio at every rung is the modulus.** The prediction, stated. -/
theorem the_ratio_is_the_modulus (k : ℕ) :
    (L.period (k + 1) : ℝ) / (L.period k : ℝ) = (L.modulus : ℝ) := by
  have hk : (L.period k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (L.period_pos k).ne'
  rw [L.ratio_law k]
  push_cast
  field_simp

/-- **F — and it survives any common rescaling.** Move 4 forbids an absolute duration, so only
ratios are observable; a domain's level structure is therefore testable **without knowing its
absolute scale**, which is what makes this the family's best measurement target — there is no
calibration to fit, hence nothing to fit. -/
theorem ratios_are_calibration_free (c : ℝ) (hc : c ≠ 0) (k : ℕ) :
    (c * (L.period (k + 1) : ℝ)) / (c * (L.period k : ℝ))
      = (L.period (k + 1) : ℝ) / (L.period k : ℝ) :=
  mul_div_mul_left _ _ hc

/-- **F — the ladder is strictly increasing**, so the rungs are genuinely ordered. -/
theorem period_strictMono (k : ℕ) : L.period k < L.period (k + 1) := by
  rw [L.ratio_law k]
  have h1 := L.period_pos k
  have h2 := L.one_lt_modulus
  nlinarith

/-! ## §4 — the realignment: the family's discriminating prediction -/

/-- **F — the orientation refinement is coprime to EVERY rung.** From coprimality with the modulus,
`2` is coprime to `m^k` at every height, so the two refinements never merge — not merely at the base
but all the way up. -/
theorem orientation_coprime_at_every_rung (k : ℕ) : Nat.Coprime 2 (L.modulus ^ k) :=
  Nat.Coprime.pow_right k L.coprime_orientation

/-- **F — SO THE LADDER AND THE ORIENTATION REALIGN EXACTLY AT `2·m^k`.** Joint closure happens on
the product lattice and nowhere else, at every rung, via the shipped general commensurability law.

The prediction is calibration-free: the modulus at every rung, and a computable re-phasing place. -/
theorem realignment_at_a_rung (k : ℕ) (x : ℝ) :
    (Closed ((2 : ℕ) : ℝ) x ∧ Closed ((L.modulus ^ k : ℕ) : ℝ) x) ↔
      ∃ n : ℤ, x = (n : ℝ) * (((2 : ℕ) : ℝ) * ((L.modulus ^ k : ℕ) : ℝ)) :=
  joint_closure_of_coprime (by norm_num) (pow_pos L.modulus_pos k).ne'
    (L.orientation_coprime_at_every_rung k) x

end LadderShape

/-! ## §5 — the ladder's content IS a probe family

The cross-family work records that lifting a scope label to the two determination bits needs content
borne at a position together with a probe family, and that none is shipped. A ladder carries one: the
content is a depth, the probes are the rungs, and agreement at rung `k` is congruence modulo the
rung's own period — which is `GranularLevels.EligibleAt`'s relation, generalised to an arbitrary
modulus. -/

/-- Two depths **agree at rung `k`** when they are congruent modulo that rung's period. -/
def ladderAgree (m : ℕ) (k : ℕ) (x y : ℤ) : Prop := ((m : ℤ)) ^ (k + 1) ∣ (x - y)

/-- The bounded probe family: the rungs up to `N`. -/
def boundedRungs (N : ℕ) : Set ℕ := {k | k ≤ N}

/-- The whole probe family. -/
def allRungs : Set ℕ := Set.univ

theorem boundedRungs_sub (N : ℕ) : boundedRungs N ⊆ allRungs := fun _ _ => Set.mem_univ _

/-- **F — an elementary unboundedness fact**, proved here rather than cited so no API drift can
touch it: above one, the powers outrun their exponent. -/
theorem nat_lt_pow {m : ℕ} (hm : 1 < m) : ∀ n : ℕ, n < m ^ n
  | 0 => by norm_num
  | (n + 1) => by
      have ih : n < m ^ n := nat_lt_pow hm n
      have h1 : 1 ≤ m ^ n := Nat.one_le_pow _ _ (by omega)
      have h2 : m ^ (n + 1) = m ^ n * m := pow_succ m n
      nlinarith

/-- **F — THE WHOLE FAMILY DETERMINES, ALWAYS.** Two depths congruent at every rung are equal: the
periods grow without bound, so a nonzero difference would have to exceed itself. -/
theorem whole_determines {m : ℕ} (hm : 1 < m) (P : ℤ → Prop) :
    Determines (ladderAgree m) allRungs P := by
  intro x y _ _ h
  by_contra hne
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
  set d : ℕ := (x - y).natAbs with hd
  have hdpos : 0 < d := Int.natAbs_pos.mpr hsub
  have hdvd : ((m : ℤ)) ^ (d + 1) ∣ (x - y) := h d (Set.mem_univ _)
  have hle : ((m : ℤ)) ^ (d + 1) ≤ |x - y| :=
    Int.le_of_dvd (abs_pos.mpr hsub) ((dvd_abs _ _).mpr hdvd)
  have hlt : d < m ^ (d + 1) :=
    lt_of_lt_of_le (nat_lt_pow hm d) (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have habs : |x - y| = (d : ℤ) := by rw [hd]; exact (Int.abs_eq_natAbs _)
  have hcast : ((m : ℤ)) ^ (d + 1) = ((m ^ (d + 1) : ℕ) : ℤ) := by push_cast; ring
  rw [habs, hcast] at hle
  have : m ^ (d + 1) ≤ d := by exact_mod_cast hle
  omega

/-- **F — SO THE LADDER'S CONTENT HAS NO LOSSY REGION.** Every region is determined by the whole
family of rungs, so none carries the discrete pole's profile. The arithmetic route realises the
bridge and spectral scopes and provably not the discrete one — the mirror of the deck, which realises
the discrete and spectral ones and no non-degenerate bridge region. Each carrier is blind to one
scope, and to a different one. -/
theorem no_lossy_region {m : ℕ} (hm : 1 < m) (P : ℤ → Prop) :
    ¬ (¬ Determines (ladderAgree m) (boundedRungs 0) P ∧
       ¬ Determines (ladderAgree m) allRungs P) :=
  fun h => h.2 (whole_determines hm P)

/-- A **bounded range** of depths: below the period of rung `N`. -/
def boundedRange (m N : ℕ) : ℤ → Prop := fun x => 0 ≤ x ∧ x < ((m : ℤ)) ^ (N + 1)

/-- **F — a bounded range is FINITE-EXACT.** The rungs up to `N` determine it: two depths in the
range congruent modulo the rung-`N` period differ by less than that period, hence not at all. -/
theorem boundedRange_boundedDetermined {m N : ℕ} (hm : 1 < m) :
    Determines (ladderAgree m) (boundedRungs N) (boundedRange m N) := by
  rintro x y ⟨hx0, hx1⟩ ⟨hy0, hy1⟩ h
  have hdvd : ((m : ℤ)) ^ (N + 1) ∣ (x - y) := h N (le_refl N)
  by_contra hne
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hle : ((m : ℤ)) ^ (N + 1) ≤ |x - y| :=
    Int.le_of_dvd (abs_pos.mpr hsub) ((dvd_abs _ _).mpr hdvd)
  rcases abs_cases (x - y) with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at hle <;> omega

/-- **F — while the whole of `ℤ` is LIMIT-ONLY.** No bounded family of rungs determines it — the
empty depth and one full rung-`N` period agree up to `N` — and the whole family does. -/
theorem everything_limitOnly {m : ℕ} (hm : 1 < m) (N : ℕ) :
    ¬ Determines (ladderAgree m) (boundedRungs N) (fun _ : ℤ => True) ∧
    Determines (ladderAgree m) allRungs (fun _ : ℤ => True) := by
  refine ⟨fun h => ?_, whole_determines hm _⟩
  have hmpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm.le
  have hpow : (0 : ℤ) < ((m : ℤ)) ^ (N + 1) := pow_pos hmpos _
  have key : (0 : ℤ) = ((m : ℤ)) ^ (N + 1) := by
    refine h 0 (((m : ℤ)) ^ (N + 1)) trivial trivial ?_
    intro k hk
    show ((m : ℤ)) ^ (k + 1) ∣ (0 - ((m : ℤ)) ^ (N + 1))
    have : ((m : ℤ)) ^ (k + 1) ∣ ((m : ℤ)) ^ (N + 1) :=
      pow_dvd_pow _ (by simpa [boundedRungs] using Nat.succ_le_succ hk)
    simpa using this.neg_right
  omega

/-! ### the shape a ladder yields -/

/-- Two regions: a bounded range and the whole line. -/
inductive LadderRegion
  | bounded | everything
  deriving DecidableEq, Repr

/-- **F — A LADDER YIELDS AN IRREDUCIBILITY SHAPE.** Content is a depth, probes are rungs, agreement
is congruence at a rung. The bounded range is finite-exact and the whole line is limit-only
(`toIrreducibilityShape_unique_generative`), so the irreducible position is **derived** rather than
named.

This is the payoff from the cross-family work: a content-with-probes of exactly the shape the
agreement needs. It is not yet an assignment of that content to CA-0's positions — see the header. -/
def toIrreducibilityShape (m N : ℕ) : IrreducibilityShape LadderRegion where
  Content := ℤ
  Probe := ℕ
  agree := ladderAgree m
  bounded := boundedRungs N
  whole := allRungs
  bounded_sub := boundedRungs_sub N
  borne := fun r => match r with
    | .bounded => boundedRange m N
    | .everything => fun _ => True

/-- **F — a ladder's shape has exactly one generative region, the whole line.** The bounded range is
determined by its bounded rungs, and the whole line by every rung and by no bounded part. -/
theorem toIrreducibilityShape_unique_generative {m : ℕ} (hm : 1 < m) (N : ℕ) :
    ∃! p, (toIrreducibilityShape m N).Generative p := by
  refine ⟨LadderRegion.everything, everything_limitOnly hm N, ?_⟩
  rintro y ⟨hy1, hy2⟩
  cases y with
  | bounded => exact absurd (boundedRange_boundedDetermined hm) hy1
  | everything => rfl

/-! ## §6 — the CA-0 instance: the modulus and the rung count, as named theorems -/

open RET.Neuro.WeldIsCarryNotErasure (Aspect aspect_card base base_eq_three base_eq_card_aspect)

/-- **F — the CA-0 ladder.** Its aspect carrier is the trinary and its rung count is the passage's
length. -/
def ca0Ladder : LadderShape where
  Asp := Aspect
  aspFin := inferInstance
  one_lt_aspects := by rw [aspect_card]; norm_num
  coprime_orientation := by rw [aspect_card]; decide
  rungs := Fintype.card RET.Convergence.CanonicalCouplingOrder.Coupling
  rungs_pos := by rw [RET.Neuro.RhythmLadderIsTheCouplingPassage.seven_couplings]; norm_num

/-- **F — ITS MODULUS IS THE TRINARY'S CARDINALITY, AND IT IS THREE.** Not a parameter that happens
to be three: the aspect count, which `WeldIsCarryNotErasure` reaches three independent ways. -/
theorem ca0_modulus_is_three : ca0Ladder.modulus = 3 ∧ base = Fintype.card Aspect :=
  ⟨aspect_card, base_eq_card_aspect⟩

/-- **F — and its rung count is the passage's length.** Seven rungs because seven couplings, which is
what bounds the ladder; `RhythmLadderIsTheCouplingPassage` states the anchoring behind it. -/
theorem ca0_rungs_are_the_passage :
    ca0Ladder.rungs = Fintype.card RET.Convergence.CanonicalCouplingOrder.Coupling := rfl

/-- **F — and the CA-0 ladder's span is `3⁶ = 729`.** The rung count is consumed here rather than
carried: seven rungs at ratio three give a span of `729`, which is the shipped
`the_span_is_three_to_the_six` reached from the aspect count and the passage length instead of from
the rank. -/
theorem ca0_span_is_729 : ca0Ladder.span = 729 := by
  rw [LadderShape.span_eq, ca0_modulus_is_three.1, ca0_rungs_are_the_passage,
    RET.Neuro.RhythmLadderIsTheCouplingPassage.seven_couplings]
  norm_num

/-- **F — the CA-0 ladder's ratio is three at every rung, and calibration-free.** -/
theorem ca0_ratio (k : ℕ) (c : ℝ) (hc : c ≠ 0) :
    (ca0Ladder.period (k + 1) : ℝ) / (ca0Ladder.period k : ℝ) = 3 ∧
    (c * (ca0Ladder.period (k + 1) : ℝ)) / (c * (ca0Ladder.period k : ℝ))
      = (ca0Ladder.period (k + 1) : ℝ) / (ca0Ladder.period k : ℝ) := by
  refine ⟨?_, ca0Ladder.ratios_are_calibration_free c hc k⟩
  rw [ca0Ladder.the_ratio_is_the_modulus k, ca0_modulus_is_three.1]
  norm_num

/-- **F — and its realignment is at `2·3^k`**, which at the first rung is the shipped `6`. -/
theorem ca0_realignment (k : ℕ) (x : ℝ) :
    (Closed ((2 : ℕ) : ℝ) x ∧ Closed ((ca0Ladder.modulus ^ k : ℕ) : ℝ) x) ↔
      ∃ n : ℤ, x = (n : ℝ) * (((2 : ℕ) : ℝ) * ((ca0Ladder.modulus ^ k : ℕ) : ℝ)) :=
  ca0Ladder.realignment_at_a_rung k x

/-! ## §7 — capstone -/

/-- **F (capstone) — the ladder is the aspect count and the rung count.**

(i) The modulus is not a field: it is the cardinality of the domain's own aspect carrier, so a domain
with the wrong modulus fails rather than being accommodated.
(ii) The ratio law is not a field either — it is one line about exponents, on both the period and the
tick conventions, and the spectrum is geometric in the modulus.
(iii) Only ratios are observable and they survive any common rescaling, so the family is testable
without an absolute scale.
(iv) With the orientation refinement coprime to the modulus, the two are coprime at **every** rung and
realign exactly on the `2·m^k` lattice.
(v) The ladder's content is a probe family: congruence at a rung makes a bounded range finite-exact
and the whole line limit-only, so a ladder **yields an irreducibility shape** with its irreducible
position derived.
(vi) And that content has **no lossy region at all** — the arithmetic route is blind to the discrete
scope, as the deck is blind to the bridge one.
(vii) The CA-0 ladder's modulus is the trinary's cardinality, three; its rung count is the passage's
seven; its ratio is three at every rung; and its realignment is at `2·3^k`. -/
theorem the_ladder_is_the_aspect_count_and_the_rung_count :
    (∀ (L : LadderShape) (k : ℕ), L.period (k + 1) = L.modulus * L.period k) ∧
    (∀ (L : LadderShape) (k : ℕ),
      (L.period (k + 1) : ℝ) / (L.period k : ℝ) = (L.modulus : ℝ)) ∧
    (∀ (L : LadderShape) (c : ℝ), c ≠ 0 → ∀ k : ℕ,
      (c * (L.period (k + 1) : ℝ)) / (c * (L.period k : ℝ))
        = (L.period (k + 1) : ℝ) / (L.period k : ℝ)) ∧
    (∀ (L : LadderShape) (k : ℕ), Nat.Coprime 2 (L.modulus ^ k)) ∧
    (∀ (L : LadderShape) (k : ℕ) (x : ℝ),
      (Closed ((2 : ℕ) : ℝ) x ∧ Closed ((L.modulus ^ k : ℕ) : ℝ) x) ↔
        ∃ n : ℤ, x = (n : ℝ) * (((2 : ℕ) : ℝ) * ((L.modulus ^ k : ℕ) : ℝ))) ∧
    (∀ {m : ℕ}, 1 < m → ∀ P : ℤ → Prop, Determines (ladderAgree m) allRungs P) ∧
    (ca0Ladder.modulus = 3 ∧
      ca0Ladder.rungs = Fintype.card RET.Convergence.CanonicalCouplingOrder.Coupling) :=
  ⟨fun L k => L.ratio_law k,
   fun L k => L.the_ratio_is_the_modulus k,
   fun L c hc k => L.ratios_are_calibration_free c hc k,
   fun L k => L.orientation_coprime_at_every_rung k,
   fun L k x => L.realignment_at_a_rung k x,
   fun hm P => whole_determines hm P,
   ⟨ca0_modulus_is_three.1, ca0_rungs_are_the_passage⟩⟩

/-! ## Axiom footprint -/

#print axioms LadderShape.ratio_law
#print axioms LadderShape.tick_ratio_law
#print axioms LadderShape.period_is_geometric
#print axioms LadderShape.span_eq
#print axioms LadderShape.top_rung_is_the_span_of_the_bottom
#print axioms LadderShape.the_ratio_is_the_modulus
#print axioms LadderShape.ratios_are_calibration_free
#print axioms LadderShape.period_strictMono
#print axioms LadderShape.orientation_coprime_at_every_rung
#print axioms LadderShape.realignment_at_a_rung
#print axioms nat_lt_pow
#print axioms whole_determines
#print axioms no_lossy_region
#print axioms boundedRange_boundedDetermined
#print axioms everything_limitOnly
#print axioms toIrreducibilityShape
#print axioms toIrreducibilityShape_unique_generative
#print axioms ca0Ladder
#print axioms ca0_modulus_is_three
#print axioms ca0_rungs_are_the_passage
#print axioms ca0_span_is_729
#print axioms ca0_ratio
#print axioms ca0_realignment
#print axioms the_ladder_is_the_aspect_count_and_the_rung_count

end RET.Convergence.TheLadderIsTheAspectCountAndTheRungCount
