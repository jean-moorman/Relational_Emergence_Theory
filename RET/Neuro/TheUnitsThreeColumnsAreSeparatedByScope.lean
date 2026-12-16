/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheUnitsThreeColumnsAreSeparatedByScope — the register action cannot tell the unit's three views
  apart, because two maps with the same action on both registers are the same map; what separates
  them is what each reading DETERMINES, and on that the three land on three of the four
  determination profiles with the fourth empty

## Why the register route fails, and why that is a theorem here

`TheUnitsInternalCoupling` instantiates the **bridge** column's endomorphism at the unit — the one
carrying the multiplier, hence the radial drive. The obvious next move is to give the discrete and
spectral columns their endomorphisms the same way, by their action on the two registers. **That move
is unavailable, and this module proves it is** (`register_action_does_not_separate`): a face has
exactly two registers, so two maps agreeing on both are *equal*. A reading that advances the winding
and leaves the radial alone is one map, not two — so "the count step" and "the phase rotation" cannot
be two columns of anything.

The separator is therefore not what a reading *does* but what it *determines*, which is the scope
vocabulary the substrate already derives: `ScopeIsIndexedByTheVertex` computes a scope from two
position bits, and `DeterminationBitsMirrorThePositionBits` shows those bits are
(*determined at a bounded stage*, *determined by the whole*) with one of the four combinations empty.

## The three readings of one unit depth

A unit has a depth. The three views are three readings of it:

  * **discrete** — `discreteRead d = d % B`, the level's own digit (`GranularLevels.digitAt 0`);
  * **bridge** — `bridgeRead d = scaleAddress d`, the magnitude on the one ruler;
  * **spectral** — `spectralRead d = ofInt d`, the whole tower of rung readings.

and they carry three different determination profiles:

  * discrete is **non-injective** (`discrete_is_lossy`) and iterating it recovers nothing
    (`discrete_not_determined_by_the_whole`) — it *destroys*, bits `(no, no)`;
  * spectral has **no rung that determines** (`spectral_no_rung_determines`) while the **whole family
    does** (`spectral_whole_family_determines`) — it *defers*, bits `(no, yes)`;
  * bridge is **injective** (`bridge_is_finite_exact`) — one reading fixes the content, bits
    `(yes, yes)`.

**And the sharp one:** discrete and spectral agree on the first bit and differ on the second
(`discrete_and_spectral_differ_only_in_the_whole`). Destroying and deferring are not two degrees of
one thing — they are the same answer to the bounded question and opposite answers to the whole one.
That is what makes them two columns, and it is a statement about determination that no statement
about registers could have made.

The fourth profile `(yes, no)` is empty, and not by inspection: determination is monotone in the
probe family, so nothing determined at a bounded stage is undetermined by a family containing it
(`DeterminationBitsMirrorThePositionBits.fourth_determination_combination_empty`, re-exported).

## Honest scope

F (0-sorry, no `native_decide`, this module): that two maps with the same two-register action are
equal; the three readings; the discrete reading's non-injectivity and its blindness under iteration;
the spectral reading's rung-by-rung indeterminacy and its determination by the whole family; the
bridge reading's injectivity; the pairwise separation; and the empty fourth profile.

**IDENTIFIED, named not proved:** that these three readings *are* the internal coupling's three
columns at the unit. What is proved is that they carry the three determination profiles the three
scopes carry, and that no two of them can be separated by register action. The step from "carries the
scope" to "is the column" is the standing trinary-scope reading.

**NOT claimed:** an endomorphism for the discrete or spectral column. A reading is not a motion. This
module says what the two non-bridge columns *determine*; whether either carries a motion of its own,
and what it would be, is not settled here — and the register route to it is closed by §1.

No domain term occurs in any statement.

**The modulus.** Statements here are at the modulus `base` (or its powers), the per-rung count of
non-reinforcing cells. Among moduli that count closures, the carry whose firing on the rungs is derived
is the one-rung carry (`TheCarryBetweenLevelsHasModulusOneRung.derivedOnRungs_carryFires_iff`).
-/

import RET.Neuro.TheUnitsInternalCoupling
import RET.Neuro.GranularLevels
import RET.Neuro.DeterminationBitsMirrorThePositionBits
import RET.Foundations.GroundedRoutes.Correspondences.TowerLimitOnlyScope
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheUnitsThreeColumnsAreSeparatedByScope

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (scaleAddress scaleAddress_injective)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch)
open RET.Foundations.GroundedRoutes.Correspondences.TowerLimitOnlyScope
  (TowerElement ofInt no_rung_determines all_rungs_determine finite_content_is_pinned
   maximal maximal_is_not_finite)
open RET.Neuro.ScopeIsIndexedByTheVertex (Scope)
open RET.Neuro.DeterminationBitsMirrorThePositionBits
  (determinationProfile fourth_determination_combination_empty)

/-! ## §1 — the register action cannot separate two readings -/

/-- **F — TWO MAPS WITH THE SAME TWO-REGISTER ACTION ARE THE SAME MAP.** A face has exactly two
registers, so an action is completely specified by what it does to each; two readings that agree on
both are equal, not two.

This closes the register route to the remaining columns: a reading that leaves the radial coordinate
alone and advances the winding is **one** map, so "the count step" and "the phase rotation" cannot be
two distinct columns. Whatever separates the views, it is not their action. -/
theorem register_action_does_not_separate (f g : ℂ → ℂ) (a : ℝ)
    (hf : ∀ s, (f s).re = s.re ∧ (f s).im = s.im + a)
    (hg : ∀ s, (g s).re = s.re ∧ (g s).im = s.im + a) : f = g := by
  funext s
  apply Complex.ext
  · rw [(hf s).1, (hg s).1]
  · rw [(hf s).2, (hg s).2]

/-- **F — and the winding-advance is inhabited**, so §1 rules out a real alternative rather than
quantifying over an empty class: there *is* such a map. -/
theorem winding_advance_exists (a : ℝ) :
    ∃ f : ℂ → ℂ, ∀ s, (f s).re = s.re ∧ (f s).im = s.im + a :=
  ⟨fun s => ⟨s.re, s.im + a⟩, fun s => ⟨rfl, rfl⟩⟩

/-! ## §2 — the three readings of one unit depth -/

/-- The modulus, off the shipped level ladder. -/
def B : ℤ := RET.Neuro.GranularLevels.b

theorem B_eq : B = 3 := RET.Neuro.GranularLevels.b_eq

theorem B_ne_zero : B ≠ 0 := by rw [B_eq]; norm_num

/-- **The discrete reading**: the level's own digit — the depth against the modulus. This is
`GranularLevels.digitAt 0`. -/
def discreteRead (d : ℤ) : ℤ := d % B

theorem discreteRead_is_digitAt_zero (d : ℤ) :
    discreteRead d = RET.Neuro.GranularLevels.digitAt 0 d :=
  (RET.Neuro.GranularLevels.digitAt_zero d).symm

/-- **The bridge reading**: the magnitude on the one ruler. -/
noncomputable def bridgeRead (d : ℤ) : ℝ := scaleAddress (d : ℝ)

/-- **The spectral reading**: the whole tower of rung readings. -/
def spectralRead (d : ℤ) : TowerElement := ofInt d

/-! ## §3 — the discrete reading DESTROYS -/

theorem discreteRead_zero : discreteRead 0 = 0 := by simp [discreteRead]

theorem discreteRead_B : discreteRead B = 0 := by simp [discreteRead]

/-- **F — the discrete reading is not injective.** Two distinct depths a modulus apart read alike, so
a single reading does not fix the content. -/
theorem discrete_is_lossy : ¬ Function.Injective discreteRead := by
  intro hinj
  have h : (0 : ℤ) = B := hinj (by rw [discreteRead_zero, discreteRead_B])
  rw [B_eq] at h
  exact absurd h (by norm_num)

/-- **F — AND ITERATING RECOVERS NOTHING.** Two distinct depths agree at *every* stage of repeated
reading, so more reading is not more data. This is the second determination bit answered **no**: the
discrete column destroys what it carries rather than deferring it. -/
theorem discrete_not_determined_by_the_whole :
    ∃ x y : ℤ, x ≠ y ∧ ∀ n : ℕ, (discreteRead^[n + 1]) x = (discreteRead^[n + 1]) y := by
  refine ⟨0, B, ?_, fun n => ?_⟩
  · rw [B_eq]; norm_num
  · rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      discreteRead_zero, discreteRead_B]

/-! ## §4 — the spectral reading DEFERS -/

/-- **F (re-exported) — no single rung determines the content.** At every rung there are two distinct
tower elements that read alike there. -/
theorem spectral_no_rung_determines (k : ℕ) :
    ∃ x y : TowerElement, x ≠ y ∧ x.view k = y.view k :=
  no_rung_determines k

/-- **F (re-exported) — but the whole family does.** Two tower elements agreeing at every rung are
equal: the content is carried by the family and by no member of it. This is the second determination
bit answered **yes**, which is exactly where the spectral column parts from the discrete one. -/
theorem spectral_whole_family_determines (x y : TowerElement)
    (h : ∀ k, x.view k = y.view k) : x = y :=
  all_rungs_determine x y h

/-- **F (re-exported) — and the scope is a distinction, not a description.** A unit's own depth is
pinned at some finite rung, while the tower carries content that is no finite depth at all — so
"limit-only" separates something rather than describing everything. -/
theorem spectral_scope_is_a_distinction (n : ℤ) (hn : 0 ≤ n) :
    (∃ k : ℕ, (spectralRead n).view k = n) ∧ spectralRead n ≠ maximal :=
  ⟨finite_content_is_pinned n hn, maximal_is_not_finite n hn⟩

/-! ## §5 — the bridge reading is FINITE-EXACT -/

/-- **F — the bridge reading is injective.** One reading fixes the depth: the first determination bit
answered **yes**, which neither other column can answer. -/
theorem bridge_is_finite_exact : Function.Injective bridgeRead := by
  intro a b h
  have hr : (a : ℝ) = (b : ℝ) := scaleAddress_injective h
  exact_mod_cast hr

/-! ## §6 — THE SEPARATION -/

/-- **F — THE SHARP ONE: discrete and spectral differ exactly in the whole.** Neither is determined
by a single reading; the spectral is determined by its whole family and the discrete is not. So they
are not two degrees of one scope — they give the same answer to the bounded question and opposite
answers to the whole one. Destroying and deferring, at the unit. -/
theorem discrete_and_spectral_differ_only_in_the_whole :
    (∃ x y : ℤ, x ≠ y ∧ ∀ n : ℕ, (discreteRead^[n + 1]) x = (discreteRead^[n + 1]) y) ∧
    (∀ x y : TowerElement, (∀ k, x.view k = y.view k) → x = y) :=
  ⟨discrete_not_determined_by_the_whole, spectral_whole_family_determines⟩

/-- **F — and the bridge parts from both at the first bit.** It is injective; the discrete is not,
and the spectral has no rung that determines. Three readings, three answers. -/
theorem bridge_parts_from_both :
    Function.Injective bridgeRead ∧
    (¬ Function.Injective discreteRead) ∧
    (∀ k : ℕ, ∃ x y : TowerElement, x ≠ y ∧ x.view k = y.view k) :=
  ⟨bridge_is_finite_exact, discrete_is_lossy, spectral_no_rung_determines⟩

/-- **F (re-exported) — the fourth profile is empty**, and not by inspection: determination is
monotone in the probe family, so nothing determined at a bounded stage is undetermined by a family
containing it. Three profiles realized, one excluded — the same shape as the position side's
excluded vertex. -/
theorem the_fourth_profile_is_empty (s : Scope) : determinationProfile s ≠ (true, false) :=
  fourth_determination_combination_empty s

/-- **F — the three profiles the three scopes carry.** -/
theorem the_three_profiles :
    determinationProfile Scope.lossy = (false, false) ∧
    determinationProfile Scope.finiteExact = (true, true) ∧
    determinationProfile Scope.limitOnly = (false, true) := by
  refine ⟨rfl, rfl, rfl⟩

/-! ## §7 — capstone -/

/-- **F (capstone) — the unit's three columns are separated by scope, not by register action.**

(i) Two maps with the same action on both registers are the **same map**, and such maps exist — so
the register route to the remaining columns is closed, not merely unhelpful.
(ii) The discrete reading is non-injective and iterating it recovers nothing: it destroys.
(iii) The spectral reading is determined by no rung and by its whole family: it defers.
(iv) The bridge reading is injective: one reading fixes the content.
(v) So discrete and spectral agree on the bounded question and differ on the whole one, the bridge
parts from both at the bounded one, and the fourth profile is empty because determination is monotone
in the probe family. -/
theorem the_units_three_columns_are_separated_by_scope :
    (∀ (f g : ℂ → ℂ) (a : ℝ),
      (∀ s, (f s).re = s.re ∧ (f s).im = s.im + a) →
      (∀ s, (g s).re = s.re ∧ (g s).im = s.im + a) → f = g) ∧
    (¬ Function.Injective discreteRead) ∧
    (∃ x y : ℤ, x ≠ y ∧ ∀ n : ℕ, (discreteRead^[n + 1]) x = (discreteRead^[n + 1]) y) ∧
    (∀ k : ℕ, ∃ x y : TowerElement, x ≠ y ∧ x.view k = y.view k) ∧
    (∀ x y : TowerElement, (∀ k, x.view k = y.view k) → x = y) ∧
    Function.Injective bridgeRead ∧
    (∀ s : Scope, determinationProfile s ≠ (true, false)) :=
  ⟨register_action_does_not_separate, discrete_is_lossy, discrete_not_determined_by_the_whole,
   spectral_no_rung_determines, spectral_whole_family_determines, bridge_is_finite_exact,
   the_fourth_profile_is_empty⟩

/-! ## Axiom footprint -/

#print axioms register_action_does_not_separate
#print axioms winding_advance_exists
#print axioms discreteRead_is_digitAt_zero
#print axioms discrete_is_lossy
#print axioms discrete_not_determined_by_the_whole
#print axioms spectral_no_rung_determines
#print axioms spectral_whole_family_determines
#print axioms spectral_scope_is_a_distinction
#print axioms bridge_is_finite_exact
#print axioms discrete_and_spectral_differ_only_in_the_whole
#print axioms bridge_parts_from_both
#print axioms the_fourth_profile_is_empty
#print axioms the_three_profiles
#print axioms the_units_three_columns_are_separated_by_scope

end RET.Neuro.TheUnitsThreeColumnsAreSeparatedByScope
