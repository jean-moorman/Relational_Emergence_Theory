/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheContactHasNoFraction — a partial pull toward the mean is not idempotent, so it is not
  a return face: among the whole one-parameter family of fractional contacts exactly **one** is an
  identification, and it is the whole step. There is no fraction to stage with.

## The question this settles

The contact `midPair` closes a pair's gap completely, in one application. That is the **unmediated**
form — `equalise_gap_junctions` is exactly it, and gap junctions are by construction the pairs with
no mediator (`MutualForcingNoSelfMediation`, co-axial commuting pairs). The obvious guess for the
**mediated** form is that the mediator makes the identification *partial* — a fractional pull, staged
over several closures, with the fraction to be derived.

**There is no such fraction, and this module proves it rather than failing to find one.**

Take the whole one-parameter family, each member moving both sides a fraction `t` of the way to the
mean:

```
partialPair t P = ⟨ hi + t·(mean − hi),  lo + t·(mean − lo) ⟩
```

`t = 1` is `midPair` and `t = 0` is the identity. Every member conveys the mean exactly
(`partialPair_conveys_the_mean`) and scales the tension by `1 − t`
(`partialPair_scales_the_tension`). So on the four registers of
`TheGateAndTheContactAreOneObject` the family's multiplier is `(1−t, 1−t, 1, 1)`, and the question is
which values of `t` give an identification.

**Idempotence answers it, and answers it uniquely.** A return face is idempotent — *an
identification, not a permutation* — and applying the partial pull twice scales the tension by
`(1−t)²`. Idempotence therefore demands `(1−t)² = 1−t`, hence `t = 0` or `t = 1`
(`partialPair_idempotent_iff`). The identity is excluded separately: its fixed set is everything
while the exchange fixes only the diagonal, so it fails the weld clause
(`identity_fails_the_weld_clause`). Hence

  > **`only_the_whole_step_is_a_return_face`** — `IsReturnFace swapEnds (partialPair t) ↔ t = 1`.

## What this means for the mediated case

The gap-junction comment in the simulator reasons *"a partial pull would be a mediator with a
magnitude, which is exactly what the theorem denies"*. The instinct is right and the reason given is
not: a partial pull is excluded not because it smuggles a magnitude but because **it is not an
identification at all** — it fails idempotence, so it is a permutation of the pair rather than a
collapse of it. That is a statement about every fraction, at every locus, mediated or not.

So whatever the mediator changes, it is **not the size of the step**. The step has one size. What is
left for mediation to vary is *when the step is admitted* — which is the gate, and the gate is the
other half of the same object (`TheGateAndTheContactAreOneObject`: the weld condition reads exactly
the two registers the contact annihilates). An unmediated pair has no gate and identifies at every
opportunity; a mediated pair identifies only when its gate passes.

**Staging is therefore gating, not fractioning** — and the accumulation between gate passages is
already forced elsewhere: no single afferent carries a unit from rest, because every width is at most
a half-turn (`DrivenUnit.no_single_afferent_fires_from_rest`), so a pair must accumulate across
several contributions before its gate can pass at all.

This is a dissolution, not a new constant. Nothing here introduces a rate, a fraction or a time.

## Honest scope

F (0-sorry, no `native_decide`, this module): the family and its two named members; that it conveys
the mean for every `t` and scales the tension by `1 − t`; that iterating squares that factor; that
idempotence holds exactly at `t ∈ {0,1}`; that the identity fails the weld clause; and the
biconditional that `t = 1` is the family's only return face.

NOT claimed: that staging **is** gating. That is the reading this result licenses by elimination —
the step has no fraction, so what mediation varies must be elsewhere — and elimination is not
derivation. What is proved is the negative: no fractional contact is an identification.

NOT claimed: any domain content. No domain term occurs in any statement.
-/

import RET.Neuro.TheGateAndTheContactAreOneObject
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheContactHasNoFraction

open Complex
open RET.Neuro.PairedSpiralTension (Pair tension)
open RET.Neuro.ReturnFaceDecidedAtEveryLevel (swapEnds midPair)
open RET.Neuro.TheContactIsTheCollapseFace (mean)
open RET.Neuro.TheGateAndTheContactAreOneObject (pair_eq_of_tension_and_mean)
open RET.Convergence.ReturnFaceIsTheSymmetrization (IsReturnFace)

/-! ## §1 — the fractional family -/

/-- The **partial contact** at fraction `t`: both sides moved a fraction `t` of the way to the mean.
`t = 1` is the contact itself and `t = 0` is the identity. -/
noncomputable def partialPair (t : ℂ) (P : Pair) : Pair :=
  ⟨P.hi + t * (mean P - P.hi), P.lo + t * (mean P - P.lo)⟩

/-! ## §2 — every member conveys the mean and scales the tension by `1 − t` -/

/-- **F — the whole family conveys the mean exactly.** Moving both sides toward the mean cannot move
the mean, whatever the fraction — so the two mean registers are untouched at every `t`, and the
family differs only in what it does to the difference. -/
theorem partialPair_conveys_the_mean (t : ℂ) (P : Pair) : mean (partialPair t P) = mean P := by
  show ((P.hi + t * (mean P - P.hi)) + (P.lo + t * (mean P - P.lo))) / 2 = mean P
  unfold mean
  ring

/-- **F — and scales the tension by `1 − t`.** So on the four registers the family's multiplier is
`(1−t, 1−t, 1, 1)`: the contact is the member at `t = 1`, where the first two become `0`. -/
theorem partialPair_scales_the_tension (t : ℂ) (P : Pair) :
    tension (partialPair t P) = (1 - t) * tension P := by
  show (P.hi + t * (mean P - P.hi)) - (P.lo + t * (mean P - P.lo)) = (1 - t) * (P.hi - P.lo)
  unfold mean
  ring

/-- **F — iterating squares the factor.** Two applications scale the tension by `(1−t)²`, which is
what idempotence has to reconcile with one application. -/
theorem partialPair_iterate_tension (t : ℂ) (P : Pair) :
    tension (partialPair t (partialPair t P)) = (1 - t) ^ 2 * tension P := by
  rw [partialPair_scales_the_tension, partialPair_scales_the_tension]
  ring

/-! ### The family's two named members, by the four-register coordinates

Both follow from §2 through `pair_recovered_from_the_four`'s underlying lemma: a pair is fixed by its
tension and its mean, and §2 computes both for every `t`. -/

/-- **F — at `t = 1` the family is the contact.** Its tension is `(1−1)·tension = 0`, which is
`midPair`'s, and its mean is `mean P`, which is also `midPair`'s. -/
theorem partialPair_one (P : Pair) : partialPair 1 P = midPair P :=
  pair_eq_of_tension_and_mean
    (by rw [partialPair_scales_the_tension,
            RET.Neuro.TheContactIsTheCollapseFace.midPair_annihilates_the_tension]; ring)
    (by rw [partialPair_conveys_the_mean,
            RET.Neuro.TheContactIsTheCollapseFace.midPair_conveys_the_mean])

/-- **F — and at `t = 0` it is the identity.** -/
theorem partialPair_zero (P : Pair) : partialPair 0 P = P :=
  pair_eq_of_tension_and_mean
    (by rw [partialPair_scales_the_tension]; ring)
    (partialPair_conveys_the_mean 0 P)

/-! ## §3 — idempotence holds exactly at `t = 0` and `t = 1` -/

/-- **F — a pair with non-zero tension exists**, so the family's behaviour on the difference register
is not vacuous. -/
theorem tension_witness : tension (⟨1, 0⟩ : Pair) = 1 := by
  show (1 : ℂ) - 0 = 1
  ring

/-- **F — IDEMPOTENCE FORCES `t ∈ {0, 1}`.** Applying the partial pull twice scales the tension by
`(1−t)²` and once by `(1−t)`; agreeing on a pair with non-zero tension forces `(1−t)² = 1−t`, whose
only roots are `t = 0` and `t = 1`. Conversely both of those are idempotent. -/
theorem partialPair_idempotent_iff (t : ℂ) :
    (∀ P : Pair, partialPair t (partialPair t P) = partialPair t P) ↔ (t = 0 ∨ t = 1) := by
  constructor
  · intro h
    have hP := h ⟨1, 0⟩
    have ht : (1 - t) ^ 2 * tension (⟨1, 0⟩ : Pair) = (1 - t) * tension (⟨1, 0⟩ : Pair) := by
      rw [← partialPair_iterate_tension, ← partialPair_scales_the_tension, hP]
    rw [tension_witness, mul_one, mul_one] at ht
    have hfac : (1 - t) * t = 0 := by linear_combination -ht
    rcases mul_eq_zero.mp hfac with h1 | h2
    · right; exact (sub_eq_zero.mp h1).symm
    · left; exact h2
  · rintro (rfl | rfl)
    · intro P; simp only [partialPair_zero]
    · intro P
      simp only [partialPair_one]
      exact RET.Neuro.SynapseIsTheMediator.the_contact_is_one_act P

/-! ## §4 — the identity is excluded by the weld clause -/

/-- **F — the exchange does not fix every pair.** Its fixed locus is the diagonal, and `⟨1,0⟩` is not
on it. -/
theorem swapEnds_does_not_fix_everything : swapEnds (⟨1, 0⟩ : Pair) ≠ (⟨1, 0⟩ : Pair) := by
  intro h
  have h1 : (0 : ℂ) = 1 := congrArg Pair.hi h
  norm_num at h1

/-- **F — so the identity fails the weld clause.** A return face's fixed set must be exactly the
exchange's; the identity fixes everything and the exchange does not, so `t = 0` is not a return face
even though it is idempotent. -/
theorem identity_fails_the_weld_clause : ¬ IsReturnFace swapEnds (partialPair 0) := by
  intro h
  have hfix : partialPair 0 (⟨1, 0⟩ : Pair) = (⟨1, 0⟩ : Pair) := partialPair_zero _
  exact swapEnds_does_not_fix_everything ((h.weld (⟨1, 0⟩ : Pair)).mp hfix)

/-! ## §5 — so the whole step is the family's only return face -/

/-- **F — THE RESULT: `t = 1` is the only fraction that is an identification.**

Forward: a return face is idempotent, so `t ∈ {0, 1}`; and `t = 0` fails the weld clause; so `t = 1`.
Backward: at `t = 1` the family is `midPair`, which is a return face
(`SynapseIsTheMediator.the_synapse_is_a_return_face`).

There is no partial contact. A fractional pull toward the mean is not a weaker identification — it is
not an identification at all, because it is not idempotent. -/
theorem only_the_whole_step_is_a_return_face (t : ℂ) :
    IsReturnFace swapEnds (partialPair t) ↔ t = 1 := by
  constructor
  · intro h
    rcases (partialPair_idempotent_iff t).mp h.idempotent with rfl | rfl
    · exact absurd h identity_fails_the_weld_clause
    · rfl
  · rintro rfl
    have hfun : partialPair 1 = midPair := funext partialPair_one
    rw [hfun]
    exact RET.Neuro.SynapseIsTheMediator.the_synapse_is_a_return_face

/-- **F — stated as the negative it is.** For every fraction other than the whole step, the partial
pull is not an identification. -/
theorem no_proper_fraction_is_a_contact (t : ℂ) (h : t ≠ 1) :
    ¬ IsReturnFace swapEnds (partialPair t) := by
  intro hc
  exact h ((only_the_whole_step_is_a_return_face t).mp hc)

/-- **F — and the exclusion is not vacuous: proper fractions genuinely act.** At `t = 1/2` the pull
moves a pair with non-zero tension and does not close it, so the family has members strictly between
the identity and the contact — they exist, they simply are not identifications. -/
theorem the_half_step_acts_but_does_not_close :
    tension (partialPair (1 / 2) (⟨1, 0⟩ : Pair)) = 1 / 2 ∧
    tension (partialPair (1 / 2) (⟨1, 0⟩ : Pair)) ≠ 0 := by
  have h : tension (partialPair (1 / 2) (⟨1, 0⟩ : Pair)) = 1 / 2 := by
    rw [partialPair_scales_the_tension, tension_witness]; ring
  exact ⟨h, by rw [h]; norm_num⟩

/-! ## §6 — capstone -/

/-- **F (capstone) — the contact has no fraction.**

(i) The fractional family `partialPair t` moves both sides a fraction `t` toward the mean, with
`t = 1` the contact and `t = 0` the identity.
(ii) Every member conveys the mean exactly and scales the tension by `1 − t`; two applications scale
it by `(1 − t)²`.
(iii) Idempotence — *an identification, not a permutation* — therefore holds exactly at `t = 0` and
`t = 1`.
(iv) The identity fails the weld clause, since it fixes every pair while the exchange fixes only the
diagonal.
(v) Hence `t = 1` is the family's **only** return face: there is no partial contact, and a proper
fraction is not a weaker identification but no identification at all.
(vi) The exclusion is not vacuous — proper fractions do act, they just do not close.

So the step has one size, and whatever mediation varies is not that. -/
theorem the_contact_has_no_fraction :
    (∀ P : Pair, partialPair 1 P = midPair P) ∧
    (∀ (t : ℂ) (P : Pair), mean (partialPair t P) = mean P) ∧
    (∀ (t : ℂ) (P : Pair), tension (partialPair t P) = (1 - t) * tension P) ∧
    (∀ t : ℂ, (∀ P : Pair, partialPair t (partialPair t P) = partialPair t P) ↔ (t = 0 ∨ t = 1)) ∧
    (¬ IsReturnFace swapEnds (partialPair 0)) ∧
    (∀ t : ℂ, IsReturnFace swapEnds (partialPair t) ↔ t = 1) ∧
    (∀ t : ℂ, t ≠ 1 → ¬ IsReturnFace swapEnds (partialPair t)) :=
  ⟨partialPair_one, partialPair_conveys_the_mean, partialPair_scales_the_tension,
   partialPair_idempotent_iff, identity_fails_the_weld_clause,
   only_the_whole_step_is_a_return_face, no_proper_fraction_is_a_contact⟩

/-! ## Axiom footprint -/

#print axioms partialPair_one
#print axioms partialPair_zero
#print axioms partialPair_conveys_the_mean
#print axioms partialPair_scales_the_tension
#print axioms partialPair_iterate_tension
#print axioms partialPair_idempotent_iff
#print axioms swapEnds_does_not_fix_everything
#print axioms identity_fails_the_weld_clause
#print axioms only_the_whole_step_is_a_return_face
#print axioms no_proper_fraction_is_a_contact
#print axioms the_half_step_acts_but_does_not_close
#print axioms the_contact_has_no_fraction

end RET.Neuro.TheContactHasNoFraction
