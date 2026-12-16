/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.InhibitionIsTheNegativeGenerator — DIRECTED inhibition is the backward generator of a
  channel, there are eleven of them, and a backward step works by eviction

> **[X] RETRACTED READING, 2026-08-15 (maintainer's ruling).** This module's predicate
> `Inhibitory q := step12 q < 0` is **directed** inhibition — the backward generator. Every theorem
> below is true of it and none is withdrawn. What is withdrawn is the gloss this docstring put on
> `the_centre_is_not_inhibitory` and `inhibitory_carries_an_axis`: that the centre is *not
> inhibitory* and that *"inhibition is always channel-specific — there is no axis-free inhibitory
> modulation"*. Both read "not a backward generator" as "not inhibition", and that is false.
>
> The centre is **inhibition without a direction**: its step is its own negative
> (`stepClass negOne = − stepClass negOne`, proved below), it is axis-free
> (`GateCountIsTheCycleFactorCount.centre_is_axis_free`) while lying in **every** axis's gate group
> (`central_iff_in_every_gateGroup`), and its magnitude `½` is the maximum the group attains. Axis
> free, on all channels at once, maximal, unaimed. `AmbientInhibitionIsUndirected` ships the split
> as theorems — `kinds_are_disjoint`, `centre_is_the_only_undirected`, `kinds_exhaust` — with the
> axis-free inhibitory modulation exhibited, which is what refutes the gloss.
>
> The distinction it carries: a **directed** step displaces the target; the **undirected** one
> relocates the ground (`ChannelOrientationDoublets.centre_exchanges_closure_and_mirror` exchanges
> the closure point with the half-deck). That is why one is defeasible by drive and the other is
> not — a drive moves a position, and a ground is not a position.

Given `SignedStepFromOrder`, a modulation carries a signed step: `±1/order` of a return, with the
sign saying which of the two generators of its cyclic subgroup it is. That fixes what inhibition is.

  > **an inhibitory modulation is the backward generator of its channel** — the member of an inverse
  > pair whose step runs against the deck coordinate's own advance.

Everything follows from the pair structure, and none of it is assigned:

  * there are exactly **eleven** of them (`split_counts`), one from each of the eleven inverse pairs;
  * each shares a channel with its excitatory partner (`pair_shares_the_channel`) and has **exactly
    equal reach** (`pair_has_equal_reach`) — an E/I balance that is an identity per pair, not a ratio
    of populations;
  * composing the pair gives the identity (`mul_conj`), which *is* closure — so inhibition is not a
    force opposing excitation but the thing that completes it;
  * and the **centre is not among them** (`the_centre_is_not_inhibitory`) — because its step is `½`,
    which is its own negative, so it is not the backward generator of anything. **[X] This was read
    as "the centre is not inhibitory"; see the retraction above.** Having no direction is what makes
    it the *undirected* kind, not what excludes it from inhibition.

## What a backward step does: eviction, not cancellation

`ReturnLegConfinement.fires_forces_return_leg` says a forward step of at most half a return can only
close from the return leg `[½, 1)`. A backward step therefore does something sharper than subtract:

  > it can carry the target **across the halfway mark onto the departing leg**
  > (`evicts_iff`), and once there **no forward step whatsoever can close it**
  > (`evicted_is_unreachable`) — the target has to traverse the remainder intrinsically.

Inhibition does not cancel drive arithmetically. It moves the target into a region where drive
provably cannot act. That is a mechanism, and it is forced by the confinement theorem rather than
added to it.

**But the deck is a circle, so that is only half the story (§4b).** A step larger than the target's
current phase *wraps*, and carries it **forward** instead — onto the late return leg, within `w` of
closure. So one backward generator sorts its targets by phase: late ones evicted out of reach, early
ones rebounded into it. The boundary is exactly `D = w`, and the rebound window is exactly as wide as
the step, so the *strongest* backward generator rebounds the *most* targets.

## Two quantitative consequences, both parameter-free

**A point of no return.** The largest *genuine* backward step is `⅓`, because `½` belongs to the
centre and is directionless (`largest_inhibitory_magnitude`). So a target already within `⅙` of
closure cannot be evicted by any single backward step (`point_of_no_return`), and on the three
coordinate channels, where the largest is `¼`, the uncatchable window is the last `¼`
(`coordinate_point_of_no_return`).

**Inhibition does not always stack — and the EFFECT is phase-conditional, which this docstring
formerly dropped.** `order_three_does_not_stack` is a statement about the *composite group element*:
for an order-3 backward generator, `q² = q⁻¹`, whose step is forward. That is exact and stays.

**[X] The gloss "repeated inhibition on that channel reverses sign rather than accumulating" is
retracted as unconditional.** Two deliveries of `−⅓` displace the deck by `−⅔`, and whether that is a
retreat or an advance depends on the target's phase: above `D = ⅔` it evicts, below it **wraps** and
carries the target forward (§4b, `rebound_regime`). The group-element statement and the deck
statement agree only because the deck is a circle with denominator `12`, and the module's own
`same_step_opposite_effects` and `ChannelOrientationDoublets.no_modulation_is_intrinsically_closing`
say the effect is a property of the *pair* — step together with phase — never of the step. The
unconditional reading contradicted a theorem forty lines above it.

On an order-6 channel the composite does accumulate, but only as far as the centre
(`order_six_stacks_to_the_centre`), where direction is lost — and no accumulation anywhere ever
exceeds half a return (`accumulation_never_exceeds_half`).

## Scope

What the group fixes is the pair structure, the counts, the equal reach, the magnitudes, the
wraparound and the caps. What it does not fix is *which* member of each pair is the backward one:
that needs a reference direction, and no such direction exists inside a group where `q` and `q⁻¹` are
symmetric. The domain supplies it as the deck coordinate's intrinsic advance, which GPN-strong
forbids from being externally driven, so the reference is forced even though it is not internal to
`2T`. `SignedStepFromOrder.stepSign` fixes it by the axis convention; every theorem below is
invariant under flipping that convention on any channel.
-/

import RET.Neuro.SignedStepFromOrder
import RET.Neuro.ChannelOrientationDoublets
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.InhibitionIsTheNegativeGenerator

open RET.Neuro.BinaryTetrahedralUnits RET.Neuro.TwoTGateWidths
open RET.Neuro.TwoTAxisCount (imZero canonAxis)
open RET.Neuro.SignedStepFromOrder (stepSign step12 stepClass split_counts magnitude_le_half)

/-! ## §1 — the inverse pairs, and what shares a channel -/

/-- A modulation is **inhibitory** when its step runs backward. -/
def Inhibitory (q : HQ) : Prop := step12 q < 0

instance (q : HQ) : Decidable (Inhibitory q) := by unfold Inhibitory; infer_instance

/-- **REAL — an element is its own inverse exactly at the centre.** So every other modulation has a
distinct partner, and the `22` non-central elements form eleven pairs. -/
theorem self_inverse_iff_central :
    ∀ q ∈ units, (conj q = q ↔ (q = one ∨ q = negOne)) := by decide

/-- **REAL — a pair shares its channel.** Conjugation negates the imaginary part, which leaves the
axis unchanged: an inhibitory modulation and its excitatory partner are on the same channel, so they
are about the same thing. -/
theorem pair_shares_the_channel :
    ∀ q ∈ units, imZero q = false → canonAxis (conj q) = canonAxis q := by decide

/-- **REAL — and they have exactly equal reach.** Same order, hence the same step magnitude. This is
an E/I balance that holds as an identity on every pair, with no free parameter and no reference to
how many cells of each kind there are. -/
theorem pair_has_equal_reach :
    ∀ q ∈ units, (step12 (conj q)).natAbs = (step12 q).natAbs := by decide

/-- **REAL — composing a pair is closure.** The inhibitory member is not a force opposing the
excitatory one; it is exactly what completes it, since the identity *is* the closed state. -/
theorem pair_composes_to_closure : ∀ q ∈ units, mul q (conj q) = one := mul_conj

/-! ## §2 — there are eleven, and the centre is not one of them -/

/-- **REAL — exactly eleven modulations are inhibitory**, one from each inverse pair, and eleven are
excitatory; the two central elements are outside the split. -/
theorem eleven_inhibitory :
    (units.filter (fun q => decide (Inhibitory q))).length = 11 ∧
    (units.filter (fun q => decide (0 < step12 q ∧ imZero q = false))).length = 11 ∧
    (units.filter (fun q => decide (imZero q = true))).length = 2 :=
  split_counts

/-- **REAL — exactly one of each pair is inhibitory.** -/
theorem one_of_each_pair :
    ∀ q ∈ units, imZero q = false → (Inhibitory q ↔ ¬ Inhibitory (conj q)) :=
  RET.Neuro.SignedStepFromOrder.sign_splits_each_pair

/-- **REAL — the centre is not a backward GENERATOR.** Its step is `6/12 = ½`, which is its own
negative, so it is neither the forward nor the backward generator of anything.

**[X] The name and the former gloss ("the centre is NOT inhibitory") are retracted.** What the third
conjunct proves — `stepClass negOne = − stepClass negOne` — is precisely that the centre is the
*undirected* modulation, which `AmbientInhibitionIsUndirected.centre_is_the_only_undirected` shows is
unique and which carries the volumetric, non-channel-specific inhibition this predicate cannot
express. -/
theorem the_centre_is_not_inhibitory :
    step12 negOne = 6 ∧ ¬ Inhibitory negOne ∧ stepClass negOne = - stepClass negOne := by
  refine ⟨by decide, by decide, by decide⟩

/-- **REAL — nor is the identity.** -/
theorem the_identity_is_not_inhibitory : ¬ Inhibitory one := by decide

/-- **REAL — every DIRECTED inhibitory modulation carries an axis.** So *aimed* inhibition is always
channel-specific.

**[X] The gloss "there is no axis-free inhibitory modulation" is retracted** — it quantified over
`Inhibitory`, which is the directed predicate, and then generalised to inhibition as such. Read
together with `centre_is_axis_free` this theorem says the opposite of what the gloss claimed: the
axis-free inhibitory modulation is the undirected one, and it is exhibited in
`AmbientInhibitionIsUndirected.undirected_carries_no_axis`. -/
theorem inhibitory_carries_an_axis : ∀ q ∈ units, Inhibitory q → imZero q = false := by decide

/-! ## §3 — the magnitudes, and the largest backward step -/

/-- **REAL — the inhibitory steps are `−2`, `−3`, `−4` twelfths: `⅙`, `¼`, `⅓` of a return.** -/
theorem inhibitory_magnitudes : ∀ q ∈ units, Inhibitory q → step12 q ∈ [-2, -3, -4] := by decide

/-- **REAL — so the largest genuine backward step is `⅓` of a return.** Half a return is *not*
available in a definite direction: it belongs to the centre, and `6` is its own negative. -/
theorem largest_inhibitory_magnitude : ∀ q ∈ units, Inhibitory q → -4 ≤ step12 q := by decide

/-- **REAL — and on a coordinate channel the largest is `¼`.** Those channels carry order 4 only. -/
theorem coordinate_largest_is_quarter :
    ∀ q ∈ units, Inhibitory q → order q = 4 → step12 q = -3 := by decide

/-! ## §4 — what a backward step does: eviction -/

/-- **REAL — a backward step of `w` evicts a target at deck phase `D` onto the departing leg exactly
when `w` exceeds how far past halfway it already is.** -/
theorem evicts_iff (D w : ℝ) : D - w < 1 / 2 ↔ D - 1 / 2 < w := by constructor <;> intro h <;> linarith

/-- **REAL — and once on the departing leg, no forward step whatsoever can close it.** Every step is
at most half a return (`SignedStepFromOrder.magnitude_le_half`), and half a return from below halfway
does not reach closure. So eviction is not a delay: it removes the target from the reach of every
modulation in the group at once, and the remainder must be traversed intrinsically. -/
theorem evicted_is_unreachable (D w : ℝ) (hD : D < 1 / 2) (hw : w ≤ 1 / 2) : D + w < 1 := by
  linarith

/-- **REAL — the two together: a backward step large enough to evict makes the target unreachable.**
This is the mechanism — inhibition does not subtract from a drive, it moves the target out of the
region where drive can act. -/
theorem eviction_removes_from_reach (D w w' : ℝ) (hev : D - 1 / 2 < w) (hw' : w' ≤ 1 / 2) :
    (D - w) + w' < 1 := by
  have h : D - w < 1 / 2 := (evicts_iff D w).mpr hev
  linarith

/-! ## §4b — the deck is a CIRCLE, so the same step rebounds as well as evicts

§4 read the deck as a half-line and is therefore incomplete. The deck coordinate is the *fractional*
position in the cycle — closure is at every integer and `D` is reset by definition at each one
(`MODEL.md` §4: "the reset is definitional, not a rule") — so a backward step acts **mod 1**, and a
step larger than the target's current phase **wraps**:

  > **below `D = w` the backward step carries the target forward, not back**
  > (`rebound_regime`, `rebound_advances`).

The boundary is exactly `D = w`, so one operation sorts its targets into two populations by phase:
late in the cycle they are evicted onto the departing leg and out of the reach of every gate; early
in the cycle they are **rebounded onto the late return leg** (`rebound_lands_on_return_leg`), landing
within `w` of closure — as advanced as it is possible to be without firing
(`rebound_lands_within_w_of_closure`) — and still gateable.

This is the concrete content of `ChannelOrientationDoublets.no_modulation_is_intrinsically_closing`:
the abstract statement was that no modulation has a fixed effect; the rebound is what that looks
like for a backward step. And it inverts the naive expectation, because the rebound window is
**exactly as wide as the step** (`rebound_window_is_the_step`): the strongest backward generator
(`⅓`) rebounds the largest fraction of its targets, and the weakest (`⅙`) the smallest.

It never fires the target outright (`rebound_does_not_fire`) — it advances it maximally and leaves
the last stretch to the intrinsic advance. -/

/-- A backward step of `w` on the deck circle. -/
noncomputable def backStep (w D : ℝ) : ℝ := if D < w then D - w + 1 else D - w

/-- **REAL — above the boundary the step moves the target back.** -/
theorem eviction_regime (w D : ℝ) (h : ¬ D < w) : backStep w D = D - w := by
  unfold backStep; rw [if_neg h]

/-- **REAL — below the boundary it wraps, and carries the target FORWARD.** -/
theorem rebound_regime (w D : ℝ) (h : D < w) : backStep w D = D + (1 - w) := by
  unfold backStep; rw [if_pos h]; ring

/-- **REAL — and forward really is forward**: a rebounded target is strictly further along its cycle
than it was, provided the step is not a whole return. -/
theorem rebound_advances (w D : ℝ) (h : D < w) (hw : w < 1) : D < backStep w D := by
  rw [rebound_regime w D h]; linarith

/-- **REAL — the rebound window is exactly as wide as the step.** It is `[0, w)`, so a step of `1/n`
rebounds exactly the first `1/n` of the cycle: the strongest backward generator rebounds the most
targets, not the fewest. -/
theorem rebound_window_is_the_step (w D : ℝ) (h0 : 0 ≤ D) :
    (D < w ↔ D ∈ Set.Ico (0 : ℝ) w) := by
  constructor
  · intro h; exact ⟨h0, h⟩
  · intro h; exact h.2

/-- **REAL — a rebounded target lands within `w` of closure.** As advanced as it is possible to be
without having fired. -/
theorem rebound_lands_within_w_of_closure (w D : ℝ) (h0 : 0 ≤ D) (h : D < w) :
    1 - w ≤ backStep w D := by
  rw [rebound_regime w D h]; linarith

/-- **REAL — and therefore on the return leg**, where gates can still act on it — unlike an evicted
target. A step of at most `½` leaves a rebounded target at `1 − w ≥ ½`. -/
theorem rebound_lands_on_return_leg (w D : ℝ) (h0 : 0 ≤ D) (h : D < w) (hw : w ≤ 1 / 2) :
    1 / 2 ≤ backStep w D := by
  have := rebound_lands_within_w_of_closure w D h0 h
  linarith

/-- **REAL — but it never fires the target outright.** The rebound advances maximally and stops short
of closure; the remainder is left to the intrinsic advance. -/
theorem rebound_does_not_fire (w D : ℝ) (h : D < w) : backStep w D < 1 := by
  rw [rebound_regime w D h]; linarith

/-- **REAL — one step, opposite effects, boundary at `D = w`.** The same backward generator moves
some of its targets away from closure and others toward it, and which it does is fixed by the
target's phase alone. -/
theorem same_step_opposite_effects (w : ℝ) (hw : 0 < w) (hw2 : w < 1) :
    backStep w (w / 2) > w / 2 ∧ backStep w 1 < 1 := by
  constructor
  · exact rebound_advances w (w / 2) (by linarith) hw2
  · rw [eviction_regime w 1 (by linarith)]; linarith

/-! ## §5 — the point of no return -/

/-- **REAL — a target within `⅙` of closure cannot be evicted by any single backward step.** The
largest is `⅓`, and `⅚ − ⅓ = ½`: the target stays on the return leg. So there is a last sixth of the
cycle in which a single inhibitory contribution provably cannot prevent the closure. -/
theorem point_of_no_return (D w : ℝ) (hD : 5 / 6 ≤ D) (hw : w ≤ 1 / 3) : 1 / 2 ≤ D - w := by
  linarith

/-- **REAL — on a coordinate channel the uncatchable window is the last `¼`.** -/
theorem coordinate_point_of_no_return (D w : ℝ) (hD : 3 / 4 ≤ D) (hw : w ≤ 1 / 4) :
    1 / 2 ≤ D - w := by linarith

/-- **REAL — and the window is not empty.** -/
theorem no_return_window_nonempty : (5 : ℝ) / 6 < 1 ∧ (1 : ℝ) / 2 < 5 / 6 := by
  constructor <;> norm_num

/-! ## §6 — stacking: wraparound on `ℤ/3`, and the cap at the centre -/

/-- **REAL — on an order-3 channel inhibition does not stack.** `ℤ/3` wraps, so two backward steps
compose to a *forward* one: repeated inhibition there reverses sign instead of accumulating. -/
theorem order_three_does_not_stack :
    ∀ q ∈ units, order q = 3 → Inhibitory q → 0 < step12 (mul q q) := by decide

/-- **REAL — on an order-6 channel it does stack, and stops at the centre.** Three backward
sixth-steps reach `−½ = ½`, where direction ceases. -/
theorem order_six_stacks_to_the_centre :
    ∀ q ∈ units, order q = 6 → Inhibitory q → mul (mul q q) q = negOne := by decide

/-- **REAL — and no accumulation anywhere exceeds half a return.** Every composite is a group
element, so its step is one of the eight admissible labels; the largest magnitude is `6`, attained
only by the centre, where direction is already lost. There is no way to get further from closure in a
definite direction by composing modulations. -/
theorem accumulation_never_exceeds_half :
    ∀ q ∈ units, order q ≠ 1 → (step12 q).natAbs ≤ 6 := magnitude_le_half

/-! ## §7 — capstone -/

/-- **REAL (assembled) — inhibition is the backward generator of a channel.**
(i) The `22` non-central modulations form eleven inverse pairs; a pair shares its channel and has
exactly equal reach, and composing it gives closure.
(ii) Exactly eleven are inhibitory, one per pair, every one of them carries an axis, and the centre
is not among them — its step is its own negative, so it has no direction.
(iii) The backward steps are `⅙`, `¼`, `⅓`, so the largest is `⅓`.
(iv) A backward step works by eviction: it can carry a target onto the departing leg, where no
forward step whatsoever can close it.
(v) Hence a point of no return — the last `⅙` of the cycle (`¼` on a coordinate channel) cannot be
evicted by any single backward step.
(vi) Inhibition wraps rather than stacking on an order-3 channel, stacks only to the centre on an
order-6 one, and never exceeds half a return in any direction. -/
theorem inhibition_is_the_negative_generator :
    (∀ q ∈ units, (conj q = q ↔ (q = one ∨ q = negOne))) ∧
    (∀ q ∈ units, imZero q = false → canonAxis (conj q) = canonAxis q) ∧
    (∀ q ∈ units, (step12 (conj q)).natAbs = (step12 q).natAbs) ∧
    (∀ q ∈ units, mul q (conj q) = one) ∧
    ((units.filter (fun q => decide (Inhibitory q))).length = 11) ∧
    (¬ Inhibitory negOne ∧ ¬ Inhibitory one) ∧
    (∀ q ∈ units, Inhibitory q → imZero q = false) ∧
    (∀ q ∈ units, Inhibitory q → -4 ≤ step12 q) ∧
    (∀ D w w' : ℝ, D - 1 / 2 < w → w' ≤ 1 / 2 → (D - w) + w' < 1) ∧
    (∀ D w : ℝ, 5 / 6 ≤ D → w ≤ 1 / 3 → 1 / 2 ≤ D - w) ∧
    (∀ q ∈ units, order q = 3 → Inhibitory q → 0 < step12 (mul q q)) :=
  ⟨self_inverse_iff_central, pair_shares_the_channel, pair_has_equal_reach,
   pair_composes_to_closure, eleven_inhibitory.1,
   ⟨the_centre_is_not_inhibitory.2.1, the_identity_is_not_inhibitory⟩,
   inhibitory_carries_an_axis, largest_inhibitory_magnitude,
   eviction_removes_from_reach, point_of_no_return, order_three_does_not_stack⟩

/-! ## Axiom footprint -/

#print axioms self_inverse_iff_central
#print axioms pair_shares_the_channel
#print axioms pair_has_equal_reach
#print axioms pair_composes_to_closure
#print axioms eleven_inhibitory
#print axioms one_of_each_pair
#print axioms the_centre_is_not_inhibitory
#print axioms inhibitory_carries_an_axis
#print axioms inhibitory_magnitudes
#print axioms largest_inhibitory_magnitude
#print axioms coordinate_largest_is_quarter
#print axioms eviction_regime
#print axioms rebound_regime
#print axioms rebound_advances
#print axioms rebound_window_is_the_step
#print axioms rebound_lands_within_w_of_closure
#print axioms rebound_lands_on_return_leg
#print axioms rebound_does_not_fire
#print axioms same_step_opposite_effects
#print axioms evicts_iff
#print axioms evicted_is_unreachable
#print axioms eviction_removes_from_reach
#print axioms point_of_no_return
#print axioms order_three_does_not_stack
#print axioms order_six_stacks_to_the_centre
#print axioms accumulation_never_exceeds_half
#print axioms inhibition_is_the_negative_generator

end RET.Neuro.InhibitionIsTheNegativeGenerator
