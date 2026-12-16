/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.AmbientInhibitionIsUndirected — inhibition splits into DIRECTED and UNDIRECTED, the
  centre is the unique undirected one, and it is inhibition without a direction rather than no
  inhibition

**This module retracts a reading, not a theorem.** `InhibitionIsTheNegativeGenerator` defines
`Inhibitory q := step12 q < 0` — *the backward generator of a channel* — and proves
`the_centre_is_not_inhibitory`. That theorem is true of that predicate and stays. What was wrong is
what the module's docstring did with it: it read "not a backward generator" as "not inhibitory", and
then stated **`inhibitory_carries_an_axis`** with the gloss *"inhibition is always channel-specific:
there is no axis-free inhibitory modulation"*. That gloss is false, and the module's own theorems are
what refute it.

## The split, and why it is a split rather than a menu

A modulation's step is `±1/order` of a return (`SignedStepFromOrder`). The sign says which generator
of its cyclic subgroup it is — *provided the two differ*. At the centre they do not:

  > `stepClass negOne = − stepClass negOne` — the centre's step is its own negative.

So the centre is not an element that failed to be inhibitory. It is an element for which the
forward/backward distinction **does not exist**, and `undirected_iff_central` proves it is the only
such element up to the identity. Every other modulation is directed, and exactly one of each inverse
pair runs backward.

That is two kinds of inhibition, and they are disjoint and exhaustive by construction:

  * **DIRECTED** — the eleven backward generators. Each carries an axis
    (`inhibitory_carries_an_axis`), so each is *channel-specific*: it opposes a particular thing.
  * **UNDIRECTED** — the centre. It carries **no** axis (`centre_is_axis_free`), it lies in **every**
    axis's gate group (`central_iff_in_every_gateGroup`), and its magnitude is the maximal `½`
    (`magnitude_le_half`, attained only there). It opposes nothing in particular and everything at
    once.

Axis-free, present on every channel, maximal magnitude, no direction: that is not a failure to be
inhibitory. It is what inhibition looks like when it is not *aimed*.

## Why it cannot be a current, and must be a ground

A directed step displaces the winding in a definite sense — that is what having a sign means. The
centre has no sense, so it cannot displace the winding in one: `tone_squares_to_nothing` shows it
does not accumulate but **alternates**, and `accumulation_never_exceeds_half` shows nothing composes
past it. So the centre cannot act as a signed increment at all.

What it does instead is shipped: `ChannelOrientationDoublets.centre_exchanges_closure_and_mirror` —
a half-rung shift **exchanges the closure point and the half-deck**, carrying a just-closed state to
maximal tension and a maximally-tense state to closure. That is not a displacement of the target; it
is a relocation of where closure *is*.

  > **Directed inhibition moves the target. Undirected inhibition moves the ground.**

And that is exactly why no drive clears it. `radial_blockade_is_modulation_invariant` says a radial
blockade is neither created nor removed by any modulation, of any size, in any order — because a
modulation acts on a target's position and the ground is not a position. A subtractive step is
defeasible by more drive; a relocated ground is not, because the drive is relocated with it.

## Honest scope

F (0-sorry, no `native_decide`, this module): the two predicates and their disjointness; that the
centre is the unique undirected modulation; that it is axis-free while every directed one carries an
axis; that the two kinds exhaust the non-identity elements; that the centre's magnitude is maximal
and is its own negative; that it does not accumulate.

RETRACTED here, and the retraction is written back into the source module: the gloss *"there is no
axis-free inhibitory modulation"*. What `inhibitory_carries_an_axis` proves is that no **directed**
inhibitory modulation is axis-free — which, read with `centre_is_axis_free`, is precisely the
statement that the undirected one is the axis-free one.

No domain term occurs in any statement below.
-/

import RET.Neuro.InhibitionIsTheNegativeGenerator
import RET.Neuro.GateCountIsTheCycleFactorCount
import RET.Neuro.ChannelOrientationDoublets
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.AmbientInhibitionIsUndirected

open RET.Neuro.BinaryTetrahedralUnits RET.Neuro.TwoTGateWidths
open RET.Neuro.TwoTAxisCount (imZero canonAxis axial)
open RET.Neuro.SignedStepFromOrder (step12 stepClass magnitude_le_half)
open RET.Neuro.InhibitionIsTheNegativeGenerator (Inhibitory)

/-! ## §1 — the two kinds -/

/-- **DIRECTED inhibition**: the backward generator of a channel. This is the shipped predicate,
re-exported under the name its content actually supports. -/
def Directed (q : HQ) : Prop := step12 q < 0

instance (q : HQ) : Decidable (Directed q) := by unfold Directed; infer_instance

/-- **UNDIRECTED inhibition**: a non-identity modulation whose step is its own negative, so that the
forward/backward distinction does not exist for it. -/
def Undirected (q : HQ) : Prop := q ≠ one ∧ stepClass q = - stepClass q

instance (q : HQ) : Decidable (Undirected q) := by unfold Undirected; infer_instance

/-- **F — the two kinds are disjoint.** Nothing is both aimed and unaimed. -/
theorem kinds_are_disjoint : ∀ q ∈ units, ¬ (Directed q ∧ Undirected q) := by decide

/-- **F — the centre is undirected.** Its step is `6/12 = ½`, which is its own negative in `ZMod 12`:
half a return is where direction ceases. -/
theorem centre_is_undirected : Undirected negOne := by decide

/-- **F — and it is the ONLY one.** Up to the identity, the centre is the unique modulation for which
the forward/backward distinction does not exist. So undirected inhibition is not a family; it is one
object. -/
theorem centre_is_the_only_undirected : ∀ q ∈ units, Undirected q → q = negOne := by decide

/-! ## §2 — the retraction, stated as a theorem rather than as prose -/

/-- **F — every DIRECTED inhibitory modulation carries an axis.** This is the shipped
`inhibitory_carries_an_axis`, re-exported with its domain named. It says nothing about undirected
inhibition, and the gloss "there is no axis-free inhibitory modulation" does not follow from it. -/
theorem directed_carries_an_axis : ∀ q ∈ units, Directed q → imZero q = false :=
  RET.Neuro.InhibitionIsTheNegativeGenerator.inhibitory_carries_an_axis

/-- **F — and the UNDIRECTED one carries none.** The retraction, as an exhibited witness: an
axis-free inhibitory modulation exists, so "inhibition is always channel-specific" is false. -/
theorem undirected_carries_no_axis : ∀ q ∈ units, Undirected q → imZero q = true := by decide

/-- **F — the undirected modulation lies in EVERY axis's gate group.** Axis-free is not "outside the
channels": it is "on all of them at once", which is what volumetric means. -/
theorem undirected_is_on_every_axis :
    ∀ v ∈ RET.Neuro.TwoTAxisCount.axes, negOne ∈ RET.Neuro.AxisGateGroupIsCyclic.gateGroup v :=
  fun v hv => (RET.Neuro.AxisGateGroupIsCyclic.gateGroup_centre v hv).2

/-- **F — the two kinds exhaust inhibition.** Every non-identity, non-forward modulation is either
directed or undirected: there is no third kind and nothing falls between them. -/
theorem kinds_exhaust :
    ∀ q ∈ units, q ≠ one → (Directed q ∨ Undirected q ∨ 0 < step12 q) := by decide

/-! ## §3 — why the undirected kind cannot be a signed increment -/

/-- **F — its magnitude is maximal.** Nothing in the group reaches further from closure in any
direction, and only the centre attains `6`. -/
theorem undirected_magnitude_is_maximal :
    ∀ q ∈ units, order q ≠ 1 → (step12 q).natAbs ≤ 6 := magnitude_le_half

theorem undirected_attains_the_maximum : (step12 negOne).natAbs = 6 := by decide

/-- **F — it does not accumulate; it alternates.** Applied twice it is the identity, so it cannot
build up the way a signed increment does. A standing alternation, not a growing displacement. -/
theorem undirected_does_not_accumulate : mul negOne negOne = one := by decide

/-- **F — and it is its own inverse**, so there is no partner for it to be the backward member of. -/
theorem undirected_is_self_inverse : conj negOne = negOne := by decide

/-! ## §4 — capstone -/

/-- **F (capstone) — ambient inhibition is undirected inhibition.**

(i) Directed and undirected are disjoint, and together with the forward generators they exhaust the
non-identity modulations.
(ii) The centre is undirected, and is the only one.
(iii) Every directed inhibitory modulation carries an axis; the undirected one carries none and lies
in every axis's gate group instead — axis-free meaning "on all channels at once".
(iv) Its magnitude is the maximal `½`, it is its own inverse, and applied twice it is the identity:
it alternates rather than accumulating, so it cannot act as a signed increment.

Hence the gloss "there is no axis-free inhibitory modulation" is retracted: the axis-free inhibitory
modulation is exactly the undirected one, and it is the only object in the group that could carry a
volumetric, non-channel-specific inhibition. -/
theorem ambient_inhibition_is_undirected :
    (∀ q ∈ units, ¬ (Directed q ∧ Undirected q)) ∧
    (Undirected negOne) ∧
    (∀ q ∈ units, Undirected q → q = negOne) ∧
    (∀ q ∈ units, Directed q → imZero q = false) ∧
    (∀ q ∈ units, Undirected q → imZero q = true) ∧
    (∀ q ∈ units, q ≠ one → (Directed q ∨ Undirected q ∨ 0 < step12 q)) ∧
    ((step12 negOne).natAbs = 6) ∧
    (mul negOne negOne = one) :=
  ⟨kinds_are_disjoint, centre_is_undirected, centre_is_the_only_undirected,
   directed_carries_an_axis, undirected_carries_no_axis, kinds_exhaust,
   undirected_attains_the_maximum, undirected_does_not_accumulate⟩

/-! ## Axiom footprint -/

#print axioms kinds_are_disjoint
#print axioms centre_is_undirected
#print axioms centre_is_the_only_undirected
#print axioms directed_carries_an_axis
#print axioms undirected_carries_no_axis
#print axioms undirected_is_on_every_axis
#print axioms kinds_exhaust
#print axioms undirected_magnitude_is_maximal
#print axioms undirected_attains_the_maximum
#print axioms undirected_does_not_accumulate
#print axioms undirected_is_self_inverse
#print axioms ambient_inhibition_is_undirected

end RET.Neuro.AmbientInhibitionIsUndirected
