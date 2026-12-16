/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.SecondOrderActionIsConjugation — acting on a modulation as a modulation is
  conjugation, it re-aims and never erases, and first-order delivery provably cannot do the job

The disinhibitory question: what is "targeting an inhibitor" natively?  The derivation is by
type.  A first-order action has the type Modulation × State → State — a delivery, a deck step,
translation in the group.  A second-order action has the type Modulation × Modulation →
Modulation *preserving the composition structure* — an automorphism — and the group's own
automorphisms in the substrate's grammar are inner: conjugation, the frame change the tree
already performs everywhere (`el ↦ g·el·g⁻¹`).

What conjugation provably does and does not do:

  * **preserves the kind** (`conjugation_preserves_kind`): order — hence width, hence locus
    (`LocusFollowsTheChannelClass.locus_is_frame_invariant` is this fact) — is untouched;
  * **can re-aim the axis** (`reaiming_exists`): the same inhibitor, redirected to another
    channel.  Second-order action *redistributes* inhibition;
  * **never reaches the partner** (`conjugation_never_reaches_the_partner`): on the
    sense-bearing kinds an element and its inverse lie in different conjugacy classes, so no
    second-order action whatsoever converts an inhibitor into its excitatory partner.
    Disinhibition is not sign-flipping;
  * **is a bijection** (`conjugation_is_injective`): with kind preservation, the inhibitory
    content of the repertoire is *conserved* under every second-order action.  Re-aiming, never
    erasure — the carry grammar at the second order.  Released here is imposed there;
  * **translation cannot be the mechanism** (`translation_does_not_preserve_kind`): composing
    against a modulation changes its order — a delivery acts on the target's state, not on the
    modulation as an object.  Wiring "disinhibitory synapses" as ordinary deliveries onto
    backward-typed units is therefore mistyped by theorem, not by taste.

**The two faces.**  This is the isometric face of the B-role's action; the radial face is
division (the conductance `φ^{2d} < 1` — attenuated, never negated), and their identity is not
new here: conjugation-as-scale is the shipped trace-scaling content (`TraceScalingAsHopfReturn`,
`CrossedProductCovarianceAsL3L2` — the inner action whose trace shadow is scaling).  The
disinhibitory role is that coupling at circuit scale: conjugate on the frame register, divide on
the scale register, one operation.

## The registered empirical face

Redistribution, not removal: under second-order action the total backward delivery per kind is
conserved while its channel allocation moves.  A disinhibition experiment that measures released
inhibition without finding the re-imposed share elsewhere has measured half of a bijection.

## Honest scope

Decided here: the five properties above, over the constructed group.  Identified: that the
biological VIP→SST motif is this action (the reading); the per-register identity with division
is carried from the trace-scaling modules, not re-proved.
-/

import RET.Neuro.SignedStepFromOrder
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.SecondOrderActionIsConjugation

open RET.Neuro.BinaryTetrahedralUnits RET.Neuro.TwoTGateWidths
open RET.Neuro.TwoTAxisCount (imZero canonAxis)

/-- The **second-order action**: conjugation — the frame change the substrate already uses. -/
def conjAct (g q : HQ) : HQ := mul (mul g q) (conj g)

/-! ## §1 — it is an action on the repertoire -/

theorem conjAct_mem : ∀ g ∈ units, ∀ q ∈ units, conjAct g q ∈ units := by decide

/-- **Injective in the acted-on modulation**: with kind preservation this makes every
second-order action a bijection of the repertoire — inhibitory content is conserved, never
erased. -/
theorem conjugation_is_injective :
    ∀ g ∈ units, ∀ q ∈ units, ∀ p ∈ units, conjAct g q = conjAct g p → q = p := by decide

/-! ## §2 — it preserves the kind, and with it the locus -/

/-- **The kind is untouched.**  Order — hence width, hence compartment — survives every
second-order action; only the aim can move. -/
theorem conjugation_preserves_kind :
    ∀ g ∈ units, ∀ q ∈ units, order (conjAct g q) = order q := by decide

/-! ## §3 — it can re-aim, and it can never flip -/

/-- **Re-aiming exists**: there is a frame change carrying a sense-bearing modulation to a
different axis.  Second-order action redirects inhibition across channels. -/
theorem reaiming_exists :
    ∃ g ∈ units, ∃ q ∈ units, imZero q = false ∧ canonAxis (conjAct g q) ≠ canonAxis q := by
  decide

/-- **The partner is unreachable.**  On the sense-bearing kinds (orders 3 and 6) no conjugation
reaches the inverse: an element and its inverse lie in different classes there, so no
second-order action converts an inhibitor into its excitatory partner.  Disinhibition is not
sign inversion. -/
theorem conjugation_never_reaches_the_partner :
    ∀ g ∈ units, ∀ q ∈ units, imZero q = false → order q ≠ 4 →
      conjAct g q ≠ conj q := by decide

/-! ## §4 — first-order delivery provably cannot be the mechanism -/

/-- **Translation does not preserve the kind.**  Composing against a modulation changes its
order — the type of a delivery is an action on the target's state, not on the modulation as an
object.  The "disinhibitory synapse as ordinary delivery" wiring is mistyped by theorem. -/
theorem translation_does_not_preserve_kind :
    ∃ g ∈ units, ∃ q ∈ units, order (mul g q) ≠ order q := by decide

/-! ## §5 — capstone -/

/-- **Second-order action is conjugation: it re-aims and never erases.**
(i) It is an injective action on the repertoire preserving the kind — hence the locus — so the
inhibitory content is conserved under it.
(ii) It can move the axis: redistribution across channels exists.
(iii) It can never reach the partner on the sense-bearing kinds: no disinhibition is a sign
flip.
(iv) Translation changes the kind, so a first-order delivery cannot act on a modulation as a
modulation: the mechanism is the frame change, whose scale shadow is division. -/
theorem second_order_action_is_conjugation :
    (∀ g ∈ units, ∀ q ∈ units, conjAct g q ∈ units) ∧
    (∀ g ∈ units, ∀ q ∈ units, ∀ p ∈ units, conjAct g q = conjAct g p → q = p) ∧
    (∀ g ∈ units, ∀ q ∈ units, order (conjAct g q) = order q) ∧
    (∃ g ∈ units, ∃ q ∈ units, imZero q = false ∧ canonAxis (conjAct g q) ≠ canonAxis q) ∧
    (∀ g ∈ units, ∀ q ∈ units, imZero q = false → order q ≠ 4 → conjAct g q ≠ conj q) ∧
    (∃ g ∈ units, ∃ q ∈ units, order (mul g q) ≠ order q) :=
  ⟨conjAct_mem, conjugation_is_injective, conjugation_preserves_kind,
   reaiming_exists, conjugation_never_reaches_the_partner,
   translation_does_not_preserve_kind⟩

/-! ## Axiom footprint -/

#print axioms conjAct_mem
#print axioms conjugation_is_injective
#print axioms conjugation_preserves_kind
#print axioms reaiming_exists
#print axioms conjugation_never_reaches_the_partner
#print axioms translation_does_not_preserve_kind
#print axioms second_order_action_is_conjugation

end RET.Neuro.SecondOrderActionIsConjugation
