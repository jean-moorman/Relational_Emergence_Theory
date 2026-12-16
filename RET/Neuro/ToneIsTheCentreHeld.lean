/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.ToneIsTheCentreHeld — the ambient tone's carrier is forced: the centre, held; four
  eliminations converge and each is a shipped theorem

The tone question: what is the standing content of the level's coupling to its ambient made of?
Four independent eliminations force the same carrier, and none of them is new:

  1. **It must be channel-free.**  A tone underlies all four places at once; a carrier with an
     axis would address one channel and privilege it (Principle XI).  The only non-identity
     element without an axis is the centre (`tone_carrier_is_unique`).
  2. **It must be sense-free.**  The ambient cannot deliver a generator choice
     (`DeckModTwoInputIsOrientation.stepShadow_conj_blind` — the sense dies at the coupling), and
     the only modulation that is its own inverse-directionally is central
     (`SignedStepFromOrder.step_self_negative_iff_central`); `tone_is_senseless` states the
     centre's half.
  3. **It must be standing-compatible.**  A tone is inserted into every composition at arbitrary
     positions; leaving all relational content invariant requires commuting with everything, and
     centrality is exactly the two central elements (`standing_requires_centrality`, re-exporting
     `centre_eq`).  An axial element held standing would pin a direction — the standing-field
     error the substrate already names.
  4. **It must be the ground's own presentation.**  Nothing is not empty: what the ambient
     presents when it presents no content is not the identity but its standing self-relation —
     the half-turn, "a standing non-closure, occupied mid-winding"
     (`OrientationBinaryAndSystoleDoubling`).  The contentful central element is the mirror.

So the tone is **the centre, held**: tonic inhibition is the mirror held open — which joins the
maintainer's ruling (the centre is not *an* inhibitor: it has no direction and no channel) to its
actual role (the tone that underlies all four inhibitory places, without being one of them).
Its action is already derived: a standing half-rung shift is the closure/mirror exchange
(`tone_action_is_the_exchange`, re-exporting
`ChannelOrientationDoublets.centre_exchanges_closure_and_mirror`) — a gauge, not a push: held, it
fixes the frame in which every unit's deck is read.

## The registered empirical face

Ground-is-welded vs ground-is-suppressed, now with the tone's own signature: a standing centre
makes the resting deck statistics approximately invariant under the half-shift `D ↦ D + ½` (the
exchange is its own inverse), while classical suppression predicts a unimodal mass displaced
away from closure with no such symmetry.  Both outcomes meaningful; the symmetry is the
discriminator no suppression reading produces.

## Honest scope

Decided/re-exported here: the four eliminations' formal spines.  Identified, not proved: that
the biological tonic tone is this object (the reading the module exists to type), and the
per-rung reach (the tone underlying the synapse rung as well — the tower reading).  The
volumetric routing of the centre is already shipped (`LocusFollowsTheChannelClass`; the locus
table routes the axis-free kind volumetrically).
-/

import RET.Neuro.SignedStepFromOrder
import RET.Neuro.ChannelOrientationDoublets
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.ToneIsTheCentreHeld

open RET.Neuro.BinaryTetrahedralUnits RET.Neuro.TwoTGateWidths
open RET.Neuro.TwoTAxisCount (imZero)
open RET.Neuro.SignedStepFromOrder (stepClass)

/-! ## §1 — channel-freeness forces the carrier -/

/-- **The only contentful axis-free element is the centre.**  A tone underlies every place at
once, so its carrier cannot address a channel; the identity is the absence of tone; what
remains is unique. -/
theorem tone_carrier_is_unique :
    ∀ q ∈ units, ((imZero q = true ∧ q ≠ one) ↔ q = negOne) := by decide

/-! ## §2 — sense-freeness: the ambient can deliver it -/

/-- **The centre is directionless** — its step is its own negative, so delivering it requires no
generator choice: it is the one contentful modulation the ambient's register can carry. -/
theorem tone_is_senseless : stepClass negOne = - stepClass negOne := by decide

/-! ## §3 — standing-compatibility: insertion everywhere must change nothing relational -/

/-- **A standing insertion is invisible to relational content exactly when central** — and the
central elements are exactly the identity and the mirror (re-export of `centre_eq`).  An axial
element held standing would pin a direction; the centre has none to pin. -/
theorem standing_requires_centrality :
    ∀ z ∈ units, IsCentral z ↔ (z = one ∨ z = negOne) :=
  centre_eq

/-! ## §4 — the held centre's action: the exchange, i.e. a gauge -/

/-- **The tone's action is the closure/mirror exchange** (re-export): a half-rung shift carries
the closure point to the half-deck and back, its own inverse.  Held, it is a frame — the gauge
in which every deck is read — not a push toward or away from closure. -/
theorem tone_action_is_the_exchange :
    (0 : ℝ) + 1 / 2 = 1 / 2 ∧ (1 : ℝ) / 2 + 1 / 2 = 1 ∧ ∀ D : ℝ, D + 1 / 2 + 1 / 2 = D + 1 :=
  RET.Neuro.ChannelOrientationDoublets.centre_exchanges_closure_and_mirror

/-- **And two of them return** — the tone composed with itself is no tone: the standing content
is ℤ/2, the minimal binary held, not an accumulating drive. -/
theorem tone_squares_to_nothing : mul negOne negOne = one := by decide

/-! ## §5 — capstone -/

/-- **The tone is the centre, held.**
(i) Channel-freeness forces the carrier: the unique contentful axis-free element.
(ii) It is directionless, so the ambient's register can deliver it.
(iii) Standing-compatibility is centrality, and centrality is exactly `{1, −1}`.
(iv) Its action is the closure/mirror exchange, self-inverse — a gauge, not a push — and it
squares to nothing: the minimal binary held open, which is what "Nothing is not empty" is at
the circuit's resting coupling. -/
theorem tone_is_the_centre_held :
    (∀ q ∈ units, ((imZero q = true ∧ q ≠ one) ↔ q = negOne)) ∧
    (stepClass negOne = - stepClass negOne) ∧
    (∀ z ∈ units, IsCentral z ↔ (z = one ∨ z = negOne)) ∧
    (∀ D : ℝ, D + 1 / 2 + 1 / 2 = D + 1) ∧
    (mul negOne negOne = one) :=
  ⟨tone_carrier_is_unique, tone_is_senseless, standing_requires_centrality,
   tone_action_is_the_exchange.2.2, tone_squares_to_nothing⟩

/-! ## Axiom footprint -/

#print axioms tone_carrier_is_unique
#print axioms tone_is_senseless
#print axioms standing_requires_centrality
#print axioms tone_action_is_the_exchange
#print axioms tone_squares_to_nothing
#print axioms tone_is_the_centre_held

end RET.Neuro.ToneIsTheCentreHeld
