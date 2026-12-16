/- QUARANTINED 2026-12-12, moved out of the build from lean/RET/Neuro/L4CycleIsThePresentationGroup.lean; never delete.
Bookkeeping: L6's general lemma at 81 (salvage L6 first).
Justification: drafts/2026-12-12_cleanup-orchestrator/QUARANTINE_JUSTIFICATIONS.md. -/

/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.L4CycleIsThePresentationGroup — the phase coupling's level carries the same presentation
  cycle, at the modulus **its** rank forces; so the presentation route covers exactly the two window
  couplings whose law is an idempotence, and the other two provably need something else

## What is new here, and what is deliberately not

`L6CycleIsThePresentationGroup` builds the presentation cycle and derives the GCC's level modulus from
its rank. That module's own scope note records which half of it is generic: `Exch`, `flexOf`,
`dualOf`, `presentationCycle`, `act`, `act_dual` and `act_flex` contain **no modulus** and are the
presentation cycle as such, available wherever there is a modulus.

So this module does **not** rebuild any of that, and does not pretend to. What it supplies is the two
things that are genuinely this level's:

  > **its modulus, derived** — `rank phase = 3`, the anchoring makes the granular index the rank, and
  > level `k`'s modulus is `b^{k+1}`, so this level's is `b⁴ = 81` (`the_modulus_is_forced_by_the_rank`);
  > **its action** — the generic action instantiated there, and shown to differ from the actions at
  > the GCC's level and at the finest level (`the_L4_action_is_its_own`).

That is the whole of the level-specificity `card_is_four` and `cycle_is_unique` leave available, and
writing more would be writing the same theorem twice.

## Why the presentation route reaches this level at all — and where it stops

The route runs through a **collapse's fixed locus**: a collapse has one, and
`PresentationExchangeAtEveryModulus` splits it into two presentation classes exchanged by a half-turn.
So it is available exactly where the coupling's characteristic law is an idempotence. Across GCC's
five-position window that is **two of four** remaining couplings, and the split is visible in the
shipped laws (`the_window_splits_by_law`):

| coupling | level | its law | presentation route |
|---|---|---|---|
| GCC | synaptic | `gcc (gcc x) = gcc x` — **idempotent** | yes (`L6CycleIsThePresentationGroup`) |
| phase | compartment | `phase (phase x) = phase x` — **idempotent** | yes (here) |
| granular | arbor | **no law** — `transmit s = s`, the identity | no locus to split |
| internal | unit | **no law** — an expanding cascade, not even an involution | no locus to split |

The identity fixes *everything* rather than splitting a locus in two, and the expanding cascade's
fixed set is the weld line alone — a single locus, not a two-class split. Neither is a collapse, so
neither has a weld set for presentations to be presentations *of*. Those two levels need a different
starting point, and this module says that rather than reaching for one.

**NOT claimed**: that granular and internal have no presentation structure. What is exhibited is that
their faces are the identity and a non-involution respectively, so the route *used here* does not
reach them. Ruling the structure out entirely is a separate statement and is not made.

## Honest scope

F (0-sorry, no `native_decide`, this module): the derivation of this level's modulus from the phase
coupling's rank; the generic cycle's consequences instantiated here; both intertwinings at this
modulus; that this level's action differs from the GCC's level's and from the finest level's; that the
two presentation lattices differ; and the window's split by law, with all four laws re-exported.

Everything else is re-export from `L6CycleIsThePresentationGroup` and
`PresentationExchangeAtEveryModulus`, named at its source.

No domain term occurs in any statement.
-/

import RET.Neuro.L6CycleIsThePresentationGroup
import RET.Neuro.NoCouplingFaceIsAHalfTurn
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.L4CycleIsThePresentationGroup

open RET.Neuro.PresentationExchangeAtEveryModulus
  (GCCIdentifiedAt swapAt halfTurnAt levelModulus levelModulus_zero levelModulus_one
   GroundPresentationAt AntipodalPresentationAt
   halfTurnAt_ground_to_antipodal halfTurnAt_antipodal_to_ground)
open RET.Neuro.L6CycleIsThePresentationGroup
  (Exch addrOf faceOf flexOf dualOf presentationCycle act act_dual act_flex diagonalAt
   diagonalAt_eq diagonalAt_involutive quarter_is_off_the_presentation_lattice
   presentation_card presentation_commute presentation_cycle_closes
   presentation_single_register_does_not_close presentation_four_corners_exhaust
   presentation_no_corner_is_a_weld presentation_cycle_is_unique)
open RET.Neuro.ClosureCycleIsForcedAtEveryLevel (RegisterTypedCycle twist)
open RET.Convergence.CanonicalCouplingOrder (Coupling rank)
open RET.Neuro.LevelAnchoringIsForced (Level anchor granularIndex anchor_matches_the_ladder)
open RET.Neuro.GranularLevels (b b_eq)

/-! ## §1 — this level's modulus, DERIVED from the phase coupling's rank -/

/-- **F — the phase coupling sits at position 3 of the forced passage.** -/
theorem phase_rank : rank Coupling.phase = 3 := rfl

/-- **F — its level is the compartment one, and that is forced** by `unique_anchoring`. -/
theorem phase_level_index : granularIndex (anchor Coupling.phase) = rank Coupling.phase :=
  anchor_matches_the_ladder Coupling.phase

/-- **F — level 3's modulus is `b⁴ = 81`.** -/
theorem levelModulus_three : levelModulus 3 = 81 := by
  unfold levelModulus; rw [b_eq]; norm_num

/-- **F — THE MODULUS IS FORCED BY THE RANK.** The phase coupling's level has granular index
`rank phase = 3`, and level `k`'s modulus is `b^{k+1}`, so this level's is `b⁴ = 81`. Computed from
the forced order, not named. -/
theorem the_modulus_is_forced_by_the_rank :
    levelModulus (granularIndex (anchor Coupling.phase)) = 81 := by
  rw [phase_level_index, phase_rank]
  exact levelModulus_three

/-- This level's modulus, as the number its rank forces. -/
noncomputable def m4 : ℝ := levelModulus (granularIndex (anchor Coupling.phase))

theorem m4_eq : m4 = 81 := the_modulus_is_forced_by_the_rank

theorem m4_pos : 0 < m4 := by rw [m4_eq]; norm_num

/-- **F — and it is not the GCC's level's modulus.** The two idempotent couplings sit at different
positions of the passage, so they carry different moduli. -/
theorem m4_ne_m6 : m4 ≠ RET.Neuro.L6CycleIsThePresentationGroup.m6 := by
  rw [m4_eq, RET.Neuro.L6CycleIsThePresentationGroup.m6_eq]
  norm_num

/-! ## §2 — the cycle, re-exported: it is the generic one -/

/-- **F (re-exported) — the carrier has four elements**, re-derived from the two binaries. The
carrier and the cycle carry no modulus; they are the presentation cycle as such. -/
theorem the_card : Fintype.card Exch = 4 := presentation_card

/-- **F (re-exported) — the two half-turns commute.** -/
theorem the_commute (p : Exch) : dualOf (flexOf p) = flexOf (dualOf p) := presentation_commute p

/-- **F (re-exported) — the cycle closes.** -/
theorem the_cycle_closes (p : Exch) : dualOf (flexOf (dualOf (flexOf p))) = p :=
  presentation_cycle_closes p

/-- **F (re-exported) — neither register closes alone.** -/
theorem the_single_register_does_not_close (p : Exch) :
    flexOf (flexOf p) = p ∧ dualOf (dualOf p) = p ∧ flexOf p ≠ dualOf p :=
  presentation_single_register_does_not_close p

/-- **F (re-exported) — no exchange is a weld.** -/
theorem the_no_corner_is_a_weld (p : Exch) :
    flexOf p ≠ p ∧ dualOf p ≠ p ∧ twist presentationCycle p ≠ p :=
  presentation_no_corner_is_a_weld p

/-- **F (re-exported) — and it is THE cycle**, given the two coordinates. -/
theorem the_cycle_is_unique (C' : RegisterTypedCycle Exch)
    (ha : ∀ p, C'.addr p = addrOf p) (hf : ∀ p, C'.face p = faceOf p) (p : Exch) :
    C'.flex p = flexOf p ∧ C'.dual p = dualOf p :=
  presentation_cycle_is_unique C' ha hf p

/-! ## §3 — the action at THIS level's modulus -/

/-- **F — the register half-turn is composition with the order exchange, exactly**, at this
modulus. -/
theorem act_dual_here (p : Exch) (D : ℝ) : act m4 (dualOf p) D = swapAt m4 (act m4 p D) :=
  act_dual m4 p D

/-- **F — and the radial half-turn is composition with the presentation exchange**, modulo this
level's own closure. -/
theorem act_flex_here (p : Exch) (D : ℝ) :
    GCCIdentifiedAt m4 (act m4 (flexOf p) D) (halfTurnAt m4 (act m4 p D)) :=
  act_flex m4 p D

/-- **F — the diagonal's fixed point is off this level's presentation lattice.** -/
theorem the_quarter_is_off_the_lattice : ¬ ∃ n : ℤ, m4 / 4 = m4 * (n : ℝ) / 2 :=
  quarter_is_off_the_presentation_lattice m4_pos

/-- **F — and this level's presentation classes are exchanged by its half-turn.** -/
theorem the_half_turn_exchanges_the_classes {D : ℝ} :
    (GroundPresentationAt m4 D → AntipodalPresentationAt m4 (halfTurnAt m4 D)) ∧
    (AntipodalPresentationAt m4 D → GroundPresentationAt m4 (halfTurnAt m4 D)) :=
  ⟨fun h => halfTurnAt_ground_to_antipodal h, fun h => halfTurnAt_antipodal_to_ground h⟩

/-! ## §4 — what is this level's: the action, and the lattice -/

/-- **F — THIS LEVEL'S ACTION IS ITS OWN.** The presentation half-turn advances by half *this*
modulus, so the action here is neither the GCC's level's nor the finest level's. The cycle is one
object up to isomorphism; this is where the level enters. -/
theorem the_L4_action_is_its_own :
    act (levelModulus 3) Exch.pres 0 ≠ act (levelModulus 1) Exch.pres 0 ∧
    act (levelModulus 3) Exch.pres 0 ≠ act (levelModulus 0) Exch.pres 0 := by
  constructor
  · simp only [act, halfTurnAt]
    rw [levelModulus_three, levelModulus_one]
    norm_num
  · simp only [act, halfTurnAt]
    rw [levelModulus_three, levelModulus_zero]
    norm_num

/-- **F — and the two levels' presentation lattices are strictly different.** `9` is a ground
presentation at the GCC's level's modulus and is not one here. -/
theorem the_lattices_differ :
    GroundPresentationAt (levelModulus 1) 9 ∧ ¬ GroundPresentationAt (levelModulus 3) 9 := by
  constructor
  · rw [levelModulus_one]
    exact ⟨1, by norm_num⟩
  · rw [levelModulus_three]
    rintro ⟨p, hp⟩
    have hr : (9 : ℝ) = 81 * (p : ℝ) := hp
    have hz : (9 : ℤ) = 81 * p := by exact_mod_cast hr
    omega

/-! ## §5 — the window splits by law, two and two -/

open RET.Convergence.GPNStrongFullCouplingLaws (GenF gccF phaseF gccF_idem phaseF_idem)
open RET.Convergence.GranularAmbientViewAsPointing (transmit transmit_faithful)
open RET.Convergence.InternalSelfRelationClosure (internalSelfRel)
open RET.Convergence.GL2ZMobiusOrbits (phi)

/-- **F (re-exported) — the GCC's law is an idempotence.** -/
theorem gcc_law_is_idempotent (q : GenF Empty) : gccF (gccF q) = gccF q := gccF_idem q

/-- **F (re-exported) — and so is the phase coupling's.** These are the two window couplings the
presentation route reaches, and it reaches them because an idempotence has a fixed locus to split. -/
theorem phase_law_is_idempotent (q : GenF Empty) : phaseF (phaseF q) = phaseF q := phaseF_idem q

/-- **F (re-exported) — granular's face is the identity**, which fixes everything rather than
splitting a locus in two. It carries no quotient law at all. -/
theorem granular_face_is_the_identity (s : ℂ) : transmit s = s := transmit_faithful s

/-- **F (re-exported) — and internal's face is not even an involution.** Its fixed set is the weld
line alone, a single locus rather than a two-class split. -/
theorem internal_face_is_not_an_involution :
    ¬ (∀ z : ℂ, internalSelfRel (phi ^ 2) (internalSelfRel (phi ^ 2) z) = z) :=
  RET.Neuro.NoCouplingFaceIsAHalfTurn.internalSelfRel_not_involutive
    RET.Neuro.NoCouplingFaceIsAHalfTurn.phiSq_sq_ne_one

/-- **F (assembled) — THE WINDOW SPLITS TWO AND TWO.** The GCC and the phase coupling carry an
idempotence, so each has a fixed locus for presentations to be presentations of; granular's face is
the identity and internal's is not an involution, so neither is a collapse and the route stops there.
The per-coupling work differs by law, and this is where it differs. -/
theorem the_window_splits_by_law :
    (∀ q : GenF Empty, gccF (gccF q) = gccF q) ∧
    (∀ q : GenF Empty, phaseF (phaseF q) = phaseF q) ∧
    (∀ s : ℂ, transmit s = s) ∧
    (¬ ∀ z : ℂ, internalSelfRel (phi ^ 2) (internalSelfRel (phi ^ 2) z) = z) :=
  ⟨gcc_law_is_idempotent, phase_law_is_idempotent, granular_face_is_the_identity,
   internal_face_is_not_an_involution⟩

/-! ## §6 — capstone -/

/-- **F (capstone) — the phase coupling's level carries the presentation cycle at its own modulus.**

(i) The modulus is **derived**: `rank phase = 3`, the anchoring makes the granular index the rank, and
level `k`'s modulus is `b^{k+1}` — so this level's is `b⁴ = 81`, and it is not the GCC's level's.
(ii) The cycle is the generic presentation cycle, re-exported: four elements, commuting half-turns,
closing, neither register alone, no exchange a weld, and unique given the coordinates.
(iii) The action instantiates here — exactly for the order exchange, modulo this level's own closure
for the presentation half-turn — with the diagonal's fixed point off this level's lattice.
(iv) What is this level's is the action and the lattice: the action here is neither the GCC's level's
nor the finest level's, and the lattices are strictly different.
(v) And the route reaches exactly the two window couplings whose law is an idempotence; granular's
face is the identity and internal's is not an involution, so neither has a locus to split. -/
theorem l4_cycle_is_the_presentation_group :
    (levelModulus (granularIndex (anchor Coupling.phase)) = 81) ∧
    (m4 ≠ RET.Neuro.L6CycleIsThePresentationGroup.m6) ∧
    Fintype.card Exch = 4 ∧
    (∀ p : Exch, dualOf (flexOf (dualOf (flexOf p))) = p) ∧
    (∀ p : Exch, flexOf p ≠ p ∧ dualOf p ≠ p ∧ twist presentationCycle p ≠ p) ∧
    (∀ (p : Exch) (D : ℝ), act m4 (dualOf p) D = swapAt m4 (act m4 p D)) ∧
    (∀ (p : Exch) (D : ℝ),
      GCCIdentifiedAt m4 (act m4 (flexOf p) D) (halfTurnAt m4 (act m4 p D))) ∧
    (¬ ∃ n : ℤ, m4 / 4 = m4 * (n : ℝ) / 2) ∧
    (act (levelModulus 3) Exch.pres 0 ≠ act (levelModulus 1) Exch.pres 0) ∧
    ((∀ q : GenF Empty, gccF (gccF q) = gccF q) ∧
      (∀ q : GenF Empty, phaseF (phaseF q) = phaseF q) ∧
      (∀ s : ℂ, transmit s = s) ∧
      (¬ ∀ z : ℂ, internalSelfRel (phi ^ 2) (internalSelfRel (phi ^ 2) z) = z)) :=
  ⟨the_modulus_is_forced_by_the_rank, m4_ne_m6, the_card, the_cycle_closes,
   the_no_corner_is_a_weld, act_dual_here, act_flex_here, the_quarter_is_off_the_lattice,
   the_L4_action_is_its_own.1, the_window_splits_by_law⟩

/-! ## Axiom footprint -/

#print axioms phase_rank
#print axioms phase_level_index
#print axioms levelModulus_three
#print axioms the_modulus_is_forced_by_the_rank
#print axioms m4_eq
#print axioms m4_ne_m6
#print axioms the_card
#print axioms the_commute
#print axioms the_cycle_closes
#print axioms the_single_register_does_not_close
#print axioms the_no_corner_is_a_weld
#print axioms the_cycle_is_unique
#print axioms act_dual_here
#print axioms act_flex_here
#print axioms the_quarter_is_off_the_lattice
#print axioms the_half_turn_exchanges_the_classes
#print axioms the_L4_action_is_its_own
#print axioms the_lattices_differ
#print axioms gcc_law_is_idempotent
#print axioms phase_law_is_idempotent
#print axioms granular_face_is_the_identity
#print axioms internal_face_is_not_an_involution
#print axioms the_window_splits_by_law
#print axioms l4_cycle_is_the_presentation_group

end RET.Neuro.L4CycleIsThePresentationGroup
