/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheRungPhaseIsTheTrinary — the rung's digit IS the trinary: its three values are the
  three views, its advance is the skeleton's forward order `D → B → S`, and the one step the
  skeleton has no edge for is exactly the carry into the rung above

The tree carries two derived orders that no theorem relates.

  * `DirectedSkeletonAndTheBridgeCut.trinary_forward_steps` — among `{D, B, S}` the only forward
    generator steps are `D → B` and `B → S`, so the trinary is **linearly ordered** with a unique
    source, a unique mediator and a unique sink. Derived off the non-symmetric `endpoints`, by
    `decide`.
  * `GranularLevels.digitAt` / `SubUnitLevels.parentAt` — the carry tower, each rung `base` times
    slower than the one below, unbounded downward (`FractalRecursionIsForcedByTheCollapse.
    no_level_is_bottom`).

They are one order. `digitAt k` takes exactly `base = 3` values (`digitAt_lt`, `digitAt_nonneg`),
and the trinary has exactly three views; so the rung's digit is not a number that happens to run
mod the trinary's cardinality — its value set **is** the trinary, and its advance is the trinary's
own forward order.

**The two absent edges are two different things, and both are here.** `K₄` minus the `{D,S}` pair
leaves the trinary with two missing directed steps, and this module types them apart:

  > `¬ GenStep D S` is the **cut** — within a rung there is no shortcut from the lossy pole to the
  > limit-only one, which is what forces bridge content (`bridge_is_the_cut`).
  > `¬ GenStep S D` is the **carry** — the step that would close the trinary on itself is missing
  > because closing it *leaves the rung*: `carry_fires_exactly_at_the_wrap` shows the parent
  > advances at precisely the counts where the phase would step `S → D`, and nowhere else.

So the trinary's failure to close is not a defect of the skeleton; it is where the tower is.

**And the modulus is the trinary's cardinality, as one object rather than two numbers.**
`the_modulus_is_the_trinary_count` states `b = trinaryVertices.length`. On the rung's own ruler one
passage meets all three non-reinforcing cells and then carries once
(`TheCarryBetweenLevelsHasModulusOneRung.a_passage_traverses_the_three_cells_and_carries_once`); the
reading here, one closure per cell, is the count at modulus `b`.

## Honest scope

F (0-sorry, no `native_decide`, this module): the phase/vertex correspondence and its injectivity
and surjectivity on the three views; the no-wrap advance and the wrap; that a no-wrap advance is a
forward generator step; that the wrap step is not one; that the parent advances exactly at the wrap
and nowhere else; the typing of the two absences; and the modulus/cardinality identity.

IDENTIFIED: that the rung's digit and the trinary are the same object — the theorems below exhibit
a correspondence carrying the forward order and the carry, which is the content of the claim, but
the claim itself is the reading. No domain term occurs in any statement.

**The modulus.** Statements here are at the modulus `base` (or its powers), the per-rung count of
non-reinforcing cells. Among moduli that count closures, the carry whose firing on the rungs is derived
is the one-rung carry (`TheCarryBetweenLevelsHasModulusOneRung.derivedOnRungs_carryFires_iff`).
-/

import RET.Neuro.SubUnitLevels
import RET.Neuro.DirectedSkeletonAndTheBridgeCut
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheRungPhaseIsTheTrinary

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex trinaryVertices)
open RET.Neuro.DirectedSkeletonAndTheBridgeCut (GenStep trinary_forward_steps)
open RET.Neuro.GranularLevels (b b_eq digitAt digitAt_zero)
open RET.Neuro.SubUnitLevels (parent)

/-! ## §1 — the rung's phase, and the vertex it is -/

/-- The rung's **phase**: the level-zero digit of the count. -/
def phase (x : ℤ) : ℤ := x % 3

/-- **F — the phase is the shipped level-zero digit.** Nothing new is introduced: `phase` is
`digitAt 0` with the modulus evaluated. -/
theorem phase_eq_digitAt_zero (x : ℤ) : phase x = digitAt 0 x := by
  rw [digitAt_zero, b_eq]; rfl

/-- **F — the phase takes exactly three values.** -/
theorem phase_trichotomy (x : ℤ) : phase x = 0 ∨ phase x = 1 ∨ phase x = 2 := by
  unfold phase; omega

/-- **The view the phase is.** The digit's three values are the trinary's three vertices, in the
skeleton's forward order. -/
def phaseVertex (p : ℤ) : Vertex :=
  if p = 0 then Vertex.D else if p = 1 then Vertex.B else Vertex.S

/-- **F — the correspondence is injective on the three values.** -/
theorem phaseVertex_inj {p q : ℤ}
    (hp : p = 0 ∨ p = 1 ∨ p = 2) (hq : q = 0 ∨ q = 1 ∨ q = 2)
    (h : phaseVertex p = phaseVertex q) : p = q := by
  unfold phaseVertex at h
  rcases hp with hp | hp | hp <;> rcases hq with hq | hq | hq <;>
    subst hp <;> subst hq <;> simp_all

/-- **F — and it hits every view.** So the digit's value set is the trinary, not a proper part of
it. -/
theorem phaseVertex_surj_on_trinary :
    phaseVertex 0 = Vertex.D ∧ phaseVertex 1 = Vertex.B ∧ phaseVertex 2 = Vertex.S := by
  refine ⟨rfl, rfl, rfl⟩

/-! ## §2 — the advance is the skeleton's forward order -/

/-- **F — below the top value the phase advances by one.** -/
theorem phase_advance_no_wrap (x : ℤ) (h : phase x ≠ 2) : phase (x + 1) = phase x + 1 := by
  unfold phase at *; omega

/-- **F — and at the top value it wraps to the ground.** -/
theorem phase_wraps (x : ℤ) (h : phase x = 2) : phase (x + 1) = 0 := by
  unfold phase at *; omega

/-- **F — A NO-WRAP ADVANCE IS A FORWARD GENERATOR STEP.** Stepping the count within a rung moves
the phase along the trinary's own linear order: `D → B` from the ground, `B → S` from the mediator.
The order is not imposed on the digit; it is the digit's advance. -/
theorem advance_is_a_forward_step (x : ℤ) (h : phase x ≠ 2) :
    GenStep (phaseVertex (phase x)) (phaseVertex (phase (x + 1))) := by
  rw [phase_advance_no_wrap x h]
  rcases phase_trichotomy x with hp | hp | hp
  · rw [hp]; exact trinary_forward_steps.1
  · rw [hp]; exact trinary_forward_steps.2.1
  · exact absurd hp h

/-- **F — the wrap step is NOT a forward generator step.** The skeleton has no edge closing the
trinary on itself. -/
theorem wrap_is_not_a_forward_step :
    ¬ GenStep (phaseVertex 2) (phaseVertex 0) :=
  trinary_forward_steps.2.2.2.2.2

/-! ## §3 — the absent closing edge is the carry -/

/-- **F — the parent advances exactly at the wrap.** At the top phase the count carries into the
rung above; below it the parent does not move at all. So the step the trinary has no edge for is
precisely the step that leaves the rung. -/
theorem carry_fires_exactly_at_the_wrap (x : ℤ) :
    (parent (x + 1) = parent x + 1 ↔ phase x = 2) ∧
    (phase x ≠ 2 → parent (x + 1) = parent x) := by
  have hb : b = 3 := b_eq
  unfold parent phase
  rw [hb]
  constructor
  · constructor
    · intro h; omega
    · intro h; omega
  · intro h; omega

/-- **F — THE TWO ABSENCES ARE TYPED.** `K₄` minus the `{D,S}` pair leaves two missing directed
steps and they are different things: the forward absence `D ↛ S` is the cut that forces bridge
content within a rung, and the backward absence `S ↛ D` is the carry, which fires at exactly the
counts where that step would be taken. -/
theorem the_two_absences_are_typed :
    ¬ GenStep Vertex.D Vertex.S ∧
    ¬ GenStep Vertex.S Vertex.D ∧
    (∀ x : ℤ, phase x = 2 → parent (x + 1) = parent x + 1) ∧
    (∀ x : ℤ, phase x ≠ 2 → parent (x + 1) = parent x) := by
  refine ⟨trinary_forward_steps.2.2.2.2.1, trinary_forward_steps.2.2.2.2.2, ?_, ?_⟩
  · intro x hx; exact (carry_fires_exactly_at_the_wrap x).1.mpr hx
  · intro x hx; exact (carry_fires_exactly_at_the_wrap x).2 hx

/-! ## §4 — one modulus, one cardinality -/

/-- **F — the tower's modulus IS the trinary's count.** Not two numbers agreeing: the digit's value
set is the vertex set, so `base` and `|{D,B,S}|` are one cardinality. -/
theorem the_modulus_is_the_trinary_count : b = (trinaryVertices.length : ℤ) := by
  rw [b_eq]; rfl

/-- **F — and a full rung cycle is one traversal of the trinary plus one carry.** Three counts
carry the phase `D → B → S`, and the fourth wraps, advancing the rung above by exactly one. -/
theorem a_rung_is_a_traversal_plus_a_carry (x : ℤ) (h : phase x = 0) :
    phaseVertex (phase x) = Vertex.D ∧
    phaseVertex (phase (x + 1)) = Vertex.B ∧
    phaseVertex (phase (x + 2)) = Vertex.S ∧
    phase (x + 3) = 0 ∧
    parent (x + 3) = parent (x + 2) + 1 := by
  have hb : b = 3 := b_eq
  refine ⟨by rw [h]; rfl, ?_, ?_, ?_, ?_⟩
  · have : phase (x + 1) = 1 := by unfold phase at *; omega
    rw [this]; rfl
  · have : phase (x + 2) = 2 := by unfold phase at *; omega
    rw [this]; rfl
  · unfold phase at *; omega
  · have h2 : phase (x + 2) = 2 := by unfold phase at *; omega
    have := (carry_fires_exactly_at_the_wrap (x + 2)).1.mpr h2
    have hx : x + 2 + 1 = x + 3 := by ring
    rwa [hx] at this

/-! ## §5 — capstone -/

/-- **F (capstone) — the rung's phase is the trinary.**

(i) The rung's level-zero digit takes exactly three values, and they correspond to the three
trinary views injectively and onto.
(ii) Advancing the count below the top value carries the phase along the skeleton's own forward
order — `D → B` and `B → S` — so the trinary's linear order is the digit's advance.
(iii) The step that would close the trinary is not a forward generator step, and the parent
advances at exactly the counts where that step would be taken and nowhere else: the absent closing
edge is the carry.
(iv) The forward absence `D ↛ S` is a different thing — the cut that forces bridge content within a
rung.
(v) The tower's modulus and the trinary's cardinality are one number because they are one set. -/
theorem the_rung_phase_is_the_trinary :
    (∀ x : ℤ, phase x = digitAt 0 x) ∧
    (∀ x : ℤ, phase x = 0 ∨ phase x = 1 ∨ phase x = 2) ∧
    (phaseVertex 0 = Vertex.D ∧ phaseVertex 1 = Vertex.B ∧ phaseVertex 2 = Vertex.S) ∧
    (∀ x : ℤ, phase x ≠ 2 →
      GenStep (phaseVertex (phase x)) (phaseVertex (phase (x + 1)))) ∧
    (¬ GenStep (phaseVertex 2) (phaseVertex 0)) ∧
    (∀ x : ℤ, parent (x + 1) = parent x + 1 ↔ phase x = 2) ∧
    (¬ GenStep Vertex.D Vertex.S) ∧
    (b = (trinaryVertices.length : ℤ)) :=
  ⟨phase_eq_digitAt_zero, phase_trichotomy, phaseVertex_surj_on_trinary,
   advance_is_a_forward_step, wrap_is_not_a_forward_step,
   fun x => (carry_fires_exactly_at_the_wrap x).1,
   trinary_forward_steps.2.2.2.2.1, the_modulus_is_the_trinary_count⟩

/-! ## Axiom footprint -/

#print axioms phase_eq_digitAt_zero
#print axioms phase_trichotomy
#print axioms phaseVertex_inj
#print axioms phaseVertex_surj_on_trinary
#print axioms phase_advance_no_wrap
#print axioms phase_wraps
#print axioms advance_is_a_forward_step
#print axioms wrap_is_not_a_forward_step
#print axioms carry_fires_exactly_at_the_wrap
#print axioms the_two_absences_are_typed
#print axioms the_modulus_is_the_trinary_count
#print axioms a_rung_is_a_traversal_plus_a_carry
#print axioms the_rung_phase_is_the_trinary

end RET.Neuro.TheRungPhaseIsTheTrinary
