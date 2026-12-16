/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Foundations.TwoRegisterWeld — the two-conjunct law as a structure you must instantiate: a
  closure model with one conjunct, or with a trivial one, or with a conjunct that responds to the
  other register's motion, cannot be built at all

## The law

A weld is a conjunction of **exactly two** conjuncts, one per register — the count of conditions is
the count of registers, and there is no third and no fewer
(`PairedSpiralTension.weld_is_both_registers`, used at `Neuro/DrivenUnit.lean`:
`GatedClosureAt m D w a b := Reaches D w ∧ ClearAt m a b`). The law is foundational rather than
domain-specific: it descends from the two registers, which descend from the minimal binary and from
the fact that neither register hosts the weld of its own binary
(`Convergence/MutualForcingNoSelfMediation`).

Stated in prose, it is easy to violate while writing something that compiles. This module makes it a
structure, so the violations fail to **construct**.

## What the fields buy, and why each is needed

`radial` and `isometric` are the two conjuncts; `holds` is their conjunction, so **"no third"** is
definitional. The remaining four fields are the teeth:

* **`radial_independent` / `isometric_independent`** — each conjunct is realised *without* the other.
  This is **"no fewer"**: it forbids a vacuous slot (`no_trivial_conjunct`) and forbids one conjunct
  implying the other (`neither_conjunct_implies_the_other`), so a one-conjunct model padded with
  `True`, or with a redundant second condition, cannot be built.

* **`radial_blind` / `isometric_blind`** — *each conjunct is invariant under the other register's
  motion*. This is `DrivenUnit.radial_mismatch_is_drive_proof` generalised: no isometric modulation
  of any size clears a radial mismatch. It is the field with the real teeth, because it turns
  register-typing into something checkable: `not_radial_of_isometric_sensitive` says a candidate
  conjunct that *responds* to the other register's motion provably is not that conjunct.

* **`radial_shift_acts` / `isometric_shift_acts`** — each shift genuinely moves its own register, so
  the blindness above is not vacuously satisfied by taking the shifts to be identities.

## The error this catches

The recurring failure is not "forgetting a conjunct". It is taking a quantity from one register and
reading it with the other register's instrument — which produces a one-conjunct model wearing the
name of a two-conjunct one. Its tells are a free scale constant, a probe parameter the answer moves
with, or a step described as "the one identification, named". Each is the seam where two registers
were fused, and `not_radial_of_isometric_sensitive` is the mechanical form of the check that catches
it: *does your candidate conjunct move when the other register moves?*

The structure is inhabited by `DrivenUnit.GatedClosureAt m` at every modulus `m > 1` (`gatedWeldAt`,
`gatedWeldAt_holds`). At modulus one its count-agreement conjunct holds everywhere, and no weld has a
conjunct that holds everywhere (`no_weld_has_the_modulus_one_agreement_as_its_radial_conjunct`).
-/

import RET.Neuro.DrivenUnit
import Mathlib

set_option linter.unusedVariables false

namespace RET.Foundations.TwoRegisterWeld

universe u v w

/-! ## §1 — the structure -/

/-- A **two-register weld** on a carrier `X`, with radial motions indexed by `R` and isometric
motions by `I`.

To build one you must supply *both* conjuncts, exhibit each holding without the other, and show each
is blind to the other register's motion while its own motion moves it. A one-conjunct model cannot
discharge these. -/
structure Weld (X : Type u) (R : Type v) (I : Type w) where
  /-- the radial conjunct -/
  radial : X → Prop
  /-- the isometric conjunct -/
  isometric : X → Prop
  /-- motion in the radial register -/
  radialShift : R → X → X
  /-- motion in the isometric register -/
  isometricShift : I → X → X
  /-- **drive-proofness**: no isometric motion of any size changes the radial conjunct -/
  radial_blind : ∀ (i : I) (x : X), radial (isometricShift i x) ↔ radial x
  /-- dually: no radial motion changes the isometric conjunct -/
  isometric_blind : ∀ (r : R) (x : X), isometric (radialShift r x) ↔ isometric x
  /-- the radial conjunct is realised without the isometric one -/
  radial_independent : ∃ x : X, radial x ∧ ¬ isometric x
  /-- and conversely -/
  isometric_independent : ∃ x : X, isometric x ∧ ¬ radial x
  /-- radial motion genuinely moves the radial conjunct (so `isometric_blind` is not vacuous) -/
  radial_shift_acts : ∃ (r : R) (x : X), ¬ (radial (radialShift r x) ↔ radial x)
  /-- isometric motion genuinely moves the isometric conjunct -/
  isometric_shift_acts : ∃ (i : I) (x : X), ¬ (isometric (isometricShift i x) ↔ isometric x)

variable {X : Type u} {R : Type v} {I : Type w}

/-- The **weld itself**: the conjunction. "No third" is definitional — there is nowhere to put one. -/
def holds (W : Weld X R I) (x : X) : Prop := W.radial x ∧ W.isometric x

/-! ## §2 — either conjunct vetoes alone -/

/-- **F — the radial conjunct vetoes.** -/
theorem radial_veto (W : Weld X R I) {x : X} (h : ¬ W.radial x) : ¬ holds W x := by
  rintro ⟨hr, -⟩; exact h hr

/-- **F — and so does the isometric one.** The veto is not a matter of degree. -/
theorem isometric_veto (W : Weld X R I) {x : X} (h : ¬ W.isometric x) : ¬ holds W x := by
  rintro ⟨-, hi⟩; exact h hi

/-! ## §3 — "no fewer": a one-conjunct model is not a weld -/

/-- **F — NO VACUOUS CONJUNCT.** Neither slot can be filled with `True`: the other conjunct's
independence witness refutes it. So a one-conjunct model padded out to two cannot be built. -/
theorem no_trivial_conjunct (W : Weld X R I) :
    ¬ (∀ x : X, W.radial x) ∧ ¬ (∀ x : X, W.isometric x) := by
  obtain ⟨x, hxr, hxi⟩ := W.radial_independent
  obtain ⟨y, hyi, hyr⟩ := W.isometric_independent
  exact ⟨fun h => hyr (h y), fun h => hxi (h x)⟩

/-- **F — NEITHER CONJUNCT IMPLIES THE OTHER.** So a second condition that merely restates the first
is not admissible either — the two are genuinely two. -/
theorem neither_conjunct_implies_the_other (W : Weld X R I) :
    ¬ (∀ x : X, W.radial x → W.isometric x) ∧ ¬ (∀ x : X, W.isometric x → W.radial x) := by
  obtain ⟨x, hxr, hxi⟩ := W.radial_independent
  obtain ⟨y, hyi, hyr⟩ := W.isometric_independent
  exact ⟨fun h => hxi (h x hxr), fun h => hyr (h y hyi)⟩

/-- **F — THE WELD IS NOT ITS RADIAL CONJUNCT.** A model that states only the radial condition is
provably not this weld. -/
theorem weld_ne_radial (W : Weld X R I) : ¬ (∀ x : X, holds W x ↔ W.radial x) := by
  obtain ⟨x, hxr, hxi⟩ := W.radial_independent
  intro h
  exact hxi ((h x).mpr hxr).2

/-- **F — nor its isometric conjunct.** -/
theorem weld_ne_isometric (W : Weld X R I) : ¬ (∀ x : X, holds W x ↔ W.isometric x) := by
  obtain ⟨y, hyi, hyr⟩ := W.isometric_independent
  intro h
  exact hyr ((h y).mpr hyi).1

/-! ## §4 — the diagnostic: cross-register reads are excluded mechanically -/

/-- **F — THE GUARD. A candidate conjunct that RESPONDS to isometric motion is not the radial
conjunct.** This is the mechanical form of the check the recurring error fails: the radial conjunct
is drive-proof, so anything that moves when you push isometrically is a different object wearing its
name. -/
theorem not_radial_of_isometric_sensitive (W : Weld X R I) (P : X → Prop)
    (hsens : ∃ (i : I) (x : X), ¬ (P (W.isometricShift i x) ↔ P x)) : P ≠ W.radial := by
  rintro rfl
  obtain ⟨i, x, hx⟩ := hsens
  exact hx (W.radial_blind i x)

/-- **F — dually, a candidate that responds to radial motion is not the isometric conjunct.** -/
theorem not_isometric_of_radial_sensitive (W : Weld X R I) (P : X → Prop)
    (hsens : ∃ (r : R) (x : X), ¬ (P (W.radialShift r x) ↔ P x)) : P ≠ W.isometric := by
  rintro rfl
  obtain ⟨r, x, hx⟩ := hsens
  exact hx (W.isometric_blind r x)

/-- **F — and the diagnostics are not vacuous**: each register's own motion does move its own
conjunct, so there is something for a mis-typed candidate to be caught by. -/
theorem shifts_are_active (W : Weld X R I) :
    (∃ (r : R) (x : X), ¬ (W.radial (W.radialShift r x) ↔ W.radial x)) ∧
    (∃ (i : I) (x : X), ¬ (W.isometric (W.isometricShift i x) ↔ W.isometric x)) :=
  ⟨W.radial_shift_acts, W.isometric_shift_acts⟩

/-! ## §5 — the structure is inhabited: the gated closure at a modulus past one -/

open RET.Neuro.DrivenUnit (Reaches ClearAt GatedClosureAt clearAt_rotates clearAt_symm clearAt_one)

/-- The gated closure's carrier: an isometric pair `(D, w)` and a radial pair `(a, b)`. -/
abbrev GateCarrier : Type := ℝ × ℝ × ℤ × ℤ

theorem clearAt_zero_zero (m : ℤ) : ClearAt m 0 0 := by unfold ClearAt; simp

theorem not_clearAt_one_zero {m : ℤ} (hm : 1 < m) : ¬ ClearAt m 1 0 := by
  intro h
  have h' : ClearAt m 0 (0 + 1) := by simpa using (clearAt_symm m 1 0).mp h
  exact clearAt_rotates m hm 0 0 (clearAt_zero_zero m) h'

/-- **`DrivenUnit.GatedClosureAt m`, for `m > 1`, as a two-register weld.** Every field is discharged
from the definitions, so the structure above is inhabited and its constraints are meetable. -/
def gatedWeldAt (m : ℤ) (hm : 1 < m) : Weld GateCarrier ℤ ℝ where
  radial := fun x => ClearAt m x.2.2.1 x.2.2.2
  isometric := fun x => Reaches x.1 x.2.1
  radialShift := fun n x => (x.1, x.2.1, x.2.2.1 + n, x.2.2.2)
  isometricShift := fun v x => (x.1, x.2.1 + v, x.2.2.1, x.2.2.2)
  radial_blind := fun _ _ => Iff.rfl
  isometric_blind := fun _ _ => Iff.rfl
  radial_independent := by
    refine ⟨(0, 0, 0, 0), clearAt_zero_zero m, ?_⟩
    show ¬ Reaches (0 : ℝ) 0
    unfold Reaches; norm_num
  isometric_independent := by
    refine ⟨(1, 1, 1, 0), ?_, not_clearAt_one_zero hm⟩
    show Reaches (1 : ℝ) 1
    unfold Reaches; norm_num
  radial_shift_acts := by
    refine ⟨1, (0, 0, 0, 0), ?_⟩
    show ¬ (ClearAt m ((0 : ℤ) + 1) 0 ↔ ClearAt m (0 : ℤ) 0)
    rw [zero_add]
    exact fun h => not_clearAt_one_zero hm (h.mpr (clearAt_zero_zero m))
  isometric_shift_acts := by
    refine ⟨1, (0, 0, 0, 0), ?_⟩
    show ¬ (Reaches (0 : ℝ) (0 + 1) ↔ Reaches (0 : ℝ) 0)
    unfold Reaches
    intro h
    have : (1 : ℝ) ≤ 0 + 0 := h.mp (by norm_num)
    norm_num at this

/-- **F — the instantiation agrees with the gated closure**: `holds (gatedWeldAt m hm)` is
`GatedClosureAt m`, with the conjuncts in the order that definition uses. -/
theorem gatedWeldAt_holds (m : ℤ) (hm : 1 < m) (D w : ℝ) (a b : ℤ) :
    holds (gatedWeldAt m hm) (D, w, a, b) ↔ GatedClosureAt m D w a b := by
  unfold holds GatedClosureAt gatedWeldAt
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- **F — at modulus one the count agreement is no weld's radial conjunct**: it holds everywhere,
and no conjunct of a weld does. -/
theorem no_weld_has_the_modulus_one_agreement_as_its_radial_conjunct (W : Weld GateCarrier ℤ ℝ) :
    W.radial ≠ fun x => ClearAt 1 x.2.2.1 x.2.2.2 := by
  intro h
  exact (no_trivial_conjunct W).1 (fun x => by rw [h]; exact clearAt_one _ _)

/-! ## §5b — the caught error, worked -/

/-- **F — THE RECURRING ERROR, CAUGHT MECHANICALLY.** A width-threshold condition — `Reaches` on the
isometric pair — responds to isometric motion, so by `not_radial_of_isometric_sensitive` it is
provably **not** the radial conjunct.

That is the shape of the failure this guard exists for: a radial quantity (a scale-ruler distance)
handed to the isometric conjunct, yielding a one-conjunct model that compiles and is wrong. The guard
rejects it with no domain knowledge whatever — it only asks whether the candidate moves when the
other register moves. -/
theorem width_threshold_is_not_radial (m : ℤ) (hm : 1 < m) :
    (fun x : GateCarrier => Reaches x.1 x.2.1) ≠ (gatedWeldAt m hm).radial := by
  refine not_radial_of_isometric_sensitive (gatedWeldAt m hm) _ ⟨1, (0, 0, 0, 0), ?_⟩
  show ¬ (Reaches (0 : ℝ) (0 + 1) ↔ Reaches (0 : ℝ) 0)
  unfold Reaches
  intro h
  have : (1 : ℝ) ≤ 0 + 0 := h.mp (by norm_num)
  norm_num at this

/-- **F — and dually, a count-agreement condition is not the isometric conjunct.** The two
diagnostics together fence both directions of the cross-register substitution. -/
theorem count_agreement_is_not_isometric (m : ℤ) (hm : 1 < m) :
    (fun x : GateCarrier => ClearAt m x.2.2.1 x.2.2.2) ≠ (gatedWeldAt m hm).isometric := by
  refine not_isometric_of_radial_sensitive (gatedWeldAt m hm) _ ⟨1, (0, 0, 0, 0), ?_⟩
  show ¬ (ClearAt m ((0 : ℤ) + 1) 0 ↔ ClearAt m (0 : ℤ) 0)
  rw [zero_add]
  exact fun h => not_clearAt_one_zero hm (h.mpr (clearAt_zero_zero m))

/-! ## §6 — capstone -/

/-- **F (capstone) — the two-conjunct law, as a guard.**

(i) A weld is the conjunction of two conjuncts, one per register; "no third" is definitional and
either conjunct vetoes alone.
(ii) **"No fewer" is enforced**: no slot may be vacuous, and neither conjunct may imply the other, so
a one-conjunct model — padded with `True` or with a restatement — cannot be constructed. The weld is
provably not equivalent to either conjunct alone.
(iii) **Register-typing is checkable**: each conjunct is blind to the other register's motion while
its own motion moves it, so a candidate that *responds* to the other register's motion is provably
not that conjunct. This is the mechanical form of the check that the recurring cross-register error
fails.
(iv) The structure is inhabited by `DrivenUnit.GatedClosureAt m` for every `m > 1`
(`gatedWeldAt`), so the constraints are meetable rather than merely restrictive. -/
theorem two_register_weld_guard (W : Weld X R I) :
    (∀ x : X, ¬ W.radial x → ¬ holds W x) ∧
    (∀ x : X, ¬ W.isometric x → ¬ holds W x) ∧
    (¬ (∀ x : X, W.radial x) ∧ ¬ (∀ x : X, W.isometric x)) ∧
    (¬ (∀ x : X, W.radial x → W.isometric x) ∧ ¬ (∀ x : X, W.isometric x → W.radial x)) ∧
    (¬ (∀ x : X, holds W x ↔ W.radial x)) ∧
    (¬ (∀ x : X, holds W x ↔ W.isometric x)) ∧
    (∀ P : X → Prop, (∃ (i : I) (x : X), ¬ (P (W.isometricShift i x) ↔ P x)) → P ≠ W.radial) ∧
    (∀ P : X → Prop, (∃ (r : R) (x : X), ¬ (P (W.radialShift r x) ↔ P x)) → P ≠ W.isometric) :=
  ⟨fun _ h => radial_veto W h, fun _ h => isometric_veto W h,
   no_trivial_conjunct W, neither_conjunct_implies_the_other W,
   weld_ne_radial W, weld_ne_isometric W,
   fun P h => not_radial_of_isometric_sensitive W P h,
   fun P h => not_isometric_of_radial_sensitive W P h⟩

/-! ## Axiom footprint -/

#print axioms radial_veto
#print axioms isometric_veto
#print axioms no_trivial_conjunct
#print axioms neither_conjunct_implies_the_other
#print axioms weld_ne_radial
#print axioms weld_ne_isometric
#print axioms not_radial_of_isometric_sensitive
#print axioms not_isometric_of_radial_sensitive
#print axioms shifts_are_active
#print axioms gatedWeldAt
#print axioms gatedWeldAt_holds
#print axioms no_weld_has_the_modulus_one_agreement_as_its_radial_conjunct
#print axioms width_threshold_is_not_radial
#print axioms count_agreement_is_not_isometric
#print axioms two_register_weld_guard

end RET.Foundations.TwoRegisterWeld
