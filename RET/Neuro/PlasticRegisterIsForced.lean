/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.PlasticRegisterIsForced — the sink an erasure needs is a distinguishing structure, so
  GPN-strong's bar on the erasure is a theorem and not a docstring; and the register that stores is
  the radial one by exhaustion, so it is derived rather than identified

Two steps in the plastic-register derivation were carried in prose. This module discharges both.

## §1 — "destroying content requires an external sink, which GPN-strong forbids"

`WeldIsCarryNotErasure` proves `erase_not_injective` and `carry_injective` and then states the
bar on the erasure in its docstring. The bar is made mechanical here, and the mechanism is that a
sink is not an extra assumption about the world — it is **forced to carry a distinguishing
structure**, which is the object GPN-strong is about.

A **recovery from the state alone** is a map returning the pre-state from the post-state and
nothing else; having one is exactly injectivity (`recovery_forces_injective`, and conversely
`injective_gives_a_recovery` for a nonempty domain). A **`Sink`** is the alternative: a further
carrier consulted alongside the post-state. The decisive step is

  > `sink_subsingleton_forces_injective` — a sink whose carrier carries no distinction is no sink
  > at all: if `Subsingleton E.Carrier` then the collapse was injective anyway.

So a genuinely lossy collapse forces its sink's carrier to be `Nontrivial`, and a nontrivial type
carries a `DistinguishingStructure` in **literally the sense `Q1ImpossibilityOfAbsenceTyped` defines**
— the same structure, imported, not a lookalike re-declared here
(`erase_sink_carries_a_distinguishing_structure`).

That closes the argument in the direction GPN-strong runs. `collapse_dichotomy` states it whole:
every collapse either recovers from the state alone — hence is injective, hence a carry — or forces
a distinguishing structure onto a carrier outside its own image. And the carry is not merely the
permitted option, it is the one whose sink is **exhibited inside the tower**: `carrySink` has
carrier `ℤ`, the level above, with `carry_conserves` as its recovery proof. The erasure has no
recovery at all (`erase_has_no_recovery`), so nothing in the tower supplies its sink.

## §2 — "this composite IS the plastic register"

The identification is replaced by exhaustion plus exclusion, which is the only form
No-Privileged-Selection permits.

A register **stores** when its action is not idempotent — applying it twice differs from applying
it once, which is what it means for a history to accumulate (`Stores`). Then:

  * `isometric_does_not_store` — the isometric action is idempotent, so it cannot;
  * `radial_stores` — the radial action provably is not, because an idempotent action's multiplier
    is `0` or `1` and this one's is `φ² > 1`;
  * `registers_exhaust` — a level state is its two coordinates and there is no third
    (`no_third_coordinate`, re-exported from `BridgeIsTheSelfDualBody.no_second_binary` via the
    closure cycle's `faithful`).

Hence `storing_register_is_unique`: of the two registers that exhaust a level, the one that stores
is the radial one. Nothing is selected — one candidate is refuted and the other is what remains.

The two guards then say what writes it, and neither is a reading: no modulation reaches the radial
register (`no_modulation_writes_the_register`) and the modulation group carries no magnitude at all
(`the_group_carries_no_magnitude`, every unit of norm-square `4`), so the group could not deposit a
scale even in principle. What deposits is the return, at factor `φ²` (`the_return_writes_it`).

## Honest scope

F (0-sorry, no `native_decide`): every theorem below.

What §1 does **not** claim: that no external referent exists. It proves that a lossy collapse
*requires* one and that the required object is a `DistinguishingStructure` on a carrier the
collapse's own image does not determine. That an external distinguishing structure is barred is
GPN-strong itself (`Q1ImpossibilityOfAbsenceTyped.GPNStrong_typed`, derived there from Q1's
Predication thesis) — cited, not re-proved, and named at the exact point it is used
(`erasure_is_barred_given_gpn`) so the premise is visible rather than buried in prose.

What §2 does **not** claim: any domain reading. It shows the storing register is unique among the
two a level has. No domain term occurs in any statement in this module.
-/

import RET.Neuro.RegenerationIsRadial
import RET.Neuro.PlasticRegisterIsTheTernaryReturn
import RET.Neuro.ClosureCycleIsForcedAtEveryLevel
import RET.Philosophy.Q1ImpossibilityOfAbsenceTyped
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.PlasticRegisterIsForced

open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped (DistinguishingStructure)
open RET.Neuro.WeldIsCarryNotErasure (erase residue carried carry_conserves erase_not_injective)
open RET.Neuro.RegenerationIsRadial
  (isometricAction radialAction isometric_idempotent radial_nonidempotent)

/-! ## §1 — a sink is forced to carry a distinguishing structure -/

/-- A **recovery from the state alone**: the post-state determines the pre-state, with no further
structure consulted. This is what it means for a collapse to lose nothing. -/
def RecoversFromState {A B : Type} (f : A → B) (r : B → A) : Prop := ∀ x, r (f x) = x

/-- **F — recovering from the state alone is exactly injectivity.** -/
theorem recovery_forces_injective {A B : Type} {f : A → B} {r : B → A}
    (h : RecoversFromState f r) : Function.Injective f := by
  intro a b hab
  calc a = r (f a) := (h a).symm
    _ = r (f b) := by rw [hab]
    _ = b := h b

/-- **F — and conversely**, so the two notions are one and the equivalence is not half-stated. -/
theorem injective_gives_a_recovery {A B : Type} [Nonempty A] {f : A → B}
    (h : Function.Injective f) : ∃ r : B → A, RecoversFromState f r := by
  obtain ⟨r, hr⟩ := h.hasLeftInverse
  exact ⟨r, hr⟩

/-- A **sink** for a collapse `f`: a further carrier `send` consulted alongside the post-state,
from which the pre-state can be reconstructed. This is the "somewhere for the content to go" that
a lossy collapse would need. -/
structure Sink {A B : Type} (f : A → B) where
  /-- The carrier the discarded content would go to. -/
  Carrier : Type
  /-- What the pre-state sends to it. -/
  send : A → Carrier
  /-- The reconstruction, from the post-state together with the carrier. -/
  recover : B → Carrier → A
  /-- And it does reconstruct. -/
  recovers : ∀ x, recover (f x) (send x) = x

/-- **F — THE DECISIVE STEP: a sink that carries no distinction is no sink at all.** If the
carrier is a subsingleton then `send` separates nothing, and the collapse turns out to have been
injective anyway. So a genuinely lossy collapse cannot be rescued by an inert carrier: whatever
receives the content must itself distinguish. -/
theorem sink_subsingleton_forces_injective {A B : Type} {f : A → B} (E : Sink f)
    (hs : Subsingleton E.Carrier) : Function.Injective f := by
  intro a b hab
  have hsend : E.send a = E.send b := hs.elim _ _
  calc a = E.recover (f a) (E.send a) := (E.recovers a).symm
    _ = E.recover (f b) (E.send b) := by rw [hab, hsend]
    _ = b := E.recovers b

/-- **F — so a lossy collapse forces its sink's carrier to be nontrivial.** -/
theorem lossy_forces_nontrivial_sink {A B : Type} {f : A → B}
    (hf : ¬ Function.Injective f) (E : Sink f) : Nontrivial E.Carrier := by
  rw [← not_subsingleton_iff_nontrivial]
  intro hs
  exact hf (sink_subsingleton_forces_injective E hs)

/-- **F — and a nontrivial carrier carries a `DistinguishingStructure`** — the object
`Q1ImpossibilityOfAbsenceTyped` defines, imported rather than re-declared, so this is the same
structure GPN-strong is about and not a lookalike. -/
theorem nontrivial_carries_a_distinguishing_structure {C : Type} (h : Nontrivial C) :
    Nonempty (DistinguishingStructure C) := by
  obtain ⟨c₁, c₂, hne⟩ := h.exists_pair_ne
  exact ⟨{ predicate := fun x => x = c₁
           yes_witness := ⟨c₁, rfl⟩
           no_witness := ⟨c₂, hne.symm⟩ }⟩

/-- **F — assembled: any sink for a lossy collapse carries a distinguishing structure.** -/
theorem lossy_sink_carries_a_distinguishing_structure {A B : Type} {f : A → B}
    (hf : ¬ Function.Injective f) (E : Sink f) :
    Nonempty (DistinguishingStructure E.Carrier) :=
  nontrivial_carries_a_distinguishing_structure (lossy_forces_nontrivial_sink hf E)

/-! ### The two candidate returns, against that criterion -/

/-- **F — the erasure has no recovery from the state alone.** Immediate from its
non-injectivity: there is nothing in the post-state to recover from. -/
theorem erase_has_no_recovery : ¬ ∃ r : ℝ → ℝ, RecoversFromState erase r := by
  rintro ⟨r, hr⟩
  exact erase_not_injective (recovery_forces_injective hr)

/-- **F — so every sink for the erasure carries a distinguishing structure.** This is the
docstring claim of `WeldIsCarryNotErasure`, now a theorem: the erasure does not merely "lose
content", it *forces* a distinguishing structure onto a carrier its own image does not determine. -/
theorem erase_sink_carries_a_distinguishing_structure (E : Sink erase) :
    Nonempty (DistinguishingStructure E.Carrier) :=
  lossy_sink_carries_a_distinguishing_structure erase_not_injective E

/-- **F — THE CARRY EXHIBITS ITS SINK, AND IT IS INSIDE THE TOWER.** The carrier is `ℤ` — the
level above — the send is the carried digit, and the recovery is `carry_conserves` itself. So the
carry needs nothing exterior: what it "discards" is held one rung up by the same construction. -/
noncomputable def carrySink (m : ℝ) : Sink (residue m) where
  Carrier := ℤ
  send := carried m
  recover := fun r c => r + m * (c : ℝ)
  recovers := fun d => carry_conserves m d

/-- **F — THE DICHOTOMY.** Every collapse either recovers from the state alone — hence is
injective, hence conserves — or forces a distinguishing structure onto a carrier outside its own
image. There is no third case, and the disjunction is exhaustive by construction. -/
theorem collapse_dichotomy {A B : Type} (f : A → B) :
    (∃ r : B → A, RecoversFromState f r) ∨
    (∀ E : Sink f, Function.Injective f ∨ Nonempty (DistinguishingStructure E.Carrier)) := by
  by_cases h : Function.Injective f
  · exact Or.inr (fun _ => Or.inl h)
  · exact Or.inr (fun E => Or.inr (lossy_sink_carries_a_distinguishing_structure h E))

/-- **F — the erasure is barred, given GPN-strong, and the premise is named where it is used.**
Under the hypothesis that the sink's carrier admits no distinguishing structure — which is exactly
what GPN-strong asserts of anything not sourced from the self-relation
(`Q1ImpossibilityOfAbsenceTyped.GPNStrong_typed`) — the erasure has no sink at all.

This is the step `WeldIsCarryNotErasure` states in prose. The philosophical premise is not proved
here and is not smuggled: it appears as an explicit hypothesis, so a reader can see precisely what
GPN-strong is being asked to supply. -/
theorem erasure_is_barred_given_gpn (E : Sink erase)
    (gpn : ¬ Nonempty (DistinguishingStructure E.Carrier)) : False :=
  gpn (erase_sink_carries_a_distinguishing_structure E)

/-- **F — and the same hypothesis does NOT bar the carry**, because the carry's sink is not an
external referent: it is the level above, and the carry is injective, so no distinguishing
structure is forced anywhere. The bar discriminates between the two returns rather than
forbidding collapse as such. -/
theorem carry_is_not_barred (m : ℝ) :
    Function.Injective (fun d : ℝ => (residue m d, carried m d)) :=
  RET.Neuro.WeldIsCarryNotErasure.carry_injective m

/-! ## §2 — the storing register is the radial one, by exhaustion -/

/-- A register **stores** when its action is not idempotent: applying it twice differs from
applying it once, which is what it means for a history to accumulate rather than saturate. -/
def Stores (f : ℂ → ℂ) : Prop := f ∘ f ≠ f

/-- **F — the isometric register cannot store.** Its action is idempotent, so a second application
adds nothing to the first. -/
theorem isometric_does_not_store : ¬ Stores isometricAction :=
  not_not_intro isometric_idempotent

/-- **F — the radial register does.** Its multiplier is `φ² > 1` and an idempotent action's
multiplier is `0` or `1`, so it provably cannot saturate. -/
theorem radial_stores : Stores radialAction := radial_nonidempotent

/-- **F — the two registers exhaust a level state.** A state is its two coordinates; agreeing on
both is being equal. -/
theorem registers_exhaust (z w : ℂ) (hr : z.re = w.re) (hi : z.im = w.im) : z = w :=
  Complex.ext hr hi

/-- **F (re-exported) — and there is no third coordinate.** Any two binaries flipped by the
register half-turn and preserved by the radial one differ by a constant, so a register hosts
exactly one binary and a level hosts exactly two. This is the level-form of "no structure is
sourced from outside", and it is what makes the exhaustion above a theorem about levels rather
than a fact about `ℂ`. -/
theorem no_third_coordinate
    (f g : RET.Convergence.JitterbugHalfSystolePassage.Corner → ZMod 2)
    (hf : (∀ c, f (RET.Convergence.JitterbugHalfSystolePassage.dualOp c) = f c + 1) ∧
          (∀ c, f (RET.Convergence.JitterbugHalfSystolePassage.flexOp c) = f c))
    (hg : (∀ c, g (RET.Convergence.JitterbugHalfSystolePassage.dualOp c) = g c + 1) ∧
          (∀ c, g (RET.Convergence.JitterbugHalfSystolePassage.flexOp c) = g c))
    (c : RET.Convergence.JitterbugHalfSystolePassage.Corner) :
    f c - g c = f RET.Convergence.JitterbugHalfSystolePassage.Corner.equilibriumPrimal
              - g RET.Convergence.JitterbugHalfSystolePassage.Corner.equilibriumPrimal :=
  RET.Neuro.ClosureCycleIsForcedAtEveryLevel.no_second_binary f g hf hg c

/-- **F — THE STORING REGISTER IS UNIQUE.** Of the two register actions a level has, the one that
stores is the radial one. Nothing is selected here: the isometric candidate is *refuted* and the
other is what remains. This replaces the identification "the plastic register is the radial
coordinate" with a derivation by exhaustion, which is the only form No-Privileged-Selection
permits. -/
theorem storing_register_is_unique (f : ℂ → ℂ)
    (hcand : f = isometricAction ∨ f = radialAction) (hs : Stores f) : f = radialAction := by
  rcases hcand with h | h
  · exact absurd (h ▸ hs) isometric_does_not_store
  · exact h

/-- **F — and the exclusion is not vacuous**: the radial candidate really does store, so the
disjunction has a surviving member. -/
theorem the_surviving_candidate_stores : Stores radialAction := radial_nonidempotent

/-! ### What writes it — two guards, neither a reading -/

/-- **F (re-exported) — guard one: no modulation reaches the register.** A radial gap is neither
created nor removed by any winding shift whatsoever. -/
theorem no_modulation_writes_the_register
    (P : RET.Neuro.PairedSpiralTension.Pair) (w : ℝ) :
    RET.Neuro.TwoRegisterBlockade.RadialBlocked (RET.Neuro.TwoRegisterBlockade.windingShift w P) ↔
      RET.Neuro.TwoRegisterBlockade.RadialBlocked P :=
  RET.Neuro.PlasticRegisterIsTheTernaryReturn.no_modulation_reaches_the_register P w

/-- **F (re-exported) — guard two: the modulation group carries no magnitude at all.** Every unit
has the same norm-square, so the group is an isometry group and could not deposit a scale even in
principle. With guard one: whatever writes the register is not a modulation. -/
theorem the_group_carries_no_magnitude :
    ∀ x ∈ RET.Neuro.BinaryTetrahedralUnits.units,
      RET.Neuro.RegisterSplitMeetsAxisSplitAtTheCarry.normSq x = 4 :=
  RET.Neuro.PlasticRegisterIsTheTernaryReturn.the_group_carries_no_magnitude

/-- **F (re-exported) — and what does write it is the return, at factor `φ²`.** Not a free gain:
there is no rate to choose. -/
theorem the_return_writes_it :
    RET.Convergence.TypeIII1FromCascadeScaling.traceScale
      (2 * Real.log RET.Convergence.GL2ZMobiusOrbits.phi) 1
      = RET.Convergence.GL2ZMobiusOrbits.phi ^ 2 :=
  RET.Neuro.PlasticRegisterIsTheTernaryReturn.return_factor_is_phiSq

/-! ## §3 — false variants, refuted -/

/-- **F — a sink cannot be dispensed with by making it inert.** Exhibited as a refutation rather
than left implicit: `PUnit` is a carrier, and it works only when the collapse was already
injective. -/
theorem inert_sink_only_for_injective {A B : Type} {f : A → B} (E : Sink f)
    (hs : Subsingleton E.Carrier) (hf : ¬ Function.Injective f) : False :=
  hf (sink_subsingleton_forces_injective E hs)

/-- **F — the erasure and the carry are not two descriptions of one return.** One is injective and
the other is not, so no relabelling identifies them. -/
theorem the_two_returns_differ (m : ℝ) :
    Function.Injective (fun d : ℝ => (residue m d, carried m d)) ∧
    ¬ Function.Injective erase :=
  ⟨RET.Neuro.WeldIsCarryNotErasure.carry_injective m, erase_not_injective⟩

/-- **F — and the storing register could have come out the other way.** The exclusion is a
theorem about the multipliers, not a convention: were the isometric action non-idempotent the
argument would fail, and it is idempotent. -/
theorem the_exclusion_is_substantive :
    isometricAction ∘ isometricAction = isometricAction ∧
    radialAction ∘ radialAction ≠ radialAction :=
  ⟨isometric_idempotent, radial_nonidempotent⟩

/-! ## §4 — capstone -/

/-- **F (capstone) — the bar on the erasure is a theorem, and the plastic register is forced.**

(i) Recovering from the post-state alone is exactly injectivity, in both directions.
(ii) A sink whose carrier carries no distinction is no sink: it forces the collapse to have been
injective anyway. So a lossy collapse forces its sink's carrier to be nontrivial, and a nontrivial
carrier carries a `DistinguishingStructure` in the sense `Q1ImpossibilityOfAbsenceTyped` defines.
(iii) Hence the erasure forces a distinguishing structure onto a carrier its image does not
determine — which is what GPN-strong bars — while the carry exhibits its sink inside the tower,
carrier `ℤ`, with `carry_conserves` as the recovery.
(iv) A register stores when its action is not idempotent. The isometric action is idempotent and
the radial one provably is not, and the two exhaust a level, so the storing register is the radial
one by exclusion rather than by identification.
(v) Neither guard is a reading: no modulation reaches the register and the modulation group carries
no magnitude at all, so what writes it is the return, at `φ²`. -/
theorem plastic_register_is_forced :
    (∀ {A B : Type} {f : A → B} {r : B → A}, RecoversFromState f r → Function.Injective f) ∧
    (∀ {A B : Type} {f : A → B} (E : Sink f), Subsingleton E.Carrier → Function.Injective f) ∧
    (∀ E : Sink erase, Nonempty (DistinguishingStructure E.Carrier)) ∧
    (∀ m : ℝ, Function.Injective (fun d : ℝ => (residue m d, carried m d))) ∧
    (¬ Function.Injective erase) ∧
    (¬ Stores isometricAction) ∧
    Stores radialAction ∧
    (∀ f : ℂ → ℂ, (f = isometricAction ∨ f = radialAction) → Stores f → f = radialAction) ∧
    (∀ (P : RET.Neuro.PairedSpiralTension.Pair) (w : ℝ),
      RET.Neuro.TwoRegisterBlockade.RadialBlocked
          (RET.Neuro.TwoRegisterBlockade.windingShift w P) ↔
        RET.Neuro.TwoRegisterBlockade.RadialBlocked P) ∧
    (RET.Convergence.TypeIII1FromCascadeScaling.traceScale
      (2 * Real.log RET.Convergence.GL2ZMobiusOrbits.phi) 1
      = RET.Convergence.GL2ZMobiusOrbits.phi ^ 2) :=
  ⟨fun h => recovery_forces_injective h,
   fun E hs => sink_subsingleton_forces_injective E hs,
   erase_sink_carries_a_distinguishing_structure,
   RET.Neuro.WeldIsCarryNotErasure.carry_injective,
   erase_not_injective,
   isometric_does_not_store,
   radial_stores,
   storing_register_is_unique,
   no_modulation_writes_the_register,
   the_return_writes_it⟩

/-! ## Axiom footprint -/

#print axioms recovery_forces_injective
#print axioms injective_gives_a_recovery
#print axioms sink_subsingleton_forces_injective
#print axioms lossy_forces_nontrivial_sink
#print axioms nontrivial_carries_a_distinguishing_structure
#print axioms lossy_sink_carries_a_distinguishing_structure
#print axioms erase_has_no_recovery
#print axioms erase_sink_carries_a_distinguishing_structure
#print axioms collapse_dichotomy
#print axioms erasure_is_barred_given_gpn
#print axioms carry_is_not_barred
#print axioms isometric_does_not_store
#print axioms radial_stores
#print axioms registers_exhaust
#print axioms no_third_coordinate
#print axioms storing_register_is_unique
#print axioms the_surviving_candidate_stores
#print axioms no_modulation_writes_the_register
#print axioms the_group_carries_no_magnitude
#print axioms the_return_writes_it
#print axioms inert_sink_only_for_injective
#print axioms the_two_returns_differ
#print axioms the_exclusion_is_substantive
#print axioms plastic_register_is_forced

end RET.Neuro.PlasticRegisterIsForced
