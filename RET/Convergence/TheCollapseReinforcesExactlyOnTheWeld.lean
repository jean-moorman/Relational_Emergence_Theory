/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheCollapseReinforcesExactlyOnTheWeld — an action's points split into where it reinforces and where
  it does not; the collapse reinforces exactly on the weld, which is inhabited, so generation points
  into it

## Reinforcing and non-reinforcing, at a point

Q3 makes the undifferentiated self-relation the identity: it relates the self to itself
(`PriorityFromInitiality.nothing_self_relation_is_identity`). Move 5's two modes on the minimal binary
are the identity and the swap (`TheMinimalGroupLawIsTheReturn`): the reinforcing self-relation relates
each element to itself, the non-reinforcing one relates it to the other.

So an action `f : X → X` **reinforces at `x`** when it relates `x` to itself, `f x = x`, and does not
reinforce at `x` otherwise. Its **reinforcing locus** is `{x // f x = x}` and its **non-reinforcing
locus** is `{x // f x ≠ x}`; every point lies in exactly one (`the_loci_split_the_carrier`).

* the action is the identity exactly when its non-reinforcing locus is empty
  (`nonReinforcingLocus_empty_iff_identity`);
* its reinforcing locus is inhabited exactly when it reinforces somewhere
  (`reinforcingLocus_nonempty_iff`);
* on an inhabited carrier, being the identity gives an inhabited reinforcing locus
  (`identity_reinforces_somewhere`), and not conversely (`reinforcing_somewhere_is_not_identity`).

## The collapse

The collapse reinforces at `s` exactly when `s` is on the weld (`collapse_reinforces_iff_onWeld`), so
its reinforcing locus **is** the weld (`collapse_reinforcing_locus_is_the_weld`), and off the weld it
does not reinforce (`collapse_does_not_reinforce_off_the_weld`). The weld is inhabited
(`the_weld_is_inhabited`), so a generative pointing into the collapse's reinforcing locus exists
(`generation_points_into_the_weld`). Restricted to the weld, the collapse reinforces at every point
(`collapseOnWeld_is_identity`), so its non-reinforcing locus there is empty
(`collapseOnWeld_nonReinforcing_empty`).

No domain term occurs in any statement.
-/

import RET.Convergence.GCCSpectralCollapse
import RET.Convergence.GenerationIsReinforcing
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheCollapseReinforcesExactlyOnTheWeld

open RET.Convergence.GCCSpectralCollapse (gccCollapse gccCollapse_re gccCollapse_fixed_iff_onLine)
open RET.Convergence.GenerationIsReinforcing (Reinforcing GenerativePointing generation_iff_reinforcing)

/-! ## §1 — an action's two loci -/

/-- Where an action **reinforces**: the points it relates to themselves. -/
abbrev ReinforcingLocus {X : Type} (f : X → X) : Type := {x : X // f x = x}

/-- Where an action **does not reinforce**: the points it relates to another. -/
abbrev NonReinforcingLocus {X : Type} (f : X → X) : Type := {x : X // f x ≠ x}

/-- **F — the two loci split the carrier**: every point lies in exactly one of them. -/
noncomputable def the_loci_split_the_carrier {X : Type} (f : X → X) :
    ReinforcingLocus f ⊕ NonReinforcingLocus f ≃ X :=
  haveI := Classical.decPred (fun x => f x = x)
  Equiv.sumCompl (fun x => f x = x)

/-- **F — the action is the identity exactly when its non-reinforcing locus is empty.** -/
theorem nonReinforcingLocus_empty_iff_identity {X : Type} (f : X → X) :
    IsEmpty (NonReinforcingLocus f) ↔ ∀ x, f x = x := by
  constructor
  · intro he x
    by_contra h
    exact he.false ⟨x, h⟩
  · intro hid
    exact ⟨fun x => x.2 (hid x.1)⟩

/-- **F — the reinforcing locus is inhabited exactly when the action reinforces somewhere.** -/
theorem reinforcingLocus_nonempty_iff {X : Type} (f : X → X) :
    Reinforcing (ReinforcingLocus f) ↔ ∃ x, f x = x := by
  constructor
  · rintro ⟨⟨x, hx⟩⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨x, hx⟩⟩

/-- **F — on an inhabited carrier, an action that reinforces everywhere reinforces somewhere.** -/
theorem identity_reinforces_somewhere {X : Type} [Nonempty X] (f : X → X)
    (h : IsEmpty (NonReinforcingLocus f)) : Reinforcing (ReinforcingLocus f) := by
  have hid := (nonReinforcingLocus_empty_iff_identity f).mp h
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨⟨x, hid x⟩⟩

/-- **F — and not conversely**: an action can reinforce at one point and not at another. -/
theorem reinforcing_somewhere_is_not_identity :
    ∃ (X : Type) (_ : Nonempty X) (f : X → X),
      Reinforcing (ReinforcingLocus f) ∧ ¬ IsEmpty (NonReinforcingLocus f) := by
  refine ⟨Bool, ⟨false⟩, fun _ => false, ⟨⟨false, rfl⟩⟩, ?_⟩
  rw [nonReinforcingLocus_empty_iff_identity]
  intro hid
  exact absurd (hid true) (by decide)

/-! ## §2 — the collapse reinforces exactly on the weld -/

/-- **F — the collapse reinforces at `s` exactly when `s` is on the weld.** -/
theorem collapse_reinforces_iff_onWeld (s : ℂ) : gccCollapse s = s ↔ s.re = 1 / 2 :=
  gccCollapse_fixed_iff_onLine s

/-- The weld, as a carrier. -/
abbrev WeldPt : Type := {s : ℂ // s.re = 1 / 2}

/-- **F — THE COLLAPSE'S REINFORCING LOCUS IS THE WELD.** -/
def collapse_reinforcing_locus_is_the_weld : ReinforcingLocus gccCollapse ≃ WeldPt :=
  Equiv.subtypeEquivRight collapse_reinforces_iff_onWeld

/-- **F — off the weld the collapse does not reinforce.** -/
theorem collapse_does_not_reinforce_off_the_weld (s : ℂ) (h : s.re ≠ 1 / 2) :
    gccCollapse s ≠ s :=
  fun hs => h ((collapse_reinforces_iff_onWeld s).mp hs)

/-- **F — the weld is inhabited**, so the collapse reinforces somewhere. -/
theorem the_weld_is_inhabited : Reinforcing (ReinforcingLocus gccCollapse) :=
  ⟨⟨(⟨1 / 2, 0⟩ : ℂ), (collapse_reinforces_iff_onWeld _).mpr rfl⟩⟩

/-- **F — hence a generative pointing into the collapse's reinforcing locus exists.** -/
theorem generation_points_into_the_weld :
    Nonempty (GenerativePointing (ReinforcingLocus gccCollapse)) :=
  (generation_iff_reinforcing _).mpr the_weld_is_inhabited

/-- The collapse **restricted to the weld**: it lands there, because its image is the weld. -/
noncomputable def collapseOnWeld : WeldPt → WeldPt :=
  fun s => ⟨gccCollapse s.1, gccCollapse_re s.1⟩

/-- **F — restricted to the weld, the collapse reinforces at every point.** -/
theorem collapseOnWeld_is_identity (s : WeldPt) : collapseOnWeld s = s := by
  apply Subtype.ext
  show gccCollapse s.1 = s.1
  exact (collapse_reinforces_iff_onWeld _).mpr s.2

/-- **F — so its non-reinforcing locus on the weld is empty.** -/
theorem collapseOnWeld_nonReinforcing_empty : IsEmpty (NonReinforcingLocus collapseOnWeld) :=
  (nonReinforcingLocus_empty_iff_identity collapseOnWeld).mpr collapseOnWeld_is_identity

/-! ## §3 — capstone -/

/-- **F (capstone) — the collapse reinforces exactly on the weld.**

(i) An action's points split into its reinforcing and non-reinforcing loci; it is the identity exactly
when the second is empty, and it reinforces somewhere exactly when the first is inhabited; the first
condition gives the second on an inhabited carrier, and not conversely.
(ii) The collapse reinforces at `s` exactly when `s` is on the weld, so its reinforcing locus is the
weld; off the weld it does not reinforce.
(iii) The weld is inhabited, so a generative pointing into it exists; and restricted to the weld the
collapse reinforces at every point. -/
theorem the_collapse_reinforces_exactly_on_the_weld :
    (∀ (X : Type) (f : X → X), IsEmpty (NonReinforcingLocus f) ↔ ∀ x, f x = x) ∧
    (∀ (X : Type) (f : X → X), Reinforcing (ReinforcingLocus f) ↔ ∃ x, f x = x) ∧
    (∃ (X : Type) (_ : Nonempty X) (f : X → X),
      Reinforcing (ReinforcingLocus f) ∧ ¬ IsEmpty (NonReinforcingLocus f)) ∧
    (∀ s : ℂ, gccCollapse s = s ↔ s.re = 1 / 2) ∧
    Nonempty (ReinforcingLocus gccCollapse ≃ WeldPt) ∧
    Reinforcing (ReinforcingLocus gccCollapse) ∧
    Nonempty (GenerativePointing (ReinforcingLocus gccCollapse)) ∧
    (∀ s : WeldPt, collapseOnWeld s = s) ∧
    IsEmpty (NonReinforcingLocus collapseOnWeld) :=
  ⟨fun _ f => nonReinforcingLocus_empty_iff_identity f,
   fun _ f => reinforcingLocus_nonempty_iff f,
   reinforcing_somewhere_is_not_identity,
   collapse_reinforces_iff_onWeld,
   ⟨collapse_reinforcing_locus_is_the_weld⟩,
   the_weld_is_inhabited,
   generation_points_into_the_weld,
   collapseOnWeld_is_identity,
   collapseOnWeld_nonReinforcing_empty⟩

/-! ## Axiom footprint -/

#print axioms the_loci_split_the_carrier
#print axioms nonReinforcingLocus_empty_iff_identity
#print axioms reinforcingLocus_nonempty_iff
#print axioms identity_reinforces_somewhere
#print axioms reinforcing_somewhere_is_not_identity
#print axioms collapse_reinforces_iff_onWeld
#print axioms collapse_reinforcing_locus_is_the_weld
#print axioms collapse_does_not_reinforce_off_the_weld
#print axioms the_weld_is_inhabited
#print axioms generation_points_into_the_weld
#print axioms collapseOnWeld_is_identity
#print axioms collapseOnWeld_nonReinforcing_empty
#print axioms the_collapse_reinforces_exactly_on_the_weld

end RET.Convergence.TheCollapseReinforcesExactlyOnTheWeld
