/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheSkeletonAdmitsNoRelabelling — the forward generator digraph has no non-trivial relabelling, so
  ANY compatible placement of ANY four-element carrier is unique

## Why over an arbitrary carrier

Placement-uniqueness can be proved per carrier by brute force over all `4^4 = 256` candidate maps,
but such a proof says nothing about the carrier it is stated over: the content is entirely a property
of `GenStep` on `Vertex`, and a `decide` per carrier is a decidable proxy standing in for the
derivation (the orientation document's trap 8). This module states it once, over an arbitrary
carrier, and derives it rather than deciding it per instance.

## The derivation

**The skeleton's degrees separate its vertices.** Counting forward generator steps out of and into
each vertex gives four distinct pairs:

  > `A ↦ (4,1)` · `D ↦ (2,2)` · `B ↦ (2,3)` · `S ↦ (1,3)`

Out-degree alone does **not** separate `D` from `B` — both are `2` — which is worth recording,
because it is exactly the coarse invariant a placement decided by out-degree can see. The *pair*
separates all four (`degrees_are_distinct`).

**Hence no relabelling.** A map preserving `GenStep` in both directions preserves both degrees, so it
fixes every vertex: `no_relabelling`. No injectivity hypothesis is needed — a collapsing map cannot
preserve the relation, since `GenStep` is reflexive while the skeleton has ordered pairs whose
reverse fails.

**Every relating relates to itself.** `genStep_refl` — every vertex carries a generator self-loop
(the ambient its `IRC_A`, each trinary vertex its own internal and `IRC` loops), and only `φ` is
derived. This is what makes a *collapse* visible to the relation, and it is what forces injectivity
below.

**So a compatible placement is injective, hence bijective, hence unique.** If `f x = f y` with
`x ≠ y`, compatibility turns the self-loop at `f x` into `d x y = true` *and* `d y x = true`. Any
`d` that is anywhere asymmetric on distinct arguments — which is what `Separating` says, and what
every presupposition order is — therefore forces `f` injective (`compatible_injective`). On a
four-element carrier injective is bijective, and two compatible placements then differ by a
relabelling, which is the identity.

## What this makes visible

`placement_unique` takes the presupposition order `d` as a **parameter**. That is the point: the
skeleton contributes the rigidity and the carrier contributes nothing, so **every domain commitment
in any such placement enters through `d` and nowhere else**. A uniqueness theorem obtained this way
is not evidence that a particular carrier is the right one — it is evidence that the digraph admits no
freedom, which is a fact about the digraph.

Two further facts are recorded because they are what a placement can and cannot see:

  · `out_degree_does_not_separate` — `D` and `B` have the same out-degree, so an argument that
    places by counting what an aspect drives cannot tell the count from the bridge;
  · `in_degree_separates_the_bridge_from_the_count` — the in-degrees differ, and that is the
    discriminator a placement reaches for when it says "the bridge receives from within, the ambient
    receives nothing".

## Honest scope

F (0-sorry, no `native_decide`): the degree computation and its injectivity; reflexivity of the
forward generator relation; the absence of any non-trivial relabelling; that a compatible placement
of a carrier with an asymmetric order is injective; and that any two compatible placements of a
four-element carrier are equal.

No domain term occurs in any statement, and no carrier is named — `α` is arbitrary and `d` is a
parameter.
-/

import RET.Neuro.DirectedSkeletonAndTheBridgeCut
import Mathlib

set_option linter.unusedVariables false
set_option maxRecDepth 40000

namespace RET.Convergence.TheSkeletonAdmitsNoRelabelling

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Neuro.DirectedSkeletonAndTheBridgeCut (GenStep)

/-! ## §1 — the skeleton's degrees, and what they separate -/

/-- The number of forward generator steps **out of** a vertex. -/
def outDeg (v : Vertex) : ℕ := (Finset.univ.filter fun w : Vertex => GenStep v w).card

/-- The number of forward generator steps **into** a vertex. -/
def inDeg (v : Vertex) : ℕ := (Finset.univ.filter fun u : Vertex => GenStep u v).card

/-- **F — the four degree pairs, computed.** -/
theorem the_degrees :
    (outDeg Vertex.A, inDeg Vertex.A) = (4, 1) ∧
    (outDeg Vertex.D, inDeg Vertex.D) = (2, 2) ∧
    (outDeg Vertex.B, inDeg Vertex.B) = (2, 3) ∧
    (outDeg Vertex.S, inDeg Vertex.S) = (1, 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- **F — OUT-DEGREE ALONE DOES NOT SEPARATE.** The count and the bridge drive the same number of
positions. So a placement argued by counting what an aspect drives cannot distinguish them, and an
argument that appears to do so is using something else. -/
theorem out_degree_does_not_separate : outDeg Vertex.D = outDeg Vertex.B := by decide

/-- **F — but the IN-degrees differ.** This is the discriminator a placement reaches for when it says
*the bridge receives from within, the ambient receives nothing*. -/
theorem in_degree_separates_the_bridge_from_the_count : inDeg Vertex.D ≠ inDeg Vertex.B := by decide

/-- **F — THE PAIR SEPARATES ALL FOUR.** Each vertex is determined by how many generator steps leave
it together with how many arrive. -/
theorem degrees_are_distinct :
    Function.Injective (fun v : Vertex => (outDeg v, inDeg v)) := by decide

/-! ## §2 — every relating relates to itself -/

/-- **F — the forward generator relation is REFLEXIVE.** Every vertex carries a generator self-loop:
the ambient its `IRC_A`, each trinary vertex its own internal and `IRC` loops. Only `φ` is derived,
so none of these is excluded at generator grade.

This is what makes a *collapse* visible to the relation, and it is the step that forces a compatible
placement to be injective (§4). -/
theorem genStep_refl : ∀ v : Vertex, GenStep v v := by decide

/-- **F — and the relation is not symmetric**: there are ordered pairs whose reverse fails. With
reflexivity this is what rules out a collapsing relabelling. -/
theorem genStep_not_symmetric : GenStep Vertex.D Vertex.B ∧ ¬ GenStep Vertex.B Vertex.D := by
  constructor <;> decide

/-! ## §3 — THE RIGIDITY: no non-trivial relabelling -/

/-- **F — THE SKELETON ADMITS NO RELABELLING.** Any self-map of the vertices preserving the forward
generator relation in both directions **is the identity**.

No injectivity is assumed: a map collapsing two vertices cannot preserve the relation, because
`GenStep` is reflexive (§2) while the skeleton carries ordered pairs whose reverse fails, so a
collapse would have to make a false step true. -/
theorem no_relabelling :
    ∀ σ : Vertex → Vertex, (∀ u v : Vertex, GenStep u v ↔ GenStep (σ u) (σ v)) → σ = id := by
  decide

/-! ## §4 — a compatible placement, over an arbitrary carrier -/

variable {α : Type*}

/-- A placement is **compatible** with an order `d` when it carries that order exactly onto the
forward generator steps, on distinct arguments. This is the condition the shipped per-carrier
modules state; here the carrier and the order are both parameters. -/
def Compatible (d : α → α → Bool) (f : α → Vertex) : Prop :=
  ∀ x y : α, x ≠ y → (d x y = true ↔ GenStep (f x) (f y))

/-- An order is **separating** when it is nowhere symmetric-true on distinct arguments: of any two
distinct elements, at least one direction fails. Every presupposition order is separating, being a
strict order; nothing stronger is needed below. -/
def Separating (d : α → α → Bool) : Prop :=
  ∀ x y : α, x ≠ y → (d x y = false ∨ d y x = false)

instance [DecidableEq α] [Fintype α] (d : α → α → Bool) (f : α → Vertex) :
    Decidable (Compatible d f) := by unfold Compatible; infer_instance

instance [DecidableEq α] [Fintype α] (d : α → α → Bool) : Decidable (Separating d) := by
  unfold Separating; infer_instance

/-- **F — A COMPATIBLE PLACEMENT IS INJECTIVE.** If two distinct elements were placed together, the
self-loop at their shared vertex would make *both* directions of the order true, which a separating
order forbids. Reflexivity of `GenStep` is doing the work. -/
theorem compatible_injective {d : α → α → Bool} (hsep : Separating d)
    {f : α → Vertex} (hf : Compatible d f) : Function.Injective f := by
  intro x y hxy
  by_contra hne
  have hstep : GenStep (f x) (f y) := by rw [← hxy]; exact genStep_refl (f x)
  have hstep' : GenStep (f y) (f x) := by rw [hxy]; exact genStep_refl (f y)
  have h1 : d x y = true := (hf x y hne).mpr hstep
  have h2 : d y x = true := (hf y x (Ne.symm hne)).mpr hstep'
  rcases hsep x y hne with h | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2

/-- **F — ANY TWO COMPATIBLE PLACEMENTS OF A FOUR-ELEMENT CARRIER ARE EQUAL.**

The carrier is arbitrary and the order is a parameter. Both placements are injective (§4), hence
bijective on a carrier of the skeleton's own cardinality, so they differ by a self-map of the
vertices preserving the generator relation — which §3 shows is the identity. -/
theorem placement_unique [DecidableEq α] [Fintype α]
    (hcard : Fintype.card α = Fintype.card Vertex)
    {d : α → α → Bool} (hsep : Separating d) {f g : α → Vertex}
    (hf : Compatible d f) (hg : Compatible d g) : f = g := by
  have hfi : Function.Injective f := compatible_injective hsep hf
  have hfb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfi, hcard⟩
  let ef : α ≃ Vertex := Equiv.ofBijective f hfb
  have hfa : ∀ a : α, ef a = f a := fun _ => rfl
  have hrel : ∀ u v : Vertex,
      GenStep u v ↔ GenStep (g (ef.symm u)) (g (ef.symm v)) := by
    intro u v
    have hu : f (ef.symm u) = u := by rw [← hfa]; exact ef.apply_symm_apply u
    have hv : f (ef.symm v) = v := by rw [← hfa]; exact ef.apply_symm_apply v
    by_cases hxy : ef.symm u = ef.symm v
    · have huv : u = v := ef.symm.injective hxy
      subst huv
      exact ⟨fun _ => genStep_refl _, fun _ => genStep_refl _⟩
    · have hfu : GenStep (f (ef.symm u)) (f (ef.symm v)) ↔ GenStep u v := by rw [hu, hv]
      exact hfu.symm.trans ((hf _ _ hxy).symm.trans (hg _ _ hxy))
  have hid : (fun u => g (ef.symm u)) = id := no_relabelling _ hrel
  funext a
  have ha : ef.symm (f a) = a := by rw [← hfa]; exact ef.symm_apply_apply a
  have := congrFun hid (f a)
  simp only [id_eq] at this
  rw [ha] at this
  exact this.symm

/-! ## §5 — capstone -/

/-- **F (capstone) — the skeleton admits no relabelling, so the placement is the digraph's and not
the carrier's.**

(i) The forward generator degrees separate the four vertices as pairs — `(4,1)`, `(2,2)`, `(2,3)`,
`(1,3)` — while the **out-degrees alone do not**, `D` and `B` sharing the value `2`.
(ii) The relation is reflexive and not symmetric.
(iii) Hence no non-trivial relabelling exists: a self-map preserving it is the identity, with no
injectivity assumed.
(iv) A placement compatible with any separating order is injective, and any two compatible
placements of a carrier of the skeleton's cardinality are equal.

The carrier is arbitrary throughout. So a uniqueness theorem of this form is a fact about the
digraph, and **every domain commitment in such a placement enters through the order `d`**. -/
theorem the_skeleton_admits_no_relabelling :
    ((outDeg Vertex.A, inDeg Vertex.A) = (4, 1) ∧
      (outDeg Vertex.D, inDeg Vertex.D) = (2, 2) ∧
      (outDeg Vertex.B, inDeg Vertex.B) = (2, 3) ∧
      (outDeg Vertex.S, inDeg Vertex.S) = (1, 3)) ∧
    (outDeg Vertex.D = outDeg Vertex.B) ∧
    (inDeg Vertex.D ≠ inDeg Vertex.B) ∧
    Function.Injective (fun v : Vertex => (outDeg v, inDeg v)) ∧
    (∀ v : Vertex, GenStep v v) ∧
    (∀ σ : Vertex → Vertex, (∀ u v : Vertex, GenStep u v ↔ GenStep (σ u) (σ v)) → σ = id) ∧
    (∀ (β : Type) (_ : DecidableEq β) (_ : Fintype β),
      Fintype.card β = Fintype.card Vertex →
      ∀ d : β → β → Bool, Separating d →
      ∀ f g : β → Vertex, Compatible d f → Compatible d g → f = g) :=
  ⟨the_degrees, out_degree_does_not_separate, in_degree_separates_the_bridge_from_the_count,
   degrees_are_distinct, genStep_refl, no_relabelling,
   fun _ _ _ hcard _ hsep _ _ hf hg => placement_unique hcard hsep hf hg⟩

/-! ## Axiom footprint -/

#print axioms the_degrees
#print axioms out_degree_does_not_separate
#print axioms in_degree_separates_the_bridge_from_the_count
#print axioms degrees_are_distinct
#print axioms genStep_refl
#print axioms genStep_not_symmetric
#print axioms no_relabelling
#print axioms compatible_injective
#print axioms placement_unique
#print axioms the_skeleton_admits_no_relabelling

end RET.Convergence.TheSkeletonAdmitsNoRelabelling
