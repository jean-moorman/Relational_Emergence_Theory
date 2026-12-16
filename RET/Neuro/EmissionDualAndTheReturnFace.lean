/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.EmissionDualAndTheReturnFace — the three emission loci are exchanged in pairs with the
  mediating one fixed; the exchange's weld is inhabited, so it HAS a return face; that face is the
  constant retraction onto the fixed scope and — because the weld is a singleton — it is UNIQUE

`ScopeIsIndexedByTheVertex.emission_scopes` reads the three σ mirror edges' scopes off their tails.
`DualScopeIsTheRegisterExchange` derives the exchange of those scopes from the mirror register.
Composing them puts the exchange on the *edges*:

  > `the_emission_loci_are_exchanged` — the lossy and limit-only loci swap and the finite-exact one
  > is fixed; and `the_fixed_locus_is_exactly_the_mediating_tail` says that among **all** twenty-two
  > coupling edges the fixed ones are exactly those whose mirror tail is the mediator.

**Then the decision procedure of `ReturnFaceIsTheSymmetrization`, run here.** That module proves an
involution admits a return face exactly when its weld is inhabited, and settles two instances
oppositely: the source↔sink reflection has one (its weld is the self-dual line) and the closure
cycle has none (its half-turns fix nothing). The exchange above is a third instance and it falls on
the positive side — its weld is the single fixed scope (`the_exchange_weld_is_inhabited`).

**And here the return face is the constant retraction, uniquely.** A return face lands in its own
weld (`returnFace_maps_into_weld`); this weld has exactly one element
(`dualScope_fixes_only_the_bridge`); so *every* return face of the exchange is the constant map onto
it (`the_return_face_is_unique`). `ReturnFaceIsTheSymmetrization` explicitly does **not** claim
uniqueness in general — the retraction direction is free — and at this instance it is forced,
because a singleton weld leaves no direction to choose.

  > So the fixed scope is not only the exchange's fixed point but the **image of its return**
  > (`the_bridge_is_the_image_of_the_return`).

**The coupling's own return face was already three theorems away.** `OuterWeldTwoConjuncts` proves
`emit` idempotent with fixed locus the weld line, and `ReturnFaceIsTheSymmetrization` supplies the
invariance — which are exactly `IsReturnFace`'s three clauses. They are assembled here
(`emission_face_is_a_return_face`), so this coupling's return face is now stated as one rather than
implied by three separate facts.

**Three couplings, one procedure, two answers.** `the_decision_procedure_at_three_couplings` puts
them side by side: the reflection and the scope exchange have inhabited welds and return faces; the
closure cycle's welds are empty and it has none. The negative case is not a gap — it is what puts
that cycle's weld outside it.

## What is proved (0-sorry, no `native_decide`)

The exchange on the three emission edges and over all twenty-two; the inhabitedness of the
exchange's weld; that the constant retraction is a return face of it and that every return face of
it equals that retraction; that the fixed scope is the return's image; the assembly of this
coupling's own return face from the three shipped clauses; and the three-instance comparison. Six
variants are refuted in §6.

No domain term occurs in any statement.
-/

import RET.Neuro.DualScopeIsTheRegisterExchange
import RET.Neuro.OuterWeldTwoConjuncts
import RET.Convergence.ReturnFaceIsTheSymmetrization
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.EmissionDualAndTheReturnFace

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (EdgeLabel Vertex)
open RET.Convergence.CA0MirrorGraph (mirrorEndpoints)
open RET.Neuro.ScopeIsIndexedByTheVertex (Scope scopeAt emission_scopes)
open RET.Neuro.DualScopeIsTheRegisterExchange
  (dualScope dualScope_involutive dualScope_fixes_only_the_bridge
   duality_realizes_the_discrete_spectral_exchange)
open RET.Convergence.ReturnFaceIsTheSymmetrization
  (IsReturnFace Weld mem_weld_iff returnFace_maps_into_weld returnFace_fixes_the_weld
   no_returnFace_of_fixedPointFree weld_nonempty_of_returnFace)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier zUnifier_fixed_locus)

/-! ## §1 — the three loci, their scopes, and the exchange on the edges -/

/-- **F (re-exported) — the three σ mirror edges carry the three scopes, read off their tails.** -/
theorem the_three_emission_scopes :
    scopeAt (mirrorEndpoints EdgeLabel.sigma_D).1 = Scope.lossy ∧
    scopeAt (mirrorEndpoints EdgeLabel.sigma_B).1 = Scope.finiteExact ∧
    scopeAt (mirrorEndpoints EdgeLabel.sigma_S).1 = Scope.limitOnly :=
  emission_scopes

/-- **F — THE EXCHANGE, ON THE EDGES.** The two outer loci swap and the middle one is fixed. This is
`duality_realizes_the_discrete_spectral_exchange` composed with the fact that the loci's scopes are
their tails' — nothing is matched by hand at either step. -/
theorem the_emission_loci_are_exchanged :
    dualScope (scopeAt (mirrorEndpoints EdgeLabel.sigma_D).1)
      = scopeAt (mirrorEndpoints EdgeLabel.sigma_S).1 ∧
    dualScope (scopeAt (mirrorEndpoints EdgeLabel.sigma_S).1)
      = scopeAt (mirrorEndpoints EdgeLabel.sigma_D).1 ∧
    dualScope (scopeAt (mirrorEndpoints EdgeLabel.sigma_B).1)
      = scopeAt (mirrorEndpoints EdgeLabel.sigma_B).1 := by decide

/-- **F — and over ALL twenty-two coupling edges, the fixed ones are exactly the mediator-tailed
ones.** The statement is not confined to the three σ edges, so the mediator is picked out among the
whole register rather than among a chosen three. -/
theorem the_fixed_locus_is_exactly_the_mediating_tail :
    ∀ e : EdgeLabel,
      (dualScope (scopeAt (mirrorEndpoints e).1) = scopeAt (mirrorEndpoints e).1
        ↔ (mirrorEndpoints e).1 = Vertex.B) := by decide

/-- **F — the three loci are three distinct edges**, so the exchange is not acting on one edge under
three names. -/
theorem the_loci_are_distinct :
    mirrorEndpoints EdgeLabel.sigma_D ≠ mirrorEndpoints EdgeLabel.sigma_B ∧
    mirrorEndpoints EdgeLabel.sigma_B ≠ mirrorEndpoints EdgeLabel.sigma_S ∧
    mirrorEndpoints EdgeLabel.sigma_D ≠ mirrorEndpoints EdgeLabel.sigma_S :=
  RET.Neuro.ThreeEmissionLoci.loci_are_distinct

/-! ## §2 — the decision procedure: is the exchange's weld inhabited? -/

/-- **F — the exchange's weld is inhabited.** Its single element is the fixed scope. By
`no_returnFace_of_fixedPointFree`'s contrapositive this is exactly the condition for a return face
to exist, so the exchange falls on the positive side of the procedure. -/
theorem the_exchange_weld_is_inhabited : Scope.finiteExact ∈ Weld dualScope := by
  rw [mem_weld_iff]
  rfl

/-- **F — and the weld is a SINGLETON.** Every element of it is the fixed scope, which is what makes
the return face below unique rather than merely existent. -/
theorem the_exchange_weld_is_a_singleton :
    ∀ s : Scope, s ∈ Weld dualScope ↔ s = Scope.finiteExact := by
  intro s
  rw [mem_weld_iff]
  exact dualScope_fixes_only_the_bridge s

/-! ## §3 — the return face of the exchange: the constant retraction, and it is unique -/

/-- The **constant retraction** onto the fixed scope. -/
def bridgeRetraction : Scope → Scope := fun _ => Scope.finiteExact

/-- **F — it IS a return face of the exchange.** All three clauses: it carries the two exchanged
roles to one place, it is an identification rather than a permutation, and its fixed locus is
exactly the exchange's weld. -/
theorem bridgeRetraction_is_a_return_face : IsReturnFace dualScope bridgeRetraction where
  invariant := fun _ => rfl
  idempotent := fun _ => rfl
  weld := fun s => by
    unfold bridgeRetraction
    rw [eq_comm]
    exact (dualScope_fixes_only_the_bridge s).symm

/-- **F — THE UNIQUENESS. Every return face of the exchange is that retraction.** A return face
lands in its own weld, and this weld has one element, so there is no retraction direction left to
choose. `ReturnFaceIsTheSymmetrization` declines to claim uniqueness in general and it is available
here, from the weld being a singleton. -/
theorem the_return_face_is_unique (C : Scope → Scope) (h : IsReturnFace dualScope C) :
    C = bridgeRetraction := by
  funext s
  have hw : C s ∈ Weld dualScope := returnFace_maps_into_weld h s
  exact (the_exchange_weld_is_a_singleton (C s)).mp hw

/-- **F — so the fixed scope is the IMAGE of the return, not only its fixed point.** Everything the
exchange acts on is carried there. -/
theorem the_bridge_is_the_image_of_the_return :
    ∀ s : Scope, bridgeRetraction s = Scope.finiteExact := fun _ => rfl

/-- **F — and the return moves the two poles while fixing the third**, so it is a genuine
identification and not the identity. -/
theorem the_return_identifies_the_two_poles :
    bridgeRetraction Scope.lossy = bridgeRetraction Scope.limitOnly ∧
    bridgeRetraction Scope.lossy ≠ Scope.lossy ∧
    bridgeRetraction Scope.finiteExact = Scope.finiteExact := by
  refine ⟨rfl, ?_, rfl⟩
  decide

/-! ## §4 — this coupling's own return face, assembled from its three shipped clauses -/

/-- **F — the coupling's emission face IS a return face.** `OuterWeldTwoConjuncts` proves it
idempotent and computes its fixed locus; `ReturnFaceIsTheSymmetrization` supplies the invariance.
Those are the three clauses, and this states them as one object. -/
theorem emission_face_is_a_return_face :
    IsReturnFace zUnifier RET.Neuro.OuterWeldTwoConjuncts.emit where
  invariant := RET.Convergence.ReturnFaceIsTheSymmetrization.gccCollapse_invariant
  idempotent := RET.Neuro.OuterWeldTwoConjuncts.radial_face_idempotent
  weld := fun s =>
    (RET.Neuro.OuterWeldTwoConjuncts.radial_face_fixed_locus s).trans
      (zUnifier_fixed_locus s).symm

/-- **F — its weld is inhabited**, which is the same condition the exchange met above. -/
theorem the_coupling_weld_is_inhabited : ∃ s : ℂ, s ∈ Weld zUnifier :=
  weld_nonempty_of_returnFace emission_face_is_a_return_face

/-- **F — and this coupling's return face is the symmetrization of its own involution.**
Re-exported at the point of use, so the two positive instances are visibly the same fact. -/
theorem the_coupling_return_face_is_the_symmetrization :
    IsReturnFace zUnifier (RET.Convergence.ReturnFaceIsTheSymmetrization.sym zUnifier) :=
  RET.Convergence.ReturnFaceIsTheSymmetrization.returnFace_of_FE_is_the_symmetrization

/-! ## §5 — three couplings, one procedure, two answers -/

open RET.Convergence.JitterbugHalfSystolePassage (Corner dualOp)

/-- **F (re-exported) — the closure cycle's register half-turn has an empty weld.** -/
theorem the_cycle_weld_is_empty : Weld dualOp = (∅ : Set Corner) :=
  RET.Convergence.ReturnFaceIsTheSymmetrization.cycle_welds_are_empty.2.1

/-- **F (re-exported) — so it admits no return face at all.** -/
theorem the_cycle_has_no_return_face (C : Corner → Corner) : ¬ IsReturnFace dualOp C :=
  RET.Convergence.ReturnFaceIsTheSymmetrization.corner_cycle_has_no_returnFace C

/-- **F (assembled) — THE PROCEDURE, RUN THREE TIMES.** The question is one: does the involution fix
anything? The reflection and the scope exchange answer yes and have return faces; the closure cycle
answers no and has none. The negative answer is not a missing construction — it is what places that
cycle's weld outside it. -/
theorem the_decision_procedure_at_three_couplings :
    ((∃ s : ℂ, s ∈ Weld zUnifier) ∧ IsReturnFace zUnifier RET.Neuro.OuterWeldTwoConjuncts.emit) ∧
    ((Scope.finiteExact ∈ Weld dualScope) ∧ IsReturnFace dualScope bridgeRetraction) ∧
    ((Weld dualOp = (∅ : Set Corner)) ∧ (∀ C : Corner → Corner, ¬ IsReturnFace dualOp C)) :=
  ⟨⟨the_coupling_weld_is_inhabited, emission_face_is_a_return_face⟩,
   ⟨the_exchange_weld_is_inhabited, bridgeRetraction_is_a_return_face⟩,
   ⟨the_cycle_weld_is_empty, the_cycle_has_no_return_face⟩⟩

/-! ## §6 — the false variants, REFUTED -/

/-- **F — the exchange is not fixed at the lossy locus**, so the fixed locus of §1 could have come
out at a different edge. -/
theorem refutes_lossy_locus_fixed :
    ¬ (dualScope (scopeAt (mirrorEndpoints EdgeLabel.sigma_D).1)
        = scopeAt (mirrorEndpoints EdgeLabel.sigma_D).1) := by decide

/-- **F — nor at the limit-only locus.** -/
theorem refutes_limitOnly_locus_fixed :
    ¬ (dualScope (scopeAt (mirrorEndpoints EdgeLabel.sigma_S).1)
        = scopeAt (mirrorEndpoints EdgeLabel.sigma_S).1) := by decide

/-- **F — the return face is not the identity.** An identity would fix everything, and the weld has
one element; so the retraction genuinely identifies. -/
theorem refutes_return_face_is_the_identity :
    ¬ IsReturnFace dualScope (id : Scope → Scope) := by
  intro h
  have := (h.weld Scope.lossy).mp rfl
  exact absurd this (by decide)

/-- **F — the constant map onto a POLE is not a return face.** So the choice of image is not free:
retracting onto the lossy scope fails the weld clause. -/
theorem refutes_retraction_onto_a_pole :
    ¬ IsReturnFace dualScope (fun _ => Scope.lossy) := by
  intro h
  have := (h.weld Scope.lossy).mp rfl
  exact absurd this (by decide)

/-- **F — the exchange's weld is not empty**, which is what separates it from the closure cycle. -/
theorem refutes_empty_exchange_weld : ¬ (Weld dualScope = (∅ : Set Scope)) := by
  intro h
  have : Scope.finiteExact ∈ (∅ : Set Scope) := h ▸ the_exchange_weld_is_inhabited
  exact this

/-- **F — and the closure cycle's weld is not inhabited**, which is what separates it from both
positive instances. Two instances say yes and one says no; the procedure discriminates. -/
theorem refutes_inhabited_cycle_weld : ¬ (∃ c : Corner, c ∈ Weld dualOp) := by
  rintro ⟨c, hc⟩
  rw [the_cycle_weld_is_empty] at hc
  exact hc

/-! ## §7 — capstone -/

/-- **F (capstone) — the emission dual and its return face.**

(i) The three σ mirror edges carry the three scopes, read off their tails; the exchange swaps the
two outer loci and fixes the middle one; and over all twenty-two coupling edges the fixed ones are
exactly those whose mirror tail is the mediator.
(ii) The exchange's weld is inhabited and is a singleton, so by the shipped decision procedure it
admits a return face.
(iii) That return face is the constant retraction onto the fixed scope, and **every** return face of
the exchange equals it — uniqueness, which is unavailable in general and forced here by the weld
being a singleton. So the fixed scope is the image of the return, not merely its fixed point.
(iv) This coupling's own return face assembles from the three clauses already shipped for it.
(v) The same procedure at the closure cycle answers no, because its half-turns fix nothing — so of
three couplings two have return faces and one provably cannot. -/
theorem emission_dual_and_the_return_face :
    (scopeAt (mirrorEndpoints EdgeLabel.sigma_D).1 = Scope.lossy ∧
      scopeAt (mirrorEndpoints EdgeLabel.sigma_B).1 = Scope.finiteExact ∧
      scopeAt (mirrorEndpoints EdgeLabel.sigma_S).1 = Scope.limitOnly) ∧
    (dualScope (scopeAt (mirrorEndpoints EdgeLabel.sigma_D).1)
        = scopeAt (mirrorEndpoints EdgeLabel.sigma_S).1 ∧
      dualScope (scopeAt (mirrorEndpoints EdgeLabel.sigma_B).1)
        = scopeAt (mirrorEndpoints EdgeLabel.sigma_B).1) ∧
    (∀ e : EdgeLabel,
      (dualScope (scopeAt (mirrorEndpoints e).1) = scopeAt (mirrorEndpoints e).1
        ↔ (mirrorEndpoints e).1 = Vertex.B)) ∧
    (Scope.finiteExact ∈ Weld dualScope) ∧
    (∀ s : Scope, s ∈ Weld dualScope ↔ s = Scope.finiteExact) ∧
    IsReturnFace dualScope bridgeRetraction ∧
    (∀ C : Scope → Scope, IsReturnFace dualScope C → C = bridgeRetraction) ∧
    IsReturnFace zUnifier RET.Neuro.OuterWeldTwoConjuncts.emit ∧
    ((Weld dualOp = (∅ : Set Corner)) ∧ (∀ C : Corner → Corner, ¬ IsReturnFace dualOp C)) :=
  ⟨the_three_emission_scopes,
   ⟨the_emission_loci_are_exchanged.1, the_emission_loci_are_exchanged.2.2⟩,
   the_fixed_locus_is_exactly_the_mediating_tail,
   the_exchange_weld_is_inhabited,
   the_exchange_weld_is_a_singleton,
   bridgeRetraction_is_a_return_face,
   the_return_face_is_unique,
   emission_face_is_a_return_face,
   ⟨the_cycle_weld_is_empty, the_cycle_has_no_return_face⟩⟩

/-! ## Axiom footprint -/

#print axioms the_three_emission_scopes
#print axioms the_emission_loci_are_exchanged
#print axioms the_fixed_locus_is_exactly_the_mediating_tail
#print axioms the_loci_are_distinct
#print axioms the_exchange_weld_is_inhabited
#print axioms the_exchange_weld_is_a_singleton
#print axioms bridgeRetraction_is_a_return_face
#print axioms the_return_face_is_unique
#print axioms the_bridge_is_the_image_of_the_return
#print axioms the_return_identifies_the_two_poles
#print axioms emission_face_is_a_return_face
#print axioms the_coupling_weld_is_inhabited
#print axioms the_coupling_return_face_is_the_symmetrization
#print axioms the_cycle_weld_is_empty
#print axioms the_cycle_has_no_return_face
#print axioms the_decision_procedure_at_three_couplings
#print axioms refutes_lossy_locus_fixed
#print axioms refutes_limitOnly_locus_fixed
#print axioms refutes_return_face_is_the_identity
#print axioms refutes_retraction_onto_a_pole
#print axioms refutes_empty_exchange_weld
#print axioms refutes_inhabited_cycle_weld
#print axioms emission_dual_and_the_return_face

end RET.Neuro.EmissionDualAndTheReturnFace
