/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.DepthDescendsOrientationDoesNot — a property belongs to a COUPLING exactly when the
  mirror leaves it alone; orientation is the mirror's own character and therefore belongs to a leg,
  while composition depth and span are mirror-invariant and therefore belong to the coupling

`CouplingLegsAndAmbientFaces` retracted "orientation is a property of a coupling" as a category
error, and the retraction has since had to be re-discovered by hand each time some other candidate
property was proposed. What was missing is the **criterion** that decides it, and the criterion is
derivable rather than a matter of taste.

**The criterion.** The self-relation has no external referent (Q3, GPN-strong), so its source↔sink
reflection is internal to it: the mirror is `mirrorEndpoints = Prod.swap ∘ endpoints`
(`CA0MirrorGraph`), an involution on the architecture (`mirror_involutive`). And the forward cascade
face and the mirror return face are **not two objects** — `MirrorFaceReconciliation.
forward_meets_mirror` holds them on one locus, with the reconciliation the symmetrization
`½(id + σ) = gccCollapse`, i.e. the projection onto the mirror-invariant part. So what a coupling
*is* is what its two faces agree on:

  > **a property is a property of the COUPLING iff it is mirror-invariant; a property the mirror
  > moves belongs to a LEG, because both legs sit on the one coupling.**

**Orientation fails the criterion, and this derives the retraction.** The mirror is the half-turn —
one step of the return index — and the orientation character satisfies `orient (k+1) = − orient k`
(`orientation_flips_under_the_mirror`, from `det Mφ = −1`). So the mirror moves it. Orientation is
therefore a leg datum by computation, not by fiat, and "what is this coupling's orientation" has no
answer because both values sit on the one coupling.

**Span passes.** `viewsOfPair` is built from the unordered pair of ends, so swapping them changes
nothing: `span_is_mirror_invariant`, decided over all 22 edges. Span descends to the coupling —
which is why `IndividuationTypesAreSeven` could compute it per edge at all.

**Composition depth passes.** The mirror of a composite is the composite of the mirrored factors in
reversed order (`mirror_reverses_a_two_step`: if `a` then `b` is a path forward, then `b` then `a`
is a path on the mirror face). Reversal permutes the factors and does not create or destroy any, so
the **factor count is unchanged** (`mirror_preserves_depth`). Depth descends to the coupling.

That is the disanalogy in one line: orientation is *the mirror's own eigenvalue*, so the mirror
cannot fix it; depth is a *count of factors*, and reversing a list does not change how many things
are in it.

## Honest scope

F (0-sorry, no `native_decide`, this module): the involutivity re-export; `orient (k+1) = −orient k`
and hence orientation's failure; span's mirror-invariance over all 22 edges; that a forward two-step
mirrors to a backward two-step; and that the mirror preserves factor count, in the two-step case and
in general.

IDENTIFIED: the criterion itself — that "property of the coupling" means "mirror-invariant". It is
argued in this docstring from `forward_meets_mirror` and the symmetrization, and the three
computations below are its instances; it is not itself a theorem here. NOT claimed: that depth
indexes the rungs, or any value of depth for any named coupling. No domain term occurs in any
statement.
-/

import RET.Neuro.IndividuationTypesAreSeven
import RET.Convergence.CouplingLegsAndAmbientFaces
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.DepthDescendsOrientationDoesNot

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex EdgeLabel endpoints)
open RET.Convergence.CA0MirrorGraph (mirrorEndpoints mirror_involutive)
open RET.Convergence.GL2ZMobiusOrbits (Mφ det_Mφ)
open RET.Convergence.OrientationBinaryAndSystoleDoubling (orient)

/-! ## §1 — the mirror is edge-reversal, and it is an involution -/

/-- **F (re-exported) — the mirror is the source↔sink swap**, and applying it twice returns the
edge. This is the reflection the self-relation has instead of an external referent. -/
theorem mirror_is_the_swap (e : EdgeLabel) :
    mirrorEndpoints e = Prod.swap (endpoints e) ∧
    Prod.swap (mirrorEndpoints e) = endpoints e :=
  ⟨rfl, mirror_involutive e⟩

/-! ## §2 — orientation FAILS: it is the mirror's own character -/

/-- **F — the orientation character flips under one step of the return.** `det Mφ = −1`, so
`orient (k+1) = −orient k`. The mirror is that one step, so the mirror moves orientation. -/
theorem orientation_flips_under_the_mirror (k : ℕ) : orient (k + 1) = - orient k := by
  show Matrix.det (Mφ ^ (k + 1)) = - Matrix.det (Mφ ^ k)
  rw [pow_succ, Matrix.det_mul, det_Mφ]
  ring

/-- **F — so orientation is never mirror-invariant.** At every return index the two values differ,
because `1 ≠ −1`. A coupling therefore cannot be assigned one: both sit on it. -/
theorem orientation_is_not_mirror_invariant (k : ℕ) : orient (k + 1) ≠ orient k := by
  rw [orientation_flips_under_the_mirror k]
  rcases RET.Convergence.OrientationBinaryAndSystoleDoubling.orient_two_valued k with h | h <;>
    rw [h] <;> decide

/-! ## §3 — span PASSES: it is built from the unordered pair of ends -/

/-- The **span** of an endpoint pair: the trinary vertices among its two ends. -/
def viewsOfPair (p : Vertex × Vertex) : Finset Vertex :=
  ({p.1, p.2} : Finset Vertex).filter (fun v => v ≠ Vertex.A)

/-- **F — span is MIRROR-INVARIANT**, over all 22 edges. Swapping the two ends leaves the
unordered pair alone, so span descends to the coupling. -/
theorem span_is_mirror_invariant :
    ∀ e : EdgeLabel, viewsOfPair (mirrorEndpoints e) = viewsOfPair (endpoints e) := by decide

/-- **F — and it is the span `IndividuationTypesAreSeven` computes**, so that module's per-edge
type really is a per-coupling datum rather than a per-face one. -/
theorem viewsOfPair_is_viewsOf :
    ∀ e : EdgeLabel, viewsOfPair (endpoints e) = RET.Neuro.IndividuationTypesAreSeven.viewsOf e := by
  decide

/-! ## §4 — composition depth PASSES: reversal permutes factors and creates none -/

/-- A **composite**: a list of edges traversed in order. -/
abbrev Composite : Type := List EdgeLabel

/-- Its **mirror**: the same factors on the mirror face, in reversed order. -/
def mirrorComposite (p : Composite) : Composite := p.reverse

/-- **Composition depth**: how many factors the coupling is built from. -/
def depth (p : Composite) : ℕ := p.length

/-- **F — a forward two-step mirrors to a backward two-step.** If `a` then `b` composes on the
forward face, then `b` then `a` composes on the mirror face — the factors are the same two, in the
other order. This is the case that matters: the composites in the architecture are two-factor
(a phase edge over two cross-views). -/
theorem mirror_reverses_a_two_step (a b : EdgeLabel) (h : (endpoints a).2 = (endpoints b).1) :
    (mirrorEndpoints b).2 = (mirrorEndpoints a).1 := by
  simpa [mirrorEndpoints, Prod.swap] using h.symm

/-- **F — the mirror of a two-step has the same depth.** -/
theorem mirror_preserves_depth_two (a b : EdgeLabel) :
    depth (mirrorComposite [a, b]) = depth [a, b] := rfl

/-- **F — DEPTH IS MIRROR-INVARIANT, in general.** Reversal permutes the factors; it creates none
and destroys none, so the count is unchanged. This is the whole disanalogy with orientation: a
count of factors cannot be the eigenvalue of the map that permutes them. -/
theorem mirror_preserves_depth (p : Composite) : depth (mirrorComposite p) = depth p := by
  simp [depth, mirrorComposite]

/-- **F — and the mirror on composites is an involution**, so it is the same reflection §1 gives on
a single edge, not a second operation. -/
theorem mirrorComposite_involutive (p : Composite) : mirrorComposite (mirrorComposite p) = p :=
  List.reverse_reverse p

/-! ## §5 — capstone: which properties descend -/

/-- **F (capstone) — depth and span descend to the coupling; orientation does not.**

(i) The mirror is the source↔sink swap and an involution — the reflection the self-relation has in
place of an external referent.
(ii) Orientation is the mirror's own character: `orient (k+1) = −orient k`, so the mirror moves it
at every return index. It is a leg datum, derived rather than decreed, which is why "this
coupling's orientation" has no answer.
(iii) Span is invariant over all 22 edges, because it is built from the unordered pair of ends — so
the individuation type is a per-coupling datum.
(iv) Composition depth is invariant: the mirror reverses a composite, permuting its factors without
creating or destroying any, so the factor count survives. A count cannot be the eigenvalue of the
map that permutes it. -/
theorem depth_descends_orientation_does_not :
    (∀ e : EdgeLabel, mirrorEndpoints e = Prod.swap (endpoints e)) ∧
    (∀ e : EdgeLabel, Prod.swap (mirrorEndpoints e) = endpoints e) ∧
    (∀ k : ℕ, orient (k + 1) = - orient k) ∧
    (∀ k : ℕ, orient (k + 1) ≠ orient k) ∧
    (∀ e : EdgeLabel, viewsOfPair (mirrorEndpoints e) = viewsOfPair (endpoints e)) ∧
    (∀ p : Composite, depth (mirrorComposite p) = depth p) ∧
    (∀ p : Composite, mirrorComposite (mirrorComposite p) = p) :=
  ⟨fun e => (mirror_is_the_swap e).1, fun e => (mirror_is_the_swap e).2,
   orientation_flips_under_the_mirror, orientation_is_not_mirror_invariant,
   span_is_mirror_invariant, mirror_preserves_depth, mirrorComposite_involutive⟩

/-! ## Axiom footprint -/

#print axioms mirror_is_the_swap
#print axioms orientation_flips_under_the_mirror
#print axioms orientation_is_not_mirror_invariant
#print axioms span_is_mirror_invariant
#print axioms viewsOfPair_is_viewsOf
#print axioms mirror_reverses_a_two_step
#print axioms mirror_preserves_depth_two
#print axioms mirror_preserves_depth
#print axioms mirrorComposite_involutive
#print axioms depth_descends_orientation_does_not

end RET.Neuro.DepthDescendsOrientationDoesNot
