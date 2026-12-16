/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheMediatorIsTheFixedPointByGPN — the bridge-as-mediator and the bridge-as-fixed-point
  are not two facts that coincide; they are ONE CELL of the position square, and the other fixed cell
  is the ambient's, which bears no distinguishing structure

Two characterisations of the bridge have been used side by side without being related:

  * **the mediator** — `bridge_is_the_unique_mediator`: among the trinary vertices, the bridge is the
    unique one that both receives a generator step and sends one;
  * **the exchange's fixed point** — `dualScope_fixes_only_the_bridge`: the scope exchange fixes
    exactly the bridge.

They are the same cell, and the coincidence is forced. The argument is four steps and needs no
premise beyond what is already shipped.

## §1 — the exchange is `Prod.swap` on the two position bits

`mirrorProfile_is_the_swap` — and it is not an analogy: the shipped `mirrorEndpoints` **is**
`Prod.swap ∘ endpoints`, carried up from edges to vertices. So the exchange acts on
`profile v = (receives, sends)` by swapping its two components, and on nothing else.

## §2 — mediating is the DIAGONAL of that square, and the diagonal is what the swap fixes

`Mediates` is `receives ∧ sends` — the conjunction, which is **symmetric in its two arguments**. So
`mediates_iff_diagonal_profile`: mediating is exactly `profile v = (true, true)`. And
`swap_fixed_iff_bits_agree`: a profile is swap-fixed exactly when its two bits agree. Being the
mediator and being swap-fixed are therefore both conditions on the *diagonal* of the square, and
nothing has yet distinguished them — that is the whole reason they can coincide at all.

## §3 — the diagonal has two cells, and one is the ambient's

The agreeing profiles are exactly two: `(false, false)` and `(true, true)`
(`the_agreeing_profiles_are_two`). If both were inhabited the swap would have two fixed vertices and
"the fixed point" would not name anything.

  > **`the_isolated_profile_is_uninhabited`** — no trinary vertex has profile `(false, false)`.

The cell `(false, false)` is the relating with both ends at Nothing — the ambient's
(`DualScopeIsTheRegisterExchange.the_ambient_realizes_the_null_profile`) — and Nothing bears no
distinguishing structure, so it is not a position.

## §4 — so the two characterisations are one cell, forced

`the_unique_inhabited_fixed_profile`: for a trinary vertex, swap-fixed ⟺ profile `(true, true)`.
Combining with §2, `mediator_and_fixed_point_are_one_cell`:

  > for every trinary `v`, **`Mediates v ↔ mirrorProfile v = profile v`**

— mediating and being fixed by the exchange are the *same condition*, pointwise, with no appeal to
which vertex the bridge is. `the_bridge_is_both` then evaluates it, and
`refutes_a_frame_dependent_mediator` closes the other direction: were the mediator moved by the
exchange there would be two distinct mediators, which `bridge_is_the_unique_mediator` forbids.

Symmetry of the conjunction (§2) makes the two conditions *compatible*; `(false, false)` satisfies
"swap-fixed" and not "mediates", and it is the ambient's cell. Among trinary vertices the two
conditions are therefore equivalent.

0-sorry, no `native_decide`.

No domain term occurs in any theorem.
-/

import RET.Neuro.DualScopeIsTheRegisterExchange
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheMediatorIsTheFixedPointByGPN

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Neuro.ScopeIsIndexedByTheVertex
  (Scope ReceivesFromWithin SendsWithin Mediates scopeAt no_isolated_trinary_vertex
   mediates_iff_bridge)
open RET.Neuro.DualScopeIsTheRegisterExchange
  (profile mirrorProfile mirrorProfile_is_the_swap scopeOfProfile dualScope
   dualScope_fixes_only_the_bridge)

/-! ## §1 — the exchange is the swap, on the profile and on nothing else -/

/-- **F (re-exported) — the mirror profile is the forward profile swapped.** -/
theorem the_exchange_is_the_swap : ∀ v : Vertex, mirrorProfile v = Prod.swap (profile v) :=
  mirrorProfile_is_the_swap

/-! ## §2 — mediating is the diagonal, and the swap fixes the diagonal -/

/-- **F — mediating is exactly the diagonal profile.** `Mediates` is the conjunction of the two
bits, and a conjunction is symmetric — which is why it can be a swap condition at all. -/
theorem mediates_iff_diagonal_profile (v : Vertex) :
    Mediates v ↔ profile v = (true, true) := by
  cases v <;> decide

/-- **F — a profile is swap-fixed exactly when its two bits agree.** -/
theorem swap_fixed_iff_bits_agree (p : Bool × Bool) : Prod.swap p = p ↔ p.1 = p.2 := by
  obtain ⟨x, y⟩ := p; cases x <;> cases y <;> decide

/-- **F — and the agreeing profiles are exactly two.** So the diagonal has two cells, and until one
is emptied the exchange has two fixed points. -/
theorem the_agreeing_profiles_are_two (p : Bool × Bool) :
    p.1 = p.2 ↔ (p = (false, false) ∨ p = (true, true)) := by
  obtain ⟨x, y⟩ := p; cases x <;> cases y <;> decide

/-! ## §3 — the other diagonal cell is the ambient's -/

/-- **F — no trinary vertex carries `(false, false)`**, the ambient's cell. -/
theorem the_isolated_profile_is_uninhabited :
    ∀ v : Vertex, v ≠ Vertex.A → profile v ≠ (false, false) := by
  intro v hv
  cases v <;> simp_all <;> decide

/-- **F — hence for a trinary vertex, swap-fixed IS the diagonal-true cell.** -/
theorem the_unique_inhabited_fixed_profile (v : Vertex) (hv : v ≠ Vertex.A) :
    Prod.swap (profile v) = profile v ↔ profile v = (true, true) := by
  cases v <;> simp_all <;> decide

/-! ## §4 — the two characterisations are one cell -/

/-- **F — THE FORCING. Mediating and being fixed by the exchange are the same condition**, pointwise
on trinary vertices, with no appeal to which vertex the bridge is. -/
theorem mediator_and_fixed_point_are_one_cell (v : Vertex) (hv : v ≠ Vertex.A) :
    Mediates v ↔ mirrorProfile v = profile v := by
  rw [mediates_iff_diagonal_profile, the_exchange_is_the_swap,
      the_unique_inhabited_fixed_profile v hv]

/-- **F — and the bridge is the cell.** The mediator, the exchange's fixed point, and the
finite-exact scope are one vertex, evaluated. -/
theorem the_bridge_is_both :
    Mediates Vertex.B ∧
    mirrorProfile Vertex.B = profile Vertex.B ∧
    scopeOfProfile (profile Vertex.B) = Scope.finiteExact := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **F — a frame-dependent mediator is refuted, not disfavoured.** If the exchange moved the
mediator, the moved vertex would mediate too — and `bridge_is_the_unique_mediator` allows only one.
So the route between the poles cannot depend on which face reads it. -/
theorem refutes_a_frame_dependent_mediator (v : Vertex) (hv : v ≠ Vertex.A) (hm : Mediates v) :
    mirrorProfile v = profile v :=
  (mediator_and_fixed_point_are_one_cell v hv).mp hm

/-- **F (re-exported) — and on the scope side the fixed point is the bridge alone**, so the two
uniqueness statements are about the same object. -/
theorem the_scope_fixed_point_is_the_bridge :
    ∀ s : Scope, dualScope s = s ↔ s = Scope.finiteExact :=
  dualScope_fixes_only_the_bridge

/-! ## §5 — capstone -/

/-- **F (capstone) — the mediator and the exchange's fixed point are one cell.**

(i) The exchange acts on the position square by `Prod.swap` and on nothing else.
(ii) Mediating is the conjunction of the two bits, hence the diagonal; and the swap fixes exactly
the diagonal. So both conditions live on the diagonal — compatible, but not yet equivalent.
(iii) The diagonal has two cells, and one is the ambient's, with both ends at Nothing; no trinary
vertex carries it.
(iv) Hence, pointwise on trinary vertices, `Mediates v ↔ mirrorProfile v = profile v`; the bridge is
that cell; and a mediator moved by the exchange is refuted by uniqueness. -/
theorem the_mediator_is_the_fixed_point :
    (∀ v : Vertex, mirrorProfile v = Prod.swap (profile v)) ∧
    (∀ v : Vertex, Mediates v ↔ profile v = (true, true)) ∧
    (∀ p : Bool × Bool, Prod.swap p = p ↔ p.1 = p.2) ∧
    (∀ p : Bool × Bool, p.1 = p.2 ↔ (p = (false, false) ∨ p = (true, true))) ∧
    (∀ v : Vertex, v ≠ Vertex.A → profile v ≠ (false, false)) ∧
    (∀ v : Vertex, v ≠ Vertex.A → (Mediates v ↔ mirrorProfile v = profile v)) ∧
    (Mediates Vertex.B ∧ mirrorProfile Vertex.B = profile Vertex.B) ∧
    (∀ s : Scope, dualScope s = s ↔ s = Scope.finiteExact) :=
  ⟨the_exchange_is_the_swap, mediates_iff_diagonal_profile, swap_fixed_iff_bits_agree,
   the_agreeing_profiles_are_two, the_isolated_profile_is_uninhabited,
   mediator_and_fixed_point_are_one_cell, ⟨the_bridge_is_both.1, the_bridge_is_both.2.1⟩,
   the_scope_fixed_point_is_the_bridge⟩

/-! ## Axiom footprint -/

#print axioms the_exchange_is_the_swap
#print axioms mediates_iff_diagonal_profile
#print axioms swap_fixed_iff_bits_agree
#print axioms the_agreeing_profiles_are_two
#print axioms the_isolated_profile_is_uninhabited
#print axioms the_unique_inhabited_fixed_profile
#print axioms mediator_and_fixed_point_are_one_cell
#print axioms the_bridge_is_both
#print axioms refutes_a_frame_dependent_mediator
#print axioms the_scope_fixed_point_is_the_bridge
#print axioms the_mediator_is_the_fixed_point

end RET.Neuro.TheMediatorIsTheFixedPointByGPN
