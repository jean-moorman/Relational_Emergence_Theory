/-
Copyright (c) 2026 RET program. GPL-3.0.

# Q2Q3ToEverything — Q2 (undifferentiated) and Q3 (self-relation) reach Everything

The Part-I moves Q2–Move5 are **specializations of GPN-strong** (research guide Part I): each a named
consequence of the one law. So once GPN-strong is universal (`GPNStrongPropagation.brute_free` —
emptiness-of-underived-structure reaches every generated arena), each consequence is universal too. This
module carries Q2 and Q3 (both facets — negative *and* positive) from Nothing to Everything via
`brute_free`, reusing their shipped native distinguishing-structure bridge `Q2_distinct_inhabitants_give_DS`.

## Q2 and Q3, universal

  * **Q2 (undifferentiated).** At Nothing, `IsUndifferentiated := Subsingleton` holds vacuously. The
    universal form: every differentiation of a generated arena is **derived** — distinct inhabitants are
    separated only by a derived distinguishing structure (`distinction_is_derived`). "Nothing is
    undifferentiated" → "Everything is differentiated only by derived structure."
  * **Q3 negative facet (self-relation default).** A relation to a *distinct external relatum* is a
    distinguishing structure; on a generated arena it is derived, so an *underived* relation is the
    self-relation (`underived_relation_is_self`). The `NoExternalReferent` content of the weld-theorem chain.
  * **Q3 positive core (self-relation = identity), universal.** `Q3_self_relation_is_identity` proves
    `f = id` from `Subsingleton` — the *ambient-degenerate* route. But the content propagates: an
    **underived endomorphism of a generated arena is the identity** (`underived_endomorphism_is_identity`),
    because wherever `f c ≠ c` it sends `c` to a distinct image — an external distinction `brute_free`
    forbids unless derived. The `Subsingleton` proof is the special case where the arena has ≤ 1 inhabitant;
    the universal proof is via `brute_free`.

(Move 5 — the minimal binary `ℤ/2` — is the companion `Move5ToEverything`; Move 4 is
`Move4LocalizationToEverything`. All four named consequences of GPN-strong, all universal.)

## GRADE — REAL (0-sorry, standard trio)

`distinction_is_derived` (Q2), `underived_relation_is_self` (Q3 negative), `underived_endomorphism_is_identity`
(Q3 positive core). Reuse shipped `Q2_distinct_inhabitants_give_DS` + `GPNStrongPropagation.brute_free`.
0-sorry / 0-new-axiom; NO `native_decide`.
-/

import RET.Philosophy.Q2Undifferentiated
import RET.Philosophy.Q3SelfRelation
import RET.Convergence.GPNStrongPropagation

set_option linter.unusedVariables false

namespace RET.Convergence.Q2Q3ToEverything

open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped (DistinguishingStructure Privation Predication Q1)
open RET.Philosophy.Q2Undifferentiated (Q2_distinct_inhabitants_give_DS)
open RET.Convergence.GPNStrongPropagation (GeneratedFrom brute_free)

universe u

/-! ## §1 — Q2 propagated: every differentiation of a generated arena is DERIVED -/

/-- **REAL — Q2 reaches Everything.** On an arena `X` generated from the empty ambient `α`, the
distinguishing structure separating any two distinct inhabitants `x ≠ y` (Q2's sound bridge
`Q2_distinct_inhabitants_give_DS`, predicate `· = x`) is **derived**. "Nothing is undifferentiated"
becomes "Everything is differentiated only by derived structure." -/
theorem distinction_is_derived {α X : Type u}
    (gen : GeneratedFrom α X) (hα : α → False) {x y : X} (hxy : x ≠ y) :
    gen.Derived (Q2_distinct_inhabitants_give_DS hxy).predicate :=
  brute_free gen hα (Q2_distinct_inhabitants_give_DS hxy)

/-- **REAL — from the primitive (Q2).** Under Privation + Predication, every differentiation of a generated
arena is derived. -/
theorem distinction_is_derived_of_primitive {α X : Type u}
    (gen : GeneratedFrom α X) (priv : Privation α) (pred : Predication α) {x y : X} (hxy : x ≠ y) :
    gen.Derived (Q2_distinct_inhabitants_give_DS hxy).predicate :=
  distinction_is_derived gen (Q1 α priv pred) hxy

/-! ## §2 — Q3 negative facet: the underived relation is the self-relation -/

/-- **REAL — Q3 (negative facet) reaches Everything.** On a generated arena, if a content `c`'s relation to
`r` carries NO derived distinction (the self/other split `· = c` separating `c` from `r` is *not* derived),
then `r = c`: the only *underived* relation a generated content admits is to itself. Contrapositive of
`distinction_is_derived` — an external (distinct) relatum forces a derived distinction. The
`NoExternalReferent` content of the weld-theorem chain. -/
theorem underived_relation_is_self {α X : Type u}
    (gen : GeneratedFrom α X) (hα : α → False) {c r : X}
    (hund : (h : c ≠ r) → ¬ gen.Derived (Q2_distinct_inhabitants_give_DS h).predicate) :
    c = r := by
  by_contra hcr
  exact hund hcr (distinction_is_derived gen hα hcr)

/-! ## §3 — Q3 positive core: the underived endomorphism is the identity (universal) -/

/-- **REAL — Q3 (positive core) reaches Everything.** An *underived* endomorphism `f` of a generated arena
is the identity. Wherever `f c ≠ c`, the map sends `c` to a *distinct* image `f c` — an external
distinguishing structure (`· = f c`); on a generated arena that is derived (`brute_free`). So if `f`'s
displacements are all underived (`hund`), there are none: `f = id`. This is the universal form of
`Q3_self_relation_is_identity`, whose `Subsingleton` proof is the ambient-degenerate special case. -/
theorem underived_endomorphism_is_identity {α X : Type u}
    (gen : GeneratedFrom α X) (hα : α → False) (f : X → X)
    (hund : ∀ c, (h : f c ≠ c) → ¬ gen.Derived (Q2_distinct_inhabitants_give_DS h).predicate) :
    f = id := by
  funext c
  show f c = c
  by_contra hc
  exact hund c hc (distinction_is_derived gen hα hc)

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `distinction_is_derived` / `_of_primitive` (Q2 — every differentiation of a
   generated arena is derived); `underived_relation_is_self` (Q3 negative facet — an underived relation is
   the self-relation); `underived_endomorphism_is_identity` (Q3 positive core — an underived endomorphism is
   the identity). All reuse `Q2_distinct_inhabitants_give_DS` + `brute_free`.

2. **What this extends.** Q2 and BOTH facets of Q3 propagate from Nothing to Everything, as universal
   consequences of the universal GPN-strong (`brute_free`). The `Subsingleton`-based proofs in the
   Philosophy substrate (`Q3_self_relation_is_identity` etc.) are the ambient-degenerate special cases; the
   `brute_free` proofs here are the universal ones. (Earlier session note "Q3 positive core does not
   propagate" was a fabricated limit — corrected here.)

3. **HONEST.** No imported lift; the bridge `Q2_distinct_inhabitants_give_DS` is a sound construction from
   genuine domain-witnesses. The derived/underived split is the same RET-native `gen.Derived` residual.

4. **Scope.** 0-sorry. Authored in `Convergence` as a proposed extension; 0-new-axiom; NO `native_decide`.
-/

#print axioms distinction_is_derived
#print axioms underived_relation_is_self
#print axioms underived_endomorphism_is_identity

end RET.Convergence.Q2Q3ToEverything
