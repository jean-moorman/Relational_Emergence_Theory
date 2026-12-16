/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.ExactReadingCannotCarryGeneration — a reading that composes is blind to bracketing,
  because the TARGET associates; so on a non-associative carrier the exact reading identifies
  exactly what the associator separates, and a width read off a composite's order does not compose
  under any operation whatever

## The engine, and where its force comes from

A reading carries composition to composition: `read (m x y) = read x * read y`
(`BridgeCompositionIsProduct.Reading`, whose `compose` field is exactly this). Then, for **any**
carrier `A` with **any** binary operation `m`:

  > `composing_reading_is_blind_to_bracketing` — `read ((xy)z) = read (x(yz))`.

The proof uses associativity **of the target and of nothing else**: both sides unfold to a product of
the same three readings, and the target's `mul_assoc` closes it. The source is never assumed
associative — it cannot be, since that is the hypothesis the theorem is about. So a composing reading
does not merely happen to miss the bracketing; it is barred from seeing it by the structure it reads
*into*.

Hence, where the two bracketings differ, the reading identifies them and is not injective
(`exact_reading_identifies_the_bracketings`).

## The two levels, and they answer oppositely

* **At `ν`** every triple of the constructed group associates (`nu_bracketings_agree`, decided over
  all `24³`), so nothing is separated and the composing reading identifies nothing it should not
  (`at_nu_nothing_is_identified`). A finite composite there has a value.
* **At `σ`** the two bracketings differ **exactly** on the generative triples
  (`sigma_bracketings_differ_iff_generates`). So for every generative triple a composing reading is
  non-injective (`at_sigma_the_exact_reading_is_lossy`), and what it identifies is exactly the pair
  the associator separates — which `bracketing_gap_is_the_generated_content` makes the generated
  content itself.

So the loss is not incidental to exactness: `the_exact_reading_loses_exactly_the_generative_triples`
states both directions at once — the reading is forced to identify the bracketings of a generative
triple, and on a non-generative triple there is nothing to identify.

## And the shipped scopes sit where that puts them

`OnlyTheCascadeGenerates.generative_iff_integration` makes generation the terminal coupling's and no
other's, and `CanonicalCouplingOrder`'s shipped `scopeOfProfile` puts that coupling at `limitOnly`
while the five interior positions carry `finiteExact`. `generation_is_not_at_the_exact_scope`
re-exports the two together: the generative position is not one of the exactly-reading ones.

## The second defect, independent of the first

A width read off a composite's **order** does not compose under any binary operation at all. Two
pairs of units with the same two orders whose products have different orders force any such reading
to identify those two orders (`a_composing_order_reading_identifies_two_and_four`, from `i·j` against
`i·i`), and the width `n ↦ 1/n` does not (`the_width_does_not_compose`). The quantifier is over
**every** `op : M → M → M` — no associativity, no commutativity, no unit — so this is not a failure
of a particular composition law but of the order as a thing to read.

## Honest scope

F (0-sorry, no `native_decide`, this module): the engine and its non-injectivity corollary, both over
an arbitrary carrier and an arbitrary semigroup target; the `ν` and `σ` instantiations; the
both-directions statement; the order-reading obstruction and the width's failure of it; and the
scope re-exports.

NOT claimed: that any particular carrier is the right one for any particular coupling. The theorems
are conditional on which operation is being composed and which reading is being taken, and say what
each choice costs. No domain term occurs in any statement.
-/

import RET.Neuro.BranchShapeIsTheAssociator
import RET.Neuro.TwoTGateWidths
import RET.Convergence.OnlyTheCascadeGenerates
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.ExactReadingCannotCarryGeneration

open RET.Neuro.BinaryTetrahedralUnits (HQ mul units iU jU one negOne)
open RET.Neuro.TwoTGateWidths (order)
open RET.Neuro.BranchShapeIsTheAssociator
  (leftShape rightShape nu_bracketings_agree sigma_bracketings_differ_iff_generates
   bracketing_gap_is_the_generated_content)
open RET.Neuro.GenerationIsNonCollinearity (assoc chan Generates)
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (OO)
open RET.Convergence.CanonicalCouplingOrder (Coupling Position scopeAtPosition)
open RET.Neuro.ScopeIsIndexedByTheVertex (Scope)

/-! ## §1 — the engine: a composing reading is blind to bracketing -/

/-- **F — A COMPOSING READING CANNOT SEE THE BRACKETING.** For any carrier `A`, any binary operation
`m` on it, and any reading into a semigroup that carries `m` to the target's multiplication, the two
bracketings of three elements have the *same* reading.

The only structural fact used is the **target's** associativity. The source is never assumed
associative — that is precisely what the theorem is about — so the blindness is imposed by what the
reading reads into, not by what it reads. -/
theorem composing_reading_is_blind_to_bracketing
    {A M : Type*} [Semigroup M] (m : A → A → A) (read : A → M)
    (hom : ∀ x y, read (m x y) = read x * read y) (x y z : A) :
    read (m (m x y) z) = read (m x (m y z)) := by
  simp only [hom, mul_assoc]

/-- **F — so where the bracketings differ, the reading is not injective.** It identifies two
genuinely distinct elements of the carrier, and it has no choice about it. -/
theorem exact_reading_identifies_the_bracketings
    {A M : Type*} [Semigroup M] (m : A → A → A) (read : A → M)
    (hom : ∀ x y, read (m x y) = read x * read y) (x y z : A)
    (hsep : m (m x y) z ≠ m x (m y z)) :
    ¬ Function.Injective read := fun hinj =>
  hsep (hinj (composing_reading_is_blind_to_bracketing m read hom x y z))

/-- **F — stated on the pair it identifies.** The two bracketings are carried to one value, so the
reading's fibre over that value contains both. -/
theorem the_two_bracketings_share_a_fibre
    {A M : Type*} [Semigroup M] (m : A → A → A) (read : A → M)
    (hom : ∀ x y, read (m x y) = read x * read y) (x y z : A) :
    read (leftShape m x y z) = read (rightShape m x y z) :=
  composing_reading_is_blind_to_bracketing m read hom x y z

/-! ## §2 — at `ν` there is nothing to identify -/

/-- **F (re-exported) — every triple of the constructed group associates.** Decided over all `24³`
triples, so at this level the two bracketings are one element and a finite composite has a value. -/
theorem nu_has_one_bracketing :
    ∀ x ∈ units, ∀ y ∈ units, ∀ z ∈ units,
      leftShape mul x y z = rightShape mul x y z :=
  nu_bracketings_agree

/-- **F — so at `ν` the blindness costs nothing.** The reading identifies the two bracketings, and
they were already equal: there is no pair of distinct elements being collapsed. -/
theorem at_nu_nothing_is_identified
    {M : Type*} [Semigroup M] (read : HQ → M)
    (hom : ∀ x y, read (mul x y) = read x * read y)
    (x : HQ) (hx : x ∈ units) (y : HQ) (hy : y ∈ units) (z : HQ) (hz : z ∈ units) :
    leftShape mul x y z = rightShape mul x y z ∧
    read (leftShape mul x y z) = read (rightShape mul x y z) :=
  ⟨nu_bracketings_agree x hx y hy z hz,
   the_two_bracketings_share_a_fibre mul read hom x y z⟩

/-! ## §3 — at `σ` what is identified is exactly the generated content -/

/-- **F — AT `σ` A COMPOSING READING IS LOSSY ON EVERY GENERATIVE TRIPLE.** The two bracketings of a
generative triple of channels are distinct, and the reading identifies them; so no composing reading
into any semigroup is injective there. -/
theorem at_sigma_the_exact_reading_is_lossy
    {M : Type*} [Semigroup M] (read : OO → M)
    (hom : ∀ x y : OO, read (x * y) = read x * read y)
    (i j k : Fin 7) (h : Generates i j k) :
    ¬ Function.Injective read :=
  exact_reading_identifies_the_bracketings (· * ·) read hom (chan i) (chan j) (chan k)
    ((sigma_bracketings_differ_iff_generates i j k).mpr h)

/-- **F — and what it identifies is the generated content.** The difference of the two bracketings
**is** the associator (`bracketing_gap_is_the_generated_content`), and the reading sends both to one
value — so exactly the associator is what the reading cannot report. -/
theorem what_is_identified_is_the_associator
    {M : Type*} [Semigroup M] (read : OO → M)
    (hom : ∀ x y : OO, read (x * y) = read x * read y) (x y z : OO) :
    leftShape (· * ·) x y z - rightShape (· * ·) x y z = assoc x y z ∧
    read (leftShape (· * ·) x y z) = read (rightShape (· * ·) x y z) :=
  ⟨bracketing_gap_is_the_generated_content x y z,
   the_two_bracketings_share_a_fibre (· * ·) read hom x y z⟩

/-- **F — BOTH DIRECTIONS AT ONCE.** On a generative triple the reading is forced to identify two
distinct elements; on a non-generative one there is nothing to identify, because the bracketings
already agree. So the loss tracks generation exactly — it is not a coarseness of the reading that
happens to bite sometimes. -/
theorem the_exact_reading_loses_exactly_the_generative_triples
    {M : Type*} [Semigroup M] (read : OO → M)
    (hom : ∀ x y : OO, read (x * y) = read x * read y) (i j k : Fin 7) :
    (Generates i j k → ¬ Function.Injective read) ∧
    (¬ Generates i j k →
      leftShape (· * ·) (chan i) (chan j) (chan k)
        = rightShape (· * ·) (chan i) (chan j) (chan k)) := by
  refine ⟨fun h => at_sigma_the_exact_reading_is_lossy read hom i j k h, fun h => ?_⟩
  by_contra hne
  exact h ((sigma_bracketings_differ_iff_generates i j k).mp hne)

/-! ## §4 — the shipped scopes put generation off the exactly-reading positions -/

/-- **F (re-exported) — generation is the terminal coupling's and no other's.** -/
theorem generation_is_the_cascades (c : Coupling) :
    RET.Convergence.OnlyTheCascadeGenerates.Generative c ↔ c = Coupling.integration :=
  RET.Convergence.OnlyTheCascadeGenerates.generative_iff_integration c

/-- **F (re-exported) — and the shipped scope function puts that coupling at `limitOnly` while the
interior positions carry `finiteExact`.** So the generative position is not one of the positions
whose reading is exact from finite data. -/
theorem generation_is_not_at_the_exact_scope :
    scopeAtPosition Position.integration = Scope.limitOnly ∧
    scopeAtPosition Position.granular = Scope.finiteExact ∧
    scopeAtPosition Position.integration ≠ scopeAtPosition Position.granular := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ## §5 — the second defect: a width read off the ORDER does not compose at all -/

/-- **F — the two products that settle it.** `i·j` has order `4` and `i·i` has order `2`, while all
four factors have order `4`: the order of a product is not a function of the two factors' orders. -/
theorem the_two_products :
    order iU = 4 ∧ order jU = 4 ∧ order (mul iU jU) = 4 ∧ order (mul iU iU) = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- **F — ANY COMPOSING READING THAT FACTORS THROUGH THE ORDER MUST IDENTIFY `2` AND `4`.**
The quantifier is over **every** binary operation `op` on the target — no associativity, no
commutativity, no unit is assumed — so this is not a failure of some particular composition law. It
is that the order of a product is not determined by the factors' orders, and a reading that composes
has nothing else to determine it with. -/
theorem a_composing_order_reading_identifies_two_and_four
    {M : Type*} (op : M → M → M) (g : ℕ → M)
    (hom : ∀ x ∈ units, ∀ y ∈ units,
      g (order (mul x y)) = op (g (order x)) (g (order y))) :
    g 2 = g 4 := by
  have h1 := hom iU (by decide) jU (by decide)
  have h2 := hom iU (by decide) iU (by decide)
  rw [show order (mul iU jU) = 4 from by decide, show order iU = 4 from by decide,
      show order jU = 4 from by decide] at h1
  rw [show order (mul iU iU) = 2 from by decide, show order iU = 4 from by decide] at h2
  exact h2.trans h1.symm

/-- **F — SO THE WIDTH IS NOT A READING OF THE COMPOSITE.** The width `n ↦ 1/n` separates `2` from
`4`, so by the previous theorem it composes under no binary operation whatever. Whatever a width read
off a composite's order is, it is not the composite's reading. -/
theorem the_width_does_not_compose :
    ¬ ∃ op : ℝ → ℝ → ℝ, ∀ x ∈ units, ∀ y ∈ units,
      (1 : ℝ) / (order (mul x y) : ℝ)
        = op ((1 : ℝ) / (order x : ℝ)) ((1 : ℝ) / (order y : ℝ)) := by
  rintro ⟨op, hop⟩
  have h := a_composing_order_reading_identifies_two_and_four op
    (fun n : ℕ => (1 : ℝ) / (n : ℝ)) hop
  norm_num at h

/-- **F — and the failure is not repaired by a sign.** The same two products settle it for the signed
width, since the obstruction is on the magnitudes' denominators. -/
theorem the_signed_width_does_not_compose_either
    (s : ℕ → ℝ) (hs : ∀ n, s n = 1 ∨ s n = -1) :
    ¬ ∃ op : ℝ → ℝ → ℝ, ∀ x ∈ units, ∀ y ∈ units,
      s (order (mul x y)) * ((1 : ℝ) / (order (mul x y) : ℝ))
        = op (s (order x) * ((1 : ℝ) / (order x : ℝ)))
             (s (order y) * ((1 : ℝ) / (order y : ℝ))) := by
  rintro ⟨op, hop⟩
  have h := a_composing_order_reading_identifies_two_and_four op
    (fun n : ℕ => s n * ((1 : ℝ) / (n : ℝ))) hop
  simp only at h
  rcases hs 2 with h2 | h2 <;> rcases hs 4 with h4 | h4 <;>
    rw [h2, h4] at h <;> norm_num at h

/-! ## §6 — capstone -/

/-- **F (capstone) — an exact reading cannot carry generation, and a width off the order is not an
exact reading.**

(i) A reading that carries composition to composition is **blind to the bracketing**, and the force
comes from the *target's* associativity alone — the source is never assumed associative.
(ii) So wherever the two bracketings differ the reading identifies them and is not injective.
(iii) At `ν` they never differ, so nothing is identified.
(iv) At `σ` they differ **exactly** on the generative triples, and their difference **is** the
associator — so what a composing reading cannot report is precisely the generated content, in both
directions.
(v) The shipped scopes agree: generation is the terminal coupling's alone, and it sits at
`limitOnly` while the interior positions read `finiteExact`.
(vi) Independently: a width read off a composite's order composes under **no** binary operation, so
it is not a reading of the composite at all. -/
theorem exact_reading_cannot_carry_generation :
    (∀ {A M : Type} [Semigroup M] (m : A → A → A) (read : A → M),
      (∀ x y, read (m x y) = read x * read y) → ∀ x y z : A,
        read (m (m x y) z) = read (m x (m y z))) ∧
    (∀ x ∈ units, ∀ y ∈ units, ∀ z ∈ units,
      leftShape mul x y z = rightShape mul x y z) ∧
    (∀ i j k : Fin 7,
      (leftShape (· * ·) (chan i) (chan j) (chan k)
        ≠ rightShape (· * ·) (chan i) (chan j) (chan k)) ↔ Generates i j k) ∧
    (∀ x y z : OO, leftShape (· * ·) x y z - rightShape (· * ·) x y z = assoc x y z) ∧
    (∀ c : Coupling,
      RET.Convergence.OnlyTheCascadeGenerates.Generative c ↔ c = Coupling.integration) ∧
    (scopeAtPosition Position.integration ≠ scopeAtPosition Position.granular) ∧
    (¬ ∃ op : ℝ → ℝ → ℝ, ∀ x ∈ units, ∀ y ∈ units,
      (1 : ℝ) / (order (mul x y) : ℝ)
        = op ((1 : ℝ) / (order x : ℝ)) ((1 : ℝ) / (order y : ℝ))) :=
  ⟨fun m read hom x y z => composing_reading_is_blind_to_bracketing m read hom x y z,
   nu_bracketings_agree,
   sigma_bracketings_differ_iff_generates,
   bracketing_gap_is_the_generated_content,
   generation_is_the_cascades,
   generation_is_not_at_the_exact_scope.2.2,
   the_width_does_not_compose⟩

/-! ## Axiom footprint -/

#print axioms composing_reading_is_blind_to_bracketing
#print axioms exact_reading_identifies_the_bracketings
#print axioms the_two_bracketings_share_a_fibre
#print axioms nu_has_one_bracketing
#print axioms at_nu_nothing_is_identified
#print axioms at_sigma_the_exact_reading_is_lossy
#print axioms what_is_identified_is_the_associator
#print axioms the_exact_reading_loses_exactly_the_generative_triples
#print axioms generation_is_the_cascades
#print axioms generation_is_not_at_the_exact_scope
#print axioms the_two_products
#print axioms a_composing_order_reading_identifies_two_and_four
#print axioms the_width_does_not_compose
#print axioms the_signed_width_does_not_compose_either
#print axioms exact_reading_cannot_carry_generation

end RET.Neuro.ExactReadingCannotCarryGeneration
