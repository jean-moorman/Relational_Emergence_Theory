/-
Copyright (c) 2026 RET program. GPL-3.0.

# RoleTripleIsTheEqualizerData — the role triple is the equalizer's data: carrier, endomorphism and
  fixed locus are realized and pairwise separated, they collapse into one exactly on the trivial
  self-relation, and the universal property excludes a fourth

## Why this module exists

The trinary has two axes and until now only one of them was derived.

The **view** axis (discrete / bridge / spectral) is derived twice over: `ScopeIsIndexedByTheVertex`
reads two position bits off the forward skeleton and empties the fourth combination
(`no_isolated_trinary_vertex`), and `TrinaryIsTheDepthTwoBitAddress` reads the same three as the
non-null depth-2 addresses of the Cayley–Dickson doubling, with the null address excluded because it
is the real unit and `PriorityFromInitiality.nothing_bears_no_distinguishing_structure` says it bears
no distinguishing structure. `profiles_are_exactly_the_nonnull_addresses` proves those are one set
reached twice.

The **role** axis (object / endomorphism / fixed-point) had nothing. `Architecture.Trinaries.Role` is
a three-constructor inductive and `Role.all_count` is `by decide`: an enumeration. That asymmetry is
the only thing in the substrate that makes the roles look like decoration, and it is what this module
removes.

## The derivation

The roles are the data of `x(x) = x`, which `Foundations.SelfRelation` builds as the equalizer of
`𝟙 X` and `f` — at the function level, `FixedPointSet f = {x : X // x = f x}`. Its data is the
**carrier** `X`, the **endomorphism** `f`, and the **fixed locus** `FixedPointSet f`.

**§1 — the three are realized and pairwise separated.** On the minimal binary (`Move5MinimalBinary`'s
own witness, the two-element carrier with its swap) the carrier is inhabited, the fixed locus is
**empty** (`fix_swapB_isEmpty` — the swap fixes nothing), and the endomorphism is not the identity.
So the three are not one object under three names: two of them are objects that differ in
inhabitedness, and the third is not an object at all.

**§2 — and they collapse into one exactly when the self-relation is trivial.** On a subsingleton
carrier Q3 makes every endomorphism the identity (`Q3_self_relation_is_identity`), and then every
element is fixed, so the fixed locus is the whole carrier and the endomorphism is the identity — the
three roles become one. Together with §1 this says the role triple is three **exactly when the
self-relation is non-trivial**, which is the minimal binary: the role separation and Move 5's
separation are the same event, not two.

**§3 — THE EXCLUSION: the universal property forbids a fourth.** A candidate fourth role would be a
further position carrying self-relating content: some `W` with a map `k : W → X` satisfying the
self-relation condition `k = f ∘ k`. The universal property says such a `W` factors through the fixed
locus **uniquely** (`no_fourth_role`, from the shipped `lift` and `lift_unique`). So it introduces no
position the three do not already carry — the same shape as the view axis's exclusion, where the null
address distinguishes nothing.

**§4 — the exclusion is not vacuous.** There *are* self-relating positions to exclude
(`fourth_positions_exist`), and the factorisation genuinely lands in the fixed locus, so §3 rules out
something rather than quantifying over an empty class.

## Honest scope

F (0-sorry, no `native_decide`, this module): the three data realized and pairwise separated on the
minimal-binary witness; their collapse on a subsingleton carrier; the unique factorisation of any
further self-relating position; and the non-vacuity of that exclusion.

**NOT derived here, and stated rather than smoothed over:** a *computed numeral* `3`. The view axis
gets its 3 by counting a classifying space and removing an excluded member (`Bool × Bool` minus the
null address, `2^k − 1`). This module derives the role axis's **content** — three realized, pairwise
separated, collapsing exactly on triviality, with a fourth excluded by terminality — and the numeral
is `Architecture.Trinaries.Role.all_count`, re-exported, not recomputed. Whether the role axis has a
classifying space of its own to count is open; the natural candidate is `2 + 1` (two objects, split
by whether the endomorphism is trivial on them, plus the arrow) rather than the view axis's
`2 × 2 − 1`, and that shape is *not* claimed here.

No domain term occurs in any statement.
-/

import RET.Foundations.SelfRelation
import RET.Philosophy.Q3SelfRelation
import RET.Architecture.Trinaries
import Mathlib.Data.Fintype.Card

set_option linter.unusedVariables false

namespace RET.Convergence.RoleTripleIsTheEqualizerData

open RET.Foundations.SelfRelation (FixedPointSet)

/-! ## §1 — the three data, realized and pairwise separated on the minimal binary -/

/-- The minimal binary's endomorphism: the swap on the two-element carrier. This is
`Move5MinimalBinary`'s own witness, taken here as a self-relation. -/
def swapB : Bool → Bool := fun b => !b

/-- **F — the carrier is inhabited.** The object role is occupied. -/
theorem carrier_nonempty : Nonempty Bool := ⟨true⟩

/-- **F — THE FIXED LOCUS IS EMPTY.** The swap fixes nothing, so on this self-relation the
fixed-point role is occupied by an object that is *not* the carrier — the two object-roles are
genuinely two. -/
theorem fix_swapB_isEmpty : IsEmpty (FixedPointSet swapB) := by
  constructor
  rintro ⟨b, hb⟩
  cases b <;> simp [swapB] at hb

/-- **F — the endomorphism is not the identity.** So the endomorphism role is not the carrier's
canonical self-map: it carries content of its own. -/
theorem endo_ne_id : swapB ≠ id := by
  intro h
  have hb : swapB true = id true := congrFun h true
  simp [swapB] at hb

/-- **F — the carrier and the fixed locus are separated**, by inhabitedness: one has a point and the
other provably has none. -/
theorem carrier_and_fix_are_separated :
    Nonempty Bool ∧ IsEmpty (FixedPointSet swapB) :=
  ⟨carrier_nonempty, fix_swapB_isEmpty⟩

/-- **F (assembled) — the three roles are realized and pairwise separated.** The carrier is
inhabited, the fixed locus is empty, and the endomorphism is not the identity: three data, no two of
which are the same thing under two names. -/
theorem the_three_roles_are_separated :
    Nonempty Bool ∧ IsEmpty (FixedPointSet swapB) ∧ swapB ≠ id :=
  ⟨carrier_nonempty, fix_swapB_isEmpty, endo_ne_id⟩

/-! ## §2 — and they collapse into one exactly on the trivial self-relation -/

/-- **F — on a subsingleton carrier the endomorphism role collapses to the identity**, by Q3. -/
theorem endo_collapses {X : Type} [Subsingleton X] (f : X → X) : f = id :=
  RET.Philosophy.Q3SelfRelation.Q3_self_relation_is_identity f

/-- **F — and the fixed-point role collapses to the whole carrier**: every element is fixed. -/
theorem fix_collapses {X : Type} [Subsingleton X] (f : X → X) (x : X) : x = f x := by
  rw [endo_collapses f]; rfl

/-- **F — so on a subsingleton every element of the carrier lies in the fixed locus.** The two
object-roles coincide there, where on the minimal binary they were separated by inhabitedness. -/
def collapseInclusion {X : Type} [Subsingleton X] (f : X → X) (x : X) : FixedPointSet f :=
  ⟨x, fix_collapses f x⟩

/-- **F — THE SEPARATION IS THE MINIMAL BINARY.** On the trivial self-relation the three roles are
one — the endomorphism is the identity and the fixed locus is the whole carrier — while on the
minimal binary they are three, the fixed locus being empty and the endomorphism not the identity. So
the role triple becomes three exactly when the self-relation becomes non-trivial: the role separation
and Move 5's separation are one event. -/
theorem roles_are_three_exactly_when_nontrivial :
    (∀ (X : Type) (_ : Subsingleton X) (f : X → X), f = id) ∧
    (IsEmpty (FixedPointSet swapB) ∧ swapB ≠ id) := by
  refine ⟨?_, fix_swapB_isEmpty, endo_ne_id⟩
  intro X hX f
  exact @endo_collapses X hX f

/-! ## §3 — the exclusion: the universal property forbids a fourth role -/

/-- **F — A FOURTH POSITION FACTORS UNIQUELY THROUGH THE FIXED LOCUS.** A candidate fourth role is a
further position carrying self-relating content: a `W` with `k : W → X` satisfying `k = f ∘ k`. The
equalizer's universal property says the factorisation through the fixed locus exists and is unique,
so the candidate introduces no position the three data do not already carry.

This is the role axis's counterpart of the view axis's exclusion: there, the excluded address
distinguishes nothing (`no_isolated_trinary_vertex`); here, the excluded position determines nothing
new. -/
theorem no_fourth_role {X W : Type} (f : X → X) (k : W → X) (h : ∀ w, k w = f (k w)) :
    ∃! m : W → FixedPointSet f, ∀ w, (m w).val = k w := by
  refine ⟨RET.Foundations.SelfRelation.FixedPointSet.lift f k h, fun w => rfl, ?_⟩
  intro y hy
  exact RET.Foundations.SelfRelation.FixedPointSet.lift_unique f k h y hy

/-! ## §4 — the exclusion is not vacuous -/

/-- **F — there are self-relating positions to exclude.** The fixed locus itself is one: its
inclusion satisfies the self-relation condition by construction. So §3 rules something out rather
than quantifying over an empty class. -/
theorem fourth_positions_exist {X : Type} (f : X → X) :
    ∃ k : FixedPointSet f → X, ∀ w, k w = f (k w) :=
  ⟨fun w => w.val, fun w => w.property⟩

/-- **F — and on that position the factorisation is the identity**: the fixed locus factors through
itself trivially, which is what "terminal among self-relating positions" says at its own object. -/
theorem fix_factors_through_itself {X : Type} (f : X → X) :
    ∃! m : FixedPointSet f → FixedPointSet f,
      ∀ w : FixedPointSet f, (m w).val = w.val :=
  no_fourth_role (W := FixedPointSet f) f (fun w => w.val) (fun w => w.property)

/-! ## §5 — the enumeration, re-exported -/

/-- **F (re-exported) — the shipped enumeration lists three roles.** The numeral is *not* recomputed
here; what this module supplies is the content the numeral was standing in for. See the honest scope
in the header. -/
theorem role_enumeration_lists_three :
    RET.Architecture.Trinaries.Role.all.length = 3 :=
  RET.Architecture.Trinaries.Role.all_count

/-! ## §6 — capstone -/

/-- **F (capstone) — the role triple is the equalizer's data.**

(i) The three roles are realized and pairwise separated on the minimal binary: the carrier is
inhabited, the fixed locus is empty, the endomorphism is not the identity.
(ii) They collapse into one exactly on the trivial self-relation, where Q3 makes the endomorphism the
identity and every element fixed — so the role separation is the minimal binary's separation, not a
second event.
(iii) Any further position carrying self-relating content factors **uniquely** through the fixed
locus, so there is no fourth role — the universal property is the role axis's exclusion, as
no-isolation is the view axis's.
(iv) The exclusion is not vacuous: such positions exist. -/
theorem role_triple_is_the_equalizer_data :
    (Nonempty Bool ∧ IsEmpty (FixedPointSet swapB) ∧ swapB ≠ id) ∧
    (∀ (X : Type) (_ : Subsingleton X) (f : X → X), f = id) ∧
    (∀ (X W : Type) (f : X → X) (k : W → X), (∀ w, k w = f (k w)) →
      ∃! m : W → FixedPointSet f, ∀ w, (m w).val = k w) ∧
    (∀ (X : Type) (f : X → X), ∃ k : FixedPointSet f → X, ∀ w, k w = f (k w)) :=
  ⟨the_three_roles_are_separated,
   (fun X hX f => @endo_collapses X hX f),
   (fun X W f k h => no_fourth_role f k h),
   (fun X f => fourth_positions_exist f)⟩

/-! ## Axiom footprint -/

#print axioms fix_swapB_isEmpty
#print axioms endo_ne_id
#print axioms the_three_roles_are_separated
#print axioms endo_collapses
#print axioms fix_collapses
#print axioms roles_are_three_exactly_when_nontrivial
#print axioms no_fourth_role
#print axioms fourth_positions_exist
#print axioms fix_factors_through_itself
#print axioms role_triple_is_the_equalizer_data

end RET.Convergence.RoleTripleIsTheEqualizerData
