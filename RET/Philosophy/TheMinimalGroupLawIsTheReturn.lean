/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Philosophy.TheMinimalGroupLawIsTheReturn — the group law on the minimal binary is not chosen:
  three of its four cells are the identity law and the fourth is the return closing, because the only
  idempotent in a group is the identity; so the isomorphism to `ℤ/2` is constructed rather than cited

## What was cited and is now built

`Move5MinimalGroup.two_element_group_iso_zmod_two` — the group-uniqueness step of Move 5 — was
discharged by Mathlib's `mulEquivOfPrimeCardEq`: *any two groups of prime cardinality are
isomorphic*. That is the classification of groups of prime order, and it carries Lagrange, cyclicity
and primality with it. None of that is needed at two, and none of it is RET's.

At two the multiplication table has four cells and every one of them is forced:

  * `1·1 = 1`, `1·τ = τ`, `τ·1 = τ` — the identity law, three cells, no content;
  * `τ·τ = ?` — the only cell with a choice in it, and the choice is empty.

**Why the fourth cell has no choice.** `τ·τ` is an element of the carrier, so it is `1` or `τ`. If it
were `τ`, then `τ` would be idempotent — and the only idempotent in a group is the identity
(`idempotent_is_identity`, one cancellation), contradicting `τ ≠ 1`. So `τ·τ = 1`
(`the_return_closes`).

That is the return, at the group level: **the non-identity mode composed with itself comes back to
the identity.** It is the same fact the substrate carries everywhere else about non-trivial modes —
that they are not idempotent, so a mode which is its own composite is no mode at all — and here it is
what completes the table.

## The table, and that nothing in it was selected

With the fourth cell forced, the whole law is determined by the carrier:

  > **`the_product_returns_iff_the_factors_agree`** — `a · b = 1 ↔ a = b`.

Every element is its own inverse (`every_mode_is_its_own_inverse`), and when two elements differ one
of them is the identity, so their product is the other (`distinct_product`). No cell of the table was
written down; each is a consequence.

## So the isomorphism is constructed

`theIso` builds `G ≃* Multiplicative (ZMod 2)` outright — the map sending the identity to `0` and the
one other mode to `1`, whose multiplicativity is the forced table read four ways, and whose
bijectivity is injectivity plus the equal degree. `group_uniqueness_at_two` replaces the cited
theorem, from the table rather than from the classification.

## And the target matters, so the uniqueness is stated on RET's own object (§6b)

The construction targets RET's own object: the minimal binary group is the permutation group of the
minimal binary, whose non-identity element is Move 5's mode-swap. `theIsoToPerm` builds
`G ≃* Equiv.Perm MinimalBinary` from the forced table, and `any_two_order_two_groups_are_isomorphic`
— what `mulEquivOfPrimeCardEq` supplied at `p = 2` — is routed through it.

**What writing a `ZMod` numeral costs, measured.** `(1 : ZMod 2)` elaborates through `ZMod.instField`,
which wants `Fact (Nat.Prime 2)`, so a map defined by `ZMod` numerals carries primality in its
dependency closure. The group structure itself does not: `Multiplicative (ZMod 2)`'s unit, its
multiplication and equality against its unit are all clean. *(An earlier note here said the numerals
were not the cause, on the strength of a test whose "numeral-free" case still contained a `+ 1`. That
was wrong, and it is what made the first version of `theIso` carry `Nat.Prime`.)* So the `ZMod`
presentation is reached by composition instead, and no numeral is written anywhere in this module.

## And the forced cell is Move 5's own involution

The permutation group of the minimal binary has two elements, and its non-identity element is Move
5's mode-swap — `swapPerm` is *built from* `MinimalBinary.swap_involutive`, not matched to it. The
fourth cell delivered by the forced table at that group, `swapPerm * swapPerm = 1`, is therefore the
same statement as the involutivity the swap was constructed with
(`the_forced_cell_is_move5s_involution`). The group-level return and Move 5's mode-swap are one fact.

## What is proved (0-sorry, no `native_decide`)

That the only idempotent in a group is the identity; that a two-element carrier is the identity and
exactly one other mode; that the fourth cell is forced and the return closes; the complete table —
the product returns exactly when the factors agree, every mode is its own inverse, and distinct
factors multiply to the non-identity one; the constructed isomorphism onto the minimal binary's own permutation group and the uniqueness of
the order-two group it gives; the `ZMod` presentation reached by composition; and that the forced
cell at that group is Move 5's involutivity.

No domain term occurs in any statement.
-/

import RET.Philosophy.Move5MinimalBinary
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Philosophy.TheMinimalGroupLawIsTheReturn

open RET.Philosophy.Move5MinimalBinary (MinimalBinary)

universe u v

/-! ## §1 — the only idempotent in a group is the identity -/

/-- **F — A MODE THAT IS ITS OWN COMPOSITE IS THE IDENTITY.** One cancellation: `a·a = a` is
`a·a = a·1`. This is the whole content of the fourth cell's forcing, and it is the group-level form
of what the substrate says of every non-trivial mode — that it is not idempotent. -/
theorem idempotent_is_identity {G : Type u} [Group G] {a : G} (h : a * a = a) : a = 1 := by
  have h2 : a * a = a * 1 := by rw [mul_one]; exact h
  exact mul_left_cancel h2

/-- **F — so a non-identity mode is not idempotent.** The contrapositive, stated because it is the
form the table's forcing uses. -/
theorem non_identity_is_not_idempotent {G : Type u} [Group G] {a : G} (ha : a ≠ 1) : a * a ≠ a :=
  fun h => ha (idempotent_is_identity h)

/-! ## §2 — a two-element carrier is the identity and exactly one other mode -/

variable {G : Type u} [Group G] [Fintype G]

/-- **F — there is another mode.** -/
theorem exists_the_other_mode (h : Fintype.card G = 2) : ∃ τ : G, τ ≠ 1 := by
  haveI : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact exists_ne 1

/-- **F — and there is no third.** Every element is the identity or that one other mode: the carrier
is exactly the two, so the table has exactly four cells. -/
theorem eq_one_or_eq_the_other (h : Fintype.card G = 2) {τ : G} (hτ : τ ≠ 1) (g : G) :
    g = 1 ∨ g = τ := by
  classical
  have hcard : ({1, τ} : Finset G).card = 2 := Finset.card_pair (Ne.symm hτ)
  have huniv : ({1, τ} : Finset G) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hcard, h])
  have hg : g ∈ ({1, τ} : Finset G) := huniv ▸ Finset.mem_univ g
  simpa using hg

/-- **F — the other mode is unique.** Two non-identity elements are equal, so "the other mode" names
one thing. -/
theorem the_other_mode_is_unique (h : Fintype.card G = 2) {a b : G} (ha : a ≠ 1) (hb : b ≠ 1) :
    a = b := by
  obtain ⟨τ, hτ⟩ := exists_the_other_mode h
  rcases eq_one_or_eq_the_other h hτ a with rfl | rfl
  · exact absurd rfl ha
  · rcases eq_one_or_eq_the_other h hτ b with rfl | rfl
    · exact absurd rfl hb
    · rfl

/-! ## §3 — three cells by the identity law, and the fourth by the return -/

omit [Fintype G] in
/-- **F — the three cells with no content.** The identity law fixes them; nothing here is a choice. -/
theorem the_three_identity_cells (a : G) : (1 : G) * 1 = 1 ∧ (1 : G) * a = a ∧ a * 1 = a :=
  ⟨one_mul 1, one_mul a, mul_one a⟩

/-- **F — THE FOURTH CELL: THE RETURN CLOSES.** The one cell with a choice in it has none. `τ·τ` is
an element of the carrier, so it is `1` or `τ`; were it `τ` the mode would be idempotent, and the
only idempotent is the identity. So the non-identity mode composed with itself comes back to the
identity. -/
theorem the_return_closes (h : Fintype.card G = 2) {τ : G} (hτ : τ ≠ 1) : τ * τ = 1 := by
  rcases eq_one_or_eq_the_other h hτ (τ * τ) with hc | hc
  · exact hc
  · exact absurd (idempotent_is_identity hc) hτ

/-- **F — and the alternative is refuted, not merely unchosen.** A carrier on which the non-identity
mode were idempotent would have that mode be the identity — so the second reading of the fourth cell
does not describe a group at all. -/
theorem the_other_reading_is_refuted (h : Fintype.card G = 2) {τ : G} (hτ : τ ≠ 1) :
    τ * τ ≠ τ :=
  non_identity_is_not_idempotent hτ

/-! ## §4 — the table, complete -/

/-- **F — every mode is its own inverse.** The return closes at each of the two, the identity
trivially and the other by §3. -/
theorem every_mode_is_its_own_inverse (h : Fintype.card G = 2) (g : G) : g * g = 1 := by
  by_cases hg : g = 1
  · rw [hg, one_mul]
  · exact the_return_closes h hg

/-- **F — THE TABLE: the product returns to the identity exactly when the factors agree.** This
determines the law without naming a generator: no element is privileged, and the whole table is a
consequence of the carrier having two modes. -/
theorem the_product_returns_iff_the_factors_agree (h : Fintype.card G = 2) (a b : G) :
    a * b = 1 ↔ a = b := by
  constructor
  · intro hab
    have hcancel : a * b = a * a := by rw [hab, every_mode_is_its_own_inverse h a]
    exact (mul_left_cancel hcancel).symm
  · rintro rfl
    exact every_mode_is_its_own_inverse h a

/-- **F — and when the factors differ, one of them is the identity, so the product is the other.**
With the previous theorem this pins every cell. -/
theorem distinct_product (h : Fintype.card G = 2) {a b : G} (hab : a ≠ b) :
    (a = 1 ∧ a * b = b) ∨ (b = 1 ∧ a * b = a) := by
  by_cases ha : a = 1
  · exact Or.inl ⟨ha, by rw [ha, one_mul]⟩
  · by_cases hb : b = 1
    · exact Or.inr ⟨hb, by rw [hb, mul_one]⟩
    · exact absurd (the_other_mode_is_unique h ha hb) hab

/-! ## §5 — the minimal binary's own permutation group, and its forced cell -/

/-- The permutation of the minimal binary given by Move 5's mode-swap. It is **built from**
`swap_involutive` — the involutivity supplies both inverse laws — so it is not a second object
matched to Move 5's, it is Move 5's. -/
def swapPerm : Equiv.Perm MinimalBinary :=
  ⟨MinimalBinary.swap, MinimalBinary.swap,
   MinimalBinary.swap_involutive, MinimalBinary.swap_involutive⟩

/-- **F — the minimal binary's permutation group has two elements.** -/
theorem perm_card : Fintype.card (Equiv.Perm MinimalBinary) = 2 := by
  rw [Fintype.card_perm]
  decide

/-- **F — and the swap is not the identity there**, by Move 5's own non-triviality. -/
theorem swapPerm_ne_one : swapPerm ≠ 1 := by
  intro hc
  exact MinimalBinary.swap_ne_id (congrArg Equiv.toFun hc)

/-- **F — THE FORCED CELL IS MOVE 5'S INVOLUTIVITY.** At the minimal binary's permutation group the
forced fourth cell says `swapPerm * swapPerm = 1`; and `swapPerm` was constructed from
`swap_involutive`, which says the same thing about the swap directly. The group-level return and Move
5's mode-swap are one fact, reached from the table on one side and from Move 5 on the other. -/
theorem swapPerm_sq : swapPerm * swapPerm = 1 :=
  the_return_closes perm_card swapPerm_ne_one

theorem the_forced_cell_is_move5s_involution :
    swapPerm ≠ 1 ∧
    swapPerm * swapPerm = 1 ∧
    (∀ x : MinimalBinary, MinimalBinary.swap (MinimalBinary.swap x) = x) :=
  ⟨swapPerm_ne_one, swapPerm_sq, MinimalBinary.swap_involutive⟩

/-! ## §6 — so the isomorphism is constructed, onto that group -/

open Classical in
/-- The map to the minimal binary's permutation group: the identity mode to the identity, the one
other mode to Move 5's swap. Its multiplicativity is the forced table read at the four cells. -/
noncomputable def toPerm (h : Fintype.card G = 2) : G →* Equiv.Perm MinimalBinary where
  toFun := fun g => if g = 1 then 1 else swapPerm
  map_one' := by simp
  map_mul' := by
    intro a b
    by_cases ha : a = 1
    · subst ha; simp
    · by_cases hb : b = 1
      · subst hb; simp [ha]
      · have hab : a = b := the_other_mode_is_unique h ha hb
        subst hab
        rw [if_pos (every_mode_is_its_own_inverse h a), if_neg ha]
        exact swapPerm_sq.symm

open Classical in
theorem toPerm_injective (h : Fintype.card G = 2) : Function.Injective (toPerm h) := by
  intro a b hab
  have hv : (if a = 1 then (1 : Equiv.Perm MinimalBinary) else swapPerm)
      = (if b = 1 then (1 : Equiv.Perm MinimalBinary) else swapPerm) := hab
  by_cases ha : a = 1
  · by_cases hb : b = 1
    · rw [ha, hb]
    · rw [if_pos ha, if_neg hb] at hv
      exact absurd hv.symm swapPerm_ne_one
  · by_cases hb : b = 1
    · rw [if_neg ha, if_pos hb] at hv
      exact absurd hv swapPerm_ne_one
    · exact the_other_mode_is_unique h ha hb

/-- **F — THE ISOMORPHISM, CONSTRUCTED.** Not cited from the classification of groups of prime
order: the map is written down, its multiplicativity is the forced table, and its bijectivity is
injectivity together with the equal degree. Its target is Move 5's binary and its non-identity value
is Move 5's swap. -/
noncomputable def theIsoToPerm (h : Fintype.card G = 2) : G ≃* Equiv.Perm MinimalBinary :=
  MulEquiv.ofBijective (toPerm h)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨toPerm_injective h, by rw [h, perm_card]⟩)

/-- **F — GROUP-UNIQUENESS AT TWO.** The replacement for the cited `mulEquivOfPrimeCardEq`: a
two-element group is the minimal binary's permutation group, by the forced table. -/
theorem group_uniqueness_at_two_native (h : Fintype.card G = 2) :
    Nonempty (G ≃* Equiv.Perm MinimalBinary) :=
  ⟨theIsoToPerm h⟩

/-- **F — and hence any two order-two groups are isomorphic**, which is what the cited theorem
supplied at `p = 2`. Reached from the table rather than from the classification, so no primality, no
Lagrange and no cyclicity enters — neither in the argument nor in the target. -/
theorem any_two_order_two_groups_are_isomorphic
    {H : Type v} [Group H] [Fintype H]
    (hG : Fintype.card G = 2) (hH : Fintype.card H = 2) : Nonempty (G ≃* H) :=
  ⟨(theIsoToPerm hG).trans (theIsoToPerm hH).symm⟩

/-! ## §6b — the `ZMod` presentation, reached through it

`Multiplicative (ZMod 2)` is Mathlib's presentation of the two-element group. Reaching it by *writing
a `ZMod` numeral* pulls in `ZMod.instField`, which wants `Fact (Nat.Prime 2)` — that was measured, and
it is the numerals that do it: the group structure itself, including equality against the unit, is
clean. So the presentation change is made without writing one, by composing the construction above
with its own instance at `Multiplicative (ZMod 2)`. -/

theorem card_multiplicative_zmod_two' : Fintype.card (Multiplicative (ZMod 2)) = 2 := rfl

/-- **F — the `ZMod` presentation, with no numeral written.** `G ≃* Perm MinimalBinary` composed with
the same construction at `Multiplicative (ZMod 2)`, reversed. -/
noncomputable def theIso (h : Fintype.card G = 2) : G ≃* Multiplicative (ZMod 2) :=
  (theIsoToPerm h).trans (theIsoToPerm card_multiplicative_zmod_two').symm

theorem group_uniqueness_at_two (h : Fintype.card G = 2) :
    Nonempty (G ≃* Multiplicative (ZMod 2)) :=
  ⟨theIso h⟩

/-- **F — so the minimal binary's permutation group is `ℤ/2`**, by the constructed isomorphism. -/
theorem perm_of_the_minimal_binary_is_z2 :
    Nonempty (Equiv.Perm MinimalBinary ≃* Multiplicative (ZMod 2)) :=
  group_uniqueness_at_two perm_card

/-! ## §7 — capstone -/

/-- **F (capstone) — the group law on the minimal binary is the return.**

(i) The only idempotent in a group is the identity — one cancellation — so a non-identity mode is not
idempotent.
(ii) A two-element carrier is the identity and exactly one other mode, and there is no third; so the
table has four cells, three of which are the identity law.
(iii) The fourth is forced: `τ·τ` lies in the carrier and cannot be `τ`, so **the return closes**,
`τ·τ = 1`. The alternative is refuted rather than left unchosen.
(iv) The table is then complete without naming a generator: the product returns to the identity
exactly when the factors agree, every mode is its own inverse, and distinct factors multiply to the
non-identity one.
(v) So the isomorphism to `Multiplicative (ZMod 2)` is **constructed**, and with it the uniqueness of
the order-two group — the content the classification of groups of prime order was cited for, with no
primality, Lagrange or cyclicity.
(vi) At the minimal binary's own permutation group the forced cell is Move 5's involutivity, which is
what `swapPerm` was built from. -/
theorem the_minimal_group_law_is_the_return :
    (∀ (K : Type u) (_ : Group K) (a : K), a * a = a → a = 1) ∧
    (∀ (K : Type u) (_ : Group K) (_ : Fintype K), Fintype.card K = 2 →
      ∃ τ : K, τ ≠ 1) ∧
    (Fintype.card G = 2 → ∀ τ : G, τ ≠ 1 → τ * τ = 1 ∧ τ * τ ≠ τ) ∧
    (Fintype.card G = 2 → ∀ a b : G, a * b = 1 ↔ a = b) ∧
    (Fintype.card G = 2 → Nonempty (G ≃* Multiplicative (ZMod 2))) ∧
    (swapPerm ≠ 1 ∧ swapPerm * swapPerm = 1) :=
  ⟨fun K _ a h => idempotent_is_identity h,
   fun K _ _ h => exists_the_other_mode h,
   fun h τ hτ => ⟨the_return_closes h hτ, the_other_reading_is_refuted h hτ⟩,
   fun h a b => the_product_returns_iff_the_factors_agree h a b,
   fun h => group_uniqueness_at_two h,
   ⟨swapPerm_ne_one, the_return_closes perm_card swapPerm_ne_one⟩⟩

/-! ## Axiom footprint -/

#print axioms idempotent_is_identity
#print axioms non_identity_is_not_idempotent
#print axioms exists_the_other_mode
#print axioms eq_one_or_eq_the_other
#print axioms the_other_mode_is_unique
#print axioms the_three_identity_cells
#print axioms the_return_closes
#print axioms the_other_reading_is_refuted
#print axioms every_mode_is_its_own_inverse
#print axioms the_product_returns_iff_the_factors_agree
#print axioms distinct_product
#print axioms theIso
#print axioms group_uniqueness_at_two
#print axioms swapPerm
#print axioms perm_card
#print axioms swapPerm_ne_one
#print axioms the_forced_cell_is_move5s_involution
#print axioms perm_of_the_minimal_binary_is_z2
#print axioms swapPerm_sq
#print axioms toPerm
#print axioms toPerm_injective
#print axioms theIsoToPerm
#print axioms group_uniqueness_at_two_native
#print axioms any_two_order_two_groups_are_isomorphic
#print axioms the_minimal_group_law_is_the_return

end RET.Philosophy.TheMinimalGroupLawIsTheReturn
