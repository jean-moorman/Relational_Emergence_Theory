/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheRadialPairIsTheMinimalBinary — the determinant-one radial pair, labelled by Move 5's carrier: its
  own exchange is `MinimalBinary.swap` on the labels, at every `λ` including the collapsed one; the
  labels separate exactly when the pair is genuinely two; and the labels host no second binary

## The labelled pair

A pair is its two members together with the two-element index distinguishing them; the index here is
Move 5's carrier (`pairAt`, `false ↦ λ⁻¹`, `true ↦ λ`). The labelled object is the determinant-one
pair (`pairAt_product`), and `pairExchange 1` is its own exchange (`the_exchange_swaps_the_pair`,
from `MutualForcingNoSelfMediation.pairExchange_swaps`), which is inversion
(`RadialBinaryCollapseIsTheTraceBoundary.exchange_is_inversion`).

## The exchange on the labels is the swap — at every `λ`

  > **`the_exchange_is_move5s_swap`** — `pairExchange 1 (pairAt λ b) = pairAt λ (MinimalBinary.swap b)`

an identity of maps, with no hypothesis on `λ`. Because it holds at every `λ`, it holds at the collapsed
point `λ = 1` as well, where the labelling is constant (`pairAt_one_is_constant`) and not injective
(`pairAt_not_injective_at_the_collapsed_point`). So the intertwining does not distinguish a genuine pair
from a collapsed one (`the_transport_does_not_carry_the_identification`).

## Separation is `GenuinelyTwo`

The labels carry different members (`pairAt_separates_iff`), the labelling is injective
(`pairAt_injective_iff`), and the exchange is non-trivial (`exchange_nontrivial_iff`), each exactly when
`GenuinelyTwo λ`. Move 5's `move5_lower_bound`, fed `MinimalBinary.swap`, bounds the label carrier
below by two (`move5_forces_the_mode_carrier`). Any two injective two-valued classifications of the
labels differ by a constant (`no_second_binary_on_the_modes`), so the labels host one binary.

The labelling of the pair by the legs — the return leg's member is the contracting one — is pinned in
`TheContractingMemberIsTheReturn`. A collapsed `λ` is an involution and so is not the ladder's step
(`TheGenuinePairHasAContractingMember.rank_one_cannot_realise_the_ladder`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.RadialBinaryCollapseIsTheTraceBoundary
import RET.Convergence.MinimalBinaryIsTheOrientationCharacter
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheRadialPairIsTheMinimalBinary

open RET.Convergence.RadialBinaryCollapseIsTheTraceBoundary
  (GenuinelyTwo exchange_is_inversion pair_product_is_one)
open RET.Convergence.MutualForcingNoSelfMediation
  (pairExchange pairExchange_swaps pairExchange_fixed_iff)
open RET.Philosophy.Move5MinimalBinary
  (MinimalBinary move5_lower_bound)

/-! ## §1 — the pair, indexed by Move 5's own carrier -/

/-- The determinant-one radial pair, **labelled**. A pair is its two members together with the
two-element index that distinguishes them, and the index taken here is Move 5's own carrier. The two
labels are exchanged by the swap and neither is privileged; the labelling of the pair by the legs,
where the return leg's member is the contracting one, is pinned in `TheContractingMemberIsTheReturn`. -/
noncomputable def pairAt (lam : ℝ) : MinimalBinary → ℝ
  | false => lam⁻¹
  | true => lam

theorem pairAt_false (lam : ℝ) : pairAt lam false = lam⁻¹ := rfl

theorem pairAt_true (lam : ℝ) : pairAt lam true = lam := rfl

/-- **F — the labelled pair's product is the forced orientation-preserving one.** So the object being
labelled is the determinant-one pair and not an arbitrary two-element subset of `ℝ`. -/
theorem pairAt_product (lam : ℝ) (h : lam ≠ 0) :
    pairAt lam false * pairAt lam true = 1 :=
  inv_mul_cancel₀ h

/-- **F (re-exported) — and `pairExchange` genuinely swaps that pair**, which is what makes it the
pair's own exchange rather than a map selected to act on it. -/
theorem the_exchange_swaps_the_pair (lam : ℝ) (h : lam ≠ 0) :
    pairExchange (lam * lam⁻¹) lam = lam⁻¹ :=
  pairExchange_swaps h

/-! ## §2 — THE INTERTWINING: the pair's exchange IS Move 5's swap -/

/-- **F — the radial pair's own exchange, read on the pair's own labels, is `MinimalBinary.swap`.**
An identity of maps: inversion carries the first member to the second and the second back to the
first, which on the labels is `Bool.not`. No hypothesis on `lam`: inversion is involutive on all of
`ℝ`. -/
theorem the_exchange_is_move5s_swap (lam : ℝ) (b : MinimalBinary) :
    pairExchange 1 (pairAt lam b) = pairAt lam (MinimalBinary.swap b) := by
  cases b
  · show pairExchange 1 lam⁻¹ = lam
    rw [exchange_is_inversion, inv_inv]
  · show pairExchange 1 lam = lam⁻¹
    exact exchange_is_inversion lam

/-! ## §3 — Move 5's own forcing theorem, acting on it -/

/-- **F — `move5_lower_bound`, fed `MinimalBinary.swap`, bounds the labelling carrier below by
two.** -/
theorem move5_forces_the_mode_carrier : 2 ≤ Fintype.card MinimalBinary :=
  move5_lower_bound MinimalBinary MinimalBinary.swap MinimalBinary.swap_ne_id

/-- **F (assembled).** The swap's non-triviality, the carrier bound, and the intertwining of the
pair's exchange with the swap. -/
theorem the_pairs_exchange_is_what_move5_consumes :
    (MinimalBinary.swap ≠ id) ∧
    2 ≤ Fintype.card MinimalBinary ∧
    (∀ (lam : ℝ) (b : MinimalBinary),
      pairExchange 1 (pairAt lam b) = pairAt lam (MinimalBinary.swap b)) :=
  ⟨MinimalBinary.swap_ne_id, move5_forces_the_mode_carrier, the_exchange_is_move5s_swap⟩

/-! ## §4 — the labelling separates exactly when the pair is genuinely two -/

/-- **F — the two labels carry different members exactly when the pair is genuine.** -/
theorem pairAt_separates_iff (lam : ℝ) :
    pairAt lam false ≠ pairAt lam true ↔ GenuinelyTwo lam := ne_comm

/-- **F — equivalently, the labelling is injective exactly then.** A collapsed pair labels one
member twice, which is a two-valued classification that classifies nothing. -/
theorem pairAt_injective_iff (lam : ℝ) :
    Function.Injective (pairAt lam) ↔ GenuinelyTwo lam := by
  constructor
  · intro hinj hc
    exact (by decide : (false : Bool) ≠ true) (hinj hc.symm)
  · intro hg a b hab
    cases a <;> cases b
    · rfl
    · exact absurd hab.symm hg
    · exact absurd hab hg
    · rfl

/-- **F — and the exchange is non-trivial exactly then.** The pair's exchange fails to be the
identity precisely when the pair is genuinely two. -/
theorem exchange_nontrivial_iff (lam : ℝ) :
    (∃ b : MinimalBinary, pairExchange 1 (pairAt lam b) ≠ pairAt lam b) ↔ GenuinelyTwo lam := by
  constructor
  · rintro ⟨b, hb⟩ hc
    apply hb
    rw [the_exchange_is_move5s_swap]
    cases b
    · show pairAt lam true = pairAt lam false
      exact hc
    · show pairAt lam false = pairAt lam true
      exact hc.symm
  · intro hg
    refine ⟨false, ?_⟩
    rw [the_exchange_is_move5s_swap]
    show pairAt lam true ≠ pairAt lam false
    exact hg

/-! ## §5 — the transport at the collapsed point -/

/-- **F — at the collapsed point the labelling is CONSTANT.** `pairAt 1` carries both labels to `1`:
there is no pair there at all. -/
theorem pairAt_one_is_constant (b : MinimalBinary) : pairAt 1 b = 1 := by
  cases b
  · show (1 : ℝ)⁻¹ = 1
    exact inv_one
  · rfl

/-- **F — and the labelling is not injective there.** -/
theorem pairAt_not_injective_at_the_collapsed_point : ¬ Function.Injective (pairAt 1) := by
  rw [pairAt_injective_iff]
  intro h
  exact h inv_one.symm

/-- **F — and the transport still holds there.** `the_exchange_is_move5s_swap` at the collapsed point:
the transport does not distinguish a genuine pair from a collapsed one. -/
theorem the_intertwining_holds_at_the_collapsed_point (b : MinimalBinary) :
    pairExchange 1 (pairAt 1 b) = pairAt 1 (MinimalBinary.swap b) :=
  the_exchange_is_move5s_swap 1 b

/-- **F (assembled).** At `lam = 1` the labelling is constant and not injective, and the transport
holds. -/
theorem the_transport_does_not_carry_the_identification :
    (∀ b : MinimalBinary, pairAt 1 b = 1) ∧
    (¬ Function.Injective (pairAt 1)) ∧
    (∀ b : MinimalBinary,
      pairExchange 1 (pairAt 1 b) = pairAt 1 (MinimalBinary.swap b)) :=
  ⟨pairAt_one_is_constant, pairAt_not_injective_at_the_collapsed_point,
   the_intertwining_holds_at_the_collapsed_point⟩

/-! ## §6 — and there is no second binary for it to have been instead -/

/-- **F (re-exported) — any two injective two-valued classifications of the labels differ by a
constant.** So they induce one partition: the labelling carrier hosts one binary, not a family. A
shared characterisation would leave two objects; this removes the second. -/
theorem no_second_binary_on_the_modes (f g : MinimalBinary → ZMod 2)
    (hf : Function.Injective f) (hg : Function.Injective g) (b : MinimalBinary) :
    f b - g b = f false - g false :=
  RET.Convergence.MinimalBinaryIsTheOrientationCharacter.no_second_binary f g hf hg b

/-- **F (re-exported) — so agreement at one label forces agreement everywhere.** -/
theorem classifications_agree (f g : MinimalBinary → ZMod 2)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (h0 : f false = g false) : f = g :=
  RET.Convergence.MinimalBinaryIsTheOrientationCharacter.classifications_agree f g hf hg h0

/-! ## §7 — capstone -/

/-- **F (capstone) — the labelled radial pair.**

(i) A pair is its members together with the two-element index distinguishing them; the index taken is
Move 5's own carrier, and the labelled object is the determinant-one pair (product `1`) with
`pairExchange` its shipped exchange.
(ii) **That exchange, read on those labels, IS `MinimalBinary.swap`** — an identity of maps, computed,
with no hypothesis on `lam`. Nothing is compared and no bijection is exhibited.
(iii) Move 5's `move5_lower_bound`, applied to that swap, bounds the labelling carrier below by two.
(iv) The labelling separates, and the exchange is non-trivial, exactly when the pair is genuinely
two.
(v) And no second binary exists on the labels — two injective classifications differ by a constant —
so this is one binary, not two that agree.
(vi) The transport of (ii) holds at the collapsed point too (§5), where the labelling is constant
and not injective. -/
theorem the_radial_pair_is_the_minimal_binary :
    (∀ (lam : ℝ) (b : MinimalBinary),
      pairExchange 1 (pairAt lam b) = pairAt lam (MinimalBinary.swap b)) ∧
    (MinimalBinary.swap ≠ id) ∧
    (2 ≤ Fintype.card MinimalBinary) ∧
    (∀ lam : ℝ, lam ≠ 0 → pairAt lam false * pairAt lam true = 1) ∧
    (∀ lam : ℝ, Function.Injective (pairAt lam) ↔ GenuinelyTwo lam) ∧
    (∀ lam : ℝ,
      (∃ b : MinimalBinary, pairExchange 1 (pairAt lam b) ≠ pairAt lam b) ↔ GenuinelyTwo lam) ∧
    (∀ (f g : MinimalBinary → ZMod 2), Function.Injective f → Function.Injective g →
      ∀ b : MinimalBinary, f b - g b = f false - g false) ∧
    ((∀ b : MinimalBinary, pairAt 1 b = 1) ∧ ¬ Function.Injective (pairAt 1) ∧
      (∀ b : MinimalBinary,
        pairExchange 1 (pairAt 1 b) = pairAt 1 (MinimalBinary.swap b))) :=
  ⟨the_exchange_is_move5s_swap,
   MinimalBinary.swap_ne_id,
   move5_forces_the_mode_carrier,
   pairAt_product,
   pairAt_injective_iff,
   exchange_nontrivial_iff,
   (fun f g hf hg b => no_second_binary_on_the_modes f g hf hg b),
   the_transport_does_not_carry_the_identification⟩

/-! ## Axiom footprint -/

#print axioms pairAt_false
#print axioms pairAt_product
#print axioms the_exchange_swaps_the_pair
#print axioms the_exchange_is_move5s_swap
#print axioms move5_forces_the_mode_carrier
#print axioms the_pairs_exchange_is_what_move5_consumes
#print axioms pairAt_separates_iff
#print axioms pairAt_injective_iff
#print axioms exchange_nontrivial_iff
#print axioms no_second_binary_on_the_modes
#print axioms classifications_agree
#print axioms pairAt_one_is_constant
#print axioms pairAt_not_injective_at_the_collapsed_point
#print axioms the_intertwining_holds_at_the_collapsed_point
#print axioms the_transport_does_not_carry_the_identification
#print axioms the_radial_pair_is_the_minimal_binary

end RET.Convergence.TheRadialPairIsTheMinimalBinary
