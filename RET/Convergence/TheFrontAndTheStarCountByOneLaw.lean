/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheFrontAndTheStarCountByOneLaw — on any carrier with a closure `ρ`, a fixed-point-free crossing `σ`
  and a third closure `τ`, four times `ρ`'s orbits less `σ`'s plus `τ`'s is the shortfall from four of
  `ρ`'s orbits plus that of `τ`'s, and the law does not tell `ρ` from `τ`; with orbits of four under `ρ`
  it gives the charge of `τ` as four times the count, so a front counting two carries eight; with
  orbits of three under `ρ` the corners are even, the charge of `τ` is eight less the corners, even and
  at most six, so no star counting two carries a front's eight; on an even carrier a closure's odd
  orbits are even in number; and a relabelling of the carrier keeps every count and every charge

## §1 — the charge

The **charge** of a closure is the sum over its orbits of each orbit's shortfall from four
(`charge`). It is four times the orbits less the carrier (`charge_eq`).

## §2 — one law

With the crossing's orbits half the carrier, `4·(cyc ρ − cyc σ + cyc τ) = charge ρ + charge τ`
(`one_law`), and exchanging `ρ` and `τ` leaves both sides unchanged (`the_law_is_symmetric`).

## §3 — the front

With every orbit of `ρ` of four, `charge ρ = 0` and `charge τ = 4·(cyc ρ − cyc σ + cyc τ)`
(`front_charge`); counting two, the charge is eight (`front_counting_two_carries_eight`).

## §4 — the star

With every orbit of `ρ` of three, `charge ρ = cyc ρ` and `charge τ + cyc ρ = 4·(count)`
(`star_charge`); the corners are even (`corners_are_even`); counting two on a nonempty carrier, the
corners are at least two and `charge τ = 8 − cyc ρ`, even and at most six
(`star_counting_two_charge`).

## §5 — no star carries a front's charge

A star counting two carries strictly less charge than a front counting two
(`no_star_carries_a_fronts_charge`).

## §6 — odd orbits come in pairs

On a carrier of even size the orbits of odd size of any closure are even in number
(`odd_orbits_are_even_in_number`); so at a star and on a front (`odd_orbits_at_a_star`,
`odd_orbits_on_a_front`).

## §7 — relabelling

Conjugating a closure by a relabelling of the carrier keeps its orbits and its charge
(`cyc_conj`, `charge_conj`), so the count and the charges of a triple are kept (`relabelling_keeps_all`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheStarsCountingIdentity
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.TheFrontAndTheStarCountByOneLaw

open Equiv Equiv.Perm
open RET.Convergence.TheExchangesThatConnectMustReturn
  (cyc part parts mem_part sameCycle_equivalence)
open RET.Convergence.TheStarsCountingIdentity (sum_card_parts)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ## §1 — the charge -/

/-- The **charge** of a closure: each orbit's shortfall from four, summed over its orbits. -/
def charge (f : Perm X) : ℤ :=
  ∑ P ∈ Finset.univ.image (part (SameCycle f)), (4 - (P.card : ℤ))

/-- **F — the charge is four times the orbits less the carrier.** -/
theorem charge_eq (f : Perm X) : charge f = 4 * (cyc f : ℤ) - Fintype.card X := by
  unfold charge
  have hsum := sum_card_parts (sameCycle_equivalence f)
  have hcast : (∑ P ∈ Finset.univ.image (part (SameCycle f)), (P.card : ℤ)) =
      (Fintype.card X : ℤ) := by exact_mod_cast hsum
  have hE : (Finset.univ.image (part (SameCycle f))).card = cyc f := rfl
  rw [Finset.sum_sub_distrib, Finset.sum_const, hE, nsmul_eq_mul, hcast]
  ring

/-! ## §2 — one law -/

/-- **F — ONE LAW.** With the crossing's orbits half the carrier, four times the count is the charge of
`ρ` plus the charge of `τ`. -/
theorem one_law (ρ σ τ : Perm X) (hσ : Fintype.card X = 2 * cyc σ) :
    4 * ((cyc ρ : ℤ) - cyc σ + cyc τ) = charge ρ + charge τ := by
  have h : (Fintype.card X : ℤ) = 2 * (cyc σ : ℤ) := by exact_mod_cast hσ
  rw [charge_eq, charge_eq, h]
  ring

/-- **F — the law does not tell `ρ` from `τ`.** -/
theorem the_law_is_symmetric (ρ σ τ : Perm X) :
    (4 * ((cyc ρ : ℤ) - cyc σ + cyc τ) = 4 * ((cyc τ : ℤ) - cyc σ + cyc ρ)) ∧
    charge ρ + charge τ = charge τ + charge ρ :=
  ⟨by ring, add_comm _ _⟩

/-! ## §3 — the front: orbits of four under `ρ` -/

/-- **F — THE FRONT'S CHARGE.** With every orbit of `ρ` of four, `ρ` carries no charge and `τ` carries
four times the count. -/
theorem front_charge (ρ σ τ : Perm X) (hρ : Fintype.card X = 4 * cyc ρ)
    (hσ : Fintype.card X = 2 * cyc σ) :
    charge ρ = 0 ∧ charge τ = 4 * ((cyc ρ : ℤ) - cyc σ + cyc τ) := by
  have h0 : charge ρ = 0 := by
    rw [charge_eq]
    have : (Fintype.card X : ℤ) = 4 * (cyc ρ : ℤ) := by exact_mod_cast hρ
    rw [this]; ring
  refine ⟨h0, ?_⟩
  have := one_law ρ σ τ hσ
  rw [h0, zero_add] at this
  exact this.symm

/-- **F — A FRONT COUNTING TWO CARRIES EIGHT.** -/
theorem front_counting_two_carries_eight (ρ σ τ : Perm X) (hρ : Fintype.card X = 4 * cyc ρ)
    (hσ : Fintype.card X = 2 * cyc σ) (h2 : (cyc ρ : ℤ) - cyc σ + cyc τ = 2) :
    charge τ = 8 := by
  rw [(front_charge ρ σ τ hρ hσ).2, h2]; norm_num

/-! ## §4 — the star: orbits of three under `ρ` -/

/-- **F — THE STAR'S CHARGE.** With every orbit of `ρ` of three, `ρ` carries one per orbit, and the
charge of `τ` together with the corners is four times the count. -/
theorem star_charge (ρ σ τ : Perm X) (hρ : Fintype.card X = 3 * cyc ρ)
    (hσ : Fintype.card X = 2 * cyc σ) :
    charge ρ = cyc ρ ∧ charge τ + cyc ρ = 4 * ((cyc ρ : ℤ) - cyc σ + cyc τ) := by
  have h1 : charge ρ = cyc ρ := by
    rw [charge_eq]
    have : (Fintype.card X : ℤ) = 3 * (cyc ρ : ℤ) := by exact_mod_cast hρ
    rw [this]; ring
  refine ⟨h1, ?_⟩
  have := one_law ρ σ τ hσ
  rw [h1] at this
  linarith

/-- **F — THE CORNERS ARE EVEN.** Three per corner and two per crossing on one carrier make the corners
even. -/
theorem corners_are_even (ρ σ : Perm X) (hρ : Fintype.card X = 3 * cyc ρ)
    (hσ : Fintype.card X = 2 * cyc σ) : Even (cyc ρ) := by
  rw [Nat.even_iff]; omega

/-- **F — A STAR COUNTING TWO.** On a nonempty carrier, with orbits of three under `ρ`: the corners are
at least two, the charge of `τ` is eight less the corners, it is even, and it is at most six. -/
theorem star_counting_two_charge [Nonempty X] (ρ σ τ : Perm X) (hρ : Fintype.card X = 3 * cyc ρ)
    (hσ : Fintype.card X = 2 * cyc σ) (h2 : (cyc ρ : ℤ) - cyc σ + cyc τ = 2) :
    2 ≤ cyc ρ ∧ charge τ = 8 - cyc ρ ∧ Even (charge τ) ∧ charge τ ≤ 6 := by
  have hpos : 0 < Fintype.card X := Fintype.card_pos
  have hev : (cyc ρ) % 2 = 0 := Nat.even_iff.mp (corners_are_even ρ σ hρ hσ)
  have hC : 2 ≤ cyc ρ := by omega
  have hch : charge τ = 8 - cyc ρ := by
    have := (star_charge ρ σ τ hρ hσ).2
    rw [h2] at this
    linarith
  refine ⟨hC, hch, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := corners_are_even ρ σ hρ hσ
    refine ⟨4 - (k : ℤ), ?_⟩
    rw [hch, hk]; push_cast; ring
  · rw [hch]
    have : (2 : ℤ) ≤ cyc ρ := by exact_mod_cast hC
    linarith

/-! ## §5 — no star carries a front's charge -/

/-- **F — NO STAR CARRIES A FRONT'S CHARGE.** A star counting two, on a nonempty carrier, carries
strictly less charge than a front counting two. -/
theorem no_star_carries_a_fronts_charge {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty X]
    (ρ σ τ : Perm X) (hρ : Fintype.card X = 3 * cyc ρ) (hσ : Fintype.card X = 2 * cyc σ)
    (h2 : (cyc ρ : ℤ) - cyc σ + cyc τ = 2)
    (ρ' σ' τ' : Perm Y) (hρ' : Fintype.card Y = 4 * cyc ρ') (hσ' : Fintype.card Y = 2 * cyc σ')
    (h2' : (cyc ρ' : ℤ) - cyc σ' + cyc τ' = 2) :
    charge τ < charge τ' := by
  rw [front_counting_two_carries_eight ρ' σ' τ' hρ' hσ' h2']
  have := (star_counting_two_charge ρ σ τ hρ hσ h2).2.2.2
  linarith

/-! ## §6 — odd orbits come in pairs -/

/-- **F — ON AN EVEN CARRIER THE ODD ORBITS ARE EVEN IN NUMBER**, for every closure. -/
theorem odd_orbits_are_even_in_number (f : Perm X) (h : Even (Fintype.card X)) :
    Even ((Finset.univ.image (part (SameCycle f))).filter (fun P => Odd P.card)).card := by
  set S := Finset.univ.image (part (SameCycle f)) with hS
  have hsum : ∑ P ∈ S, P.card = Fintype.card X := sum_card_parts (sameCycle_equivalence f)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun P => Odd P.card)] at hsum
  have hev : Even (∑ P ∈ S.filter (fun P => ¬ Odd P.card), P.card) := by
    apply Finset.sum_induction _ Even
    · intro a b ha hb; exact ha.add hb
    · exact ⟨0, rfl⟩
    · intro P hP; exact Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hP).2
  have hodd : ∑ P ∈ S.filter (fun P => Odd P.card), P.card =
      ∑ P ∈ S.filter (fun P => Odd P.card), (2 * (P.card / 2) + 1) := by
    refine Finset.sum_congr rfl (fun P hP => ?_)
    have := Nat.odd_iff.mp (Finset.mem_filter.mp hP).2
    omega
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one] at hodd
  obtain ⟨a, ha⟩ := hev
  obtain ⟨b, hb⟩ := h
  rw [Nat.even_iff]
  omega

/-- **F — AT A STAR THE ODD PASSAGE ORBITS ARE EVEN IN NUMBER.** -/
theorem odd_orbits_at_a_star (ρ σ τ : Perm X) (hρ : Fintype.card X = 3 * cyc ρ)
    (hσ : Fintype.card X = 2 * cyc σ) :
    Even ((Finset.univ.image (part (SameCycle τ))).filter (fun P => Odd P.card)).card :=
  odd_orbits_are_even_in_number τ ⟨cyc σ, by omega⟩

/-- **F — ON A FRONT THE ODD ORBITS ARE EVEN IN NUMBER.** -/
theorem odd_orbits_on_a_front (ρ σ τ : Perm X) (hρ : Fintype.card X = 4 * cyc ρ) :
    Even ((Finset.univ.image (part (SameCycle τ))).filter (fun P => Odd P.card)).card :=
  odd_orbits_are_even_in_number τ ⟨2 * cyc ρ, by omega⟩

/-! ## §7 — relabelling -/

/-- **F — a relation pulled back along a relabelling has as many parts.** -/
theorem parts_comap {r r' : X → X → Prop} [DecidableRel r] [DecidableRel r'] (g : Perm X)
    (hg : ∀ x y, r' x y ↔ r (g x) (g y)) : parts r' = parts r := by
  unfold parts
  have hpart : ∀ x, part r' x = (part r (g x)).image g.symm := by
    intro x; ext y
    rw [mem_part, hg, Finset.mem_image]
    constructor
    · intro h; exact ⟨g y, mem_part.mpr h, by simp⟩
    · rintro ⟨z, hz, rfl⟩; simpa using mem_part.mp hz
  have himg : Finset.univ.image (part r') =
      (Finset.univ.image (part r)).image (fun P => P.image g.symm) := by
    ext P
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨part r (g x), ⟨g x, rfl⟩, (hpart x).symm⟩
    · rintro ⟨Q, ⟨z, rfl⟩, rfl⟩
      exact ⟨g.symm z, by rw [hpart, Equiv.apply_symm_apply]⟩
  rw [himg, Finset.card_image_of_injective _ (Finset.image_injective g.symm.injective)]

/-- **F — A RELABELLING KEEPS THE ORBITS.** -/
theorem cyc_conj (g f : Perm X) : cyc (g * f * g⁻¹) = cyc f := by
  unfold cyc
  apply parts_comap g⁻¹
  intro x y
  exact Equiv.Perm.sameCycle_conj

/-- **F — A RELABELLING KEEPS THE CHARGE.** -/
theorem charge_conj (g f : Perm X) : charge (g * f * g⁻¹) = charge f := by
  rw [charge_eq, charge_eq, cyc_conj]

/-- **F — A RELABELLING KEEPS THE COUNT AND THE CHARGES OF A TRIPLE.** -/
theorem relabelling_keeps_all (g ρ σ τ : Perm X) :
    ((cyc (g * ρ * g⁻¹) : ℤ) - cyc (g * σ * g⁻¹) + cyc (g * τ * g⁻¹) =
      (cyc ρ : ℤ) - cyc σ + cyc τ) ∧
    charge (g * ρ * g⁻¹) = charge ρ ∧ charge (g * τ * g⁻¹) = charge τ := by
  refine ⟨by rw [cyc_conj, cyc_conj, cyc_conj], charge_conj g ρ, charge_conj g τ⟩

/-! ## §8 — capstone -/

/-- **F (capstone) — the front and the star count by one law.**

(i) With the crossing's orbits half the carrier, `4·(cyc ρ − cyc σ + cyc τ) = charge ρ + charge τ`, and
the law does not tell `ρ` from `τ`.
(ii) With orbits of four under `ρ`, a triple counting two gives `τ` the charge eight.
(iii) With orbits of three under `ρ` on a nonempty carrier, counting two: the corners are even and at
least two, and the charge of `τ` is eight less the corners, even, and at most six.
(iv) So such a star carries strictly less charge than a front counting two.
(v) On an even carrier the odd orbits of any closure are even in number.
(vi) A relabelling of the carrier keeps the count and the charges. -/
theorem the_front_and_the_star_count_by_one_law :
    (∀ (ρ σ τ : Perm X), Fintype.card X = 2 * cyc σ →
      4 * ((cyc ρ : ℤ) - cyc σ + cyc τ) = charge ρ + charge τ) ∧
    (∀ (ρ σ τ : Perm X), Fintype.card X = 4 * cyc ρ → Fintype.card X = 2 * cyc σ →
      (cyc ρ : ℤ) - cyc σ + cyc τ = 2 → charge τ = 8) ∧
    (∀ [Nonempty X] (ρ σ τ : Perm X), Fintype.card X = 3 * cyc ρ → Fintype.card X = 2 * cyc σ →
      (cyc ρ : ℤ) - cyc σ + cyc τ = 2 →
      2 ≤ cyc ρ ∧ charge τ = 8 - cyc ρ ∧ Even (charge τ) ∧ charge τ ≤ 6) ∧
    (∀ f : Perm X, Even (Fintype.card X) →
      Even ((Finset.univ.image (part (SameCycle f))).filter (fun P => Odd P.card)).card) ∧
    (∀ g ρ σ τ : Perm X,
      ((cyc (g * ρ * g⁻¹) : ℤ) - cyc (g * σ * g⁻¹) + cyc (g * τ * g⁻¹) =
        (cyc ρ : ℤ) - cyc σ + cyc τ) ∧
      charge (g * ρ * g⁻¹) = charge ρ ∧ charge (g * τ * g⁻¹) = charge τ) :=
  ⟨fun ρ σ τ hσ => one_law ρ σ τ hσ,
   fun ρ σ τ hρ hσ h2 => front_counting_two_carries_eight ρ σ τ hρ hσ h2,
   fun ρ σ τ hρ hσ h2 => star_counting_two_charge ρ σ τ hρ hσ h2,
   fun f h => odd_orbits_are_even_in_number f h,
   fun g ρ σ τ => relabelling_keeps_all g ρ σ τ⟩

/-! ## Axiom footprint -/

#print axioms charge_eq
#print axioms one_law
#print axioms the_law_is_symmetric
#print axioms front_charge
#print axioms front_counting_two_carries_eight
#print axioms star_charge
#print axioms corners_are_even
#print axioms star_counting_two_charge
#print axioms no_star_carries_a_fronts_charge
#print axioms odd_orbits_are_even_in_number
#print axioms odd_orbits_at_a_star
#print axioms odd_orbits_on_a_front
#print axioms parts_comap
#print axioms cyc_conj
#print axioms charge_conj
#print axioms relabelling_keeps_all
#print axioms the_front_and_the_star_count_by_one_law

end RET.Convergence.TheFrontAndTheStarCountByOneLaw
