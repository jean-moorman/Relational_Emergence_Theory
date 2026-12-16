/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheHurwitzUnitsSplitOverTheAspect — the 24 Hurwitz units are the eight Lipschitz units times a
  three-element cyclic complement, every unit factoring uniquely; the aspect restricted to the
  complement is a bijection onto its three values; while over the rotation action the same group
  admits no section

`ArborCarriesOnlyTheAspect` ships the aspect `x ↦ (a·b·c·d) mod 3` as a homomorphism from the 24
units onto `ℤ/3` with kernel exactly the eight Lipschitz units (`aspect_hom`, `aspect_kernel`,
`aspect_surjective`). This module shows that this quotient **splits**.

## The complement

`omega` is the unit `(−1 + i + j + k)/2`, written `⟨−1, 1, 1, 1⟩` in the doubled coordinates of
`BinaryTetrahedralUnits`. It has order 3 and non-zero aspect (`omega_mem_order`). Its powers
`omegaPow 0 = 1`, `omegaPow 1 = omega`, `omegaPow 2 = omega·omega` form a subgroup — the powers
multiply by adding exponents mod 3 (`omegaPow_mul`) — which meets the Lipschitz units only in `1`
(`complement_meets_kernel_trivially`). Its three elements carry three distinct aspects, one each
(`aspect_section`), with `aspect (omegaPow n) = 2n mod 3` (`aspect_omegaPow`).

## Unique factorisation

Every unit is `l · omegaPow n` for exactly one Lipschitz unit `l` and one `n : Fin 3`
(`unique_factorisation`): existence and uniqueness are each decided over the finite lists, and then
assembled into `∃!` over `HQ × Fin 3`. With the complement meeting the kernel trivially, this is the
statement that `units` is the product of the normal subgroup `lipschitz` and the subgroup
`{omegaPow n}`. Conjugation by `omega` carries `i ↦ k`, `j ↦ i`, `k ↦ j`
(`omega_conjugates_the_coordinate_units`), so the complement acts on the kernel by cycling its three
coordinate units.

## The kernel

The Lipschitz units have centre exactly `{1, −1}` (`lipschitz_centre`), and every other Lipschitz unit
has order 4 and squares to `−1` (`lipschitz_quarter_turns`).

## Split over the aspect, non-split over the rotation action

`TheCoverMapIsConjugation.the_extension_is_non_split` shows every unit lying over an order-2 rotation
of the four body-diagonal axes has order 4, so the cover `units → rotations` has no section. The
capstone `split_over_aspect_nonsplit_over_rotations` conjoins that with the existence of the order-3
section `omega` of the aspect. The two quotients are different quotients of the same group: one
splits and the other does not.

0-sorry, no `native_decide`.
-/

import RET.Neuro.ArborCarriesOnlyTheAspect
import RET.Neuro.TheCoverMapIsConjugation
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheHurwitzUnitsSplitOverTheAspect

open RET.Neuro.BinaryTetrahedralUnits
open RET.Neuro.TwoTGateWidths (order)
open RET.Neuro.ArborCarriesOnlyTheAspect (aspect aspect_kernel lipschitz_closed)
open RET.Neuro.TheCoverMapIsConjugation (conjAct permOf the_extension_is_non_split)
open RET.Neuro.ModulationIsTheClosingFigureCover (ord)

/-! ## §1 — the complement -/

/-- The unit `(−1 + i + j + k)/2`, in doubled coordinates. -/
def omega : HQ := ⟨-1, 1, 1, 1⟩

/-- The powers `1, omega, omega²`. -/
def omegaPow (n : Fin 3) : HQ :=
  match n.val with
  | 0 => one
  | 1 => omega
  | _ => mul omega omega

/-- **F — `omega` is a unit of order 3 with non-zero aspect.** -/
theorem omega_mem_order : omega ∈ units ∧ order omega = 3 ∧ aspect omega ≠ 0 := by decide

/-- **F — the powers are units.** -/
theorem omegaPow_mem : ∀ n : Fin 3, omegaPow n ∈ units := by decide

/-- **F — the powers multiply by adding exponents mod 3**, so `{omegaPow n}` is a subgroup
isomorphic to `Fin 3` under addition. -/
theorem omegaPow_mul : ∀ m n : Fin 3, mul (omegaPow m) (omegaPow n) = omegaPow (m + n) := by
  decide

/-- **F — the third power closes.** -/
theorem omega_cubed : mul (mul omega omega) omega = one := by decide

/-- **F — the complement meets the Lipschitz units only in `1`.** -/
theorem complement_meets_kernel_trivially :
    ∀ n : Fin 3, omegaPow n ∈ lipschitz ↔ n = 0 := by decide

/-- **F — the aspect on the complement is `2n mod 3`.** -/
theorem aspect_omegaPow : ∀ n : Fin 3, aspect (omegaPow n) = (2 * (n.val : ℤ)) % 3 := by decide

/-- **F — the three powers carry three distinct aspects, one each.** The aspect restricted to the
complement is injective, and every value `0, 1, 2` is attained on it. -/
theorem aspect_section :
    (∀ m n : Fin 3, aspect (omegaPow m) = aspect (omegaPow n) → m = n) ∧
    (∀ r ∈ ([0, 1, 2] : List ℤ), ∃ n : Fin 3, aspect (omegaPow n) = r) := by decide

/-! ## §2 — unique factorisation -/

/-- **F — every unit is a Lipschitz unit times a power of `omega`.** -/
theorem factorisation_exists :
    ∀ x ∈ units, ∃ l ∈ lipschitz, ∃ n : Fin 3, x = mul l (omegaPow n) := by decide

/-- **F — and the factors are determined.** -/
theorem factorisation_unique :
    ∀ l ∈ lipschitz, ∀ l' ∈ lipschitz, ∀ n n' : Fin 3,
      mul l (omegaPow n) = mul l' (omegaPow n') → l = l' ∧ n = n' := by decide

/-- **F — UNIQUE FACTORISATION.** Every unit is `l · omegaPow n` for exactly one pair with `l`
Lipschitz. -/
theorem unique_factorisation :
    ∀ x ∈ units, ∃! p : HQ × Fin 3, p.1 ∈ lipschitz ∧ x = mul p.1 (omegaPow p.2) := by
  intro x hx
  obtain ⟨l, hl, n, hn⟩ := factorisation_exists x hx
  refine ⟨(l, n), ⟨hl, hn⟩, ?_⟩
  rintro ⟨l', n'⟩ ⟨hl', hn'⟩
  obtain ⟨h1, h2⟩ := factorisation_unique l hl l' hl' n n' (hn.symm.trans hn')
  simp only [h1, h2]

/-- **F — the factorisation reads the aspect off the exponent.** The Lipschitz factor carries
aspect `0`, so the unit's aspect is the complement's. -/
theorem aspect_of_factorisation :
    ∀ l ∈ lipschitz, ∀ n : Fin 3, aspect (mul l (omegaPow n)) = aspect (omegaPow n) := by decide

/-- **F — conjugation by `omega` cycles the three coordinate units**: `i ↦ k`, `j ↦ i`,
`k ↦ j`. -/
theorem omega_conjugates_the_coordinate_units :
    conjAct omega iU = kU ∧ conjAct omega jU = iU ∧ conjAct omega kU = jU := by decide

/-- **F — and it keeps the Lipschitz units among themselves.** -/
theorem omega_normalises_lipschitz : ∀ x ∈ lipschitz, conjAct omega x ∈ lipschitz := by decide

/-! ## §3 — the kernel -/

/-- **F — the centre of the Lipschitz units is `{1, −1}`.** -/
theorem lipschitz_centre :
    ∀ z ∈ lipschitz, (∀ x ∈ lipschitz, mul z x = mul x z) ↔ (z = one ∨ z = negOne) := by decide

/-- **F — every other Lipschitz unit has order 4 and squares to `−1`.** -/
theorem lipschitz_quarter_turns :
    ∀ x ∈ lipschitz, x ≠ one → x ≠ negOne → order x = 4 ∧ mul x x = negOne := by decide

/-! ## §4 — split over the aspect, non-split over the rotation action -/

/-- **F — the aspect splits and the rotation cover does not.** There is a unit of order 3 with
non-zero aspect whose powers meet the kernel only in `1` and factor every unit uniquely; and every
unit lying over an order-2 rotation has order 4. -/
theorem split_over_aspect_nonsplit_over_rotations :
    (omega ∈ units ∧ order omega = 3 ∧ aspect omega ≠ 0) ∧
    (∀ n : Fin 3, omegaPow n ∈ lipschitz ↔ n = 0) ∧
    (∀ x ∈ units, ∃! p : HQ × Fin 3, p.1 ∈ lipschitz ∧ x = mul p.1 (omegaPow p.2)) ∧
    (∀ q ∈ units, ord (permOf q) = 2 → order q = 4) :=
  ⟨omega_mem_order, complement_meets_kernel_trivially, unique_factorisation,
   the_extension_is_non_split⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — the Hurwitz units split over the aspect.**

(i) `omega` is a unit of order 3 with non-zero aspect; its powers form a subgroup indexed by `Fin 3`
under addition, meeting the Lipschitz units only in `1`.
(ii) The three powers carry the three aspects, one each.
(iii) Every unit factors uniquely as a Lipschitz unit times a power of `omega`, and conjugation by
`omega` cycles `i, j, k`.
(iv) The Lipschitz units have centre `{1, −1}`, and each of the other six has order 4 and squares to
`−1`.
(v) Every unit over an order-2 rotation has order 4. -/
theorem the_hurwitz_units_split_over_the_aspect :
    (omega ∈ units ∧ order omega = 3 ∧ aspect omega ≠ 0) ∧
    (∀ m n : Fin 3, mul (omegaPow m) (omegaPow n) = omegaPow (m + n)) ∧
    (∀ n : Fin 3, omegaPow n ∈ lipschitz ↔ n = 0) ∧
    (∀ m n : Fin 3, aspect (omegaPow m) = aspect (omegaPow n) → m = n) ∧
    (∀ x ∈ units, ∃! p : HQ × Fin 3, p.1 ∈ lipschitz ∧ x = mul p.1 (omegaPow p.2)) ∧
    (conjAct omega iU = kU ∧ conjAct omega jU = iU ∧ conjAct omega kU = jU) ∧
    (∀ z ∈ lipschitz, (∀ x ∈ lipschitz, mul z x = mul x z) ↔ (z = one ∨ z = negOne)) ∧
    (∀ x ∈ lipschitz, x ≠ one → x ≠ negOne → order x = 4 ∧ mul x x = negOne) ∧
    (∀ q ∈ units, ord (permOf q) = 2 → order q = 4) :=
  ⟨omega_mem_order, omegaPow_mul, complement_meets_kernel_trivially, aspect_section.1,
   unique_factorisation, omega_conjugates_the_coordinate_units, lipschitz_centre,
   lipschitz_quarter_turns, the_extension_is_non_split⟩

/-! ## Axiom footprint -/

#print axioms omega_mem_order
#print axioms omegaPow_mem
#print axioms omegaPow_mul
#print axioms omega_cubed
#print axioms complement_meets_kernel_trivially
#print axioms aspect_omegaPow
#print axioms aspect_section
#print axioms factorisation_exists
#print axioms factorisation_unique
#print axioms unique_factorisation
#print axioms aspect_of_factorisation
#print axioms omega_conjugates_the_coordinate_units
#print axioms omega_normalises_lipschitz
#print axioms lipschitz_centre
#print axioms lipschitz_quarter_turns
#print axioms split_over_aspect_nonsplit_over_rotations
#print axioms the_hurwitz_units_split_over_the_aspect

end RET.Convergence.TheHurwitzUnitsSplitOverTheAspect
