/-
Copyright (c) 2026 RET program. GPL-3.0.

# RankOneAutomorphismIsAnIntegerUnit — lattice-preservation gives the integer coefficient and
  invertibility makes it a unit, so the integer-unit hypothesis of `TheGenuinePairHasAContractingMember`
  is derived rather than presented; and it is the rank-2 determinant argument one rung down

## The presentation this closes

`TheGenuinePairHasAContractingMember` states its integer-unit facts for `(a : ℤ) (ha : IsUnit a)` —
the automorphism of the bare phase circle *already presented* as an integer unit. That presentation is
the classical `Aut(T¹) = GL₁(ℤ)`, which `RankOneCarriesNoRate` cites rather than derives.

It need not. `ArenaIsTheTwoRegisterLattice` already derives the corresponding fact one rank up —
`lattice_preserving_is_integral`, where integrality is *read off* the map's carrying quanta to quanta
rather than assumed of it, and `invertible_over_the_lattice_forces_det_unit`, where invertibility over
`ℤ` forces a unit determinant. This module runs both at rank one.

## The two steps

* **Integrality.** A rank-one lattice is `ℤ · g`. A map carrying lattice points to lattice points
  sends the generator to a lattice point, so `f g = a · g` for some **integer** `a`
  (`lattice_preserving_is_integral₁`). Nothing integral is assumed of the map; the coefficient is what
  a map between quanta has.
* **Unit.** If an additive `f'` inverts `f` at the generator and is itself lattice-preserving with
  coefficient `b`, then `ℤ`-linearity gives `(a·b) · g = g`, and `g ≠ 0` cancels to `a·b = 1` — so
  `IsUnit a` (`invertible_lattice_map_has_unit_coefficient`). This is
  `invertible_over_the_lattice_forces_det_unit`'s mechanism with the determinant replaced by the
  coefficient itself, which at rank one is the same number.

`the_rank_one_hypothesis_is_derived` then supplies the integer-unit hypothesis, and
`rank_one_lattice_automorphism_collapses_its_pair` runs `int_unit_has_no_genuine_binary` with the unit
derived: an invertible lattice-preserving map of a rank-one lattice carries no genuine radial binary.

## It is the actual deck, not an abstract lattice

At `g = 1` the lattice is the phase circle's own deck — `PhaseCircleUniversalCover.deckLattice` is
`AddSubgroup.zmultiples (1 : ℝ)`, and `deck_membership_is_lattice_point` identifies its members with
the rank-one lattice points used above. So the derivation is about the bare phase circle, not about a lattice
chosen to resemble it.

## What is proved

F (0-sorry, no `native_decide`): that the generator is a lattice point; that a lattice-preserving map
has an integer coefficient at the generator; that an invertible pair of additive lattice-preserving
maps forces that coefficient to be a unit; that the deck's members are exactly the rank-one lattice
points at `g = 1`; that the derived unit discharges the integer-unit hypothesis; and the
rank-2 determinant statement re-exported beside its rank-1 counterpart.

**Not claimed:** the full classical `Aut(Tⁿ) = GL_n(ℤ)` for every `n`. What is derived is the rank-one
case, by the same route the shipped rank-2 case uses.
-/

import RET.Convergence.TheGenuinePairHasAContractingMember
import RET.Convergence.PhaseCircleUniversalCover
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.RankOneAutomorphismIsAnIntegerUnit

open RET.Convergence.RadialBinaryCollapseIsTheTraceBoundary (GenuinelyTwo)
open RET.Convergence.ArenaIsTheTwoRegisterLattice (invertible_over_the_lattice_forces_det_unit)

/-! ## §1 — the rank-one lattice, and integrality from preservation -/

/-- A **rank-one lattice point**: an integer multiple of the single generator. -/
def IsLatticePoint₁ (g z : ℝ) : Prop := ∃ n : ℤ, z = (n : ℝ) * g

/-- **F — the generator is a lattice point.** -/
theorem generator_is_lattice_point (g : ℝ) : IsLatticePoint₁ g g :=
  ⟨1, by push_cast; ring⟩

theorem zero_is_lattice_point (g : ℝ) : IsLatticePoint₁ g 0 :=
  ⟨0, by push_cast; ring⟩

/-- **F — INTEGRALITY FROM PRESERVATION.** A map carrying lattice points to lattice points sends the
generator to an **integer** multiple of it. Nothing integral is assumed of the map — the coefficient
is what a map between quanta has, which is `ArenaIsTheTwoRegisterLattice`'s move at rank one. -/
theorem lattice_preserving_is_integral₁ (g : ℝ) (f : ℝ → ℝ)
    (hpres : ∀ z, IsLatticePoint₁ g z → IsLatticePoint₁ g (f z)) :
    ∃ a : ℤ, f g = (a : ℝ) * g :=
  hpres g (generator_is_lattice_point g)

/-! ## §2 — invertibility makes the coefficient a UNIT -/

/-- **F — INVERTIBILITY OVER THE LATTICE FORCES A UNIT COEFFICIENT.** If an additive `f'` inverts `f`
at the generator, and both act on it by integer coefficients, then `ℤ`-linearity gives
`(a·b)·g = g`; a nonzero generator cancels, so `a·b = 1` and `a` is a unit.

At rank one the coefficient *is* the determinant, so this is
`invertible_over_the_lattice_forces_det_unit` one rung down — same mechanism, `ℤ`'s units. -/
theorem invertible_lattice_map_has_unit_coefficient (g : ℝ) (hg : g ≠ 0)
    (f f' : ℝ →+ ℝ) (a b : ℤ)
    (hf : f g = (a : ℝ) * g) (hf' : f' g = (b : ℝ) * g)
    (hinv : f' (f g) = g) : IsUnit a := by
  have hz : (a : ℝ) * g = (a : ℤ) • g := by rw [zsmul_eq_mul]
  have hstep : f' (f g) = (a : ℝ) * ((b : ℝ) * g) := by
    rw [hf, hz, map_zsmul, hf', zsmul_eq_mul]
  rw [hstep] at hinv
  have hprod : (a : ℝ) * (b : ℝ) = 1 := by
    have h0 : ((a : ℝ) * (b : ℝ) - 1) * g = 0 := by linear_combination hinv
    rcases mul_eq_zero.mp h0 with h | h
    · linarith
    · exact absurd h hg
  have hab : a * b = 1 := by exact_mod_cast hprod
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hab with ⟨h1, -⟩ | ⟨h1, -⟩ <;> subst h1 <;>
    exact Int.isUnit_iff.mpr (by norm_num)

/-- **F (assembled) — THE RANK-ONE HYPOTHESIS IS DERIVED.** An invertible, lattice-preserving,
additive map of a rank-one lattice has a unit integer coefficient at the generator. -/
theorem the_rank_one_hypothesis_is_derived (g : ℝ) (hg : g ≠ 0) (f f' : ℝ →+ ℝ)
    (hpres : ∀ z, IsLatticePoint₁ g z → IsLatticePoint₁ g (f z))
    (hpres' : ∀ z, IsLatticePoint₁ g z → IsLatticePoint₁ g (f' z))
    (hinv : f' (f g) = g) : ∃ a : ℤ, f g = (a : ℝ) * g ∧ IsUnit a := by
  obtain ⟨a, ha⟩ := lattice_preserving_is_integral₁ g (fun z => f z) hpres
  obtain ⟨b, hb⟩ := lattice_preserving_is_integral₁ g (fun z => f' z) hpres'
  exact ⟨a, ha, invertible_lattice_map_has_unit_coefficient g hg f f' a b ha hb hinv⟩

/-! ## §3 — so the integer-unit conclusion runs with the unit derived -/

/-- **F — A RANK-ONE LATTICE AUTOMORPHISM CARRIES NO GENUINE RADIAL BINARY**, with no `IsUnit`
assumed: `int_unit_has_no_genuine_binary`, entered through the derivation rather than through the
classical `Aut(T¹) = GL₁(ℤ)` citation. -/
theorem rank_one_lattice_automorphism_collapses_its_pair (g : ℝ) (hg : g ≠ 0) (f f' : ℝ →+ ℝ)
    (hpres : ∀ z, IsLatticePoint₁ g z → IsLatticePoint₁ g (f z))
    (hpres' : ∀ z, IsLatticePoint₁ g z → IsLatticePoint₁ g (f' z))
    (hinv : f' (f g) = g) :
    ∃ a : ℤ, f g = (a : ℝ) * g ∧ ¬ GenuinelyTwo ((a : ℝ)) := by
  obtain ⟨a, ha, hunit⟩ := the_rank_one_hypothesis_is_derived g hg f f' hpres hpres' hinv
  exact ⟨a, ha,
    RET.Convergence.TheGenuinePairHasAContractingMember.int_unit_has_no_genuine_binary a hunit⟩

/-! ## §4 — the lattice is the phase circle's own deck -/

/-- **F — the deck's members ARE the rank-one lattice points at `g = 1`.** So the derivation is about
the bare phase circle, not about a lattice chosen to resemble it. -/
theorem deck_membership_is_lattice_point (z : ℝ) :
    z ∈ RET.Convergence.PhaseCircleUniversalCover.deckLattice ↔ IsLatticePoint₁ 1 z := by
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [← hn, zsmul_eq_mul]⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [hn, zsmul_eq_mul]⟩

/-! ## §5 — the two ranks, side by side -/

/-- **F (re-exported) — the rank-2 statement**: invertibility over the lattice forces a unit
determinant. Beside §2's rank-1 statement, where the coefficient itself is the determinant, this is
one mechanism at two ranks — `ℤ`'s units against an invertible map. -/
theorem the_rank_two_counterpart (M N : Matrix (Fin 2) (Fin 2) ℤ) (h : M * N = 1) :
    M.det = 1 ∨ M.det = -1 :=
  invertible_over_the_lattice_forces_det_unit M N h

/-! ## §6 — capstone -/

/-- **F (capstone) — the rank-one unit is derived, not presented.**

(i) A rank-one lattice is `ℤ · g`, and a map carrying lattice points to lattice points sends the
generator to an integer multiple — integrality read off the map's action on quanta, not assumed.
(ii) An additive inverse at the generator forces the coefficient to be a **unit**, by `ℤ`-linearity
and cancellation of a nonzero generator. At rank one the coefficient is the determinant, so this is
the shipped rank-2 argument one rung down.
(iii) Hence the integer-unit hypothesis is discharged, and its conclusion — a rank-one automorphism
carries no genuine radial binary — runs without the classical `Aut(T¹) = GL₁(ℤ)` citation.
(iv) And the lattice in question is the phase circle's own deck, at `g = 1`. -/
theorem rank_one_automorphism_is_an_integer_unit :
    (∀ g : ℝ, IsLatticePoint₁ g g) ∧
    (∀ (g : ℝ) (f : ℝ → ℝ), (∀ z, IsLatticePoint₁ g z → IsLatticePoint₁ g (f z)) →
      ∃ a : ℤ, f g = (a : ℝ) * g) ∧
    (∀ (g : ℝ), g ≠ 0 → ∀ (f f' : ℝ →+ ℝ) (a b : ℤ), f g = (a : ℝ) * g → f' g = (b : ℝ) * g →
      f' (f g) = g → IsUnit a) ∧
    (∀ (g : ℝ), g ≠ 0 → ∀ f f' : ℝ →+ ℝ,
      (∀ z, IsLatticePoint₁ g z → IsLatticePoint₁ g (f z)) →
      (∀ z, IsLatticePoint₁ g z → IsLatticePoint₁ g (f' z)) →
      f' (f g) = g → ∃ a : ℤ, f g = (a : ℝ) * g ∧ ¬ GenuinelyTwo ((a : ℝ))) ∧
    (∀ z : ℝ, z ∈ RET.Convergence.PhaseCircleUniversalCover.deckLattice ↔ IsLatticePoint₁ 1 z) ∧
    (∀ M N : Matrix (Fin 2) (Fin 2) ℤ, M * N = 1 → M.det = 1 ∨ M.det = -1) :=
  ⟨generator_is_lattice_point,
   fun g f hpres => lattice_preserving_is_integral₁ g f hpres,
   fun g hg f f' a b hf hf' hinv =>
     invertible_lattice_map_has_unit_coefficient g hg f f' a b hf hf' hinv,
   fun g hg f f' hp hp' hinv =>
     rank_one_lattice_automorphism_collapses_its_pair g hg f f' hp hp' hinv,
   deck_membership_is_lattice_point,
   the_rank_two_counterpart⟩

/-! ## Axiom footprint -/

#print axioms generator_is_lattice_point
#print axioms zero_is_lattice_point
#print axioms lattice_preserving_is_integral₁
#print axioms invertible_lattice_map_has_unit_coefficient
#print axioms the_rank_one_hypothesis_is_derived
#print axioms rank_one_lattice_automorphism_collapses_its_pair
#print axioms deck_membership_is_lattice_point
#print axioms the_rank_two_counterpart
#print axioms rank_one_automorphism_is_an_integer_unit

end RET.Convergence.RankOneAutomorphismIsAnIntegerUnit
