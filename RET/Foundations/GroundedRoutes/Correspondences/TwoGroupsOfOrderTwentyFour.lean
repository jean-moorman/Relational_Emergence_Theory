/-
Copyright (c) 2026 RET program. GPL-3.0.

# TwoGroupsOfOrderTwentyFour — two groups of order twenty-four and maps between them: the cyclic group
  `Multiplicative (ZMod 24)`, whose Sylow 2- and 3-subgroups are unique, and the Hurwitz unit group
  built in the depth-2 doubling (code-depth: ι = 0, η = 1, ν = 2, σ = 3), whose Sylow 2-subgroup is unique
  and whose Sylow 3-subgroups are four; they are not isomorphic; for each unit `g ≠ 1` with `g³ = 1`
  (such units exist), a map from the cyclic group onto a Sylow 3-subgroup of the units has kernel the
  cyclic group's Sylow 2-subgroup, a map back has kernel the units' Sylow 2-subgroup, and the Hopf map
  reads the first as the rotation of the three positions

## §1 — the cyclic group of order twenty-four

`Cyc := Multiplicative (ZMod 24)`. Every Sylow 2-subgroup has 8 elements and every Sylow 3-subgroup 3
(`cyc_card_sylow_two`, `cyc_card_sylow_three`); being commutative, it has exactly one of each
(`cyc_sylow_two_unique`, `cyc_sylow_three_unique`).

## §2 — the Hurwitz unit group, of the same order

`TheHurwitzUnitsFormAGroupOfTheForcedQuaternions.HurwitzUnit`: 24 elements, its Sylow 2-subgroup unique
and equal to the Lipschitz units, its Sylow 3-subgroups of 3 elements and four of them. The two groups
have the same order and are not isomorphic (`the_two_groups_differ`).

## §3 — the maps between them

For each unit `g ≠ 1` with `g³ = 1` — there are eight (`card_order_three`), `omegaU` among them; the maps
depend on that choice and none is singled out — `cyclicToUnits` sends the generator of `Cyc` to `g`; its kernel has 8
elements and is the unique Sylow 2-subgroup of `Cyc` (`kernel_is_the_cyclic_sylow_two`), its image a Sylow
3-subgroup of the units; the Hopf map reads the image of `x` as plus or minus the position `x.val • shift g`,
`shift g ≠ 0` (`TheHurwitzUnitsFormAGroupOfTheForcedQuaternions.hopf_cyclicToUnits`). `unitsToCyclic` has
kernel the Lipschitz units, the units' Sylow 2-subgroup.

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheHurwitzUnitsFormAGroupOfTheForcedQuaternions

namespace RET.Foundations.GroundedRoutes.Correspondences.TwoGroupsOfOrderTwentyFour

open RET.Convergence.TheHurwitzUnitsFormAGroupOfTheForcedQuaternions

/-! ## §1 — the cyclic group of order twenty-four -/

/-- The cyclic group of order twenty-four, written multiplicatively. -/
abbrev Cyc : Type := Multiplicative (ZMod 24)

theorem card_cyc : Nat.card Cyc = 24 := by
  rw [Nat.card_eq_fintype_card]; rfl

theorem cyc_factorization_two : (Nat.card Cyc).factorization 2 = 3 := by
  rw [card_cyc, show (24 : ℕ) = 2 ^ 3 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.Prime.factorization_pow Nat.prime_two]
  simp [Nat.factorization_eq_zero_of_not_dvd]

theorem cyc_factorization_three : (Nat.card Cyc).factorization 3 = 1 := by
  rw [card_cyc, show (24 : ℕ) = 2 ^ 3 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
    Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
    Nat.Prime.factorization_self Nat.prime_three]
  simp

/-- **F — every Sylow 2-subgroup of the cyclic group has eight elements.** -/
theorem cyc_card_sylow_two (P : Sylow 2 Cyc) : Nat.card P = 8 := by
  rw [Sylow.card_eq_multiplicity, cyc_factorization_two]; norm_num

/-- **F — every Sylow 3-subgroup of the cyclic group has three elements.** -/
theorem cyc_card_sylow_three (P : Sylow 3 Cyc) : Nat.card P = 3 := by
  rw [Sylow.card_eq_multiplicity, cyc_factorization_three]; norm_num

/-- **F — the cyclic group has exactly one Sylow 2-subgroup**: it is commutative, so every subgroup is
normal. -/
theorem cyc_sylow_two_unique (P Q : Sylow 2 Cyc) : P = Q := by
  haveI := Sylow.unique_of_normal P (Subgroup.normal_of_isMulCommutative _)
  exact Subsingleton.elim P Q

/-- **F — and exactly one Sylow 3-subgroup.** -/
theorem cyc_sylow_three_unique (P Q : Sylow 3 Cyc) : P = Q := by
  haveI := Sylow.unique_of_normal P (Subgroup.normal_of_isMulCommutative _)
  exact Subsingleton.elim P Q

/-! ## §2 — the two groups -/

/-- **F — THE TWO GROUPS OF ORDER TWENTY-FOUR DIFFER.** Both have 24 elements and Sylow subgroups of
8 and 3 elements; the cyclic group has one Sylow 3-subgroup and the units four; they are not
isomorphic. -/
theorem the_two_groups_differ :
    Nat.card Cyc = 24 ∧ Nat.card HurwitzUnit = 24 ∧
    (∀ P : Sylow 2 Cyc, Nat.card P = 8) ∧ (∀ P : Sylow 2 HurwitzUnit, Nat.card P = 8) ∧
    (∀ P : Sylow 3 Cyc, Nat.card P = 3) ∧ (∀ P : Sylow 3 HurwitzUnit, Nat.card P = 3) ∧
    Nat.card (Sylow 3 Cyc) = 1 ∧ Nat.card (Sylow 3 HurwitzUnit) = 4 ∧
    IsEmpty (HurwitzUnit ≃* Cyc) :=
  ⟨card_cyc, card_hurwitzUnit, cyc_card_sylow_two, card_sylow_two, cyc_card_sylow_three,
   card_sylow_three,
   Nat.card_eq_one_iff_unique.mpr ⟨⟨cyc_sylow_three_unique⟩, inferInstance⟩,
   card_sylow_three_eq_four, not_cyclic_24⟩

/-! ## §3 — the maps between them -/

theorem three_dvd : 3 ∣ 24 := by norm_num

/-- **F — the kernel of the map from the cyclic group to the units has eight elements.** -/
theorem card_kernel (g : HurwitzUnit) (hg : g ^ 3 = 1) (hg1 : g ≠ 1) :
    Nat.card (cyclicToUnits three_dvd g hg).ker = 8 := by
  have h := (cyclicToUnits three_dvd g hg).ker.card_mul_index
  rw [Subgroup.index_ker, card_cyclicToUnits_range three_dvd g hg hg1, card_cyc] at h
  omega

/-- **F — that kernel is the cyclic group's Sylow 2-subgroup.** -/
theorem kernel_is_the_cyclic_sylow_two (g : HurwitzUnit) (hg : g ^ 3 = 1) (hg1 : g ≠ 1)
    (P : Sylow 2 Cyc) : (P : Subgroup Cyc) = (cyclicToUnits three_dvd g hg).ker := by
  let K : Sylow 2 Cyc := Sylow.ofCard (cyclicToUnits three_dvd g hg).ker
    (by rw [card_kernel g hg hg1, cyc_factorization_two]; norm_num)
  rw [cyc_sylow_two_unique P K]; rfl

/-- **F (capstone) — two groups of order twenty-four and the maps between them.**

(i) The cyclic group and the units both have 24 elements, Sylow 2-subgroups of 8 and Sylow
3-subgroups of 3; the cyclic group has one Sylow 3-subgroup and the units four; they are not isomorphic.
(ii) The units' Sylow 2-subgroup is unique and is the Lipschitz subgroup.
(iii) Such units exist (`ω`). For each unit `g ≠ 1` with `g³ = 1`, the map from the cyclic group taking its generator to `g` has
kernel the cyclic group's Sylow 2-subgroup and image a Sylow 3-subgroup of the units, and the Hopf map
reads the image of `x` as plus or minus the position `x.val • shift g`, with `shift g ≠ 0`.
(iv) The map back has kernel the Lipschitz subgroup. -/
theorem two_groups_of_order_twenty_four :
    (Nat.card Cyc = 24 ∧ Nat.card HurwitzUnit = 24 ∧
      Nat.card (Sylow 3 Cyc) = 1 ∧ Nat.card (Sylow 3 HurwitzUnit) = 4 ∧
      IsEmpty (HurwitzUnit ≃* Cyc)) ∧
    (∀ P : Sylow 2 HurwitzUnit, (P : Subgroup HurwitzUnit) = lipschitzSubgroup) ∧
    (omegaU ^ 3 = 1 ∧ omegaU ≠ 1) ∧
    (∀ (g : HurwitzUnit) (hg : g ^ 3 = 1), g ≠ 1 →
      cyclicToUnits three_dvd g hg (Multiplicative.ofAdd 1) = g ∧
      (∀ P : Sylow 2 Cyc, (P : Subgroup Cyc) = (cyclicToUnits three_dvd g hg).ker) ∧
      Nat.card (cyclicToUnits three_dvd g hg).range = 3 ∧
      (∀ x : Cyc,
        RET.Convergence.TheTurnOfTheForcedQuaternionsIsTheHopfMap.hopf
            (toQR (cyclicToUnits three_dvd g hg x)) =
          half (RET.Convergence.TheAspectRotatesTheThreePositions.pos
            ((Multiplicative.toAdd x).val • RET.Convergence.TheAspectRotatesTheThreePositions.shift g.1)) ∨
        RET.Convergence.TheTurnOfTheForcedQuaternionsIsTheHopfMap.hopf
            (toQR (cyclicToUnits three_dvd g hg x)) =
          RET.Convergence.TheTurnOfTheForcedQuaternionsIsTheHopfMap.sc (-1)
            (half (RET.Convergence.TheAspectRotatesTheThreePositions.pos
              ((Multiplicative.toAdd x).val •
                RET.Convergence.TheAspectRotatesTheThreePositions.shift g.1)))) ∧
      RET.Convergence.TheAspectRotatesTheThreePositions.shift g.1 ≠ 0) ∧
    (∀ u : HurwitzUnit, unitsToCyclic three_dvd u = 1 ↔ u ∈ lipschitzSubgroup) := by
  obtain ⟨h1, h2, -, -, -, -, h3, h4, h5⟩ := the_two_groups_differ
  exact ⟨⟨h1, h2, h3, h4, h5⟩, sylow_two_eq_lipschitz, ⟨omegaU_cube, omegaU_ne_one⟩,
    fun g hg hg1 => ⟨cyclicToUnits_generator three_dvd g hg, kernel_is_the_cyclic_sylow_two g hg hg1,
      card_cyclicToUnits_range three_dvd g hg hg1, hopf_cyclicToUnits three_dvd g hg,
      order_three_shift g hg hg1⟩,
    unitsToCyclic_eq_one_iff three_dvd⟩

#print axioms cyc_sylow_two_unique
#print axioms cyc_sylow_three_unique
#print axioms the_two_groups_differ
#print axioms card_kernel
#print axioms kernel_is_the_cyclic_sylow_two
#print axioms two_groups_of_order_twenty_four

end RET.Foundations.GroundedRoutes.Correspondences.TwoGroupsOfOrderTwentyFour
