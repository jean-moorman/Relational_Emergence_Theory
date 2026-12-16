/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheHurwitzUnitsFormAGroupOfTheForcedQuaternions — the conjugations of the depth-2 doubling (code-depth:
  ι = 0, η = 1, ν = 2, σ = 3) that carry the trinary's axes onto signed axes and are not supported on a
  pair are exactly the positive multiples of the 24 Hurwitz units; these units form a group under the
  doubling's product, sitting among the unit passages of the forced real quaternions; it is not
  commutative, its only element of order two is `−1`, its Sylow 2-subgroup is unique and is the eight
  Lipschitz units, every element's fourth power being `1`, and it has four Sylow 3-subgroups of order three; it has no
  non-trivial real character; on it the Hopf map is the conjugation of the radial mediator, landing on
  the six signed positions with the old half as fibre; and, for each of the eight units `g` with
  `g³ = 1, g ≠ 1`, a map from a cyclic group whose order three divides has kernel the multiples of three
  and is read by the Hopf map as the rotation of the three positions, while a map back has kernel the
  Lipschitz units and image three elements

## §1 — the doubled units in the depth-2 doubling

`toHH` reads a unit's doubled coordinates `⟨a, b, c, d⟩` (`BinaryTetrahedralUnits.HQ`) as the
depth-2 element `mk a b c d`. The doubling's depth-2 product of two doubled units is twice the doubled
product (`toHH_mul`).

## §2 — the group

On the 24 units, with the halved product, the unit `1` and the conjugate as inverse, the group laws
hold (`instance : Group HurwitzUnit`); associativity is the depth-2 associativity
`CayleyDicksonLevelAlgebra.level_two_associative`, read through `toHH_mul`. There are 24 elements
(`card_hurwitzUnit`); `−1` is the only element of order two (`sq_eq_one_iff`).

## §3 — in the forced real quaternions

`toQR x` is half the doubled coordinates, in `QR = CD (CD ℝ)`. It is injective (`toQR_injective`),
lands in the unit passages `S3` (`toQR_mem_S3`), and carries the group law to the product of `QR`
(`toQR_mul`), the product `TheRealProductIsForcedWithoutAssumingItsScaling` proves forced.

## §4 — not commutative

`i·j ≠ j·i` (`not_comm`); so there is no isomorphism onto `Multiplicative (ZMod 24)`
(`not_cyclic_24`).

## §5 — the Sylow layers

Every Sylow 2-subgroup has 8 elements and every Sylow 3-subgroup 3 (`card_sylow_two`,
`card_sylow_three`, from `Sylow.card_eq_multiplicity`). The Lipschitz units `±1, ±i, ±j, ±k` are a
normal subgroup of 8 elements (`card_lipschitz`, `lipschitz_normal`), hence the unique Sylow
2-subgroup (`sylow_two_eq_lipschitz`); every one of its elements has fourth power `1`
(`lipschitz_pow_four`). The powers of `ω = (−1 + i + j + k)/2` are a subgroup of 3 elements that is
not normal (`card_omega`, `omega_not_normal`); so there are four Sylow 3-subgroups
(`card_sylow_three_eq_four`).

## §6 — the conjugations that carry the axes

Over every depth-2 element `q`: `q` carries the trinary's axes onto signed axes
(`TheConjugationsThatTurnTheTrinaryAreWholeLevels.CarriesTheAxes`) and its support does not have two
elements exactly when `2q` is a positive multiple of a doubled unit (`carries_and_not_pair_iff`). Among
the 48 unit-magnitude whole-level elements, a turn keeps the parity of every subset of the trinary
exactly when the element is a unit with its magnitude divided out (`keeps_the_closing_figure_iff_unit`),
and these are the single-address and whole-level elements of `TheWholeLevelsDoubleCoverTheTurns`
(`odd_part_is_the_units`).

## §7 — no real character

Every homomorphism into `ℝˣ` is trivial (`real_characters_are_trivial`): the Lipschitz units are
commutators (`lipschitz_is_commutators`), every cube is Lipschitz (`cube_mem_lipschitz`), and the only
real cube root of `1` is `1`.

## §8 — the Hopf map on the units; maps to and from a cyclic group

On a unit `u`, the turn of the radial mediator `hopf (toQR u)` is half the doubled conjugate
`u·i·ū` (`hopf_toQR`); it is plus or minus the position `pos (shift u)` (`hopf_lands_on_the_positions`,
from `TheAspectRotatesTheThreePositions`), and two units have the same image exactly when their quotient
lies in the old half of the doubling (`hopf_fibre`), of which there are four (`card_old_half`).

For `3 ∣ n` and each unit `g` with `g³ = 1` (the map depends on that choice; eight units have `g³ = 1`,
`g ≠ 1`, `card_order_three`, among them `omegaU`), `cyclicToUnits` sends `x ∈ ℤ/n` to `g ^ x.val`: a homomorphism
taking the generator to `g` (`cyclicToUnits_generator`); for `g ≠ 1` its kernel is the `x` whose value three
divides (`cyclicToUnits_eq_one_iff`), its image the powers of `g` (`cyclicToUnits_range`), of three elements and so a
Sylow 3-subgroup (`card_cyclicToUnits_range`, `cyclicSylow`), and the Hopf map reads `cyclicToUnits x` as plus or minus
the position `x.val • shift g` (`hopf_cyclicToUnits`), with `shift g ≠ 0` (`order_three_shift`). Back,
`unitsToCyclic` sends a unit to `n/3` times its shift (the multiplier `n/3` is a choice; `2n/3` gives
another non-trivial such map): a homomorphism whose kernel is the Lipschitz subgroup
(`unitsToCyclic_eq_one_iff`) and whose image is the three powers of `n/3` (`unitsToCyclic_range`,
`card_unitsToCyclic_range`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheHurwitzUnitsAreTheNormFourVectors
import RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels
import RET.Convergence.TheWholeLevelsDoubleCoverTheTurns
import RET.Convergence.TheTurnOfTheForcedQuaternionsIsTheHopfMap
import RET.Convergence.CayleyDicksonLevelAlgebra
import RET.Neuro.ArborCarriesOnlyTheAspect
import RET.Convergence.TheAspectRotatesTheThreePositions
import Mathlib

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace RET.Convergence.TheHurwitzUnitsFormAGroupOfTheForcedQuaternions

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (HH CD)
open RET.Neuro.BinaryTetrahedralUnits (HQ units lipschitz halfInt units_card units_nodup)
open RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels
  (mk mul_mk mk_ext nsc nsc_mk nsc_injective CarriesTheAxes IsWholeLevel support
   whole_level_of_carries carries_scale unit_of unitCoeffs nz support_card_mk nz_scale eq_mk)

/-! ## §1 — the doubled units in the forced depth-2 doubling -/

/-- A unit's doubled coordinates as a depth-2 element of the doubling. -/
def toHH (x : HQ) : HH := mk x.a x.b x.c x.d

theorem toHH_injective : Function.Injective toHH := by
  intro x y h
  obtain ⟨a, b, c, d⟩ := x
  obtain ⟨a', b', c', d'⟩ := y
  simp only [toHH, mk_ext] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- **F — the forced depth-2 product of two doubled units is twice the doubled product.** -/
theorem toHH_mul : ∀ x ∈ units, ∀ y ∈ units,
    toHH x * toHH y = nsc 2 (toHH (RET.Neuro.BinaryTetrahedralUnits.mul x y)) := by
  intro x hx y hy
  have h := RET.Convergence.TheHurwitzUnitsAreTheNormFourVectors.rawMul_halves x hx y hy
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [RET.Convergence.TheHurwitzUnitsAreTheNormFourVectors.rawMul,
    RET.Convergence.TheHurwitzUnitsAreTheNormFourVectors.vec, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons] at h0 h1 h2 h3
  rw [toHH, toHH, mul_mk, toHH, nsc_mk, mk_ext]
  exact ⟨h0, h1, h2, h3⟩

theorem nsc_mul (k : ℤ) (p q : HH) : nsc k p * q = nsc k (p * q) := by
  rw [eq_mk p, eq_mk q, nsc_mk, mul_mk, mul_mk, nsc_mk, mk_ext]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem mul_nsc (k : ℤ) (p q : HH) : p * nsc k q = nsc k (p * q) := by
  rw [eq_mk p, eq_mk q, nsc_mk, mul_mk, mul_mk, nsc_mk, mk_ext]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem nsc_nsc' (m n : ℤ) (x : HH) : nsc m (nsc n x) = nsc (m * n) x :=
  RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels.nsc_nsc m n x

/-! ## §2 — the group -/

/-- The Hurwitz units, as a finite set. -/
def unitsF : Finset HQ := units.toFinset

/-- **The Hurwitz unit group's carrier.** -/
abbrev HurwitzUnit : Type := {x : HQ // x ∈ unitsF}

theorem mem_unitsF {x : HQ} : x ∈ unitsF ↔ x ∈ units := List.mem_toFinset

open RET.Neuro.BinaryTetrahedralUnits in
instance : Group HurwitzUnit where
  mul x y := ⟨mul x.1 y.1, mem_unitsF.mpr (mul_closed _ (mem_unitsF.mp x.2) _ (mem_unitsF.mp y.2))⟩
  one := ⟨one, mem_unitsF.mpr one_mem⟩
  inv x := ⟨conj x.1, mem_unitsF.mpr (inv_mem _ (mem_unitsF.mp x.2))⟩
  mul_assoc x y z := by
    apply Subtype.ext
    show mul (mul x.1 y.1) z.1 = mul x.1 (mul y.1 z.1)
    have hx := mem_unitsF.mp x.2
    have hy := mem_unitsF.mp y.2
    have hz := mem_unitsF.mp z.2
    have hxy := mul_closed _ hx _ hy
    have hyz := mul_closed _ hy _ hz
    apply toHH_injective
    have h4 : (4 : ℤ) ≠ 0 := by norm_num
    apply nsc_injective h4
    have e1 : (toHH x.1 * toHH y.1) * toHH z.1 = nsc 4 (toHH (mul (mul x.1 y.1) z.1)) := by
      rw [toHH_mul _ hx _ hy, nsc_mul, toHH_mul _ hxy _ hz, nsc_nsc']; norm_num
    have e2 : toHH x.1 * (toHH y.1 * toHH z.1) = nsc 4 (toHH (mul x.1 (mul y.1 z.1))) := by
      rw [toHH_mul _ hy _ hz, mul_nsc, toHH_mul _ hx _ hyz, nsc_nsc']; norm_num
    rw [← e1, ← e2, RET.Convergence.CayleyDicksonLevelAlgebra.level_two_associative]
  one_mul x := Subtype.ext (mul_one_left _ (mem_unitsF.mp x.2))
  mul_one x := Subtype.ext (mul_one_right _ (mem_unitsF.mp x.2))
  inv_mul_cancel x := Subtype.ext (conj_mul _ (mem_unitsF.mp x.2))

/-- **F — there are twenty-four Hurwitz units.** -/
theorem card_hurwitzUnit : Nat.card HurwitzUnit = 24 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]; decide

/-- `−1` as a unit. -/
def negOneU : HurwitzUnit := ⟨RET.Neuro.BinaryTetrahedralUnits.negOne, by decide⟩

/-- **F — the only element of order two is `−1`.** -/
theorem sq_eq_one_iff : ∀ g : HurwitzUnit, g ^ 2 = 1 ↔ g = 1 ∨ g = negOneU := by decide


/-! ## §3 — in the forced real quaternions: unit passages, multiplied by the forced product -/

open RET.Convergence.TheTurnOfTheForcedQuaternionsIsTheHopfMap (QR sc S3 N N_sc)
open RET.Convergence.TheProductReadsTheBody (castQ castQ_mul)

/-- A unit, read in the forced real quaternions: half its doubled coordinates. -/
noncomputable def toQR (x : HurwitzUnit) : QR := sc (1 / 2) (castQ (toHH x.1))

theorem castQ_nsc (k : ℤ) (p : HH) : castQ (nsc k p) = sc k (castQ p) := by
  rw [eq_mk p, nsc_mk]
  apply CD.ext <;> apply CD.ext <;> simp [castQ, sc, mk]

theorem sc_mul_sc (r s : ℝ) (p q : QR) : sc r p * sc s q = sc (r * s) (p * q) := by
  have h1 := (RET.Convergence.TheTurnOfTheForcedQuaternionsIsTheHopfMap.cd_realBilinear).smul_left
  have h2 := (RET.Convergence.TheTurnOfTheForcedQuaternionsIsTheHopfMap.cd_realBilinear).smul_right
  simp only at h1 h2
  rw [h1, h2]
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p * q
  apply CD.ext <;> apply CD.ext <;> simp [sc] <;> ring

theorem sc_sc (r s : ℝ) (p : QR) : sc r (sc s p) = sc (r * s) p := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
  apply CD.ext <;> apply CD.ext <;> simp [sc] <;> ring

/-- **F — the group law is the forced product of the real quaternions.** -/
theorem toQR_mul (x y : HurwitzUnit) : toQR (x * y) = toQR x * toQR y := by
  have hx := mem_unitsF.mp x.2
  have hy := mem_unitsF.mp y.2
  show sc (1 / 2) (castQ (toHH (RET.Neuro.BinaryTetrahedralUnits.mul x.1 y.1))) =
    sc (1 / 2) (castQ (toHH x.1)) * sc (1 / 2) (castQ (toHH y.1))
  rw [sc_mul_sc, ← castQ_mul, toHH_mul _ hx _ hy, castQ_nsc, sc_sc]
  norm_num

theorem norm_four : ∀ x ∈ units, x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2 = 4 := by decide

/-- **F — every unit is a unit passage of the forced real quaternions.** -/
theorem toQR_mem_S3 (x : HurwitzUnit) : toQR x ∈ S3 := by
  show N (sc (1 / 2) (castQ (toHH x.1))) = 1
  rw [N_sc, RET.Convergence.TheTurnOfTheForcedQuaternionsIsTheHopfMap.N_eq]
  have h := norm_four _ (mem_unitsF.mp x.2)
  have h' : ((x.1.a : ℝ)) ^ 2 + (x.1.b : ℝ) ^ 2 + (x.1.c : ℝ) ^ 2 + (x.1.d : ℝ) ^ 2 = 4 := by
    exact_mod_cast h
  simp only [castQ, toHH, mk]
  rw [h']; norm_num

theorem toQR_injective : Function.Injective toQR := by
  intro x y h
  have h2 := congrArg (sc 2) h
  simp only [toQR, sc_sc] at h2
  norm_num at h2
  have e : ∀ p : QR, sc 1 p = p := fun p => by
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p; apply CD.ext <;> apply CD.ext <;> simp [sc]
  rw [e, e] at h2
  apply Subtype.ext; apply toHH_injective
  rw [eq_mk (toHH x.1), eq_mk (toHH y.1), mk_ext]
  have r1 := congrArg (fun z : QR => z.re.re) h2
  have r2 := congrArg (fun z : QR => z.re.im) h2
  have r3 := congrArg (fun z : QR => z.im.re) h2
  have r4 := congrArg (fun z : QR => z.im.im) h2
  simp only [castQ] at r1 r2 r3 r4
  exact ⟨by exact_mod_cast r1, by exact_mod_cast r2, by exact_mod_cast r3, by exact_mod_cast r4⟩

/-! ## §4 — not commutative -/

theorem not_comm : ∃ x y : HurwitzUnit, x * y ≠ y * x :=
  ⟨⟨RET.Neuro.BinaryTetrahedralUnits.iU, by decide⟩, ⟨RET.Neuro.BinaryTetrahedralUnits.jU, by decide⟩,
   fun h => RET.Neuro.BinaryTetrahedralUnits.not_commutative (congrArg Subtype.val h)⟩

/-- **F — so the group of order twenty-four built here is not the cyclic group of that order.** -/
theorem not_cyclic_24 : IsEmpty (HurwitzUnit ≃* Multiplicative (ZMod 24)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨x, y, h⟩ := not_comm
  apply h
  apply e.injective
  rw [map_mul, map_mul, mul_comm]

/-! ## §5 — the Sylow layers -/

/-- The Lipschitz units as a subgroup. -/
def lipschitzSubgroup : Subgroup HurwitzUnit where
  carrier := {x | x.1 ∈ lipschitz}
  mul_mem' := by
    intro x y hx hy
    exact RET.Neuro.ArborCarriesOnlyTheAspect.lipschitz_closed _ hx _ hy
  one_mem' := by show RET.Neuro.BinaryTetrahedralUnits.one ∈ lipschitz; decide
  inv_mem' := by
    intro x hx
    exact RET.Neuro.ArborCarriesOnlyTheAspect.lipschitz_inv _ hx

instance : DecidablePred (· ∈ lipschitzSubgroup) := fun x =>
  inferInstanceAs (Decidable (x.1 ∈ lipschitz))

theorem card_lipschitz : Nat.card lipschitzSubgroup = 8 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem lipschitz_normal : lipschitzSubgroup.Normal := by
  constructor
  intro x hx g
  exact RET.Neuro.ArborCarriesOnlyTheAspect.lipschitz_normal _ (mem_unitsF.mp g.2) _ hx

theorem factorization_two : (Nat.card HurwitzUnit).factorization 2 = 3 := by
  rw [card_hurwitzUnit]
  rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.Prime.factorization_pow Nat.prime_two]
  simp [Nat.factorization_eq_zero_of_not_dvd]

theorem factorization_three : (Nat.card HurwitzUnit).factorization 3 = 1 := by
  rw [card_hurwitzUnit]
  rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
    Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
    Nat.Prime.factorization_self Nat.prime_three]
  simp

/-- **F — every Sylow 2-subgroup has eight elements.** -/
theorem card_sylow_two (P : Sylow 2 HurwitzUnit) : Nat.card P = 8 := by
  rw [Sylow.card_eq_multiplicity, factorization_two]; norm_num

/-- **F — every Sylow 3-subgroup has three elements.** -/
theorem card_sylow_three (P : Sylow 3 HurwitzUnit) : Nat.card P = 3 := by
  rw [Sylow.card_eq_multiplicity, factorization_three]; norm_num

/-- **The Lipschitz units are a Sylow 2-subgroup.** -/
noncomputable def lipschitzSylow : Sylow 2 HurwitzUnit :=
  Sylow.ofCard lipschitzSubgroup (by rw [card_lipschitz, factorization_two]; norm_num)

/-- **F — and the only one.** -/
theorem sylow_two_eq_lipschitz (P : Sylow 2 HurwitzUnit) : (P : Subgroup HurwitzUnit) = lipschitzSubgroup := by
  haveI := Sylow.unique_of_normal lipschitzSylow lipschitz_normal
  rw [Subsingleton.elim P lipschitzSylow]; rfl

/-- **F — the Sylow 2-subgroup has no element of order eight: every element's fourth power is the unit.** -/
theorem lipschitz_pow_four : ∀ x ∈ lipschitzSubgroup, x ^ 4 = 1 := by decide

/-- `ω = (−1 + i + j + k)/2`, in doubled coordinates `⟨−1, 1, 1, 1⟩`. -/
def omegaU : HurwitzUnit := ⟨⟨-1, 1, 1, 1⟩, by decide⟩

theorem omegaU_cube : omegaU ^ 3 = 1 := by decide

theorem omegaU_ne_one : omegaU ≠ 1 := by decide

/-- **F — the powers of `ω` have three elements.** -/
theorem card_omega : Nat.card (Subgroup.zpowers omegaU) = 3 := by
  rw [Nat.card_zpowers, orderOf_eq_prime omegaU_cube omegaU_ne_one]

/-- **F — they are not normal**: conjugating `ω` by `i` gives an element not commuting with `ω`,
while the powers of `ω` commute with `ω`. -/
theorem omega_not_normal : ¬ (Subgroup.zpowers omegaU).Normal := by
  intro h
  let iU : HurwitzUnit := ⟨RET.Neuro.BinaryTetrahedralUnits.iU, by decide⟩
  have hm := h.conj_mem omegaU (Subgroup.mem_zpowers omegaU) iU
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hm
  have hc : Commute (iU * omegaU * iU⁻¹) omegaU := hk ▸ (Commute.refl omegaU).zpow_left k
  have hnc : iU * omegaU * iU⁻¹ * omegaU ≠ omegaU * (iU * omegaU * iU⁻¹) := by decide
  exact hnc hc.eq

/-- **F — there are four Sylow 3-subgroups.** Their number divides the index eight and is one more
than a multiple of three, and it is not one, since the powers of `ω` are not normal. -/
theorem card_sylow_three_eq_four : Nat.card (Sylow 3 HurwitzUnit) = 4 := by
  have hmod := card_sylow_modEq_one 3 HurwitzUnit
  let P : Sylow 3 HurwitzUnit := default
  have hdvd := P.card_dvd_index
  have hidx : (P : Subgroup HurwitzUnit).index = 8 := by
    have h := (P : Subgroup HurwitzUnit).card_mul_index
    rw [card_sylow_three P, card_hurwitzUnit] at h
    omega
  rw [hidx] at hdvd
  have hne : Nat.card (Sylow 3 HurwitzUnit) ≠ 1 := by
    intro h1
    haveI : Subsingleton (Sylow 3 HurwitzUnit) := (Nat.card_eq_one_iff_unique.mp h1).1
    let W : Sylow 3 HurwitzUnit :=
      Sylow.ofCard (Subgroup.zpowers omegaU) (by rw [card_omega, factorization_three]; norm_num)
    exact omega_not_normal (Sylow.normal_of_subsingleton W)
  have hle : Nat.card (Sylow 3 HurwitzUnit) ≤ 8 := Nat.le_of_dvd (by norm_num) hdvd
  have hpos : 0 < Nat.card (Sylow 3 HurwitzUnit) := Nat.card_pos
  unfold Nat.ModEq at hmod
  interval_cases h : Nat.card (Sylow 3 HurwitzUnit) <;> simp_all

/-! ## §6 — the turns that carry the trinary's axes and keep the closing figure -/

open RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels (levelElements act)
open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves (Sub parity)
open RET.Convergence.TheWholeLevelsDoubleCoverTheTurns (normalize)

theorem unit_level_keeps : ∀ a ∈ unitCoeffs, ∀ b ∈ unitCoeffs, ∀ c ∈ unitCoeffs, ∀ d ∈ unitCoeffs,
    ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) → nz a b c d ≠ 3 → nz a b c d ≠ 2 →
    ∃ u ∈ units, nsc 2 (mk a b c d) = toHH u ∨ nsc 2 (mk a b c d) = nsc 2 (toHH u) := by
  decide

theorem units_carry : ∀ u ∈ units, CarriesTheAxes (toHH u) := by decide

theorem units_support : ∀ u ∈ units, (support (toHH u)).card ≠ 2 := by decide

theorem support_card_nsc {k : ℤ} (hk : k ≠ 0) (x : HH) :
    (support (nsc k x)).card = (support x).card := by
  rw [eq_mk x, nsc_mk, support_card_mk, support_card_mk, nz_scale hk]

/-- **F — THE CONJUGATIONS THAT CARRY THE TRINARY'S AXES ONTO SIGNED AXES AND ARE NOT SUPPORTED ON A
PAIR ARE EXACTLY THE POSITIVE MULTIPLES OF THE HURWITZ UNITS**, over every depth-2 element. -/
theorem carries_and_not_pair_iff (q : HH) :
    (CarriesTheAxes q ∧ (support q).card ≠ 2) ↔
      ∃ t : ℤ, 0 < t ∧ ∃ u ∈ units, nsc 2 q = nsc t (toHH u) := by
  constructor
  · rintro ⟨hq, h2⟩
    obtain ⟨t, ht, hc, hne, hcard⟩ := whole_level_of_carries q hq
    have ht0 : t ≠ 0 := ht.ne'
    obtain ⟨a', ha', ea⟩ := unit_of (hc (false, false))
    obtain ⟨b', hb', eb⟩ := unit_of (hc (false, true))
    obtain ⟨c', hc', ec⟩ := unit_of (hc (true, false))
    obtain ⟨d', hd', ed⟩ := unit_of (hc (true, true))
    have hqe : q = nsc t (mk a' b' c' d') := by
      rw [eq_mk q, nsc_mk, mk_ext]; exact ⟨ea, eb, ec, ed⟩
    have hnz : (support q).card = nz a' b' c' d' := by
      rw [hqe, support_card_nsc ht0, support_card_mk]
    have hne' : ¬ (a' = 0 ∧ b' = 0 ∧ c' = 0 ∧ d' = 0) := by
      rintro ⟨h1, h2', h3, h4⟩
      have : (support q).card = 0 := by rw [hnz, h1, h2', h3, h4]; rfl
      exact (Finset.card_pos.mpr hne).ne' this
    obtain ⟨u, hu, hu'⟩ := unit_level_keeps a' ha' b' hb' c' hc' d' hd' hne'
      (by rw [← hnz]; exact hcard) (by rw [← hnz]; exact h2)
    have hcomm : nsc 2 q = nsc t (nsc 2 (mk a' b' c' d')) := by
      rw [hqe, nsc_nsc', nsc_nsc', mul_comm]
    rcases hu' with e | e
    · exact ⟨t, ht, u, hu, by rw [hcomm, e]⟩
    · exact ⟨t * 2, by omega, u, hu, by rw [hcomm, e, nsc_nsc']⟩
  · rintro ⟨t, ht, u, hu, e⟩
    have ht0 : t ≠ 0 := ht.ne'
    refine ⟨?_, ?_⟩
    · rw [← carries_scale (show (2 : ℤ) ≠ 0 by norm_num), e, carries_scale ht0]
      exact units_carry u hu
    · rw [← support_card_nsc (show (2 : ℤ) ≠ 0 by norm_num) q, e, support_card_nsc ht0]
      exact units_support u hu

/-- **F — at unit magnitude: a whole-level element's turn keeps the parity of every subset of the
trinary exactly when it is a Hurwitz unit with its magnitude divided out.** -/
theorem keeps_the_closing_figure_iff_unit : ∀ s ∈ levelElements,
    ((∀ S : Sub, parity (act s S) = parity S) ↔ ∃ u ∈ units, normalize (toHH u) = s) := by
  decide +kernel

/-- **F — and these are the single-address and whole-level elements of
`TheWholeLevelsDoubleCoverTheTurns`.** -/
theorem odd_part_is_the_units : ∀ s ∈ levelElements,
    (s ∈ RET.Convergence.TheWholeLevelsDoubleCoverTheTurns.oddPart ↔
      ∃ u ∈ units, normalize (toHH u) = s) := by
  decide +kernel

/-! ## §7 — no real character -/

theorem cube_mem_lipschitz : ∀ g : HurwitzUnit, g ^ 3 ∈ lipschitzSubgroup := by decide

theorem lipschitz_is_commutators : ∀ z ∈ lipschitzSubgroup, ∃ x y : HurwitzUnit, x * y * x⁻¹ * y⁻¹ = z := by
  decide

/-- **F — every composition-respecting map from the Hurwitz units into the nonzero reals is
trivial**: it kills the commutators, which are the Lipschitz units, and the cube of every unit is
Lipschitz, while the only real cube root of one is one. -/
theorem real_characters_are_trivial (f : HurwitzUnit →* ℝˣ) : f = 1 := by
  have hL : ∀ z ∈ lipschitzSubgroup, f z = 1 := by
    intro z hz
    obtain ⟨x, y, rfl⟩ := lipschitz_is_commutators z hz
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (f x) (f y), mul_assoc, mul_assoc,
      mul_inv_cancel_left, mul_inv_cancel]
  ext g
  have h3 : (f g) ^ 3 = 1 := by rw [← map_pow]; exact hL _ (cube_mem_lipschitz g)
  have h3' : ((f g : ℝˣ) : ℝ) ^ 3 = 1 := by
    have := congrArg (fun u : ℝˣ => (u : ℝ)) h3; simpa using this
  show ((f g : ℝˣ) : ℝ) = 1
  nlinarith [sq_nonneg ((f g : ℝ) - 1), sq_nonneg ((f g : ℝ) + 1 / 2)]

/-! ## §8 — the Hopf map on the units, and the maps to and from a cyclic group -/

open RET.Convergence.TheTurnOfTheForcedQuaternionsIsTheHopfMap (hopf iR)
open RET.Neuro.TheCoverMapIsConjugation (conjAct conjAct_mem)
open RET.Convergence.TheAspectRotatesTheThreePositions (pos shift shift_mul)
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (StarConj conj)

/-- A doubled-coordinate vector read in `QR`: half of it. -/
noncomputable def half (x : HQ) : QR := sc (1 / 2) (castQ (toHH x))

theorem half_injective : Function.Injective half := by
  intro x y h
  have h2 := congrArg (sc 2) h
  simp only [half, sc_sc] at h2
  norm_num at h2
  have e : ∀ p : QR, sc 1 p = p := fun p => by
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p; apply CD.ext <;> apply CD.ext <;> simp [sc]
  rw [e, e] at h2
  apply toHH_injective
  rw [eq_mk (toHH x), eq_mk (toHH y), mk_ext]
  have r1 := congrArg (fun z : QR => z.re.re) h2
  have r2 := congrArg (fun z : QR => z.re.im) h2
  have r3 := congrArg (fun z : QR => z.im.re) h2
  have r4 := congrArg (fun z : QR => z.im.im) h2
  simp only [castQ] at r1 r2 r3 r4
  exact ⟨by exact_mod_cast r1, by exact_mod_cast r2, by exact_mod_cast r3, by exact_mod_cast r4⟩

theorem toHH_conj (x : HQ) : toHH (RET.Neuro.BinaryTetrahedralUnits.conj x) = conj (toHH x) := by
  rw [toHH, toHH, RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels.conj_mk]; rfl

theorem conj_sc (r : ℝ) (p : QR) : conj (sc r p) = sc r (conj p) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
  apply CD.ext <;> apply CD.ext <;>
    simp [sc, RET.Convergence.ThePositionsAreTheAnticommutingUnits.conjR]

/-- **F — conjugating doubled units in the doubling is four times the doubled conjugate.** -/
theorem toHH_conjAct : ∀ u ∈ units, ∀ x ∈ units,
    toHH u * toHH x * conj (toHH u) = nsc 4 (toHH (conjAct u x)) := by
  intro u hu x hx
  have hux := RET.Neuro.BinaryTetrahedralUnits.mul_closed _ hu _ hx
  have hcu := RET.Neuro.BinaryTetrahedralUnits.inv_mem _ hu
  rw [← toHH_conj, toHH_mul _ hu _ hx, nsc_mul, toHH_mul _ hux _ hcu, nsc_nsc']
  rfl

theorem iR_eq_half : iR = half RET.Neuro.BinaryTetrahedralUnits.iU := by
  apply CD.ext <;> apply CD.ext <;> simp [iR, half, sc, castQ, toHH, mk,
    RET.Neuro.BinaryTetrahedralUnits.iU]

/-- **F — on the units, the Hopf map is the conjugation of the radial mediator.** -/
theorem hopf_toQR (u : HurwitzUnit) :
    hopf (toQR u) = half (conjAct u.1 RET.Neuro.BinaryTetrahedralUnits.iU) := by
  have hu := mem_unitsF.mp u.2
  show (toQR u * iR) * conj (toQR u) = _
  rw [iR_eq_half]
  unfold toQR half
  rw [conj_sc, ← RET.Convergence.TheTurnOfTheForcedQuaternionsIsTheHopfMap.castQ_conj, sc_mul_sc,
    sc_mul_sc, ← castQ_mul, ← castQ_mul,
    toHH_conjAct _ hu _ (by decide : RET.Neuro.BinaryTetrahedralUnits.iU ∈ units), castQ_nsc, sc_sc]
  norm_num

theorem mul_negOne_eq : ∀ x ∈ units, toHH (RET.Neuro.BinaryTetrahedralUnits.mul
    RET.Neuro.BinaryTetrahedralUnits.negOne x) = nsc (-1) (toHH x) := by decide

/-- **F — the Hopf map sends each unit to plus or minus the position its shift names.** The radial
mediator is the position `0`; conjugation moves it by the unit's shift. -/
theorem hopf_lands_on_the_positions (u : HurwitzUnit) :
    hopf (toQR u) = half (pos (shift u.1)) ∨
      hopf (toQR u) = sc (-1) (half (pos (shift u.1))) := by
  have hu := mem_unitsF.mp u.2
  rw [hopf_toQR]
  have hp : pos 0 = RET.Neuro.BinaryTetrahedralUnits.iU := rfl
  rcases RET.Convergence.TheAspectRotatesTheThreePositions.conjugation_on_positions_is_rot_aspect
    u.1 hu 0 with h | h <;> rw [hp, zero_add] at h <;> rw [h]
  · left; rfl
  · right
    have hpm : pos (shift u.1) ∈ units := (RET.Convergence.TheAspectRotatesTheThreePositions.pos_mem).1 _
    simp only [half, mul_negOne_eq _ hpm, castQ_nsc, sc_sc]
    norm_num

/-- **F — the fibre is the previous level.** Two units have the same Hopf image exactly when the
quotient of the second by the first lies in the old half of the doubling. -/
theorem hopf_fibre (u v : HurwitzUnit) :
    hopf (toQR u) = hopf (toQR v) ↔ (toHH (u⁻¹ * v).1).im = 0 := by
  rw [hopf_toQR, hopf_toQR]
  constructor
  · intro h
    have e := half_injective h
    have key : ∀ x ∈ units, ∀ y ∈ units,
        conjAct x RET.Neuro.BinaryTetrahedralUnits.iU = conjAct y RET.Neuro.BinaryTetrahedralUnits.iU →
          (toHH (RET.Neuro.BinaryTetrahedralUnits.mul (RET.Neuro.BinaryTetrahedralUnits.conj x) y)).im = 0 := by
      decide
    exact key _ (mem_unitsF.mp u.2) _ (mem_unitsF.mp v.2) e
  · intro h
    have key : ∀ x ∈ units, ∀ y ∈ units,
        (toHH (RET.Neuro.BinaryTetrahedralUnits.mul (RET.Neuro.BinaryTetrahedralUnits.conj x) y)).im = 0 →
        conjAct x RET.Neuro.BinaryTetrahedralUnits.iU = conjAct y RET.Neuro.BinaryTetrahedralUnits.iU := by
      decide
    rw [key _ (mem_unitsF.mp u.2) _ (mem_unitsF.mp v.2) h]

/-- **F — four units lie in the old half.** -/
theorem card_old_half : (units.filter fun x => decide ((toHH x).im = 0)).length = 4 := by decide

theorem shift_pow (g : HurwitzUnit) (m : ℕ) : shift (g ^ m).1 = m • shift g.1 := by
  induction m with
  | zero =>
      show shift RET.Neuro.BinaryTetrahedralUnits.one = 0 • shift g.1
      rw [zero_nsmul]; decide
  | succ m ih =>
      rw [pow_succ, succ_nsmul, ← ih]
      exact shift_mul _ (mem_unitsF.mp (g ^ m).2) _ (mem_unitsF.mp g.2)

/-- **F — eight units `g` have `g³ = 1` and `g ≠ 1`.** -/
theorem card_order_three :
    (Finset.univ.filter fun g : HurwitzUnit => g ^ 3 = 1 ∧ g ≠ 1).card = 8 := by decide

theorem order_three_shift : ∀ g : HurwitzUnit, g ^ 3 = 1 → g ≠ 1 → shift g.1 ≠ 0 := by decide

section Cyclic

variable {n : ℕ} [NeZero n]

/-- **A map from a cyclic group whose order three divides**, one for each unit `g` with `g³ = 1`,
sending the generator to `g`. -/
def cyclicToUnits (h3 : 3 ∣ n) (g : HurwitzUnit) (hg : g ^ 3 = 1) :
    Multiplicative (ZMod n) →* HurwitzUnit where
  toFun x := g ^ (Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' a b := by
    have hgn : g ^ n = 1 := by obtain ⟨k, rfl⟩ := h3; rw [pow_mul, hg, one_pow]
    simp only [toAdd_mul, ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.mod_add_div ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) n,
      pow_add, pow_mul, hgn, one_pow, mul_one]

theorem cyclicToUnits_apply (h3 : 3 ∣ n) (g : HurwitzUnit) (hg : g ^ 3 = 1) (x : Multiplicative (ZMod n)) :
    cyclicToUnits h3 g hg x = g ^ (Multiplicative.toAdd x).val := rfl

theorem two_le (h3 : 3 ∣ n) : 1 < n := by
  have := NeZero.ne n
  obtain ⟨k, rfl⟩ := h3
  omega

/-- **F — the generator goes to `g`.** -/
theorem cyclicToUnits_generator (h3 : 3 ∣ n) (g : HurwitzUnit) (hg : g ^ 3 = 1) :
    cyclicToUnits h3 g hg (Multiplicative.ofAdd 1) = g := by
  haveI : Fact (1 < n) := ⟨two_le h3⟩
  rw [cyclicToUnits_apply, toAdd_ofAdd, ZMod.val_one, pow_one]

/-- **F — for `g ≠ 1`, the kernel is the elements whose value three divides.** -/
theorem cyclicToUnits_eq_one_iff (h3 : 3 ∣ n) (g : HurwitzUnit) (hg : g ^ 3 = 1) (hg1 : g ≠ 1)
    (x : Multiplicative (ZMod n)) :
    cyclicToUnits h3 g hg x = 1 ↔ 3 ∣ (Multiplicative.toAdd x).val := by
  have ho : orderOf g = 3 := orderOf_eq_prime hg hg1
  rw [cyclicToUnits_apply, ← orderOf_dvd_iff_pow_eq_one, ho]

/-- **F — its image is the powers of `g`.** -/
theorem cyclicToUnits_range (h3 : 3 ∣ n) (g : HurwitzUnit) (hg : g ^ 3 = 1) :
    (cyclicToUnits h3 g hg).range = Subgroup.zpowers g := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers g) _
  · rw [Subgroup.zpowers_le]
    exact ⟨_, cyclicToUnits_generator h3 g hg⟩

/-- **F — for `g ≠ 1` the image has three elements, so it is a Sylow 3-subgroup.** -/
theorem card_cyclicToUnits_range (h3 : 3 ∣ n) (g : HurwitzUnit) (hg : g ^ 3 = 1) (hg1 : g ≠ 1) :
    Nat.card (cyclicToUnits h3 g hg).range = 3 := by
  rw [cyclicToUnits_range, Nat.card_zpowers, orderOf_eq_prime hg hg1]

/-- The image as a Sylow 3-subgroup. -/
noncomputable def cyclicSylow (h3 : 3 ∣ n) (g : HurwitzUnit) (hg : g ^ 3 = 1) (hg1 : g ≠ 1) :
    Sylow 3 HurwitzUnit :=
  Sylow.ofCard (cyclicToUnits h3 g hg).range
    (by rw [card_cyclicToUnits_range h3 g hg hg1, factorization_three]; norm_num)

/-- **F — read by the Hopf map, the image of `x` is plus or minus the position `x · shift g`, and
`shift g ≠ 0` when `g ≠ 1`.** -/
theorem hopf_cyclicToUnits (h3 : 3 ∣ n) (g : HurwitzUnit) (hg : g ^ 3 = 1) (x : Multiplicative (ZMod n)) :
    hopf (toQR (cyclicToUnits h3 g hg x)) = half (pos ((Multiplicative.toAdd x).val • shift g.1)) ∨
      hopf (toQR (cyclicToUnits h3 g hg x)) =
        sc (-1) (half (pos ((Multiplicative.toAdd x).val • shift g.1))) := by
  have := hopf_lands_on_the_positions (cyclicToUnits h3 g hg x)
  rwa [cyclicToUnits_apply, shift_pow] at this

/-- **A map to a cyclic group whose order three divides**: a unit goes to `n/3` times its shift (the
multiplier `n/3` is a choice). -/
def unitsToCyclic (h3 : 3 ∣ n) : HurwitzUnit →* Multiplicative (ZMod n) where
  toFun u := Multiplicative.ofAdd (((n / 3 : ℕ) : ZMod n) * ((shift u.1).val : ZMod n))
  map_one' := by
    show Multiplicative.ofAdd (((n / 3 : ℕ) : ZMod n) * ((shift RET.Neuro.BinaryTetrahedralUnits.one).val : ZMod n)) = 1
    rw [show (shift RET.Neuro.BinaryTetrahedralUnits.one).val = 0 by decide]
    simp
  map_mul' u v := by
    show Multiplicative.ofAdd (((n / 3 : ℕ) : ZMod n) *
        ((shift (RET.Neuro.BinaryTetrahedralUnits.mul u.1 v.1)).val : ZMod n)) = _
    rw [shift_mul _ (mem_unitsF.mp u.2) _ (mem_unitsF.mp v.2), Fin.val_add, ← ofAdd_add, ← mul_add]
    congr 1
    have hn : ((n / 3 : ℕ) : ZMod n) * ((3 : ℕ) : ZMod n) = 0 := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel h3, ZMod.natCast_self]
    have e : (((shift u.1).val : ℕ) : ZMod n) + (((shift v.1).val : ℕ) : ZMod n) =
        ((((shift u.1).val + (shift v.1).val) % 3 : ℕ) : ZMod n) +
          ((3 : ℕ) : ZMod n) * ((((shift u.1).val + (shift v.1).val) / 3 : ℕ) : ZMod n) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add, Nat.mod_add_div]
    rw [e, mul_add, ← mul_assoc, hn, zero_mul, add_zero]

theorem shift_zero_iff : ∀ u : HurwitzUnit, shift u.1 = 0 ↔ u ∈ lipschitzSubgroup := by decide

/-- **F — the kernel of the map to the cyclic group is the Lipschitz subgroup.** -/
theorem unitsToCyclic_eq_one_iff (h3 : 3 ∣ n) (u : HurwitzUnit) :
    unitsToCyclic h3 u = 1 ↔ u ∈ lipschitzSubgroup := by
  rw [← shift_zero_iff]
  show Multiplicative.ofAdd (((n / 3 : ℕ) : ZMod n) * ((shift u.1).val : ZMod n)) = 1 ↔ _
  rw [ofAdd_eq_one, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  have hn0 := NeZero.ne n
  obtain ⟨m, rfl⟩ := h3
  have hm : 0 < m := by omega
  rw [Nat.mul_div_cancel_left m (by norm_num : 0 < 3)]
  generalize shift u.1 = s
  fin_cases s
  · simp
  · simp only [Fin.mk_one, mul_one, Fin.one_eq_zero_iff]
    constructor
    · intro h; have := Nat.le_of_dvd hm h; omega
    · intro h; exact absurd h (by decide)
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, iff_false]
    intro h; have := Nat.le_of_dvd (by omega) h; omega

theorem exists_shift_one : ∃ u : HurwitzUnit, shift u.1 = 1 := by decide

/-- **F — the image of the map to the cyclic group is the powers of `n/3`, of three elements.** -/
theorem unitsToCyclic_range (h3 : 3 ∣ n) :
    (unitsToCyclic h3).range = Subgroup.zpowers (Multiplicative.ofAdd ((n / 3 : ℕ) : ZMod n)) := by
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    show Multiplicative.ofAdd (((n / 3 : ℕ) : ZMod n) * ((shift u.1).val : ZMod n)) ∈ _
    rw [mul_comm, ← nsmul_eq_mul, ofAdd_nsmul]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  · rw [Subgroup.zpowers_le]
    obtain ⟨u, hu⟩ := exists_shift_one
    refine ⟨u, ?_⟩
    show Multiplicative.ofAdd (((n / 3 : ℕ) : ZMod n) * ((shift u.1).val : ZMod n)) = _
    rw [hu, Fin.val_one, Nat.cast_one, mul_one]

theorem card_unitsToCyclic_range (h3 : 3 ∣ n) : Nat.card (unitsToCyclic h3).range = 3 := by
  have hn0 := NeZero.ne n
  rw [unitsToCyclic_range, Nat.card_zpowers, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe _ hn0,
    Nat.gcd_eq_right (Nat.div_dvd_of_dvd h3), Nat.div_div_self h3 hn0]

end Cyclic

/-! ## §9 — capstone -/

/-- **F (capstone) — the Hurwitz units form a group of the forced quaternions.**

(i) Over every depth-2 element, carrying the trinary's axes onto signed axes with a support not of two
elements is being a positive multiple of a doubled Hurwitz unit.
(ii) The units form a group of 24 elements, carried injectively into the unit passages of the forced
real quaternions, its law the forced product; `−1` is its only element of order two.
(iii) It is not commutative, so not isomorphic to `Multiplicative (ZMod 24)`.
(iv) Its Sylow 2-subgroups are all the Lipschitz subgroup, of 8 elements each of fourth power `1`; its
Sylow 3-subgroups have 3 elements, and there are four.
(v) Its only homomorphism into `ℝˣ` is trivial.
(vi) The Hopf map on a unit is plus or minus the position its shift names, with the old half as fibre.
(vii) Eight units `g` have `g³ = 1, g ≠ 1`, `ω` among them. For `3 ∣ n` and each such `g`:
`cyclicToUnits` takes the generator of `ℤ/n` to `g`, has kernel the values three divides and image a
Sylow 3-subgroup; `unitsToCyclic` has kernel the Lipschitz subgroup and image of three elements. -/
theorem the_hurwitz_units_form_a_group_of_the_forced_quaternions :
    (∀ q : HH, (CarriesTheAxes q ∧ (support q).card ≠ 2) ↔
      ∃ t : ℤ, 0 < t ∧ ∃ u ∈ units, nsc 2 q = nsc t (toHH u)) ∧
    Nat.card HurwitzUnit = 24 ∧
    Function.Injective toQR ∧ (∀ x, toQR x ∈ S3) ∧ (∀ x y, toQR (x * y) = toQR x * toQR y) ∧
    (∀ g : HurwitzUnit, g ^ 2 = 1 ↔ g = 1 ∨ g = negOneU) ∧
    IsEmpty (HurwitzUnit ≃* Multiplicative (ZMod 24)) ∧
    (∀ P : Sylow 2 HurwitzUnit, (P : Subgroup HurwitzUnit) = lipschitzSubgroup ∧ Nat.card P = 8) ∧
    (∀ x ∈ lipschitzSubgroup, x ^ 4 = 1) ∧
    (∀ P : Sylow 3 HurwitzUnit, Nat.card P = 3) ∧ Nat.card (Sylow 3 HurwitzUnit) = 4 ∧
    (∀ f : HurwitzUnit →* ℝˣ, f = 1) ∧
    (∀ u : HurwitzUnit, hopf (toQR u) = half (pos (shift u.1)) ∨
      hopf (toQR u) = sc (-1) (half (pos (shift u.1)))) ∧
    (∀ u v : HurwitzUnit, hopf (toQR u) = hopf (toQR v) ↔ (toHH (u⁻¹ * v).1).im = 0) ∧
    (Finset.univ.filter fun g : HurwitzUnit => g ^ 3 = 1 ∧ g ≠ 1).card = 8 ∧
    (omegaU ^ 3 = 1 ∧ omegaU ≠ 1) ∧
    (∀ (n : ℕ) [NeZero n] (h3 : 3 ∣ n), Nat.card (unitsToCyclic h3).range = 3) ∧
    (∀ (n : ℕ) [NeZero n] (h3 : 3 ∣ n) (g : HurwitzUnit) (hg : g ^ 3 = 1), g ≠ 1 →
      cyclicToUnits h3 g hg (Multiplicative.ofAdd 1) = g ∧
      (∀ x, cyclicToUnits h3 g hg x = 1 ↔ 3 ∣ (Multiplicative.toAdd x).val) ∧
      Nat.card (cyclicToUnits h3 g hg).range = 3 ∧ shift g.1 ≠ 0 ∧
      (∀ u, unitsToCyclic h3 u = 1 ↔ u ∈ lipschitzSubgroup)) :=
  ⟨carries_and_not_pair_iff, card_hurwitzUnit, toQR_injective, toQR_mem_S3, toQR_mul, sq_eq_one_iff,
   not_cyclic_24, fun P => ⟨sylow_two_eq_lipschitz P, card_sylow_two P⟩, lipschitz_pow_four,
   card_sylow_three, card_sylow_three_eq_four, real_characters_are_trivial,
   hopf_lands_on_the_positions, hopf_fibre, card_order_three, ⟨omegaU_cube, omegaU_ne_one⟩,
   fun n _ h3 => card_unitsToCyclic_range h3,
   fun n _ h3 g hg hg1 => ⟨cyclicToUnits_generator h3 g hg, cyclicToUnits_eq_one_iff h3 g hg hg1,
     card_cyclicToUnits_range h3 g hg hg1, order_three_shift g hg hg1, unitsToCyclic_eq_one_iff h3⟩⟩

#print axioms the_hurwitz_units_form_a_group_of_the_forced_quaternions
#print axioms card_hurwitzUnit
#print axioms odd_part_is_the_units
#print axioms real_characters_are_trivial
#print axioms card_sylow_three_eq_four
#print axioms carries_and_not_pair_iff
#print axioms keeps_the_closing_figure_iff_unit
#print axioms toHH_mul
#print axioms toQR_mul
#print axioms toQR_mem_S3
#print axioms toQR_injective
#print axioms not_cyclic_24
#print axioms card_sylow_two
#print axioms card_sylow_three
#print axioms sylow_two_eq_lipschitz
#print axioms lipschitz_pow_four
#print axioms sq_eq_one_iff
#print axioms hopf_toQR
#print axioms hopf_lands_on_the_positions
#print axioms hopf_fibre
#print axioms cyclicToUnits_eq_one_iff
#print axioms cyclicToUnits_range
#print axioms hopf_cyclicToUnits
#print axioms unitsToCyclic_eq_one_iff
#print axioms unitsToCyclic_range
#print axioms card_unitsToCyclic_range
#print axioms card_order_three

end RET.Convergence.TheHurwitzUnitsFormAGroupOfTheForcedQuaternions
