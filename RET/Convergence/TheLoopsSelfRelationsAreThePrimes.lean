/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheLoopsSelfRelationsAreThePrimes — the return loop relating to itself is multiplication, its
  indecomposable self-relations are the primes, each is measured by the ruler that measures the
  systole, and the seed of both families is one doubling

## The chain

The systole's derivation (`RankOneAutomorphismIsAnIntegerUnit` → `TheGenuinePairHasAContractingMember` →
`ArenaIsTheTwoRegisterLattice` → `OrientationBinaryAndSystoleDoubling`) begins at the rank-one lattice,
the phase circle's own deck (`deck_membership_is_lattice_point`). There a map carrying lattice points
to lattice points sends the generator to an integer multiple `a` (`lattice_preserving_is_integral₁`),
and an invertible one has `a = ±1`, an involution that cannot realise the non-returning ladder. That
exclusion is what forces the second register and the golden return.

It excludes only the invertible self-maps. The rest of the rank-one self-relations remain, and they
are this module's subject:

* **the loop relating to itself is multiplication.** A lattice-preserving additive self-map of the
  loop acts on every lattice point as multiplication by its coefficient
  (`the_loops_self_relation_is_multiplication`); composing two multiplies their coefficients
  (`self_relations_compose_by_multiplication`); and descended to the phase circle it is the self-cover
  `frob a` (`frob_is_the_descended_self_relation`). The coefficients `a ≥ 2` are exactly the ones the
  doubling argument leaves standing: none is a unit (`covers_are_not_invertible`).
* **every orbit is a prime, and every prime an orbit.** A self-cover that is not a nontrivial
  composite is a prime and conversely, and every self-cover is the composite of its prime ones
  (`SelfCoverPrimeIndecomposable`, re-exported as `the_indecomposable_self_relations_are_the_primes`).
  With the orbits taken to be the loop's own self-relations, this is a theorem in both directions; no
  bijection between two presentations is supplied from outside.
* **one ruler.** A return's length is the log of its own multiplier — the rule under which the full
  golden return `Mφ²` has length `2 log φ` (`returnLength_two_is_log_multiplier`). The same rule gives
  `frob n` the length `log n`, and it turns composition into addition (`the_ruler_adds_under_composition`).
  The prime channels and the systole are therefore read on one scale; there is no second constant.
* **one doubling.** `dbl = frob 2` (`dbl_is_frob_two`) is the least indecomposable self-cover, and its
  deck's nontrivial element acts on the character by `halfTurn 1 = e^{iπ} = det Mφ`
  (`the_double_covers_deck_sign_is_the_half_return`) — the orientation character at the half-return,
  whose order is the `2` in the systole. The least indecomposable degree and the least closing depth
  are both `2` (`the_two_twos_are_one_doubling`). The multipliers differ — `2` at rank one, `φ²` at
  rank two — so the lengths differ, `log 2 < 2 log φ` (`the_seed_lengths_differ`): one `ℤ/2`, two
  multipliers.
* **ζ is the loop's self-relation zeta.** For `Re s > 1`, summing `e^{−s·ℓ}` over all self-covers gives
  `ζ(s)` (`zeta_is_the_sum_over_the_self_covers`), and the product over the indecomposable ones gives it
  again (`zeta_is_the_product_over_the_indecomposable_self_covers`) — every factor a derived object,
  every length read on the systole's ruler.

## The ruler

A return's length is the log of its own multiplier: the rule under which the golden return has length
`2 log φ`. The same rule measures the covers, so the prime channels and the systole are read on one
scale. The sum and the product over the covers are taken on `Re s > 1`, where both converge.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.RankOneAutomorphismIsAnIntegerUnit
import RET.Convergence.SelfCoverPrimeIndecomposable
import RET.Convergence.PhiSystolicIndecomposableConvergence
import RET.Convergence.OrientationBinaryAndSystoleDoubling
import RET.Convergence.PhaseCircleDoubleCoverSqrt
import RET.Convergence.DynamicalZetaFromPrimeOrbits
import Mathlib

namespace RET.Convergence.TheLoopsSelfRelationsAreThePrimes

open RET.Convergence.RotationFlowEigenvalue (PhaseCircle)
open RET.Convergence.RHAdelicFrobeniusIndexing (frob frob_apply frob_comp)
open RET.Convergence.SelfCoverPrimeIndecomposable
  (Indecomposable indecomposable_iff_prime m1_indecomposable_selfcovers_are_primes)
open RET.Convergence.RankOneAutomorphismIsAnIntegerUnit
  (IsLatticePoint₁ lattice_preserving_is_integral₁ the_rank_one_hypothesis_is_derived)
open RET.Convergence.OrientationBinaryAndSystoleDoubling
  (Reinforcing orient_full minimal_closing_return halfTurn euler_half_return euler_identity_native
   returnLength returnEigen returnLength_two_is_log_multiplier systole_from_orientation_order)
open RET.Convergence.PhaseCircleDoubleCoverSqrt (dbl deckτ deckτ_covers deckτ_character_sign)

/-! ## §1 — the loop relating to itself is multiplication -/

/-- **F — THE LOOP'S SELF-RELATION IS MULTIPLICATION.** An additive self-map of the loop that carries
lattice points to lattice points acts on every lattice point as multiplication by one integer — its
coefficient at the generator. -/
theorem the_loops_self_relation_is_multiplication (f : ℝ →+ ℝ)
    (hpres : ∀ z, IsLatticePoint₁ 1 z → IsLatticePoint₁ 1 (f z)) :
    ∃ a : ℤ, ∀ n : ℤ, f (n : ℝ) = (a : ℝ) * n := by
  obtain ⟨a, ha⟩ := lattice_preserving_is_integral₁ 1 (fun z => f z) hpres
  have ha' : f 1 = (a : ℝ) := by simpa using ha
  refine ⟨a, fun n => ?_⟩
  have hn : ((n : ℝ)) = n • (1 : ℝ) := by rw [zsmul_eq_mul, mul_one]
  rw [hn, map_zsmul, ha', zsmul_eq_mul]
  ring

/-- **F — composing self-relations multiplies their coefficients.** Multiplication on the loop is the
loop's self-relations composed: the coefficient of a composite is the product. -/
theorem self_relations_compose_by_multiplication (f f' : ℝ →+ ℝ) (a b : ℤ)
    (hf : ∀ n : ℤ, f (n : ℝ) = (a : ℝ) * n) (hf' : ∀ n : ℤ, f' (n : ℝ) = (b : ℝ) * n) :
    ∀ n : ℤ, f (f' (n : ℝ)) = ((a * b : ℤ) : ℝ) * n := by
  intro n
  rw [hf', show (b : ℝ) * n = ((b * n : ℤ) : ℝ) by push_cast; ring, hf]
  push_cast
  ring

/-- **F — descended to the phase circle, the self-relation of coefficient `n` is the self-cover
`frob n`.** The loop's multiplication by `n`, read modulo the deck, is the `n`-fold cover. -/
theorem frob_is_the_descended_self_relation (n : ℕ) (x : ℝ) :
    frob n (x : PhaseCircle) = ((n * x : ℝ) : PhaseCircle) := by
  rw [frob_apply, ← nsmul_eq_mul, AddCircle.coe_nsmul]

/-- **F — the invertible self-relations are the units** (re-exported at the deck, `g = 1`): these are
the ones the doubling argument excludes from generating. -/
theorem the_invertible_self_relations_are_units (f f' : ℝ →+ ℝ)
    (hpres : ∀ z, IsLatticePoint₁ 1 z → IsLatticePoint₁ 1 (f z))
    (hpres' : ∀ z, IsLatticePoint₁ 1 z → IsLatticePoint₁ 1 (f' z))
    (hinv : f' (f 1) = 1) : ∃ a : ℤ, f 1 = (a : ℝ) * 1 ∧ IsUnit a :=
  the_rank_one_hypothesis_is_derived 1 one_ne_zero f f' hpres hpres' hinv

/-- **F — a self-cover of degree `≥ 2` is not invertible.** So the self-relations the doubling
argument leaves standing are exactly the covers. -/
theorem covers_are_not_invertible (n : ℕ) (hn : 2 ≤ n) : ¬ IsUnit (n : ℤ) := by
  rw [Int.isUnit_iff]
  omega

/-! ## §2 — every orbit is a prime, and every prime an orbit -/

/-- **F (re-exported) — THE INDECOMPOSABLE SELF-RELATIONS ARE THE PRIMES.** A self-cover that is not a
nontrivial composite of self-covers is exactly a prime (both directions), there is no largest one, and
every self-cover is the composite of its prime ones. -/
theorem the_indecomposable_self_relations_are_the_primes :
    (∀ n, Indecomposable n ↔ Nat.Prime n) ∧
      (∀ N, ∃ n, N < n ∧ Indecomposable n) ∧
      (∀ n, n ≠ 0 → frob n =
        (n.primeFactorsList).foldr (fun p f => (frob p).comp f) (AddMonoidHom.id PhaseCircle)) :=
  m1_indecomposable_selfcovers_are_primes

/-! ## §3 — one ruler: the length of a return is the log of its multiplier -/

/-- The **ruler**: a return's length is the log of its own multiplier. -/
noncomputable def lengthOf (m : ℝ) : ℝ := Real.log m

/-- **F — the ruler measures the systole.** The full golden return `Mφ²` has multiplier
`returnEigen 3 1 = φ²`, and its length on the ruler is the systole. -/
theorem the_ruler_measures_the_systole :
    lengthOf (returnEigen 3 1) = RET.Convergence.GPNStrongNativePrimes.systole := by
  unfold lengthOf
  rw [← returnLength_two_is_log_multiplier]
  exact systole_from_orientation_order.2.2

/-- **F — the ruler measures the covers.** `frob n`'s lift is multiplication by `n`, so its multiplier
is `n` and its length is `log n`. -/
theorem the_ruler_measures_the_covers (n : ℕ) :
    (∀ x : ℝ, frob n (x : PhaseCircle) = ((n * x : ℝ) : PhaseCircle)) ∧
      lengthOf (n : ℝ) = Real.log n :=
  ⟨frob_is_the_descended_self_relation n, rfl⟩

/-- **F — the ruler turns composition into addition.** `frob a ∘ frob b = frob (a·b)`, and the
composite's length is the sum of the lengths. -/
theorem the_ruler_adds_under_composition (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (frob a).comp (frob b) = frob (a * b) ∧
      lengthOf ((a * b : ℕ) : ℝ) = lengthOf (a : ℝ) + lengthOf (b : ℝ) := by
  refine ⟨frob_comp a b, ?_⟩
  unfold lengthOf
  push_cast
  exact Real.log_mul (by exact_mod_cast ha) (by exact_mod_cast hb)

/-- **F (re-exported) — the least prime channel is primitive.** `log 2` is the least length among the
indecomposable self-covers and is not a repetition of a shorter one. -/
theorem the_least_channel_is_primitive :
    IsLeast RET.Convergence.PhiSystolicIndecomposableConvergence.arithPeriods (Real.log 2) ∧
      RET.Convergence.PhiSystolicIndecomposableConvergence.Primitive
        RET.Convergence.PhiSystolicIndecomposableConvergence.arithPeriods (Real.log 2) :=
  ⟨RET.Convergence.PhiSystolicIndecomposableConvergence.arith_systole,
   RET.Convergence.PhiSystolicIndecomposableConvergence.arith_systole_primitive⟩

/-! ## §4 — one doubling: the double cover's deck sign is the half-return -/

/-- **F — the double cover is `frob 2`.** -/
theorem dbl_is_frob_two (x : PhaseCircle) : dbl x = frob 2 x := by
  rw [frob_apply, two_nsmul]
  rfl

/-- **F — the deck of `frob 2` covers it**: `deckτ` is a deck transformation of the least
indecomposable self-cover. -/
theorem deckτ_is_a_deck_of_frob_two (x : PhaseCircle) : frob 2 (deckτ x) = frob 2 x := by
  rw [← dbl_is_frob_two, ← dbl_is_frob_two]
  exact deckτ_covers x

/-- **F — THE DOUBLE COVER'S DECK SIGN IS THE HALF-RETURN.** The nontrivial deck element of `frob 2`
multiplies the character by `halfTurn 1`, and `halfTurn 1 = det Mφ`: the orientation character of the
golden half-return. -/
theorem the_double_covers_deck_sign_is_the_half_return :
    (∀ x : PhaseCircle, fourier 1 (deckτ x) = halfTurn 1 * fourier 1 x) ∧
      halfTurn 1 = ((Matrix.det RET.Convergence.GL2ZMobiusOrbits.Mφ : ℤ) : ℂ) := by
  have h1 : halfTurn 1 = -1 := by linear_combination euler_identity_native
  refine ⟨fun x => ?_, euler_half_return⟩
  rw [deckτ_character_sign, h1]
  ring

/-- **F — THE TWO TWOS ARE ONE DOUBLING.** The least indecomposable self-cover has degree `2`, and the
least closing depth of the golden return is `2`. -/
theorem the_two_twos_are_one_doubling :
    IsLeast {n : ℕ | Indecomposable n} 2 ∧ IsLeast {k : ℕ | 0 < k ∧ Reinforcing k} 2 :=
  ⟨RET.Convergence.PhiSystolicIndecomposableConvergence.arithmetic_least_indecomposable,
   ⟨⟨by norm_num, orient_full⟩, fun k hk => minimal_closing_return k hk.1 hk.2⟩⟩

/-- **F — one `ℤ/2`, two multipliers.** At rank one the doubling's multiplier is `2`; at rank two it
is `φ²`. On the one ruler the seed lengths therefore differ: `log 2 < 2 log φ`. -/
theorem the_seed_lengths_differ :
    lengthOf 2 < RET.Convergence.GPNStrongNativePrimes.systole := by
  unfold lengthOf
  rw [RET.Convergence.GPNStrongNativePrimes.systole_eq,
    show 2 * Real.log Real.goldenRatio = Real.log (Real.goldenRatio ^ 2) by
      rw [Real.log_pow]; push_cast; ring]
  apply Real.log_lt_log (by norm_num)
  rw [Real.goldenRatio_sq]
  linarith [Real.one_lt_goldenRatio]

/-! ## §5 — ζ is the loop's self-relation zeta -/

/-- **F — ζ IS THE SUM OVER THE LOOP'S SELF-COVERS.** For `Re s > 1`, summing `e^{−s·ℓ}` over every
self-cover `frob (n+1)`, each measured on the ruler, gives `ζ(s)`. -/
theorem zeta_is_the_sum_over_the_self_covers {s : ℂ} (hs : 1 < s.re) :
    ∑' n : ℕ, Complex.exp (-(s * (lengthOf ((n + 1 : ℕ) : ℝ) : ℂ))) = riemannZeta s := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  congr 1
  funext n
  unfold lengthOf
  rw [← RET.Convergence.DynamicalZetaFromPrimeOrbits.natCast_cpow_eq_orbit_exp (n + 1)
    (Nat.succ_ne_zero n) s, Complex.cpow_neg, one_div]
  push_cast
  rfl

/-- **F — ζ IS THE PRODUCT OVER THE INDECOMPOSABLE SELF-COVERS.** For `Re s > 1`, the product of
`(1 − e^{−s·ℓ})⁻¹` over the self-covers that are not composites gives `ζ(s)` — indexed by
`Indecomposable`, a predicate stated from composition alone. -/
theorem zeta_is_the_product_over_the_indecomposable_self_covers {s : ℂ} (hs : 1 < s.re) :
    ∏' p : {n : ℕ // Indecomposable n},
        (1 - Complex.exp (-(s * (lengthOf ((p : ℕ) : ℝ) : ℂ))))⁻¹ = riemannZeta s := by
  rw [← RET.Convergence.DynamicalZetaFromPrimeOrbits.zeta_is_dynamical_zeta hs]
  exact (Equiv.subtypeEquivRight (fun n => indecomposable_iff_prime n)).tprod_eq
    (fun p : Nat.Primes => (1 - Complex.exp (-(s * (Real.log (p : ℕ) : ℂ))))⁻¹)

/-! ## §6 — capstone -/

/-- **F (capstone) — THE LOOP'S SELF-RELATIONS ARE THE PRIMES.**

(i) The loop relating to itself is multiplication by an integer, and composition multiplies.
(ii) The indecomposable self-covers are exactly the primes.
(iii) One ruler measures the systole and the covers, and it adds under composition.
(iv) The double cover's deck sign is the golden half-return's orientation character; the least
indecomposable degree and the least closing depth are both `2`; the seed lengths differ.
(v) For `Re s > 1`, ζ is the sum over the self-covers and the product over the indecomposable ones. -/
theorem the_loops_self_relations_are_the_primes :
    (∀ f : ℝ →+ ℝ, (∀ z, IsLatticePoint₁ 1 z → IsLatticePoint₁ 1 (f z)) →
      ∃ a : ℤ, ∀ n : ℤ, f (n : ℝ) = (a : ℝ) * n) ∧
    (∀ n, Indecomposable n ↔ Nat.Prime n) ∧
    (lengthOf (returnEigen 3 1) = RET.Convergence.GPNStrongNativePrimes.systole) ∧
    (∀ a b : ℕ, a ≠ 0 → b ≠ 0 →
      lengthOf ((a * b : ℕ) : ℝ) = lengthOf (a : ℝ) + lengthOf (b : ℝ)) ∧
    (∀ x : PhaseCircle, fourier 1 (deckτ x) = halfTurn 1 * fourier 1 x) ∧
    (halfTurn 1 = ((Matrix.det RET.Convergence.GL2ZMobiusOrbits.Mφ : ℤ) : ℂ)) ∧
    (IsLeast {n : ℕ | Indecomposable n} 2 ∧ IsLeast {k : ℕ | 0 < k ∧ Reinforcing k} 2) ∧
    (lengthOf 2 < RET.Convergence.GPNStrongNativePrimes.systole) ∧
    (∀ s : ℂ, 1 < s.re →
      ∑' n : ℕ, Complex.exp (-(s * (lengthOf ((n + 1 : ℕ) : ℝ) : ℂ))) = riemannZeta s) ∧
    (∀ s : ℂ, 1 < s.re →
      ∏' p : {n : ℕ // Indecomposable n},
        (1 - Complex.exp (-(s * (lengthOf ((p : ℕ) : ℝ) : ℂ))))⁻¹ = riemannZeta s) :=
  ⟨the_loops_self_relation_is_multiplication,
   indecomposable_iff_prime,
   the_ruler_measures_the_systole,
   fun a b ha hb => (the_ruler_adds_under_composition a b ha hb).2,
   the_double_covers_deck_sign_is_the_half_return.1,
   the_double_covers_deck_sign_is_the_half_return.2,
   the_two_twos_are_one_doubling,
   the_seed_lengths_differ,
   fun _ hs => zeta_is_the_sum_over_the_self_covers hs,
   fun _ hs => zeta_is_the_product_over_the_indecomposable_self_covers hs⟩

/-! ## Axiom footprint -/

#print axioms the_loops_self_relation_is_multiplication
#print axioms self_relations_compose_by_multiplication
#print axioms frob_is_the_descended_self_relation
#print axioms the_invertible_self_relations_are_units
#print axioms covers_are_not_invertible
#print axioms the_indecomposable_self_relations_are_the_primes
#print axioms the_ruler_measures_the_systole
#print axioms the_ruler_measures_the_covers
#print axioms the_ruler_adds_under_composition
#print axioms the_least_channel_is_primitive
#print axioms dbl_is_frob_two
#print axioms deckτ_is_a_deck_of_frob_two
#print axioms the_double_covers_deck_sign_is_the_half_return
#print axioms the_two_twos_are_one_doubling
#print axioms the_seed_lengths_differ
#print axioms zeta_is_the_sum_over_the_self_covers
#print axioms zeta_is_the_product_over_the_indecomposable_self_covers
#print axioms the_loops_self_relations_are_the_primes

end RET.Convergence.TheLoopsSelfRelationsAreThePrimes
