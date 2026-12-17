/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.SelfCoverPrimeIndecomposable — M1: the indecomposable
  self-covers of the phase circle ARE the primes (DERIVED, not posited).

This closes the open hole in `DynamicalZetaFromPrimeOrbits` / `RHAdelicFrobeniusIndexing`,
which index the self-relational flow's closed orbits by `frob p` *parameterized by a prime
`p`* — i.e. the prime-indexing is POSITED. The M1 milestone (handoff
`drafts/2026-06-07_r4a-native-handle-handoff/` §5) requires it DERIVED: a definition of
"self-stable indecomposable configuration" from `x(x)=x` + the phase-circle (Hopf U(1) fiber)
structure, with the bijection-to-primes a CONSEQUENCE.

## The construction

`frob n : θ ↦ n•θ` (`RHAdelicFrobeniusIndexing`) is the **n-fold self-cover** of the phase
circle — the n-fold self-closure ("full rotation, or multiple thereof"; its fixed-point
equation `frob n θ = θ` is `x(x)=x` at exponent `n`). The cover-tower composes multiplicatively
(`frob_comp : frob p ∘ frob q = frob (p·q)`), so `n ↦ frob n` is a monoid map
`(ℕ, ×, 1) → (self-covers, ∘, id)`, and it is INJECTIVE (`frob_injective`, via an
order-`d+1` torsion witness on the circle).

A self-cover is **`Indecomposable`** if it is not a nontrivial composite of self-covers —
`frob n = frob a ∘ frob b ⟹ a = 1 ∨ b = 1`. This predicate is stated purely from the
composition structure; the word "prime" does not appear in it.

## The derived bijection (the headline)

`indecomposable_iff_prime : Indecomposable n ↔ Nat.Prime n`. Primality is the CONCLUSION,
forced by `frob_comp` + injectivity (compositional indecomposability = multiplicative
irreducibility in `(ℕ,×)`, and `Irreducible n ↔ n.Prime`). And there is no largest one
(`infinitely_many_indecomposable`, Euclid). This DERIVES the prime-indexing that
`DynamicalZetaFromPrimeOrbits` previously posited.

## What is assumed (handoff §6.1)

"Indecomposable" is defined from the self-relation's composition only; "prime" is NOT in the
premise. The bijection is derived via the EXTERNAL theorem `Irreducible n ↔ n.Prime`. This is
the M2/M5-coin's single independent input (M1).

## R-α verification: see §R-alpha subsection at module bottom

**Status (2026-12):** this module is a native construction: the indecomposable self-covers are the primes, and `TheLoopsSelfRelationsAreThePrimes` proves their product is `riemannZeta` on `Re s > 1`. RH is open: the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved.
-/

import RET.Convergence.RHAdelicFrobeniusIndexing
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.SelfCoverPrimeIndecomposable

open RET.Convergence.RotationFlowEigenvalue
open RET.Convergence.RHAdelicFrobeniusIndexing

/-- Auxiliary: if two natural multiples agree on every point of the phase circle (with
`b ≤ a`), they are equal — proven by an order-`(a-b)+1` torsion witness `1/((a-b)+1)`,
whose order cannot divide `a-b` unless `a = b`. -/
private theorem nsmul_circle_inj_aux (a b : ℕ) (hba : b ≤ a)
    (h : ∀ θ : PhaseCircle, a • θ = b • θ) : a = b := by
  set d := a - b with hd
  have hab2 : a = b + d := by omega
  have hzero : ∀ θ : PhaseCircle, d • θ = 0 := by
    intro θ
    have hθ := h θ
    rw [hab2, add_nsmul] at hθ
    have hcancel : b • θ + d • θ = b • θ + 0 := by rw [add_zero]; exact hθ
    exact add_left_cancel hcancel
  by_contra hne
  have hdpos : 0 < d := by omega
  have hNpos : 0 < d + 1 := by omega
  have hzero0 : d • (((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) : AddCircle (1 : ℝ)) = 0 := hzero _
  have hdvd := addOrderOf_dvd_of_nsmul_eq_zero hzero0
  rw [AddCircle.addOrderOf_period_div hNpos] at hdvd
  have : d + 1 ≤ d := Nat.le_of_dvd hdpos hdvd
  omega

/-- **The self-cover map is injective.** `frob a = frob b ⟹ a = b`. -/
theorem frob_injective : Function.Injective frob := by
  intro a b hab
  have h : ∀ θ : PhaseCircle, a • θ = b • θ := by
    intro θ
    have hθ := DFunLike.congr_fun hab θ
    rwa [frob_apply, frob_apply] at hθ
  rcases le_total b a with hba | hab2
  · exact nsmul_circle_inj_aux a b hba h
  · exact (nsmul_circle_inj_aux b a hab2 (fun θ => (h θ).symm)).symm

/-- **`frob_comp` upgraded to an iff:** a self-cover is the composite of two self-covers iff
its index factors. The structural heart of "indecomposable ⟺ prime". -/
theorem frob_eq_comp_iff (n a b : ℕ) :
    frob n = (frob a).comp (frob b) ↔ n = a * b := by
  rw [frob_comp]
  exact ⟨fun h => frob_injective h, fun h => by rw [h]⟩

/-- A self-cover `frob n` (`n ≥ 2`) is **indecomposable** if it is not a nontrivial composite
of self-covers. Stated purely from the composition structure of self-relation — "prime" does
NOT appear. -/
def Indecomposable (n : ℕ) : Prop :=
  2 ≤ n ∧ ∀ a b : ℕ, frob n = (frob a).comp (frob b) → a = 1 ∨ b = 1

/-- **M1 (headline): the indecomposable self-covers ARE exactly the primes — DERIVED.**
Compositional indecomposability of `frob n` is multiplicative irreducibility of `n`, and
`Irreducible n ↔ n.Prime`. The prime-indexing of `DynamicalZetaFromPrimeOrbits` is now a
theorem, not a posit. -/
theorem indecomposable_iff_prime (n : ℕ) : Indecomposable n ↔ Nat.Prime n := by
  constructor
  · rintro ⟨hn2, hdec⟩
    rw [← Nat.irreducible_iff_nat_prime]
    refine ⟨?_, ?_⟩
    · rw [Nat.isUnit_iff]; omega
    · intro a b hab
      have hc : frob n = (frob a).comp (frob b) := (frob_eq_comp_iff n a b).mpr hab
      rcases hdec a b hc with h | h
      · exact Or.inl (Nat.isUnit_iff.mpr h)
      · exact Or.inr (Nat.isUnit_iff.mpr h)
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro a b hc
    have hab : n = a * b := (frob_eq_comp_iff n a b).mp hc
    rw [hab] at hp
    rcases Nat.prime_mul_iff.mp hp with ⟨_, hb⟩ | ⟨_, ha⟩
    · exact Or.inr hb
    · exact Or.inl ha

/-- **Infinitely many indecomposable self-covers** (Euclid, through the derived
characterization): no largest indecomposable self-cover. Matches the "infinite primes /
infinite spectral side" of the R4.a route. -/
theorem infinitely_many_indecomposable (N : ℕ) : ∃ n, N < n ∧ Indecomposable n := by
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes (N + 1)
  exact ⟨p, by omega, (indecomposable_iff_prime p).mpr hp⟩

/-- **Unique factorization realized as cover-composition.** `frob (l.prod)` is the composition
of the `frob`'s of `l` — so the self-covers form the free commutative monoid on the
indecomposables (= primes via `indecomposable_iff_prime`). -/
theorem frob_prod (l : List ℕ) :
    frob l.prod = l.foldr (fun p f => (frob p).comp f) (AddMonoidHom.id PhaseCircle) := by
  induction l with
  | nil => ext θ; simp [frob_apply]
  | cons p t ih =>
      rw [List.prod_cons, ← frob_comp, ih, List.foldr_cons]

/-- Every self-cover is the composition of its prime self-covers (its prime factorization,
realized in the composition monoid). -/
theorem frob_eq_prime_cover (n : ℕ) (hn : n ≠ 0) :
    frob n =
      (n.primeFactorsList).foldr (fun p f => (frob p).comp f) (AddMonoidHom.id PhaseCircle) := by
  conv_lhs => rw [← Nat.prod_primeFactorsList hn]
  exact frob_prod _

/-- **M1 assembled:** the indecomposable self-covers are exactly the primes, there are
infinitely many, and every self-cover factors uniquely into them. -/
theorem m1_indecomposable_selfcovers_are_primes :
    (∀ n, Indecomposable n ↔ Nat.Prime n) ∧
      (∀ N, ∃ n, N < n ∧ Indecomposable n) ∧
      (∀ n, n ≠ 0 → frob n =
        (n.primeFactorsList).foldr (fun p f => (frob p).comp f) (AddMonoidHom.id PhaseCircle)) :=
  ⟨indecomposable_iff_prime, infinitely_many_indecomposable, frob_eq_prime_cover⟩

#print axioms m1_indecomposable_selfcovers_are_primes

/-!
## §R-alpha verification

**REAL (0-sorry, 0-new-axiom; expect only `propext, Classical.choice, Quot.sound`):**
`frob_injective`, `frob_eq_comp_iff`, `indecomposable_iff_prime`,
`infinitely_many_indecomposable`, `frob_prod`, `frob_eq_prime_cover`,
`m1_indecomposable_selfcovers_are_primes`. The mathematical core — compositional
indecomposability of the self-cover `frob n` ⟺ `n` prime — is fully derived from the shipped
`frob_comp` + injectivity, via `Irreducible n ↔ n.Prime`. "Prime" never enters the definition
of `Indecomposable`.

**CANDIDATE (structural-shape, NOT graded here — for Verification):** the interpretation that
`frob n` IS the "self-stable Hopf configuration" of the handoff's M1 — i.e. that the
self-cover of the phase circle is the right model of a self-stable configuration of
self-relation. This module derives the prime-indexing GIVEN that identification; it does not
itself establish that `frob` is the unique/forced model of self-stability (that is the M1
modeling step, and the convergence with the Hopf-twist picture, to be graded separately).

**What this does for the route:** it removes the posit flagged in `DynamicalZetaFromPrimeOrbits`
("primes = indecomposable closed orbits" was asserted of `frob p`, prime-indexed). With the
indexing DERIVED, M1 is the single independent input; per the M2/M5-coin
(`drafts/2026-06-07_reinforcing-binary-rotation-spiral/M2_M5_COIN.md`), the spectral
identification (M5) then rests on the explicit-formula duality over THIS derived prime set, not
on a second independent posit. Does NOT prove RH; supplies M1.
-/

end RET.Convergence.SelfCoverPrimeIndecomposable
