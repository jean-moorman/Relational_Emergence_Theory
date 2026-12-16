/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.BurstDepthIsTheAspectResolvingModulus — exactly one modulus in the 3-tower resolves
  three strata, and it is `3²`

The tower's ladder is uniform. `FractalRecursionIsForcedByTheCollapse.resolution_succ` and
`resolution_strictMono` give `3, 9, 27, …` with each rung strictly finer than the last, and
`GCCPriorPosterior.prior_ne_posterior_pow` puts the prior/posterior split at **every** rung
`3^(k+1)`. So neither the ladder nor the prior/posterior weld distinguishes a level — which is
Principle XI doing its job, and is why "the return welds to the posterior ambient" cannot by itself
name a depth. That argument is circular: it yields `3^(k+1)` for whatever `k` was already assumed.

**What is not uniform is the stratification.** `GCCPriorPosterior` §G3 shows `ZMod 9` splitting into
exactly three 3-adic valuation strata — the units `{1,2,4,8,7,5}`, the middle `{3,6}`, and `{0}` —
and states the consequence: this forces the structural reading `9 = 3²` (the trinary self-relating)
over the representational `9 = 10−1`, because the strata are cut by the prime `3` and not by the
number base. That block is stated for `9` alone.

This module supplies the general count and the uniqueness it yields:

  `strata_card : (strata k).card = k + 1`
  `three_strata_iff : (strata k).card = 3 ↔ k = 2`

Read `ZMod 3^k` as a number of `k` ternary digits; the valuation asks how many trailing zeros it
carries, so the degrees of divisibility by `3` number `k + 1`. One digit gives only
divisible-or-not, a binary; three digits give four degrees. **Two ternary digits is the unique
window in which divisibility by `3` is itself a three-fold distinction** — the trinary made able to
host a trinary, which is exactly what "the trinary self-relating" says.

**A second route, sharing no step.** `CA0SkeletonIsTetrahedron` decides the generator skeleton:
`gen_DS_missing` (no direct discrete–spectral generating edge) with `gen_bridge_path`
(`D → B → S` exists). So the forward path has length two and admits no length-one shortcut, and a
return closing it in one event is a two-rung event. One route counts valuation strata, the other
counts the skeleton's path length; both land on `k = 2`.

## Honest scope

F (0-sorry, this module): the capped valuation and its bounds; the strata count `k + 1`; the
uniqueness `card = 3 ↔ k = 2`; the re-exported `ZMod 9` strata and skeleton path facts; the
capstone.

IDENTIFIED (the reading, not proved here): that the modulus a return across the three aspects must
run at is the *aspect-resolving* one — the one whose own collapse distinguishes three strata, one
per aspect. The counting and the uniqueness are theorems; that this is the modulus a wave-scale
return occupies is the domain identification. No domain term occurs in any theorem.
-/

import RET.Neuro.FractalRecursionIsForcedByTheCollapse
import RET.Convergence.GCCPriorPosterior
import RET.Convergence.CA0SkeletonIsTetrahedron
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.BurstDepthIsTheAspectResolvingModulus

open RET.Convergence.GCCPriorPosterior
  (six_cycle_eq_v3_zero two_cycle_eq_v3_one fixed_eq_v3_two prior_ne_posterior_pow)
-- `Vertex` is not defined in the skeleton module — it is opened there from `CA0Geom.MultiGraph`,
-- so it must be opened from its own home or the whole `open` list fails silently.
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Convergence.CA0SkeletonIsTetrahedron (GenAdj gen_DS_missing gen_bridge_path)

/-! ## §1 — the capped 3-adic valuation

`v3cap k n` counts how many of `3¹, …, 3ᵏ` divide `n`. For `n` with valuation `m < k` that is `m`;
for `n = 0`, which every power divides, it is `k`. So it is `min k (v₃ n)` with the convention that
puts `0` at the top stratum rather than the bottom — which is the convention the collapse forces,
since `0` is the fixed point of the doubling orbit (`fixed_eq_v3_two`). -/

/-- The **capped valuation**: how many of `3¹ … 3ᵏ` divide `n`. -/
def v3cap (k n : ℕ) : ℕ := ((Finset.range k).filter (fun j => 3 ^ (j + 1) ∣ n)).card

/-- **F — the capped valuation never exceeds the cap.** -/
theorem v3cap_le (k n : ℕ) : v3cap k n ≤ k := by
  unfold v3cap
  calc ((Finset.range k).filter (fun j => 3 ^ (j + 1) ∣ n)).card
      ≤ (Finset.range k).card := Finset.card_filter_le _ _
    _ = k := Finset.card_range k

/-- **F — zero sits at the top stratum.** Every power divides it, so it is capped. -/
theorem v3cap_zero (k : ℕ) : v3cap k 0 = k := by
  unfold v3cap
  rw [Finset.filter_true_of_mem (fun j _ => dvd_zero _)]
  exact Finset.card_range k

/-- **F — a pure power sits at its own stratum**, for every exponent up to the cap. -/
theorem v3cap_pow (k j : ℕ) (h : j ≤ k) : v3cap k (3 ^ j) = j := by
  unfold v3cap
  have hset : (Finset.range k).filter (fun i => 3 ^ (i + 1) ∣ 3 ^ j) = Finset.range j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, hd⟩
      have := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 3)).mp hd
      omega
    · intro hij
      exact ⟨by omega, pow_dvd_pow 3 (by omega)⟩
  rw [hset, Finset.card_range]

/-! ## §2 — the strata of `ZMod 3^k`, and there are exactly `k + 1`

The residues of `ZMod 3^k` are `{0, …, 3^k − 1}`, so the strata are the image of the capped
valuation over that range. -/

/-- The **strata** of the `k`-th rung: the valuations its residues realise. -/
def strata (k : ℕ) : Finset ℕ := (Finset.range (3 ^ k)).image (v3cap k)

/-- **F — the strata are exactly `0, 1, …, k`.** Upward: the valuation is capped. Downward: `3^j`
realises stratum `j` for every `j < k`, and `0` realises the top one. -/
theorem strata_eq (k : ℕ) : strata k = Finset.range (k + 1) := by
  ext j
  simp only [strata, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨n, -, rfl⟩
    exact Nat.lt_succ_of_le (v3cap_le k n)
  · intro hj
    rcases Nat.lt_or_ge j k with h | h
    · exact ⟨3 ^ j, Nat.pow_lt_pow_right (by norm_num) h, v3cap_pow k j (le_of_lt h)⟩
    · have hjk : j = k := by omega
      refine ⟨0, ?_, ?_⟩
      · positivity
      · rw [v3cap_zero, hjk]

/-- **F — THE COUNT.** The `k`-th rung of the tower resolves exactly `k + 1` strata. -/
theorem strata_card (k : ℕ) : (strata k).card = k + 1 := by
  rw [strata_eq, Finset.card_range]

/-- **F — the low rungs, explicitly.** One ternary digit gives a *binary* — divisible or not;
three digits give four degrees. -/
theorem strata_card_one : (strata 1).card = 2 := by rw [strata_card]
theorem strata_card_two : (strata 2).card = 3 := by rw [strata_card]
theorem strata_card_three : (strata 3).card = 4 := by rw [strata_card]

/-! ## §3 — uniqueness: only `3²` resolves a trinary -/

/-- **F — THE UNIQUENESS.** Exactly one rung of the tower has a three-fold stratification, and it
is the second: `k = 2`, modulus `3² = 9`. This is what the uniform ladder and the uniform
prior/posterior split provably cannot supply. -/
theorem three_strata_iff (k : ℕ) : (strata k).card = 3 ↔ k = 2 := by
  rw [strata_card]; omega

/-- **F — and the modulus that rung carries is `9`.** -/
theorem aspect_resolving_modulus : 3 ^ 2 = 9 := by norm_num

/-- **F — the ladder itself is silent on which rung.** Every rung is strictly finer than the one
above and every rung carries the prior/posterior split, so neither can name a depth. Recorded so
the uniqueness above is not mistaken for something the ladder already gave. -/
theorem ladder_does_not_select (k : ℕ) :
    (0 : ℤ) ≠ 3 ^ (k + 1) ∧ (strata k).card < (strata (k + 1)).card := by
  refine ⟨prior_ne_posterior_pow k, ?_⟩
  rw [strata_card, strata_card]
  omega

/-! ## §4 — the shipped `ZMod 9` strata, re-exported

`GCCPriorPosterior` §G3 decides the three strata of `ZMod 9` directly, by the prime `3` rather than
by the number base. Our count at `k = 2` agrees with it. -/

/-- **F (re-exported) — the three strata of `ZMod 9`**: the units, the middle, and the fixed point. -/
theorem zmod9_three_strata :
    ({1, 2, 4, 8, 7, 5} : Finset (ZMod 9)) =
        Finset.univ.filter (fun x : ZMod 9 => ¬ (3 ∣ x.val)) ∧
    ({3, 6} : Finset (ZMod 9)) =
        Finset.univ.filter (fun x : ZMod 9 => 3 ∣ x.val ∧ x ≠ 0) ∧
    ({0} : Finset (ZMod 9)) = Finset.univ.filter (fun x : ZMod 9 => x = 0) :=
  ⟨six_cycle_eq_v3_zero, two_cycle_eq_v3_one, fixed_eq_v3_two⟩

/-- **F — the general count reproduces the shipped one at `k = 2`.** Two descriptions of the same
three strata: `GCCPriorPosterior` decides them as sets, this module counts them for every rung. -/
theorem agrees_with_shipped_zmod9 : (strata 2).card = 3 ∧ 3 ^ 2 = 9 :=
  ⟨strata_card_two, aspect_resolving_modulus⟩

/-! ## §5 — the second route: the skeleton's path length is two -/

/-- **F (re-exported) — the forward path is two steps and admits no shortcut.** The discrete and
spectral vertices are not generator-adjacent, and the discrete vertex reaches the spectral one
through the bridge. So a return closing that path in one event closes **two** rungs. -/
theorem view_path_is_length_two :
    ¬ GenAdj Vertex.D Vertex.S ∧ (GenAdj Vertex.D Vertex.B ∧ GenAdj Vertex.B Vertex.S) :=
  ⟨gen_DS_missing, gen_bridge_path⟩

/-! ## §6 — capstone -/

/-- **F (capstone) — `3²` is the unique aspect-resolving modulus of the tower.**

(i) The `k`-th rung resolves exactly `k + 1` strata.
(ii) Hence exactly one rung resolves three, and it is `k = 2` — modulus `3² = 9`.
(iii) The ladder cannot supply this: every rung is strictly finer than the last and every rung
carries the prior/posterior split, so neither distinguishes a depth.
(iv) The shipped `ZMod 9` stratification agrees, decided by the prime `3` rather than the base.
(v) Independently, the generator skeleton's forward path `D → B → S` has length two with no
length-one shortcut, so a return closing it is a two-rung event.

Two routes with no shared step — one counts valuation strata, the other counts the skeleton's path
length — and both give `k = 2`. -/
theorem burst_depth_is_the_aspect_resolving_modulus :
    (∀ k : ℕ, (strata k).card = k + 1) ∧
    (∀ k : ℕ, (strata k).card = 3 ↔ k = 2) ∧
    (∀ k : ℕ, (0 : ℤ) ≠ 3 ^ (k + 1) ∧ (strata k).card < (strata (k + 1)).card) ∧
    ((strata 2).card = 3 ∧ 3 ^ 2 = 9) ∧
    (¬ GenAdj Vertex.D Vertex.S ∧ (GenAdj Vertex.D Vertex.B ∧ GenAdj Vertex.B Vertex.S)) :=
  ⟨strata_card, three_strata_iff, ladder_does_not_select, agrees_with_shipped_zmod9,
   view_path_is_length_two⟩

/-! ## Axiom footprint -/

#print axioms v3cap_le
#print axioms v3cap_zero
#print axioms v3cap_pow
#print axioms strata_eq
#print axioms strata_card
#print axioms three_strata_iff
#print axioms ladder_does_not_select
#print axioms zmod9_three_strata
#print axioms agrees_with_shipped_zmod9
#print axioms view_path_is_length_two
#print axioms burst_depth_is_the_aspect_resolving_modulus

end RET.Neuro.BurstDepthIsTheAspectResolvingModulus
