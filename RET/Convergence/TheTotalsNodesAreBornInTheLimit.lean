/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheTotalsNodesAreBornInTheLimit — the closed stages are nodeless, they converge to the total where
  the channel sum converges, a node can be born only where the stages' log diverges, and the weld is
  exactly where the doubled covers stop being absolutely summable

## The closed stages

`closedStage P s := ∏_{p < P prime} (1 − p^{−s})⁻¹`, the presentation of the covers built from the prime
covers below `P` (`TheLiteralPresentationIsCompositionClosed`). Each stage is the exponential of its
channel sum, `closedStage P s = exp (∑_{p<P} −log (1 − p^{−s}))` (`closedStage_eq_exp_channelSum`), and
has no node on `Re s > 0` (`closedStage_ne_zero`).

## Where the stages converge, no node is born

On `Re s > 1` the stages converge to the total (`stages_converge_on_the_sink_side`) and the total has no
node there (`no_node_on_the_sink_side`).

In general: a node is a limit `0` of nodeless stages, and it forces the stages' logs to diverge — if the
logs converged to some `L`, the stages would converge to `exp L ≠ 0` (`a_node_requires_log_divergence`).
So the total's nodes are born only in the limit, and only where the channel sum stops converging.

## The weld is where the doubled covers stop being absolutely summable

The channel sum `∑_p −log (1 − p^{−s}) = ∑_p ∑_k p^{−ks}/k` is a sum over the prime covers and their
iterates `frob p ∘ ⋯ ∘ frob p = frob (p^k)`. The doubled covers `frob (p²)` read with modulus `p^{−2 Re s}`
(`doubled_cover_reading_norm`), and

  > `∑_p p^{−2σ}` converges **iff** `σ > ½` (`doubled_covers_summable_iff`).

So the weld `Re s = ½` is exactly the boundary of absolute summability of the doubled covers — the
self-relation composed with itself once, at every channel. Above it the iterated covers (`k ≥ 2`)
converge absolutely, and whether a node can be born there is decided by the first-order channel sum
alone; at and below it the doubled covers themselves stop converging absolutely.

## Computed values

At `s = ½ + 14.1347 i` (a node of the total) and at `½ + 20 i` (not a node) the stages do not settle as
`P` grows to `10⁷`; at `Re s = 0.75` they stay near `|ζ(s)|`; at `Re s = 1.5` they converge exactly. The
non-convergence on the weld is driven by the sink end's term in the channel sum, of size
`x^{1−s} / ((1 − s) log x)`, from the pole of the total at `s = 1` — the same end term the heat trace
needed removed (`TheLoopsHeatTraceIsTheCompletedZeta.endsRemoved`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheLiteralPresentationIsCompositionClosed
import Mathlib

namespace RET.Convergence.TheTotalsNodesAreBornInTheLimit

open Complex Filter Topology
open RET.Convergence.TheLiteralPresentationIsCompositionClosed (prime_cover_reading_lt_one)

/-! ## §1 — the closed stages -/

/-- The **closed stage** below `P`: the product over the prime covers below `P`. -/
noncomputable def closedStage (P : ℕ) (s : ℂ) : ℂ := ∏ p ∈ P.primesBelow, (1 - (p : ℂ) ^ (-s))⁻¹

/-- The **channel sum** below `P`: the log of the closed stage, channel by channel. -/
noncomputable def channelSum (P : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ P.primesBelow, -Complex.log (1 - (p : ℂ) ^ (-s))

theorem one_sub_prime_reading_ne_zero {s : ℂ} (hs : 0 < s.re) {p : ℕ} (hp : p.Prime) :
    1 - (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have hlt := prime_cover_reading_lt_one hs hp
  rw [show (p : ℂ) ^ (-s) = 1 by linear_combination -h, norm_one] at hlt
  exact lt_irrefl _ hlt

/-- **F — each closed stage is the exponential of its channel sum.** -/
theorem closedStage_eq_exp_channelSum {s : ℂ} (hs : 0 < s.re) (P : ℕ) :
    closedStage P s = Complex.exp (channelSum P s) := by
  unfold closedStage channelSum
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Complex.exp_neg, Complex.exp_log
    (one_sub_prime_reading_ne_zero hs (Nat.prime_of_mem_primesBelow hp))]

/-- **F — the closed stages are nodeless on `Re s > 0`.** -/
theorem closedStage_ne_zero {s : ℂ} (hs : 0 < s.re) (P : ℕ) : closedStage P s ≠ 0 := by
  rw [closedStage_eq_exp_channelSum hs]
  exact Complex.exp_ne_zero _

/-! ## §2 — where the stages converge, no node is born -/

/-- **F — on the sink side `Re s > 1` the stages converge to the total.** -/
theorem stages_converge_on_the_sink_side {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun P : ℕ => closedStage P s) atTop (𝓝 (riemannZeta s)) :=
  riemannZeta_eulerProduct hs

/-- **F — and the total has no node there.** -/
theorem no_node_on_the_sink_side {s : ℂ} (hs : 1 < s.re) : riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_of_one_lt_re hs

/-- **F — A NODE REQUIRES THE LOGS TO DIVERGE.** If nodeless stages `a P = exp (b P)` tend to `0`, the
logs `b P` converge to no limit. -/
theorem a_node_requires_log_divergence (a b : ℕ → ℂ) (hab : ∀ P, a P = Complex.exp (b P))
    (h0 : Tendsto a atTop (𝓝 0)) : ¬ ∃ L : ℂ, Tendsto b atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hexp : Tendsto a atTop (𝓝 (Complex.exp L)) := by
    have := (Complex.continuous_exp.tendsto L).comp hL
    refine this.congr fun P => ?_
    simp [hab P]
  exact Complex.exp_ne_zero L (tendsto_nhds_unique hexp h0)

/-- **F — for the total's closed stages:** a node, as a limit `0` of the stages, requires the channel
sums to diverge. -/
theorem a_node_of_the_stages_requires_the_channel_sum_to_diverge {s : ℂ} (hs : 0 < s.re)
    (h0 : Tendsto (fun P : ℕ => closedStage P s) atTop (𝓝 0)) :
    ¬ ∃ L : ℂ, Tendsto (fun P : ℕ => channelSum P s) atTop (𝓝 L) :=
  a_node_requires_log_divergence _ _ (fun P => closedStage_eq_exp_channelSum hs P) h0

/-! ## §3 — the weld is where the doubled covers stop being absolutely summable -/

/-- **F — the doubled cover `frob (p²)` reads with modulus `p^{−2 Re s}`.** -/
theorem doubled_cover_reading_norm (s : ℂ) {p : ℕ} (hp : p.Prime) :
    ‖(((p ^ 2 : ℕ)) : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-(2 * s.re)) := by
  rw [Complex.norm_natCast_cpow_of_pos (pow_pos hp.pos 2), Complex.neg_re]
  push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  ring_nf

/-- **F — THE WELD IS THE BOUNDARY OF THE DOUBLED COVERS.** `∑_p p^{−2σ}` converges iff `σ > ½`. -/
theorem doubled_covers_summable_iff (σ : ℝ) :
    Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-(2 * σ))) ↔ 1 / 2 < σ := by
  constructor
  · intro h
    by_contra hle
    rw [not_lt] at hle
    apply Nat.Primes.not_summable_one_div
    refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) h
    have hp1 : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.one_lt.le
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  · intro h
    have hN : Summable (fun n : ℕ => ((n : ℝ) ^ (2 * σ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    have hsub := hN.comp_injective (Subtype.val_injective : Function.Injective (fun p : Nat.Primes => (p : ℕ)))
    refine hsub.congr fun p => ?_
    simp only [Function.comp_apply]
    rw [Real.rpow_neg (by positivity)]

/-- **F — in the reading's terms:** the doubled covers' readings are absolutely summable iff
`Re s > ½`. -/
theorem doubled_cover_readings_summable_iff (s : ℂ) :
    Summable (fun p : Nat.Primes => ‖((((p : ℕ) ^ 2 : ℕ)) : ℂ) ^ (-s)‖) ↔ 1 / 2 < s.re := by
  rw [← doubled_covers_summable_iff]
  refine summable_congr fun p => ?_
  exact doubled_cover_reading_norm s p.prop

/-! ## §4 — capstone -/

/-- **F (capstone) — THE TOTAL'S NODES ARE BORN IN THE LIMIT.**

(i) Each closed stage is the exponential of its channel sum and is nodeless on `Re s > 0`.
(ii) On the sink side the stages converge to the total, which has no node there.
(iii) A node of the stages' limit requires the channel sums to diverge.
(iv) The doubled covers are absolutely summable exactly on `Re s > ½`: the weld is their boundary. -/
theorem the_totals_nodes_are_born_in_the_limit :
    (∀ s : ℂ, 0 < s.re → ∀ P : ℕ, closedStage P s = Complex.exp (channelSum P s) ∧
      closedStage P s ≠ 0) ∧
    (∀ s : ℂ, 1 < s.re → Tendsto (fun P : ℕ => closedStage P s) atTop (𝓝 (riemannZeta s)) ∧
      riemannZeta s ≠ 0) ∧
    (∀ s : ℂ, 0 < s.re → Tendsto (fun P : ℕ => closedStage P s) atTop (𝓝 0) →
      ¬ ∃ L : ℂ, Tendsto (fun P : ℕ => channelSum P s) atTop (𝓝 L)) ∧
    (∀ s : ℂ, Summable (fun p : Nat.Primes => ‖((((p : ℕ) ^ 2 : ℕ)) : ℂ) ^ (-s)‖) ↔ 1 / 2 < s.re) :=
  ⟨fun _ hs P => ⟨closedStage_eq_exp_channelSum hs P, closedStage_ne_zero hs P⟩,
   fun _ hs => ⟨stages_converge_on_the_sink_side hs, no_node_on_the_sink_side hs⟩,
   fun _ hs h0 => a_node_of_the_stages_requires_the_channel_sum_to_diverge hs h0,
   doubled_cover_readings_summable_iff⟩

/-! ## Axiom footprint -/

#print axioms closedStage_eq_exp_channelSum
#print axioms closedStage_ne_zero
#print axioms stages_converge_on_the_sink_side
#print axioms no_node_on_the_sink_side
#print axioms a_node_requires_log_divergence
#print axioms a_node_of_the_stages_requires_the_channel_sum_to_diverge
#print axioms doubled_cover_reading_norm
#print axioms doubled_covers_summable_iff
#print axioms doubled_cover_readings_summable_iff
#print axioms the_totals_nodes_are_born_in_the_limit

end RET.Convergence.TheTotalsNodesAreBornInTheLimit
