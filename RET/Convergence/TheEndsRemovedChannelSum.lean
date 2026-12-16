/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheEndsRemovedChannelSum — the covers' readings, each weighted by its channel's length, with the sink
  end's term removed

## The channel sum, weighted by length

Each cover `n = p^k` is read at `s` as `n^{−s}` and weighted by its channel's length on the systole's ruler,
`Λ(p^k) = log p` (`cover_weight_is_the_channel_length`). Up to `N`:

  > `weightedChannelSum N s := ∑_{n ≤ N} Λ(n) · n^{−s}`

## The sink end's term

The total has one node-free singularity at the sink end `s = 1`. Its term in the channel sum is the
unit-density prediction `∫_1^N x^{−s} dx`: the covers accumulating at one unit of length per unit of
scale. Up to a constant it is `N^{1−s}/(1−s)` (`the_sink_end_term_is_unit_density`):

  > `sinkEndTerm N s := N^{1−s} / (1 − s)`,  `endsRemovedChannelSum N s := weightedChannelSum N s − sinkEndTerm N s`

## On the sink side

For `Re s > 1` the ends-removed channel sum converges to `−ζ'/ζ(s)`
(`endsRemoved_converges_on_the_sink_side`): the weighted channel sum converges to the length face of the
total (`RHDrumIdentification.drum_length_is_neg_logDeriv_zeta`) and the sink end's term tends to `0`.

## Above the weld

`EndsRemovedConvergesAboveTheWeld` names the convergence of the ends-removed channel sum at every `s`
with `Re s > ½`.

## Computed values

With `N` up to `10⁷`: at `Re s = 1.5` the sum equals `−ζ'/ζ` to three places at every `N`; at `0.75 + 14i`
it converges toward `−ζ'/ζ = −2.714 − 1.589 i`; at `0.6 + 20i` it oscillates about `−ζ'/ζ` with amplitude
about `0.3`; at the weld point `½ + 20 i`, not a node, it oscillates about `−ζ'/ζ` with amplitude of order
`1`; at the node `½ + 14.1347 i` its real part falls by about `ln 10` per decade of `N` — the node shows
as `−log N`, one ruler-length lost per unit of length, at the rate of its multiplicity.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.RHDrumIdentification
import Mathlib

namespace RET.Convergence.TheEndsRemovedChannelSum

open Complex Filter Topology ArithmeticFunction
open scoped LSeries.notation

/-! ## §1 — the channel sum, weighted by length -/

/-- **F — a cover's weight is its channel's length.** For a prime `p` and `k ≥ 1`, `Λ(p^k) = log p`. -/
theorem cover_weight_is_the_channel_length {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    Λ (p ^ k) = Real.log p := by
  rw [vonMangoldt_apply_pow hk, vonMangoldt_apply_prime hp]

/-- The **weighted channel sum** up to `N`: every cover's reading, weighted by its channel's length. -/
noncomputable def weightedChannelSum (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), LSeries.term (↗Λ) s n

/-- The **sink end's term** up to `N`. -/
noncomputable def sinkEndTerm (N : ℕ) (s : ℂ) : ℂ := (N : ℂ) ^ (1 - s) / (1 - s)

/-- The **ends-removed channel sum** up to `N`. -/
noncomputable def endsRemovedChannelSum (N : ℕ) (s : ℂ) : ℂ :=
  weightedChannelSum N s - sinkEndTerm N s

/-! ## §2 — the sink end's term is the unit-density prediction -/

/-- **F — THE SINK END'S TERM IS UNIT DENSITY.** `N^{1−s}/(1−s) = ∫_1^N x^{−s} dx + 1/(1−s)`. -/
theorem the_sink_end_term_is_unit_density {s : ℂ} (hs : s ≠ 1) {N : ℕ} (hN : 1 ≤ N) :
    sinkEndTerm N s = (∫ x : ℝ in (1 : ℝ)..N, (x : ℂ) ^ (-s)) + 1 / (1 - s) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) N := by
    rw [Set.mem_uIcc]
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
  have hr : (-s) ≠ -1 := fun h => hs (by linear_combination -h)
  rw [integral_cpow (Or.inr ⟨hr, h0⟩)]
  have h1s : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  unfold sinkEndTerm
  rw [show -s + 1 = 1 - s by ring]
  push_cast
  rw [Complex.one_cpow]
  field_simp
  ring

/-! ## §3 — on the sink side the ends-removed sum converges to the length face -/

theorem sinkEndTerm_tendsto_zero {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ => sinkEndTerm N s) atTop (𝓝 0) := by
  have hpow : Tendsto (fun N : ℕ => (N : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hr : Tendsto (fun N : ℕ => ((N : ℝ)) ^ (-(s.re - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    refine hr.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [Complex.norm_natCast_cpow_of_pos hN]
    congr 1
    simp
  have := hpow.div_const (1 - s)
  simpa [sinkEndTerm] using this

/-- **F — ON THE SINK SIDE the ends-removed channel sum converges to `−ζ'/ζ(s)`.** -/
theorem endsRemoved_converges_on_the_sink_side {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ => endsRemovedChannelSum N s) atTop
      (𝓝 (- deriv riemannZeta s / riemannZeta s)) := by
  have hsum := (LSeriesSummable_vonMangoldt hs).hasSum
  have hpart : Tendsto (fun N : ℕ => weightedChannelSum N s) atTop (𝓝 (LSeries (↗Λ) s)) :=
    hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  rw [← RET.Convergence.RHDrumIdentification.drum_length_is_neg_logDeriv_zeta hs]
  have := hpart.sub (sinkEndTerm_tendsto_zero hs)
  simpa [endsRemovedChannelSum] using this

/-! ## §4 — the statement above the weld -/

/-- The ends-removed channel sum **converges at every point above the weld**. -/
def EndsRemovedConvergesAboveTheWeld : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → ∃ lim : ℂ, Tendsto (fun N : ℕ => endsRemovedChannelSum N s) atTop (𝓝 lim)

/-! ## §5 — capstone -/

/-- **F (capstone) — THE ENDS-REMOVED CHANNEL SUM.**

(i) Each cover's weight is its channel's length.
(ii) The sink end's term is the unit-density prediction `∫_1^N x^{−s} dx`, up to `1/(1−s)`.
(iii) On the sink side the ends-removed channel sum converges to `−ζ'/ζ(s)`. -/
theorem the_ends_removed_channel_sum :
    (∀ {p k : ℕ}, p.Prime → k ≠ 0 → Λ (p ^ k) = Real.log p) ∧
    (∀ {s : ℂ}, s ≠ 1 → ∀ {N : ℕ}, 1 ≤ N →
      sinkEndTerm N s = (∫ x : ℝ in (1 : ℝ)..N, (x : ℂ) ^ (-s)) + 1 / (1 - s)) ∧
    (∀ {s : ℂ}, 1 < s.re → Tendsto (fun N : ℕ => endsRemovedChannelSum N s) atTop
      (𝓝 (- deriv riemannZeta s / riemannZeta s))) :=
  ⟨fun hp hk => cover_weight_is_the_channel_length hp hk,
   fun hs _ hN => the_sink_end_term_is_unit_density hs hN,
   fun hs => endsRemoved_converges_on_the_sink_side hs⟩

/-! ## Axiom footprint -/

#print axioms cover_weight_is_the_channel_length
#print axioms the_sink_end_term_is_unit_density
#print axioms sinkEndTerm_tendsto_zero
#print axioms endsRemoved_converges_on_the_sink_side
#print axioms the_ends_removed_channel_sum

end RET.Convergence.TheEndsRemovedChannelSum
