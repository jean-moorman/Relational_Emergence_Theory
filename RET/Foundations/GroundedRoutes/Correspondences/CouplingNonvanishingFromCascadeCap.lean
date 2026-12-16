/-
Copyright (c) 2026 RET program. GPL-3.0.

# CouplingNonvanishingFromCascadeCap — the coupling is nonzero because its channel set is CAPPED,
  and the arithmetic face of the same Euler product at the same scale is not

## One Euler factor, two channel sets

`ScalingCascadePrimeConvergence.eulerFactor ℓ s = (channelEigenvalue ℓ)^{−s} = exp(−sℓ)` is one
function on the one length→eigenvalue spectrum, evaluated on two channel sets:

  * the **arithmetic** channels — a prime `p` is the channel of length `log p`, weight `p^{−s}`
    (`prime_euler_factor`);
  * the **geometric** channels — cascade level `k` is the channel of length `c_k = 2 log ρ_k`, the
    systole, weight `ρ_k^{−2s}`. (Its `2` is the orientation character's order —
    `OrientationBinaryAndSystoleDoubling.minimal_closing_return` — not the Selberg convention.)

`ScaleBridgeMultiViewZeta` builds the coupling as the inverse Ruelle zeta of the geometric channels
at the canonical scale `s = 1`: `g = ∏_k (1 − ρ_k^{−2})`. That product **is** the Euler product of
the shipped `eulerFactor` at `s = 1` (`zetaFactor_eq_euler_complement`, `g_eq_cascade_product`), so
the coupling and `1/ζ` are one object read on the two channel sets at one scale.

## The contrast, and where it comes from

At `s = 1` the two faces come apart, and they come apart on **cardinality**:

  * **geometric — finite.** The cascade has four channels (`ℝ→ℂ→ℍ→𝕆`, capped by Hurwitz 1898 =
    Adams 1960). A *finite* product of factors `1 − e^{−ℓ}` with `ℓ > 0` is positive, with no
    convergence condition to check at all (`finite_euler_product_pos`). Hence `0 < g`
    (`coupling_pos_from_cap`) — derived from the finiteness of the index, not read off the value.
  * **arithmetic — infinite, and divergent.** The transfer trace over the prime channels at `s = 1`
    is `Σ_p 1/p`, which is not summable (`prime_trace_not_summable`). That divergence is ζ's pole at
    `s = 1`; the arithmetic Euler product carries nothing there.

So the coupling's **non-vanishing** — its existence, not its value — is the Cayley–Dickson cap. Were
the generative channels an infinite family the way the primes are, the canonical-scale product would
supply no coupling. The cap is RET's most over-determined boundary (Hurwitz = Adams, Principle 4's
over-determination at the boundary), and it is load-bearing here.

## The canonical scale is the terminal endpoint

`s = 1` is not a convention. On the scale role it is `identity`
(`RHConverterFixedPointAssembly.identity = 1`), the sink end of the `0 → 1` arrow whose source end is
`empty = 0` and whose source↔sink reflection `feScale` exchanges the two
(`canonical_scale_is_terminal`). The coupling is read at the fully-realized end of the very scale
whose midpoint `½` is where self-relational content sits — and that end is exactly where the
arithmetic face diverges.

## The running introduces no new structure

`UnisonScaleFlow.flowFactor r s = 1 − r^{−2s}` is the *same* Euler factor at the *same* channel
length, with only `s` varying (`flowFactor_eq_euler_complement`), so the whole scale flow is
`g(s) = ∏_i (1 − eulerFactor c_i s)` over the same capped set (`couplingFlow_eq_cascade_product`),
positive at every scale (`coupling_pos_from_cap_at_every_scale`). The running *rate* likewise reduces
to `(c·w)/(1−w)` in the channel length `c` and its weight `w` (`runRate_eq_length_times_weight`). So
the only `2` anywhere in the shipped running is the systole's — the orientation character's order —
and what remains undetermined in the running is `Δs` alone.

## Verification

0-sorry, 0-new-axiom, no `native_decide`; every capstone `{propext, Classical.choice, Quot.sound}`.

-/

import RET.Foundations.GroundedRoutes.Correspondences.UnisonFlowRunningRate
import RET.Convergence.ScalingCascadePrimeConvergence
import RET.Convergence.RHConverterFixedPointAssembly
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.CouplingNonvanishingFromCascadeCap

open RET.Convergence
open RET.Convergence.ScalingCascadePrimeConvergence
open RET.Foundations.GroundedRoutes.Correspondences.ScaleBridgeMultiViewZeta
open RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade
open RET.Foundations.GroundedRoutes.Correspondences.LehmerSystoleC2

/-! ## §1 — The canonical-scale weight of a channel of length `ℓ` is `e^{−ℓ}` -/

/-- **REAL — the canonical-scale (`s = 1`) Euler factor of a channel of length `ℓ` is `e^{−ℓ}`.** -/
theorem euler_factor_one (l : ℝ) : eulerFactor l 1 = Real.exp (-l) := by
  rw [eulerFactor_eq_transfer, one_mul]

/-- **REAL — the arithmetic channel's canonical-scale weight is `1/p`.** A prime `p` is the channel
of length `log p`, so at `s = 1` its Euler factor is `p^{−1}`. -/
theorem prime_channel_weight {p : ℝ} (hp : 0 < p) : eulerFactor (Real.log p) 1 = 1 / p := by
  rw [euler_factor_one, Real.exp_neg, Real.exp_log hp, one_div]

/-- **REAL — the geometric channel's canonical-scale weight is `ρ^{−2}`.** Cascade level `k` is the
channel of length `c_k = 2 log ρ_k` (the systole), so at `s = 1` its Euler factor is `ρ_k^{−2}` —
and the Ruelle factor `zetaFactor ρ = 1 − ρ^{−2}` is its complement. -/
theorem zetaFactor_eq_euler_complement {r : ℝ} (hr : 0 < r) :
    zetaFactor r = 1 - eulerFactor (2 * Real.log r) 1 := by
  have hexp : Real.exp (2 * Real.log r) = r ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hr]; ring
  rw [euler_factor_one, Real.exp_neg, hexp]
  unfold zetaFactor
  rw [one_div]

/-! ## §2 — Finiteness alone forces the Euler product to be positive -/

/-- **REAL — a FINITE channel set has a positive canonical-scale Euler product.** For any finite
index set of channels of positive length, `∏ (1 − e^{−ℓ}) > 0`. No convergence hypothesis appears:
finiteness is the whole content. This is the cap doing the work. -/
theorem finite_euler_product_pos_at {ι : Type*} (S : Finset ι) (len : ι → ℝ) {t : ℝ}
    (ht : 0 < t) (h : ∀ i ∈ S, 0 < len i) :
    0 < ∏ i ∈ S, (1 - eulerFactor (len i) t) := by
  refine Finset.prod_pos ?_
  intro i hi
  have hlt : eulerFactor (len i) t < 1 := by
    rw [eulerFactor_eq_transfer, Real.exp_lt_one_iff]
    nlinarith [h i hi]
  linarith

/-- **REAL — the canonical-scale (`s = 1`) case.** -/
theorem finite_euler_product_pos {ι : Type*} (S : Finset ι) (len : ι → ℝ)
    (h : ∀ i ∈ S, 0 < len i) :
    0 < ∏ i ∈ S, (1 - eulerFactor (len i) 1) :=
  finite_euler_product_pos_at S len one_pos h

/-! ## §3 — The arithmetic channel set: infinitely many, and the trace diverges at `s = 1` -/

/-- **REAL — the arithmetic transfer trace diverges at the canonical scale.** The sum of the prime
channels' canonical-scale Euler factors is `Σ_p 1/p`, which is not summable. This is ζ's pole at
`s = 1` in transfer-operator form: the trace of the arithmetic transfer operator is infinite exactly
where the geometric one — being a finite sum — is trivially finite. -/
theorem prime_trace_not_summable :
    ¬ Summable (fun p : Nat.Primes => eulerFactor (Real.log (p : ℕ)) 1) := by
  have hre : (fun p : Nat.Primes => eulerFactor (Real.log (p : ℕ)) 1)
      = fun p : Nat.Primes => (1 / (p : ℕ) : ℝ) := by
    funext p
    have hp : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
    exact prime_channel_weight hp
  rw [hre]
  exact Nat.Primes.not_summable_one_div

/-! ## §4 — The instance: the coupling `g` is the capped Euler product, hence positive -/

/-- The four geometric channel lengths — the cascade systoles `c_k = 2 log ρ_k` at
`ℝ / ℂ / ℍ / 𝕆`. The index is `Fin 4`: the Cayley–Dickson cap, as a finite type. -/
noncomputable def cascadeLength : Fin 4 → ℝ
  | 0 => 2 * Real.log GL2ZMobiusOrbits.phi
  | 1 => 2 * Real.log rhoEta
  | 2 => 2 * Real.log rhoNu
  | 3 => 2 * Real.log lambdaL

/-- **REAL — every cascade channel has positive length.** Each spectral radius exceeds `1`, so each
systole is positive: every channel is a genuine primitive closed orbit. -/
theorem cascadeLength_pos (i : Fin 4) : 0 < cascadeLength i := by
  have hlog : ∀ r : ℝ, 1 < r → 0 < 2 * Real.log r := by
    intro r hr
    have := Real.log_pos hr
    linarith
  fin_cases i
  · exact hlog _ phi_gt_one
  · exact hlog _ rhoEta_gt_one
  · exact hlog _ rhoNu_gt_one
  · exact hlog _ lambdaL_gt_one

/-- **REAL — the coupling IS the canonical-scale Euler product over the capped channel set.**
`g = ∏_{i : Fin 4} (1 − eulerFactor c_i 1)`: `ScaleBridgeMultiViewZeta`'s inverse Ruelle zeta and
`ScalingCascadePrimeConvergence`'s Euler factor are the same object, the second evaluated on the
geometric channels at `s = 1`. -/
theorem g_eq_cascade_product :
    g = ∏ i : Fin 4, (1 - eulerFactor (cascadeLength i) 1) := by
  rw [Fin.prod_univ_four]
  unfold g cascadeLength
  rw [zetaFactor_eq_euler_complement (lt_trans one_pos phi_gt_one),
      zetaFactor_eq_euler_complement (lt_trans one_pos rhoEta_gt_one),
      zetaFactor_eq_euler_complement (lt_trans one_pos rhoNu_gt_one),
      zetaFactor_eq_euler_complement (lt_trans one_pos lambdaL_gt_one)]

/-- **REAL — the coupling is nonzero BECAUSE the channel set is capped.** `0 < g`, obtained from
`finite_euler_product_pos` applied to the finite index `Fin 4` — i.e. from the Cayley–Dickson cap,
not from the numerical value. Contrast `prime_trace_not_summable`: on the arithmetic channel set the
same construction at the same scale has a divergent trace. -/
theorem coupling_pos_from_cap : 0 < g := by
  rw [g_eq_cascade_product]
  exact finite_euler_product_pos Finset.univ cascadeLength
    (fun i _ => cascadeLength_pos i)

/-! ## §4½ — The whole RUNNING is the same Euler factor, at the same channel lengths

The canonical-scale statements above are the `s = 1` case of a scale-independent one. The shipped
scale flow `UnisonScaleFlow.flowFactor r s = 1 − r^{−2s}` is the Euler factor at the *same* channel
length `c = 2 log r`, with only `s` varying — so the running introduces **no new structure**: the
channel lengths are fixed by the cascade and `s` is the one scale coordinate. In particular the only
`2` in the running is the systole's, i.e. the orientation character's order
(`OrientationBinaryAndSystoleDoubling.minimal_closing_return`); there is no second binary in the
shipped flow. What remains undetermined in the running is `Δs` alone.
-/

/-- **REAL — the rpow weight IS the Euler factor at the channel length `2 log r`.** -/
theorem rpow_eq_eulerFactor {r : ℝ} (hr : 0 < r) (s : ℝ) :
    r ^ (-(2 * s)) = eulerFactor (2 * Real.log r) s := by
  rw [eulerFactor_eq_transfer, Real.rpow_def_of_pos hr]
  congr 1
  ring

/-- **REAL — the scale flow's factor is the Euler complement at every scale.**
`flowFactor r s = 1 − eulerFactor (2 log r) s`: the running varies `s` only; the channel length is
the level's systole, fixed. `zetaFactor_eq_euler_complement` is the `s = 1` case. -/
theorem flowFactor_eq_euler_complement {r : ℝ} (hr : 0 < r) (s : ℝ) :
    UnisonScaleFlow.flowFactor r s = 1 - eulerFactor (2 * Real.log r) s := by
  unfold UnisonScaleFlow.flowFactor
  rw [rpow_eq_eulerFactor hr]

/-- **REAL — the whole coupling flow is the Euler product over the capped channel set.**
`g(s) = ∏_{i : Fin 4} (1 − eulerFactor c_i s)`: one function, one finite channel set, one scale
coordinate. `g_eq_cascade_product` is the `s = 1` case (`UnisonScaleFlow.flow_one_eq_frozen`). -/
theorem couplingFlow_eq_cascade_product (s : ℝ) :
    UnisonScaleFlow.couplingFlow s = ∏ i : Fin 4, (1 - eulerFactor (cascadeLength i) s) := by
  rw [Fin.prod_univ_four]
  unfold UnisonScaleFlow.couplingFlow cascadeLength
  rw [flowFactor_eq_euler_complement (lt_trans one_pos phi_gt_one),
      flowFactor_eq_euler_complement (lt_trans one_pos rhoEta_gt_one),
      flowFactor_eq_euler_complement (lt_trans one_pos rhoNu_gt_one),
      flowFactor_eq_euler_complement (lt_trans one_pos lambdaL_gt_one)]

/-- **REAL — the running RATE carries no content beyond the channel length and the scale.**
`runRate r s = (c · w) / (1 − w)` with `c = 2 log r` the channel length and `w = eulerFactor c s` its
weight at scale `s`. So the level's entire running is a function of `(c, s)`: the length is the
cascade's, the scale is the one coordinate, and nothing else enters. -/
theorem runRate_eq_length_times_weight {r : ℝ} (hr : 0 < r) (s : ℝ) :
    UnisonFlowRunningRate.runRate r s
      = (2 * Real.log r * eulerFactor (2 * Real.log r) s)
          / (1 - eulerFactor (2 * Real.log r) s) := by
  unfold UnisonFlowRunningRate.runRate
  rw [rpow_eq_eulerFactor hr, flowFactor_eq_euler_complement hr]

/-- **REAL — the running preserves the cap's non-vanishing at every positive scale.** The same
finiteness argument applies at every `s`, so the coupling is nonzero along the entire flow, not only
at the canonical scale. -/
theorem coupling_pos_from_cap_at_every_scale {s : ℝ} (hs : 0 < s) :
    0 < UnisonScaleFlow.couplingFlow s := by
  rw [couplingFlow_eq_cascade_product]
  exact finite_euler_product_pos_at Finset.univ cascadeLength hs
    (fun i _ => cascadeLength_pos i)

/-! ## §5 — The canonical scale is the scale role's terminal endpoint -/

/-- **REAL — the canonical scale `s = 1` is the scale role's `identity` endpoint.** The `0 → 1` arrow
runs from `empty` (Nothing, the source) to `identity` (the realized self-map, the sink), and the
source↔sink reflection `feScale` exchanges them. The coupling is read at the sink end of the same
scale whose midpoint is the self-relation's weld. -/
theorem canonical_scale_is_terminal :
    (1 : ℝ) = RHConverterFixedPointAssembly.identity ∧
    RHConverterFixedPointAssembly.feScale RHConverterFixedPointAssembly.identity
      = RHConverterFixedPointAssembly.empty := by
  refine ⟨rfl, ?_⟩
  unfold RHConverterFixedPointAssembly.feScale RHConverterFixedPointAssembly.identity
    RHConverterFixedPointAssembly.empty
  norm_num

/-! ## §6 — Capstone -/

/-- **REAL (assembled) — one Euler product, two channel sets, one scale.** The coupling is the
canonical-scale Euler product over the *capped* geometric channel set and is therefore positive; the
arithmetic channel set is not capped and its trace diverges at the same scale; and that scale is the
scale role's terminal endpoint. -/
theorem coupling_nonvanishing_from_cascade_cap :
    (g = ∏ i : Fin 4, (1 - eulerFactor (cascadeLength i) 1)) ∧
    0 < g ∧
    (¬ Summable (fun p : Nat.Primes => eulerFactor (Real.log (p : ℕ)) 1)) ∧
    (1 : ℝ) = RHConverterFixedPointAssembly.identity ∧
    (∀ s, UnisonScaleFlow.couplingFlow s = ∏ i : Fin 4, (1 - eulerFactor (cascadeLength i) s)) :=
  ⟨g_eq_cascade_product, coupling_pos_from_cap, prime_trace_not_summable,
    canonical_scale_is_terminal.1, couplingFlow_eq_cascade_product⟩

/-! ## Axiom footprint -/

#print axioms coupling_pos_from_cap
#print axioms couplingFlow_eq_cascade_product
#print axioms coupling_pos_from_cap_at_every_scale
#print axioms prime_trace_not_summable
#print axioms coupling_nonvanishing_from_cascade_cap

end RET.Foundations.GroundedRoutes.Correspondences.CouplingNonvanishingFromCascadeCap
