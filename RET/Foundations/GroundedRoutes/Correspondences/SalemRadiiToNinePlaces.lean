/-
Copyright (c) 2026 RET program. GPL-3.0.

# SalemRadiiToNinePlaces — the four forced radii bracketed to nine places, and the derived coupling
  with them: `g ∈ (0.09334294881, 0.09334294939)`

## What this closes, and what set the target

`CouplingValueG1` brackets the three Salem/cascade radii to three decimals and lands
`g ∈ (0.0931, 0.0938)` — a relative width of `7.5·10⁻³`. That is the binding constraint on every
downstream statement about the coupling: **a composition cannot be tighter than its loosest factor**,
so no figure quoted to more places than `g` carries is a statement about the substrate.

This module tightens the four radii to nine places and recomposes, giving a relative width of
`6.2·10⁻⁹` — the same derivation, six orders of magnitude sharper.

## The budget, computed before the target was chosen

`g = ∏ (1 − ρ_k^{−2})`, so a radius perturbation moves `g` by `d g / g = 2 dρ / (ρ³ − ρ)`. The four
sensitivities are **not** comparable:

| radius | value | `2/(ρ³ − ρ)` |
|---|---|---|
| `φ` | `1.6180339887…` | `0.764` |
| `ρ_η` (A₂) | `2.3692054070…` | `0.183` |
| `ρ_ν` (D₄) | `1.7220838057…` | `0.591` |
| `λ_L` (Lehmer, E₁₀) | `1.1762808182…` | **`4.432`** |

**Lehmer's number is the binding radius**, by a factor of twenty-four over `ρ_η` — it is the closest
of the four to `1`, where `1 − ρ^{−2}` is steepest. So a uniform "tighten everything" is the wrong
shape of effort: nine places on `λ_L` and seven on `ρ_η` would carry the same weight. Nine places on
all four is what is done below because it costs nothing extra once the method works, not because the
budget demands it uniformly.

## The method, and why it did not need new machinery

Each radius is pinned exactly as `CouplingValueG1` pins it: the polynomial is **negative below** and
**positive above** the bracket across the loose interval in which the root is already known to lie, so
the root — a simple one, the polynomial's derivative at it being `21.1`, `52.5` and `29.0` — is caught
between. Only the endpoints move.

The expectation was that `nlinarith` would strain at nine places on degree 4, 6 and 10, and need
better hint terms or bisection. It does not: **the same Positivstellensatz hint patterns close all six
tight sign lemmas unchanged**. The certificates were never near their limit at three places.

## What this does and does not settle about `α`

It settles the **derived** factor. `g` is now a number to nine places, forward-computed from four
forced algebraic radii with no observation consumed.

It does **not** on its own state a value for `e² = 4πα`, because the composition
`e² = g · (running)` needs the running factor, and **the running factor is not defined in Lean** — it
appears in `CouplingValueG1`'s docstring and nowhere in any theorem. Defining and bracketing it is a
separate and now-small job (`rpow` at a positive base, then `exp`, then `Real.exp_bound`). Until it
exists, the honest statement is the one below: the
derived factor, bracketed.

## What is proved

0-sorry, no `native_decide`, axioms `{propext, Classical.choice, Quot.sound}` or less: six tight
polynomial sign lemmas; the three tight radius brackets; `√5` and hence `φ` to nine places; the four
tight factor bounds; the tight `g` bracket; and that it lies strictly inside the shipped one, so this
refines `CouplingValueG1.g_value` rather than competing with it.

No measurement is consumed and none is claimed.
-/

import RET.Foundations.GroundedRoutes.Correspondences.CouplingValueG1
import Mathlib.Tactic

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace RET.Foundations.GroundedRoutes.Correspondences.SalemRadiiToNinePlaces

open RET.Foundations.GroundedRoutes.Correspondences.ScaleBridgeMultiViewZeta
open RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade
open RET.Foundations.GroundedRoutes.Correspondences.LehmerSystoleC2
open RET.Foundations.GroundedRoutes.Correspondences.CouplingValueG1
  (zetaFactor_lb zetaFactor_ub)
open RET.Convergence

/-! ## §1 — the six tight sign lemmas

Identical in shape to `CouplingValueG1` §1; only the endpoints move. Each says the polynomial keeps
one sign on the whole stretch from the loose end to the tight one, which is what pins the root. -/

/-- **F — `PA2` is negative up to the tight lower endpoint.** -/
theorem PA2_neg_tight {x : ℝ} (h1 : 2 ≤ x) (h2 : x ≤ 2.369205407) : PA2 x < 0 := by
  unfold PA2
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x - 2) (by linarith : (0:ℝ) ≤ 2.369205407 - x),
    sq_nonneg (x - 2), sq_nonneg (x - 2.369205407), sq_nonneg x, sq_nonneg (x * x)]

/-- **F — and positive from the tight upper endpoint on.** -/
theorem PA2_pos_tight {x : ℝ} (h1 : 2.369205408 ≤ x) (h2 : x ≤ 3) : 0 < PA2 x := by
  unfold PA2
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x - 2.369205408) (by linarith : (0:ℝ) ≤ 3 - x),
    sq_nonneg (x - 2.369205408), sq_nonneg x]

/-- **F — `PD4` negative up to its tight lower endpoint.** -/
theorem PD4_neg_tight {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 1.722083805) : PD4 x < 0 := by
  unfold PD4
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x - 1) (by linarith : (0:ℝ) ≤ 1.722083805 - x),
    sq_nonneg (x - 1.722083805), sq_nonneg (x - 1), sq_nonneg x, sq_nonneg (x * x),
    sq_nonneg (x * x * x)]

/-- **F — and positive from its tight upper endpoint on.** -/
theorem PD4_pos_tight {x : ℝ} (h1 : 1.722083806 ≤ x) (h2 : x ≤ 2) : 0 < PD4 x := by
  unfold PD4
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x - 1.722083806) (by linarith : (0:ℝ) ≤ 2 - x),
    sq_nonneg (x - 1.722083806), sq_nonneg x, sq_nonneg (x * x)]

/-- **F — the Lehmer polynomial negative up to its tight lower endpoint.** The binding radius, at
degree ten. -/
theorem L_neg_tight {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 1.176280818) : L x < 0 := by
  have hx0 : (0:ℝ) ≤ x := by linarith
  have ha : (0:ℝ) ≤ x - 1 := by linarith
  have hb : (0:ℝ) ≤ 1.176280818 - x := by linarith
  unfold L
  nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) (pow_nonneg hx0 2),
    mul_nonneg (mul_nonneg ha hb) (pow_nonneg hx0 4), mul_nonneg (mul_nonneg ha hb) (pow_nonneg hx0 6),
    mul_nonneg (mul_nonneg ha hb) (pow_nonneg hx0 8), mul_nonneg ha (pow_nonneg hx0 9),
    mul_nonneg hb (pow_nonneg hx0 9), pow_nonneg hx0 10]

/-- **F — and positive from its tight upper endpoint on.** -/
theorem L_pos_tight {x : ℝ} (h1 : 1.176280819 ≤ x) (h2 : x ≤ 2) : 0 < L x := by
  have hx0 : (0:ℝ) ≤ x := by linarith
  have ha : (0:ℝ) ≤ x - 1.176280819 := by linarith
  have hb : (0:ℝ) ≤ 2 - x := by linarith
  unfold L
  nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) (pow_nonneg hx0 2),
    mul_nonneg (mul_nonneg ha hb) (pow_nonneg hx0 4), mul_nonneg (mul_nonneg ha hb) (pow_nonneg hx0 6),
    mul_nonneg (mul_nonneg ha hb) (pow_nonneg hx0 8), mul_nonneg ha (pow_nonneg hx0 9),
    mul_nonneg hb (pow_nonneg hx0 9), pow_nonneg hx0 10, mul_nonneg ha (pow_nonneg hx0 8)]

/-! ## §2 — the three radii, to nine places -/

/-- **F — `ρ_η` to nine places.** The A₂-level radius, caught between the two sign lemmas inside the
loose interval where the root is already known to lie. -/
theorem rhoEta_tight : 2.369205407 < rhoEta ∧ rhoEta < 2.369205408 := by
  have hm := rhoEta_mem
  have hroot : PA2 rhoEta = 0 := rhoEta_exists.choose_spec.2
  constructor
  · by_contra h; push_neg at h
    have := PA2_neg_tight (le_of_lt hm.1) h; linarith
  · by_contra h; push_neg at h
    have := PA2_pos_tight h (le_of_lt hm.2); linarith

/-- **F — `ρ_ν` to nine places.** The D₄ / quaternionic-level radius. -/
theorem rhoNu_tight : 1.722083805 < rhoNu ∧ rhoNu < 1.722083806 := by
  have hm := rhoNu_mem
  have hroot : PD4 rhoNu = 0 := rhoNu_exists.choose_spec.2
  constructor
  · by_contra h; push_neg at h
    have := PD4_neg_tight (le_of_lt hm.1) h; linarith
  · by_contra h; push_neg at h
    have := PD4_pos_tight h (le_of_lt hm.2); linarith

/-- **F — Lehmer's number to nine places.** The E₁₀ radius, and the one the budget is set by. -/
theorem lambdaL_tight : 1.176280818 < lambdaL ∧ lambdaL < 1.176280819 := by
  have hm := lambdaL_mem
  have hroot : L lambdaL = 0 := lambdaL_root
  constructor
  · by_contra h; push_neg at h
    have := L_neg_tight (le_of_lt hm.1) h; linarith
  · by_contra h; push_neg at h
    have := L_pos_tight h (le_of_lt hm.2); linarith

/-! ## §3 — `√5`, hence `φ`, to nine places -/

/-- **F — `√5` to nine places**, by squaring the two rational endpoints. -/
theorem sqrt5_nine : (2.236067977 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2.236067978 := by
  constructor
  · rw [show (2.236067977 : ℝ) = Real.sqrt (2.236067977 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (2.236067978 : ℝ) = Real.sqrt (2.236067978 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **F — hence `φ` to nine places.** -/
theorem phi_nine :
    (1.6180339885 : ℝ) < GL2ZMobiusOrbits.phi ∧ GL2ZMobiusOrbits.phi < 1.618033989 := by
  obtain ⟨hlo, hhi⟩ := sqrt5_nine
  have hp : GL2ZMobiusOrbits.phi = (1 + Real.sqrt 5) / 2 := rfl
  rw [hp]
  constructor <;> linarith

/-! ## §4 — the four factor bounds, tightened -/

/-- **F — the `φ`-factor, tightened.** Exact rather than estimated: `zetaFactor φ = 1/φ = φ − 1`, so
this is the `φ` bracket shifted by one, with no inequality slack introduced at all. -/
theorem phi_factor_tight :
    0.6180339885 < zetaFactor GL2ZMobiusOrbits.phi ∧
    zetaFactor GL2ZMobiusOrbits.phi < 0.618033989 := by
  obtain ⟨hlo, hhi⟩ := phi_nine
  have hφpos : 0 < GL2ZMobiusOrbits.phi := lt_trans one_pos phi_gt_one
  have hinv : 1 / GL2ZMobiusOrbits.phi = GL2ZMobiusOrbits.phi - 1 := by
    rw [eq_comm, eq_div_iff (ne_of_gt hφpos)]
    linear_combination GL2ZMobiusOrbits.phi_unit
  rw [c0_factor_eq_inv_phi, hinv]
  constructor <;> linarith

/-- **F — the `ρ_η`-factor, tightened.** -/
theorem etaFactor_tight :
    0.8218464135 < zetaFactor rhoEta ∧ zetaFactor rhoEta < 0.82184641366 := by
  have hpos : 0 < rhoEta := lt_trans one_pos rhoEta_gt_one
  refine ⟨?_, ?_⟩
  · have := zetaFactor_lb (lo := 2.369205407) (by norm_num) rhoEta_tight.1; nlinarith [this]
  · have := zetaFactor_ub (hi := 2.369205408) hpos rhoEta_tight.2; nlinarith [this]

/-- **F — the `ρ_ν`-factor, tightened.** -/
theorem nuFactor_tight :
    0.66279699596 < zetaFactor rhoNu ∧ zetaFactor rhoNu < 0.66279699636 := by
  have hpos : 0 < rhoNu := lt_trans one_pos rhoNu_gt_one
  refine ⟨?_, ?_⟩
  · have := zetaFactor_lb (lo := 1.722083805) (by norm_num) rhoNu_tight.1; nlinarith [this]
  · have := zetaFactor_ub (hi := 1.722083806) hpos rhoNu_tight.2; nlinarith [this]

/-- **F — the Lehmer factor, tightened.** The widest of the four even now, because `λ_L` sits closest
to `1` where the factor is steepest — the sensitivity the budget identifies. -/
theorem lamFactor_tight :
    0.27726685829 < zetaFactor lambdaL ∧ zetaFactor lambdaL < 0.27726685953 := by
  have hpos : 0 < lambdaL := lt_trans one_pos lambdaL_gt_one
  refine ⟨?_, ?_⟩
  · have := zetaFactor_lb (lo := 1.176280818) (by norm_num) lambdaL_tight.1; nlinarith [this]
  · have := zetaFactor_ub (hi := 1.176280819) hpos lambdaL_tight.2; nlinarith [this]

/-! ## §5 — the derived coupling, recomposed -/

/-- **F — `g` TO NINE PLACES.** `g ∈ (0.09334294881, 0.09334294939)`, the product of the four
tightened factor bounds — a relative width of `6.2·10⁻⁹` against the shipped `7.5·10⁻³`. Forward,
parameter-free, and consuming no observation: the same derivation as `CouplingValueG1.g_value`, with
the radii pinned six orders finer. -/
theorem g_tight : 0.09334294881 < g ∧ g < 0.09334294939 := by
  have hA := phi_factor_tight
  have hB := etaFactor_tight
  have hC := nuFactor_tight
  have hD := lamFactor_tight
  have hg : g = zetaFactor GL2ZMobiusOrbits.phi * zetaFactor rhoEta * zetaFactor rhoNu *
      zetaFactor lambdaL := rfl
  set A := zetaFactor GL2ZMobiusOrbits.phi
  set B := zetaFactor rhoEta
  set C := zetaFactor rhoNu
  set D := zetaFactor lambdaL
  rw [hg]
  constructor
  · have lAB : (0.507929016869 : ℝ) < A * B := by nlinarith [hA.1, hB.1]
    have lABC : (0.336653826541 : ℝ) < A * B * C := by nlinarith [lAB, hC.1]
    nlinarith [lABC, hD.1]
  · have uAB : A * B < (0.50792901738 : ℝ) := by nlinarith [hA.1, hA.2, hB.1, hB.2]
    have uABC : A * B * C < (0.336653827084 : ℝ) := by
      nlinarith [uAB, hC.1, hC.2, hA.1, hB.1]
    nlinarith [uABC, hD.1, hD.2, hA.1, hB.1, hC.1]

/-- **F — and it refines the shipped bracket rather than competing with it.** The nine-place interval
lies strictly inside `(0.0931, 0.0938)`, so `CouplingValueG1.g_value` and this are the same number
located to different precision. -/
theorem tight_refines_the_shipped :
    (0.0931 : ℝ) < 0.09334294881 ∧ (0.09334294939 : ℝ) < 0.0938 ∧
    (0.0931 < g ∧ g < 0.0938) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  exact RET.Foundations.GroundedRoutes.Correspondences.CouplingValueG1.g_value

/-! ## §6 — capstone -/

/-- **F (capstone) — the four forced radii to nine places, and the coupling with them.**

(i) Six tight polynomial sign lemmas, the same Positivstellensatz patterns as at three places: the
certificates were never near their limit.
(ii) The three radii pinned — `ρ_η ∈ (2.369205407, 2.369205408)`,
`ρ_ν ∈ (1.722083805, 1.722083806)`, `λ_L ∈ (1.176280818, 1.176280819)` — each caught between a
negative stretch below and a positive stretch above, inside the loose interval already shipped.
(iii) `√5` and hence `φ` to nine places, with the `φ`-factor exact through `zetaFactor φ = φ − 1`.
(iv) The four factor bounds, and **`g ∈ (0.09334294881, 0.09334294939)`** — relative width
`6.2·10⁻⁹`, strictly inside the shipped `(0.0931, 0.0938)`.

The remaining distance to a statement about `e²` is the running factor, which has no Lean definition;
this module does not supply one and does not state a value for `e²`. -/
theorem salem_radii_to_nine_places :
    (2.369205407 < rhoEta ∧ rhoEta < 2.369205408) ∧
    (1.722083805 < rhoNu ∧ rhoNu < 1.722083806) ∧
    (1.176280818 < lambdaL ∧ lambdaL < 1.176280819) ∧
    ((1.6180339885 : ℝ) < GL2ZMobiusOrbits.phi ∧ GL2ZMobiusOrbits.phi < 1.618033989) ∧
    (0.09334294881 < g ∧ g < 0.09334294939) ∧
    ((0.0931 : ℝ) < 0.09334294881 ∧ (0.09334294939 : ℝ) < 0.0938) :=
  ⟨rhoEta_tight, rhoNu_tight, lambdaL_tight, phi_nine, g_tight,
   ⟨tight_refines_the_shipped.1, tight_refines_the_shipped.2.1⟩⟩

/-! ## Axiom footprint -/

#print axioms PA2_neg_tight
#print axioms PA2_pos_tight
#print axioms PD4_neg_tight
#print axioms PD4_pos_tight
#print axioms L_neg_tight
#print axioms L_pos_tight
#print axioms rhoEta_tight
#print axioms rhoNu_tight
#print axioms lambdaL_tight
#print axioms sqrt5_nine
#print axioms phi_nine
#print axioms phi_factor_tight
#print axioms etaFactor_tight
#print axioms nuFactor_tight
#print axioms lamFactor_tight
#print axioms g_tight
#print axioms tight_refines_the_shipped
#print axioms salem_radii_to_nine_places

end RET.Foundations.GroundedRoutes.Correspondences.SalemRadiiToNinePlaces
