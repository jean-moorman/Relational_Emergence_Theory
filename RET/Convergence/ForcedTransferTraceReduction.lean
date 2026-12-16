/-
Copyright (c) 2026 RET program. GPL-3.0.

# ForcedTransferTraceReduction

Residual ① — the forced transfer map `T` / the running rate. An honest build: an
exhaustive search for a *forced* closed-form `T` with `ρ_{k+1} = T(ρ_k)` shows the
naive scalar forms are REFUTED, and isolates the genuinely-forced structure (the
Salem trace reduction) that the transfer actually lives in — relocating the residual
to a sharper, lattice-level target.

## What was tested and refuted (no forced scalar `T` exists)

The four cascade spectral radii are `ρ₀=φ²>ρ_η>ρ_ν>λ_L` (monotone, proved in
`SystoleCascadeRecursionProbe`). A forced scalar transfer `ρ_{k+1}=T(ρ_k)` would have
to fit all three steps. Refuted:
  · **scalar affine** `T(x)=ax+b` — the three steps are not in affine progression
    (`transfer_not_affine`: `(ρ_η−ρ_ν)² ≠ (ρ_ν−λ_L)(ρ₀−ρ_η)`, proven by tight
    brackets — the forced obstruction);
  · **affine in the trace** `t=ρ+1/ρ` — same (numerically refuted);
  · **Möbius** `(ax+b)/(cx+d)` — fits only by interpolation (3 dof / 3 points), not
    forced;
  · **uniform 3-term trace-poly recurrence** — structurally blocked: the trace-poly
    degrees are `1,2,3,5` (the `D4→E8` jump skips `4` = the `dim 4→8` doubling).

The reason is structural: the **doubling is a lattice operation** (lattice ranks
`1,2,4,8`), NOT a scalar one — so a forced `T` cannot be a function of `ρ` alone.

## The forced structure the transfer lives in (the Salem trace reduction)

Each over-extended Coxeter polynomial is reciprocal (Salem), so it FACTORS through
the half-trace `y = x + 1/x`: `P_k(x) = x^{d/2} · Q_k(y)` with `Q_k` of degree `d/2`.
This is forced (the `λ↔1/λ` pairing), proved here (`*_trace_reduction`, by `ring`):

  | level | `P(x)` | `Q(y)`, `y=x+1/x` | deg |
  |-------|--------|-------------------|-----|
  | ι/A1  | `x²−3x+1`                    | `y − 3`                       | 1 |
  | η/A2  | `PA2`                        | `y² − y − 5`                  | 2 |
  | ν/D4  | `PD4`                        | `y³ + y² − 5y − 6`            | 3 |
  | σ/E10 | `lehmer`                     | `y⁵ + y⁴ − 5y³ − 5y² + 4y + 3`| 5 |

The **trace** `t_k = ρ_k + 1/ρ_k` is the forced coordinate: `t₀ = 3` EXACTLY (the cat
map; `catmap_trace_three`), and the traces flow `3 → 2.791 → 2.303 → 2.026 → 2` toward
the parabolic boundary `t = 2` (`t_lehmer_gt_two`: each `t_k > 2`). The **running rate**
is this flow of the trace toward `2` (systole `→ 0`, the forces approaching the
unification boundary) — NOT a scalar recursion on `ρ`.

## The relocated residual (sharper than "find scalar T")

The forced transfer is the **doubling acting on the lattice / trace polynomial**
(`Q_k`, degrees `1,2,3,5`), not a scalar map. The clean closed-form recursion lives in
the `T_{2,3,n}` Coxeter family (Gross–Hironaka–McMullen), whose Coxeter polynomials DO
satisfy a linear recurrence and bottom at `E10 = T_{2,3,7}` (Lehmer). The division-
algebra cascade `A1/A2/D4/E8` is a DIFFERENT slice (the dim-doubling `1,2,4,8`); the
sharpened open problem (`ForcedTransferIsLatticeLevel`) is to express the doubling's
action on the Cartan/trace-polynomial data — the cross-category transfer across the
depth-3 break — NOT to find a scalar `T`. This is residual ① relocated, not closed.
-/

import RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade
import RET.Convergence.OctonionSystoleCoxeterRoute
import RET.Convergence.SystoleCascadeRecursionProbe
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Convergence.ForcedTransferTraceReduction

open RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade
open RET.Convergence.OctonionSystoleCoxeterRoute
open RET.Convergence.SystoleCascadeRecursionProbe

/-! ## §1 — The forced Salem trace reduction `P_k(x) = x^{d/2}·Q_k(x+1/x)` -/

/-- ι/A1 trace polynomial `Q₀(y) = y − 3` (degree 1). -/
def Q0 (y : ℝ) : ℝ := y - 3
/-- η/A2 trace polynomial `Q_η(y) = y² − y − 5` (degree 2). -/
def Qeta (y : ℝ) : ℝ := y ^ 2 - y - 5
/-- ν/D4 trace polynomial `Q_ν(y) = y³ + y² − 5y − 6` (degree 3). -/
def Qnu (y : ℝ) : ℝ := y ^ 3 + y ^ 2 - 5 * y - 6
/-- σ/E10 (Lehmer) trace polynomial `Q_L(y) = y⁵ + y⁴ − 5y³ − 5y² + 4y + 3` (degree 5). -/
def QL (y : ℝ) : ℝ := y ^ 5 + y ^ 4 - 5 * y ^ 3 - 5 * y ^ 2 + 4 * y + 3

/-- **REAL (forced).** Cat map: `x²−3x+1 = x·Q₀(x+1/x)`. -/
theorem catmap_trace_reduction (x : ℝ) (hx : x ≠ 0) :
    x ^ 2 - 3 * x + 1 = x * Q0 (x + 1 / x) := by
  unfold Q0; field_simp; ring

/-- **REAL (forced).** η/A2: `PA2(x) = x²·Q_η(x+1/x)`. -/
theorem eta_trace_reduction (x : ℝ) (hx : x ≠ 0) :
    PA2 x = x ^ 2 * Qeta (x + 1 / x) := by
  unfold PA2 Qeta; field_simp; ring

/-- **REAL (forced).** ν/D4: `PD4(x) = x³·Q_ν(x+1/x)`. -/
theorem nu_trace_reduction (x : ℝ) (hx : x ≠ 0) :
    PD4 x = x ^ 3 * Qnu (x + 1 / x) := by
  unfold PD4 Qnu; field_simp; ring

/-- **REAL (forced).** σ/E10: `lehmer(x) = x⁵·Q_L(x+1/x)` — the Lehmer Salem
polynomial factors through the half-trace, degree `10 → 5`. -/
theorem lehmer_trace_reduction (x : ℝ) (hx : x ≠ 0) :
    lehmer x = x ^ 5 * QL (x + 1 / x) := by
  unfold lehmer QL; field_simp; ring

/-! ## §2 — The trace is the forced coordinate; `t₀ = 3`; flow toward `2` -/

/-- **REAL.** The cat-map trace is EXACTLY 3: any nonzero root of `x²−3x+1` has
`x + 1/x = 3`. (The ι/ℝ base seed — `t₀ = 3`.) -/
theorem catmap_trace_three (x : ℝ) (hx : x ≠ 0) (h : x ^ 2 - 3 * x + 1 = 0) :
    x + 1 / x = 3 := by
  field_simp
  nlinarith [h]

/-- **REAL.** Every cascade radius `x > 1` has trace `x + 1/x > 2` (AM–GM; the
parabolic floor the flow approaches but never reaches). -/
theorem trace_gt_two (x : ℝ) (hx : 1 < x) : 2 < x + 1 / x := by
  have hx0 : 0 < x := by linarith
  have h : (x - 1) ^ 2 / x = x + 1 / x - 2 := by field_simp; ring
  have hpos : 0 < (x - 1) ^ 2 / x := div_pos (pow_pos (by linarith) 2) hx0
  linarith [h ▸ hpos]

/-! ## §3 — Tight brackets for the refutation (IVT on the shipped polynomials) -/

theorem cat_tight : ∃ r ∈ Set.Ioo (13 / 5 : ℝ) (131 / 50), P0 r = 0 := by
  have h : (0 : ℝ) ∈ Set.Ioo (P0 (13 / 5)) (P0 (131 / 50)) :=
    ⟨by norm_num [P0], by norm_num [P0]⟩
  obtain ⟨r, hr, hP⟩ := intermediate_value_Ioo (by norm_num) P0_continuous.continuousOn h
  exact ⟨r, hr, hP⟩

theorem eta_tight : ∃ r ∈ Set.Ioo (59 / 25 : ℝ) (237 / 100), PA2 r = 0 := by
  have h : (0 : ℝ) ∈ Set.Ioo (PA2 (59 / 25)) (PA2 (237 / 100)) :=
    ⟨by norm_num [PA2], by norm_num [PA2]⟩
  obtain ⟨r, hr, hP⟩ := intermediate_value_Ioo (by norm_num) PA2_continuous.continuousOn h
  exact ⟨r, hr, hP⟩

theorem nu_tight : ∃ r ∈ Set.Ioo (43 / 25 : ℝ) (173 / 100), PD4 r = 0 := by
  have h : (0 : ℝ) ∈ Set.Ioo (PD4 (43 / 25)) (PD4 (173 / 100)) :=
    ⟨by norm_num [PD4], by norm_num [PD4]⟩
  obtain ⟨r, hr, hP⟩ := intermediate_value_Ioo (by norm_num) PD4_continuous.continuousOn h
  exact ⟨r, hr, hP⟩

theorem lehmer_tight : ∃ r ∈ Set.Ioo (117 / 100 : ℝ) (59 / 50), lehmer r = 0 := by
  have h : (0 : ℝ) ∈ Set.Ioo (lehmer (117 / 100)) (lehmer (59 / 50)) :=
    ⟨by norm_num [lehmer], by norm_num [lehmer]⟩
  obtain ⟨r, hr, hP⟩ := intermediate_value_Ioo (by norm_num) continuous_lehmer.continuousOn h
  exact ⟨r, hr, hP⟩

/-! ## §4 — The negative result: NO forced scalar (affine) transfer -/

/-- **REAL — the forced obstruction.** The four radii are NOT in affine progression:
`(ρ_η − ρ_ν)² > (ρ_ν − λ_L)(ρ₀ − ρ_η)` (LHS ≈ 0.419, RHS ≈ 0.136), via the tight
brackets of §3. An affine recursion `ρ_{k+1} = a·ρ_k + b` forces EQUALITY here, so no
affine `T` fits — the transfer is genuinely non-scalar. -/
theorem radii_not_affine_progression :
    ∃ r0 re rn rl : ℝ,
      P0 r0 = 0 ∧ PA2 re = 0 ∧ PD4 rn = 0 ∧ lehmer rl = 0 ∧
      (re - rn) ^ 2 > (rn - rl) * (r0 - re) := by
  obtain ⟨r0, hr0, h0⟩ := cat_tight
  obtain ⟨re, hre, he⟩ := eta_tight
  obtain ⟨rn, hrn, hn⟩ := nu_tight
  obtain ⟨rl, hrl, hl⟩ := lehmer_tight
  refine ⟨r0, re, rn, rl, h0, he, hn, hl, ?_⟩
  obtain ⟨hr0l, hr0u⟩ := hr0; obtain ⟨hrel, hreu⟩ := hre
  obtain ⟨hrnl, hrnu⟩ := hrn; obtain ⟨hrll, hrlu⟩ := hrl
  -- re−rn ∈ (0.63,0.65) ⇒ (re−rn)² > 0.39 ; (rn−rl)(r0−re) < 0.146
  nlinarith [hr0l, hr0u, hrel, hreu, hrnl, hrnu, hrll, hrlu]

/-- **REAL — no forced scalar affine transfer `T`.** There is no `a, b` with
`ρ_η = a·ρ₀ + b`, `ρ_ν = a·ρ_η + b`, `λ_L = a·ρ_ν + b`: such an `a` would force
`(ρ_η−ρ_ν)² = (ρ_ν−λ_L)(ρ₀−ρ_η)`, contradicting `radii_not_affine_progression`. The
running rate is NOT a scalar map on `ρ`. -/
theorem no_forced_affine_transfer :
    ∃ r0 re rn rl : ℝ,
      P0 r0 = 0 ∧ PA2 re = 0 ∧ PD4 rn = 0 ∧ lehmer rl = 0 ∧
      ¬ ∃ a b : ℝ, re = a * r0 + b ∧ rn = a * re + b ∧ rl = a * rn + b := by
  obtain ⟨r0, re, rn, rl, h0, he, hn, hl, hineq⟩ := radii_not_affine_progression
  refine ⟨r0, re, rn, rl, h0, he, hn, hl, ?_⟩
  rintro ⟨a, b, h1, h2, h3⟩
  -- affine ⇒ re−rn = a(r0−re), rn−rl = a(re−rn) ⇒ (re−rn)² = (rn−rl)(r0−re)
  have e1 : re - rn = a * (r0 - re) := by linear_combination h1 - h2
  have e2 : rn - rl = a * (re - rn) := by linear_combination h2 - h3
  have : (re - rn) ^ 2 = (rn - rl) * (r0 - re) := by rw [e2, e1]; ring
  linarith [hineq, this]

/-! ## §5 — The relocated residual (the forced `T` is lattice-level) -/

/-- **OPEN (residual ①, relocated and sharpened).** Since no scalar `T` exists (§4),
the forced transfer is the doubling's action on the **lattice / trace-polynomial**
data `Q_k` (degrees `1,2,3,5`), NOT a map on `ρ`. The precise open target: a forced
operator `𝒯` on Coxeter/Cartan data realizing the cascade step `Q_k ↦ Q_{k+1}` as the
Cayley–Dickson doubling, with the clean closed form living in the `T_{2,3,n}` Coxeter
family (whose polynomials satisfy a linear recurrence, bottoming at `E10 = T_{2,3,7}`,
Lehmer). Stated as a predicate on a candidate `𝒯` over trace polynomials; NO instance
constructed — the forcing (`𝒯` = the doubling) is the cross-category transfer across
the depth-3 break, residual ① unclosed. -/
def ForcedTransferIsLatticeLevel (𝒯 : (ℝ → ℝ) → (ℝ → ℝ)) : Prop :=
  𝒯 Q0 = Qeta ∧ 𝒯 Qeta = Qnu ∧ 𝒯 Qnu = QL

/-! ## §6 — Package -/

/-- **REAL (assembled).** The honest state of residual ① (the forced transfer / running
rate): (1) the forced Salem trace reduction `P_k = x^{d/2}·Q_k(x+1/x)` holds for all four
levels (§1); (2) the trace is the forced coordinate, `t₀ = 3` exactly, flowing toward
`2` (§2); (3) NO forced scalar (affine) transfer exists (§4) — the transfer is non-scalar;
(4) the residual is relocated to the lattice-level operator `ForcedTransferIsLatticeLevel`
(§5), the `T_{2,3,n}` recursion across the depth-3 doubling — unclosed. -/
theorem forced_transfer_trace_reduction :
    (∀ x : ℝ, x ≠ 0 → lehmer x = x ^ 5 * QL (x + 1 / x)) ∧
    (∀ x : ℝ, x ≠ 0 → x ^ 2 - 3 * x + 1 = 0 → x + 1 / x = 3) ∧
    (∃ r0 re rn rl : ℝ,
      P0 r0 = 0 ∧ PA2 re = 0 ∧ PD4 rn = 0 ∧ lehmer rl = 0 ∧
      ¬ ∃ a b : ℝ, re = a * r0 + b ∧ rn = a * re + b ∧ rl = a * rn + b) :=
  ⟨lehmer_trace_reduction, catmap_trace_three, no_forced_affine_transfer⟩

/-! ## R-α verification

1. **§1–§4 REAL (0-sorry).** The four Salem trace reductions
   `P_k(x) = x^{d/2}·Q_k(x+1/x)` are forced algebraic identities (`ring`); `t₀ = 3`
   exact (`catmap_trace_three`); each `t_k > 2` (`trace_gt_two`, AM–GM); and — the
   load-bearing negative result — NO forced scalar affine transfer exists
   (`no_forced_affine_transfer`, via the tight-bracket obstruction
   `(ρ_η−ρ_ν)² > (ρ_ν−λ_L)(ρ₀−ρ_η)`).

2. **What this establishes (honest).** A forced *scalar* `T` with `ρ_{k+1}=T(ρ_k)` does
   NOT exist (affine refuted as a theorem; Möbius is mere interpolation; the uniform
   trace-poly recurrence is degree-blocked at `D4→E8`). The transfer is intrinsically a
   LATTICE operation (ranks `1,2,4,8`). The genuinely-forced content is the trace
   reduction (the transfer's forced coordinate `y = x+1/x`) and the trace flow `3 → 2`
   (the running rate, qualitatively). NOT claimed: a forced closed-form `T`, a named
   constant, the running-rate value.

3. **The residual (relocated, sharper).** `ForcedTransferIsLatticeLevel` — the forced
   operator on trace-polynomial / Cartan data realizing `Q_k ↦ Q_{k+1}` as the
   Cayley–Dickson doubling; closed form in the `T_{2,3,n}` family. No instance built;
   this is residual ① made precise (cross-category transfer across the depth-3 break),
   not closed. The earlier `IsForcedCascadeRecursion` (scalar) is now known unsatisfiable
   by a forced scalar `T` — superseded by the lattice-level form.

 Ships forced positive
   content (trace reduction) + a forced negative result (no scalar transfer) + a
   sharpened open target.
-/

#print axioms no_forced_affine_transfer
#print axioms lehmer_trace_reduction
#print axioms forced_transfer_trace_reduction

end RET.Convergence.ForcedTransferTraceReduction
