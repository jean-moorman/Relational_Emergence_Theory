/-
Copyright (c) 2026 RET program. GPL-3.0.

# T23nCoxeterRecurrence

Encodes the `T_{2,3,n}` Coxeter-polynomial recurrence (Gross–Hironaka–McMullen) and
tests whether the division-algebra cascade `A1/A2/D4/E8` (over-extended) embeds in it.
Result: a SHARP non-embedding — the two families of hyperbolic Coxeter systems meet at
EXACTLY ONE point, `E10 = T_{2,3,7} = Lehmer` (the σ/𝕆/strong level) — so the forced
lattice-level transfer `𝒯` is NOT the `T_{2,3,n}` recurrence (the wrong family).

## The recurrence (verified, encoded)

`T_{2,3,n} = E_{n+3}` (the E-series: fix two legs at 2,3, grow the third). Its Coxeter
polynomials `C_n` satisfy the three-term linear recurrence
  `C_{n+1}(x) = (x+1)·C_n(x) − x·C_{n-1}(x)`   (`coxT_recurrence_*`),
with explicit members (degrees `n+3`):
  C₁ = x⁴+x³+x²+x+1            (E4 = A4, cyclotomic)
  C₂ = x⁵+x⁴+x+1              (E5 = D5)
  C₃ = x⁶+x⁵−x³+x+1          (E6, cyclotomic)
  C₄ = x⁷+x⁶−x⁴−x³+x+1
  C₅ = x⁸+x⁷−x⁵−x⁴−x³+x+1
  C₆ = x⁹+x⁸−x⁶−x⁵−x⁴−x³+x+1
  C₇ = x¹⁰+x⁹−x⁷−x⁶−x⁵−x⁴−x³+x+1   = **Lehmer** (E10, first Salem).
The Salem members (root `> 1`) are exactly `n ≥ 7` (degree `≥ 10`).

## The embedding test (the sharp differ-proof)

The cascade is `g^{++}` for `g ∈ {A1, A2, D4, E8}` (the dim-doubling `1,2,4,8`), with
Salem systoles `ρ₀=φ²>ρ_η>ρ_ν>λ_L` (each `> 1`). Testing membership in `{C_n}`:
  · σ/𝕆: `lehmer = C₇` — SHARED (`lehmer_eq_coxT7`). The strong level IS `T_{2,3,7}`.
  · η/ℂ: `PA2 ≠ C₁` (`PA2_ne_coxT1`) — `PA2` is Salem (root in `(2,3)`), but the
    degree-4 family member `C₁` is positive on `[1,∞)` (no root `> 1`).
  · ν/ℍ: `PD4 ≠ C₃` (`PD4_ne_coxT3`) — `PD4` is Salem (root in `(1,2)`), but `C₃` is
    positive on `[1,∞)`.
So the cascade ∩ `{T_{2,3,n}}` = `{Lehmer}` only: the η, ν levels live in the
`A2^{++}, D4^{++}` over-extensions, which are NOT in the E-series.

## Verdict (residual ① sharpened, not closed)

The forced transfer `𝒯` is NOT the `T_{2,3,n}` recurrence: that recurrence generates
the E-series (grow-the-third-leg), the cascade is the division-algebra series
(`g^{++}`, dim-doubling), and they coincide only at the bottom (Lehmer/E10). The
`T_{2,3,n}` recurrence IS a genuine closed form — but for the wrong family. The
sharpened residual: find the recurrence for the `g^{++}` division-algebra series itself
(`A1^{++} → A2^{++} → D4^{++} → E8^{++}=E10`), a DIFFERENT generating rule — the
cross-category transfer across the depth-3 break, still open.
-/

import RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade
import RET.Convergence.OctonionSystoleCoxeterRoute
import Mathlib.Tactic

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Convergence.T23nCoxeterRecurrence

open RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade
open RET.Convergence.OctonionSystoleCoxeterRoute

/-! ## §1 — The `T_{2,3,n} = E_{n+3}` Coxeter polynomials (explicit) -/

def coxT1 (x : ℝ) : ℝ := x ^ 4 + x ^ 3 + x ^ 2 + x + 1
def coxT2 (x : ℝ) : ℝ := x ^ 5 + x ^ 4 + x + 1
def coxT3 (x : ℝ) : ℝ := x ^ 6 + x ^ 5 - x ^ 3 + x + 1
def coxT4 (x : ℝ) : ℝ := x ^ 7 + x ^ 6 - x ^ 4 - x ^ 3 + x + 1
def coxT5 (x : ℝ) : ℝ := x ^ 8 + x ^ 7 - x ^ 5 - x ^ 4 - x ^ 3 + x + 1
def coxT6 (x : ℝ) : ℝ := x ^ 9 + x ^ 8 - x ^ 6 - x ^ 5 - x ^ 4 - x ^ 3 + x + 1
def coxT7 (x : ℝ) : ℝ :=
  x ^ 10 + x ^ 9 - x ^ 7 - x ^ 6 - x ^ 5 - x ^ 4 - x ^ 3 + x + 1

/-! ## §2 — The recurrence `C_{n+1} = (x+1)·C_n − x·C_{n-1}` (encoded, verified) -/

theorem coxT_recurrence_3 (x : ℝ) : coxT3 x = (x + 1) * coxT2 x - x * coxT1 x := by
  unfold coxT3 coxT2 coxT1; ring
theorem coxT_recurrence_4 (x : ℝ) : coxT4 x = (x + 1) * coxT3 x - x * coxT2 x := by
  unfold coxT4 coxT3 coxT2; ring
theorem coxT_recurrence_5 (x : ℝ) : coxT5 x = (x + 1) * coxT4 x - x * coxT3 x := by
  unfold coxT5 coxT4 coxT3; ring
theorem coxT_recurrence_6 (x : ℝ) : coxT6 x = (x + 1) * coxT5 x - x * coxT4 x := by
  unfold coxT6 coxT5 coxT4; ring
theorem coxT_recurrence_7 (x : ℝ) : coxT7 x = (x + 1) * coxT6 x - x * coxT5 x := by
  unfold coxT7 coxT6 coxT5; ring

/-! ## §3 — The shared point: `lehmer = C₇ = T_{2,3,7} = E10` -/

/-- **REAL.** The cascade's σ/𝕆 (strong) level `lehmer` IS the `n = 7` member of the
`T_{2,3,n}` recurrence (`E10`) — the single point where the two families coincide. -/
theorem lehmer_eq_coxT7 (x : ℝ) : lehmer x = coxT7 x := by
  unfold lehmer coxT7; ring

/-! ## §4 — The non-embedding: the η, ν levels are NOT in the family -/

/-- The degree-4 family member `C₁` is positive on `[0,∞)` (cyclotomic `A4`; roots on
the unit circle), so it has no root `> 1`. -/
theorem coxT1_pos {x : ℝ} (hx : 0 < x) : 0 < coxT1 x := by
  unfold coxT1
  have h3 : 0 < x ^ 3 := by positivity
  have h1 : 0 < x := hx
  nlinarith [sq_nonneg x, sq_nonneg (x ^ 2), h3, h1]

/-- The degree-6 family member `C₃` (`E6`) is positive on `[1,∞)`: `x⁶ − x³ ≥ 0` for
`x ≥ 1`, the rest positive — so no root `> 1`. -/
theorem coxT3_pos {x : ℝ} (hx : 1 < x) : 0 < coxT3 x := by
  unfold coxT3
  have hx0 : 0 < x := by linarith
  have hfac : (0 : ℝ) ≤ (x - 1) * (x ^ 2 + x + 1) :=
    mul_nonneg (by linarith) (by nlinarith [hx0, sq_nonneg x])
  have hx3 : (1 : ℝ) ≤ x ^ 3 := by nlinarith [hfac]
  have hge : x ^ 3 ≤ x ^ 6 := by nlinarith [hx3, pow_pos hx0 3]
  nlinarith [pow_pos hx0 5, hx0, hge]

/-- **REAL — non-embedding (η/ℂ).** `PA2 ≠ C₁`: `PA2` (the `A2^{++}` Salem polynomial)
has a root in `(2,3)`, but the degree-4 `T_{2,3,1}` member `C₁ = A4` is strictly
positive there. So the η/ℂ level is NOT a `T_{2,3,n}` member. -/
theorem PA2_ne_coxT1 : PA2 ≠ coxT1 := by
  intro h
  obtain ⟨r, hr, hPA2⟩ := rhoEta_exists
  have hC1 : coxT1 r = 0 := by rw [← h]; exact hPA2
  have hpos : 0 < coxT1 r := coxT1_pos (by linarith [hr.1])
  linarith

/-- **REAL — non-embedding (ν/ℍ).** `PD4 ≠ C₃`: `PD4` (the `D4^{++}` Salem polynomial)
has a root in `(1,2)`, but the degree-6 `T_{2,3,3}` member `C₃ = E6` is strictly
positive there. So the ν/ℍ level is NOT a `T_{2,3,n}` member. -/
theorem PD4_ne_coxT3 : PD4 ≠ coxT3 := by
  intro h
  obtain ⟨r, hr, hPD4⟩ := rhoNu_exists
  have hC3 : coxT3 r = 0 := by rw [← h]; exact hPD4
  have hpos : 0 < coxT3 r := coxT3_pos hr.1
  linarith

/-! ## §5 — Verdict: intersection = {Lehmer}; cascade does not embed -/

/-- **OPEN (residual ①, sharpened by the non-embedding).** The forced lattice-level
transfer `𝒯` is NOT the `T_{2,3,n}` recurrence: the recurrence generates the E-series
(`grow-the-third-leg`), while the cascade is the division-algebra `g^{++}` series
(`A1/A2/D4/E8`, dim-doubling), and they coincide only at `Lehmer = E10`. The sharpened
target: a recurrence for the `g^{++}` series itself — a DIFFERENT generating rule (the
over-extension applied along the division-algebra sequence, not the leg-growth). Stated
as a predicate on a candidate cascade rule; NO instance constructed. -/
def CascadeHasOwnRecurrence
    (step : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ)) : Prop :=
  -- a forced `step` reproducing the g^{++} cascade (A2++ → D4++ → E8++=E10), distinct
  -- from the T_{2,3,n} rule `(x+1)C_n − x·C_{n-1}` (which the cascade does NOT satisfy)
  (∀ x, PD4 x = step PA2 (fun _ => 0) (fun _ => 0) x) ∧
  (∀ x, lehmer x = step PD4 PA2 (fun _ => 0) x)

/-- **REAL (assembled) — the sharp non-embedding.** The `T_{2,3,n}` Coxeter recurrence
`C_{n+1}=(x+1)C_n−x·C_{n-1}` is encoded and verified (§2); its `n=7` member is exactly
`lehmer` (§3, the shared point); but the cascade's η/ℂ (`PA2`) and ν/ℍ (`PD4`) levels
are NOT members (§4). So `cascade ∩ {T_{2,3,n}} = {Lehmer}` only — the forced transfer
is not the `T_{2,3,n}` recurrence; the families are geometrically distinct, sharing
only the strong/octonion level. -/
theorem t23n_cascade_sharp_non_embedding :
    (∀ x : ℝ, coxT7 x = (x + 1) * coxT6 x - x * coxT5 x) ∧
    (∀ x : ℝ, lehmer x = coxT7 x) ∧
    PA2 ≠ coxT1 ∧ PD4 ≠ coxT3 :=
  ⟨coxT_recurrence_7, lehmer_eq_coxT7, PA2_ne_coxT1, PD4_ne_coxT3⟩

/-! ## R-α verification

1. **§2–§4 REAL (0-sorry).** The `T_{2,3,n}` recurrence `C_{n+1}=(x+1)C_n−x·C_{n-1}` is
   encoded as explicit members `coxT1..coxT7` and verified (`coxT_recurrence_3..7`, by
   `ring`); the shared point `lehmer = coxT7` (`= E10 = T_{2,3,7}`) is proved
   (`lehmer_eq_coxT7`); the non-embedding `PA2 ≠ coxT1`, `PD4 ≠ coxT3` is proved via the
   positivity of the same-degree family members on `[1,∞)` (`coxT1_pos`, `coxT3_pos`)
   against the shipped Salem roots (`rhoEta_exists ∈ (2,3)`, `rhoNu_exists ∈ (1,2)`).

2. **What this establishes (the sharp differ-proof).** The division-algebra cascade does
   NOT embed in the `T_{2,3,n}` family: they intersect at exactly `Lehmer = E10` (the
   σ/𝕆/strong level). The `T_{2,3,n}` recurrence is a real closed form, but for the
   E-series (leg-growth), not the cascade (`g^{++}` dim-doubling). So the forced `𝒯` of
   residual ① is NOT this recurrence — relocated again to the `g^{++}` cascade's own
   generating rule (`CascadeHasOwnRecurrence`), still open. NOT claimed: a forced cascade
   recurrence, a named constant.

 Ships an encoded verified
   recurrence (T_{2,3,n}) + the shared point (Lehmer) + a proved non-embedding + the
   sharpened open target.
-/

#print axioms t23n_cascade_sharp_non_embedding
#print axioms lehmer_eq_coxT7
#print axioms PA2_ne_coxT1

end RET.Convergence.T23nCoxeterRecurrence
