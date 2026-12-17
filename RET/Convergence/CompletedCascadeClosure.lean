/-
Copyright (c) 2026 RET program. GPL-3.0.

# CompletedCascadeClosure — coupling the two poles into the post-return closed cascade.

The naive/open cascade lives on the STATE space (`CoupledGNS`); the 7→1 return lives on the PARAMETER
plane (`ℂ`, centered `z = ρ−½`). They are connected by the spectral map `λ = exp(s·z)` — the eigenvalue
of the compression for the spectral point `z`. This module wires the two poles through that map and builds
the **completed cascade closure**: the FE coupling forecloses the naive cascade's absorption.

## The spectral map and the two poles (0-sorry)

`lam s z = exp(s·z)`, `norm_lam : ‖lam s z‖ = exp(s·Re z)`. So:
* `contraction_iff_re_le_zero` (`s>0`): the dynamical pole's contraction `‖λ‖ ≤ 1` ⟺ `Re z ≤ 0`
  (left-closed half — where the naive cascade absorbs);
* `closedLocus_iff_norm_one` (`s>0`): the spectral pole's closed/returned locus `z ∈ closedLocus returnP`
  ⟺ `‖λ‖ = 1` (the unit circle — the non-absorbed boundary).

## The completed cascade (0-sorry) — the FE coupling forecloses absorption

`completed_cascade_forces_closed` (`s>0`): if BOTH a spectral point `z` AND its FE-partner `σz` satisfy
the contraction (`‖λ(z)‖ ≤ 1` and `‖λ(σz)‖ ≤ 1`), then `z ∈ closedLocus returnP` (on the critical line).
The mechanism: the contraction gives `Re z ≤ 0`; the FE gives `Re(σz) = −Re z`, and its contraction gives
`Re z ≥ 0`; together `Re z = 0`. So **coupling the dynamical pole (contraction) with the spectral pole
(FE-partner) forecloses the left-half absorption** — the naive cascade's leak is compensated by the
return/self-duality. This is the post-return closed cascade.

## What this discharges, and what stays open (honest)

R5 (absorption) is NO LONGER a separate obstruction: the completed (FE-coupled) cascade has no net
absorption — every spectral point with its FE-partner is forced onto the line. What remains open is R4
(membership): that the ζ-zeros AND their FE-partners are genuinely spectral points (satisfy the
contraction). On the completed, non-absorbing cascade, R4 is the single remaining frontier. This module
does NOT supply R4; it forecloses R5 by coupling the poles, and relocates to the membership (the ζ-shadow), which is equivalent to RH and open; the weld theorem
`selfRelation_on_weld` is ζ-free.
-/

import RET.Convergence.ReturnProjectionCriticalLine
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.CompletedCascadeClosure

open RET.Convergence.ReturnClosureLaw
open RET.Convergence.ReturnProjectionCriticalLine

/-! ## §1 — The spectral map `λ = exp(s·z)` connecting the two poles -/

/-- The spectral map: the compression's eigenvalue for the parameter-plane point `z = ρ−½` is
`λ = exp(s·z)`. This is the bridge between the state pole (where `λ` lives, in the disk) and the parameter
pole (where `z` lives, the critical line). -/
noncomputable def lam (s : ℝ) (z : ℂ) : ℂ := Complex.exp ((s : ℂ) * z)

theorem norm_lam (s : ℝ) (z : ℂ) : ‖lam s z‖ = Real.exp (s * z.re) := by
  rw [lam, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

/-! ## §2 — The two poles, related through the map -/

/-- **REAL — the dynamical pole's contraction is the left-closed half.** `‖λ(z)‖ ≤ 1 ⟺ Re z ≤ 0`
(`s>0`): the region where the naive cascade absorbs. -/
theorem contraction_iff_re_le_zero (s : ℝ) (hs : 0 < s) (z : ℂ) :
    ‖lam s z‖ ≤ 1 ↔ z.re ≤ 0 := by
  rw [norm_lam, ← Real.exp_zero, Real.exp_le_exp]
  constructor
  · intro h
    by_contra hc
    rw [not_le] at hc
    exact absurd h (by nlinarith [mul_pos hs hc])
  · intro h
    have := mul_le_mul_of_nonneg_left h (le_of_lt hs)
    simpa using this

/-- **REAL — the spectral pole's closed locus is the unit circle.** `z ∈ closedLocus returnP ⟺ ‖λ(z)‖ = 1`
(`s>0`): the return's closed/critical-line content is exactly the non-absorbed boundary. -/
theorem closedLocus_iff_norm_one (s : ℝ) (hs : 0 < s) (z : ℂ) :
    z ∈ closedLocus returnP ↔ ‖lam s z‖ = 1 := by
  rw [closedLocus_returnP_eq_critical_line, Set.mem_setOf_eq, norm_lam, ← Real.exp_zero,
    Real.exp_eq_exp]
  constructor
  · intro h; rw [h]; ring
  · intro h
    rcases mul_eq_zero.mp h with hs0 | hz0
    · exact absurd hs0 (ne_of_gt hs)
    · exact hz0

/-! ## §3 — The completed cascade: the FE coupling forecloses absorption -/

/-- **REAL — the post-return closed cascade.** Coupling the dynamical pole (contraction) with the spectral
pole (the FE-partner `σz`): if a spectral point `z` AND its FE-partner `σ z` both satisfy the contraction
`‖λ‖ ≤ 1`, then `z` lies in the return's closed locus (on the critical line). The contraction gives
`Re z ≤ 0`; the FE gives `Re(σz) = −Re z` and its contraction gives `Re z ≥ 0`; together `Re z = 0`. The
naive cascade's absorption is foreclosed by completing it with the FE/return. -/
theorem completed_cascade_forces_closed (s : ℝ) (hs : 0 < s) (z : ℂ)
    (hz : ‖lam s z‖ ≤ 1) (hσz : ‖lam s (sigmaC z)‖ ≤ 1) :
    z ∈ closedLocus returnP := by
  have h1 : z.re ≤ 0 := (contraction_iff_re_le_zero s hs z).mp hz
  have h2 : (sigmaC z).re ≤ 0 := (contraction_iff_re_le_zero s hs (sigmaC z)).mp hσz
  rw [sigmaC_apply] at h2
  simp only [Complex.neg_re, Complex.conj_re] at h2
  rw [closedLocus_returnP_eq_critical_line, Set.mem_setOf_eq]
  linarith

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `lam` / `norm_lam` (the spectral map `λ = exp(s·z)` bridging the two poles);
   `contraction_iff_re_le_zero` (the dynamical pole's contraction = `Re z ≤ 0`); `closedLocus_iff_norm_one`
   (the spectral pole's closed locus = the unit circle); **`completed_cascade_forces_closed`** (coupling
   the contraction with the FE-partner forecloses absorption — the post-return closed cascade).

2. **What this builds.** The two complementary poles — the naive cascade on the state space `CoupledGNS`
   (which absorbs) and the 7→1 return on the parameter plane `ℂ` — are connected through the spectral map
   `λ = exp(s·z)`, and coupled through the FE. The completed (FE-coupled) cascade forecloses the absorption:
   every spectral point with its FE-partner is forced onto the critical line.

3. **What this discharges / leaves open (honest).** R5 (absorption) is foreclosed by the coupling — it is
   not a separate obstruction on the completed cascade. R4 (membership: the ζ-zeros and their FE-partners
   are spectral points, satisfying the contraction) is the single remaining open frontier, NOT supplied
   here and NOT smuggled.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** `#print axioms` guard below.
-/

#print axioms norm_lam
#print axioms contraction_iff_re_le_zero
#print axioms completed_cascade_forces_closed

end RET.Convergence.CompletedCascadeClosure
