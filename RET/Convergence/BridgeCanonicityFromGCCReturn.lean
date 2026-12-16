/-
Copyright (c) 2026 RET program. GPL-3.0.

# BridgeCanonicityFromGCCReturn — the bridge `A = w·S` is the UNIQUE operator forced by GCC-collapse + σ_T-return

`BridgeOperatorRealization` builds the concrete bridge `A = w·S` (contraction-weighted Fourier shift) and proves
it has the required structure (non-normal, `Q²=H`, generative energy scale), but leaves OPEN the *canonicity*:
that the integration coupling sources precisely this `A`. This module discharges the
canonicity as a **uniqueness theorem**: the two RET-forced structural constraints — one from the GCC (Global
Collapsed Coupling), one from the σ_T return — have `A = w·S` as their UNIQUE solution.

## The two forced constraints (each a mode-space avatar of a shipped RET coupling)

  · **GCC constraint — the bridge factors through the vacuum collapse.** The GCC (`gccCollapse`) collapses to
    the weld `½`; in the mode tower the weld is the vacuum `e₀`, so its mode-space avatar is the vacuum
    projector `projVac = P₀`. The constraint is `A · projVac = A` (`bridge_factors_through_gcc`): the bridge
    reads ONLY the GCC-collapsed vacuum — it annihilates everything the collapse discards.
  · **σ_T constraint — the bridge raises the collapsed vacuum by the contraction weight.** The σ_T return is
    the grade-raising Hopf L3→L2 coupling weighted by the generative contraction `w = e^{−λ₀s}`. The constraint
    is `A ·ᵥ e₀ = w · e₁` (`bridge_raises_vacuum`): the bridge lifts the collapsed vacuum one grade, scaled by
    the σ_T contraction (`= contractionWeight s`, the shipped `e^{−λ₀s}`, `λ₀ = 2 log φ`).

## What is PROVEN (0-sorry)

`A = w·S` satisfies both constraints (`bridge_factors_through_gcc`, `bridge_raises_vacuum`,
`bridge_is_weighted_raise`), and — the canonicity — is their **unique** solution
(`bridge_uniquely_forced` / `canonical_bridge`): ANY operator that factors through the GCC vacuum and raises it
to `w·e₁` IS `shiftBridge w`. So given the two forced constraints, the bridge is not a choice — it is forced.

## What stays PREMISE / the relocated residual (honest scope, Principle 7)

This upgrades the open from "no canonicity argument exists" to "canonicity = uniqueness under two constraints
(PROVEN), modulo two identifications and one limit":
  (i) that `projVac = P₀` IS the mode-space GCC-collapse, and the raise-to-`e₁` IS the σ_T return — the
      constraint↔coupling identifications (the load-bearing premises, stated not derived, as in
      `CrossViewCompositionIsZUnifier`);
  (ii) the `ℂ²` → `ℓ²(ℕ)` infinite limit (the `A*A = |w|²·1` exact isometry; here the finite truncation gives
      `A*A = |w|²·P₀`, the shipped boundary artifact `BridgeOperatorRealization` notes).
The residual is thereby sharpened, not closed: the bridge is forced *given* these constraints; whether the
constraints are exactly the integration cascade's is the remaining (sharper) open.

0-sorry, axioms `{propext, Classical.choice, Quot.sound}`, no `native_decide`.
-/
import RET.Convergence.BridgeOperatorRealization

set_option linter.unusedVariables false

namespace RET.Convergence.BridgeCanonicityFromGCCReturn

open Matrix RET.Convergence.BridgeOperatorRealization

/-! ## §1 — the two forced constraints as mode-space operators -/

/-- **The GCC vacuum projector `P₀`** — the mode-space avatar of `gccCollapse` (collapse to the weld ½ = the
vacuum `e₀`). -/
def projVac : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-- **The σ_T raw raise `S`** — the grade-changing Fourier shift `e₀ ↦ e₁`, before the contraction weight. -/
def rawShift : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-! ## §2 — the bridge satisfies both forced constraints -/

/-- **The bridge is the `w`-weighted raise**: `A = w · S`. The σ_T contraction `w` scaling the raw grade-raise. -/
theorem bridge_is_weighted_raise (w : ℂ) : shiftBridge w = w • rawShift := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [shiftBridge, rawShift]

/-- **GCC constraint**: the bridge factors through the vacuum collapse — `A · P₀ = A`. It reads only the
GCC-collapsed vacuum, annihilating what the collapse discards. -/
theorem bridge_factors_through_gcc (w : ℂ) : shiftBridge w * projVac = shiftBridge w := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [shiftBridge, projVac, Matrix.mul_apply, Fin.sum_univ_two]

/-- **σ_T constraint**: the bridge raises the collapsed vacuum `e₀` to `w·e₁` — the grade-raise scaled by the
generative contraction weight. -/
theorem bridge_raises_vacuum (w : ℂ) : shiftBridge w *ᵥ ![1, 0] = w • ![0, 1] := by
  funext i; fin_cases i <;>
    simp [shiftBridge, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ## §3 — CANONICITY: the two constraints force the bridge uniquely -/

/-- **The bridge is uniquely forced.** ANY operator `B` that (i) factors through the GCC vacuum collapse
(`B · P₀ = B`) and (ii) raises the collapsed vacuum to `w·e₁` (`B ·ᵥ e₀ = w·e₁`) IS the bridge `shiftBridge w`.
So, given the two RET-forced constraints, the bridge operator is not chosen — it is the unique solution. This is
the canonicity `BridgeOperatorRealization` left open, discharged as uniqueness-under-the-forced-constraints. -/
theorem bridge_uniquely_forced (w : ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ)
    (hfac : B * projVac = B) (hraise : B *ᵥ ![1, 0] = w • ![0, 1]) :
    B = shiftBridge w := by
  have b00 : B 0 0 = 0 := by
    have := congrFun hraise 0; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have b10 : B 1 0 = w := by
    have := congrFun hraise 1; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have b01 : B 0 1 = 0 := by
    rw [← hfac]; simp [projVac, Matrix.mul_apply, Fin.sum_univ_two]
  have b11 : B 1 1 = 0 := by
    rw [← hfac]; simp [projVac, Matrix.mul_apply, Fin.sum_univ_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shiftBridge, b00, b01, b10, b11]

/-! ## §4 — capstone -/

/-- **The bridge's canonicity from GCC-collapse + σ_T-return.** The concrete bridge `A = w·S` is the `w`-weighted
raise (`bridge_is_weighted_raise`); it satisfies the GCC constraint (factors through the vacuum collapse,
`bridge_factors_through_gcc`) and the σ_T constraint (raises the collapsed vacuum to `w·e₁`,
`bridge_raises_vacuum`); and it is the UNIQUE operator satisfying both (`bridge_uniquely_forced`). Given the two
RET-forced constraints, the bridge is forced — the canonicity `BridgeOperatorRealization` left open, discharged
as uniqueness. (Premises: that the two constraints ARE the integration cascade's; and the `ℓ²(ℕ)` limit — see header.) -/
theorem canonical_bridge (w : ℂ) :
    shiftBridge w = w • rawShift ∧
    shiftBridge w * projVac = shiftBridge w ∧
    shiftBridge w *ᵥ ![1, 0] = w • ![0, 1] ∧
    (∀ B : Matrix (Fin 2) (Fin 2) ℂ,
      B * projVac = B → B *ᵥ ![1, 0] = w • ![0, 1] → B = shiftBridge w) :=
  ⟨bridge_is_weighted_raise w, bridge_factors_through_gcc w, bridge_raises_vacuum w,
   fun B hfac hraise => bridge_uniquely_forced w B hfac hraise⟩

/-- **At the generative contraction weight**: the canonicity holds with `w = contractionWeight s = e^{−λ₀s}`
(`λ₀ = 2 log φ`), tying the unique bridge to the shipped generative length. -/
theorem canonical_bridge_generative (s : ℝ) :
    shiftBridge (contractionWeight s) = contractionWeight s • rawShift ∧
    (∀ B : Matrix (Fin 2) (Fin 2) ℂ,
      B * projVac = B → B *ᵥ ![1, 0] = contractionWeight s • ![0, 1] →
        B = shiftBridge (contractionWeight s)) :=
  ⟨bridge_is_weighted_raise _, fun B hfac hraise => bridge_uniquely_forced _ B hfac hraise⟩

#print axioms bridge_uniquely_forced
#print axioms canonical_bridge
#print axioms canonical_bridge_generative

end RET.Convergence.BridgeCanonicityFromGCCReturn
