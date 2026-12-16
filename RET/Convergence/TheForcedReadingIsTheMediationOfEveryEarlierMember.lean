/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheForcedReadingIsTheMediationOfEveryEarlierMember — the member of the heat family at `0` is the
  member at `−s` carried forward by heat time `s`, so a zero strip of half-width `Δ` at `−s` gives one of
  half-width `√(max (Δ² − 2s) 0)` at `0`

## §1 — the member at `0` from the member at `−s`

`e^{s v²} · (e^{−s v²} · K v) = e^{0 · v²} · K v`, so the cosine transform of the member at `−s`
weighted by `e^{s v²}` is `heatFamily 0` (`heat_forward_of_earlier_member`). By
`TheHeatFlowIsTheIteratedBridge.the_heat_flow_shrinks_the_strip` at `f = heatProfileFn (−s)` and heat
time `s`: if every zero of `heatFamily (−s)` lies in `|Im z| ≤ Δ`, every zero of `heatFamily 0` lies in
`|Im z| ≤ √(max (Δ² − 2s) 0)` (`the_forced_reading_is_the_mediation_of_every_earlier_member`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheHeatFlowIsTheIteratedBridge
import Mathlib

namespace RET.Convergence.TheForcedReadingIsTheMediationOfEveryEarlierMember

open Complex
open RET.Convergence.TheHeatFamilyOfTheTotal (heatFamily)
open RET.Convergence.TheHeatFamilyIsAProduct (cosTransform heatProfileFn heatProfileFn_continuous
  heatProfileFn_even heatProfileFn_ne_zero)
open RET.Convergence.TheHeatFamilyHasOrderOne (heatProfile_decay)
open RET.Convergence.TheHeatFlowIsTheIteratedBridge (the_heat_flow_shrinks_the_strip)

/-! ## §1 — the member at `0` from the member at `−s` -/

theorem heatFamily_eq_cosTransform (t : ℝ) : heatFamily t = cosTransform (heatProfileFn t) := rfl

/-- **F — the member at `−s` carried forward by heat time `s` is the member at `0`.** -/
theorem heat_forward_of_earlier_member (s : ℝ) :
    cosTransform (fun v => Real.exp (s * v ^ 2) * heatProfileFn (-s) v) = heatFamily 0 := by
  rw [heatFamily_eq_cosTransform]
  congr 1
  funext v
  simp only [heatProfileFn]
  rw [← mul_assoc, ← Real.exp_add]
  ring_nf

/-- **F — THE FORCED READING IS THE MEDIATION OF EVERY EARLIER MEMBER.** A zero strip of half-width
`Δ` at `−s` gives a zero strip of half-width `√(max (Δ² − 2s) 0)` at `0`. -/
theorem the_forced_reading_is_the_mediation_of_every_earlier_member {s Δ : ℝ} (hs : 0 ≤ s)
    (hΔ : 0 ≤ Δ) (h : ∀ z : ℂ, heatFamily (-s) z = 0 → |z.im| ≤ Δ) :
    ∀ z : ℂ, heatFamily 0 z = 0 → |z.im| ≤ Real.sqrt (max (Δ ^ 2 - 2 * s) 0) := by
  intro z hz
  refine the_heat_flow_shrinks_the_strip (heatProfileFn_continuous (-s)) (heatProfileFn_even (-s))
    (heatProfile_decay (-s)) (heatProfileFn_ne_zero (-s)) hΔ hs (fun w hw => h w hw) z ?_
  rw [heat_forward_of_earlier_member]
  exact hz

/-! ## §2 — capstone -/

/-- **Capstone.** The member at `−s` carried forward by heat time `s` is the member at `0`; a zero
strip of half-width `Δ` at `−s` gives one of half-width `√(max (Δ² − 2s) 0)` at `0`. -/
theorem the_forced_reading_is_the_mediation_of_every_earlier_member_capstone :
    (∀ s : ℝ, cosTransform (fun v => Real.exp (s * v ^ 2) * heatProfileFn (-s) v) = heatFamily 0) ∧
    (∀ s Δ : ℝ, 0 ≤ s → 0 ≤ Δ → (∀ z : ℂ, heatFamily (-s) z = 0 → |z.im| ≤ Δ) →
      ∀ z : ℂ, heatFamily 0 z = 0 → |z.im| ≤ Real.sqrt (max (Δ ^ 2 - 2 * s) 0)) :=
  ⟨heat_forward_of_earlier_member,
   fun _ _ hs hΔ h => the_forced_reading_is_the_mediation_of_every_earlier_member hs hΔ h⟩

/-! ## Axiom footprint -/

#print axioms heat_forward_of_earlier_member
#print axioms the_forced_reading_is_the_mediation_of_every_earlier_member
#print axioms the_forced_reading_is_the_mediation_of_every_earlier_member_capstone

end RET.Convergence.TheForcedReadingIsTheMediationOfEveryEarlierMember
