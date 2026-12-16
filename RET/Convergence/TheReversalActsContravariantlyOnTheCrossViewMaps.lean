/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheReversalActsContravariantlyOnTheCrossViewMaps — the leg reversal carries a map `f : R u → R v`
  to `ε_u ∘ f⁻¹ ∘ ε_v⁻¹ : R (ex v) → R (ex u)`; with the leg switch `s ↦ 1 − s` at the poles and
  conjugation at the bridge it carries `xDB` to `xBS` and back and fixes the composite `zUnifier`,
  though no relabelling of the carrier carries `xDB` onto `xBS`; on the plane the leg switch is the end
  reversal after the direction reversal, and an exchange that keeps the depth and reverses the height
  is conjugation

## §1 — the exchanges on the plane

The leg switch `planeLegSwitch s = 1 − s` (`TheClosureCycleActsOnThePlane`) is the **end reversal**
`zUnifier s = 1 − s̄`, which reverses the depth and keeps the height, after the **direction reversal**
`s ↦ s̄`, which keeps the depth and reverses the height (`the_leg_switch_is_end_after_direction_reversal`).
The end reversal is trivial exactly on `Re = ½` (`zUnifier_fixed_locus`), and there, and only there, the
leg switch is the direction reversal (`the_leg_switch_is_direction_reversal_iff`).

A map of the plane that multiplies depth advances by `a`, reverses height advances, and carries
Nothing's forward presentation `½ + it` to its return one `½ − it` is
`s ↦ (1 − a)/2 + a·Re s − i·Im s` (`the_exchange_with_depth_scalar`). With `a = −1` it is the leg switch
(the shipped `the_leg_switch_is_forced`); with `a = 1`

  > **`the_depth_keeping_exchange_is_forced`** — a map that keeps every depth advance, reverses every
  > height advance and carries `½ + it` to `½ − it` is conjugation.

So is a map that keeps every content (`SamePresented`) and reverses the height
(`the_content_keeping_exchange_is_forced`).

On the cells (`TheTrinaryIsTheMinimalBinaryAtTheTwoEnds`), reversal exchanges the two leg cells and
fixes the bridge cell, the closure at the within end. A scalar `a` with `a · deg c = deg (rev c)` is
forced to be `−1` on each leg cell and is unconstrained on the bridge cell
(`the_cell_degree_fixes_the_depth_scalar_on_the_legs_only`).

## §2 — the contravariant reversal of maps

`legRev εu εv f := εu ∘ f⁻¹ ∘ εv⁻¹`. It reverses composition (`legRev_trans`) and, for involutive
exchanges, is involutive (`legRev_legRev`). With `εPole = 1 − s` and `εBridge = conj`:

  > **`legRev_xDB`**, **`legRev_xBS`** — `legRev εPole εBridge xDB = xBS`,
  > `legRev εBridge εPole xBS = xDB`;
  > **`legRev_fixes_the_composite`** — `legRev εPole εPole dComparison = zUnifier`.

For any bridge exchange `εB`, `legRev εPole εB xDB = xBS` exactly when `εB` is conjugation
(`legRev_xDB_iff`). For `f` commuting with `εB`, `legRev εPole εB f ∘ f = εPole ∘ εB⁻¹`
(`composite_is_pole_over_bridge`), and this is `zUnifier` exactly when `εB` is conjugation
(`composite_is_zUnifier_iff`).

No relabelling `r : ℂ ≃ ℂ` satisfies `r ∘ xDB ∘ r⁻¹ = xBS`
(`TheReversalSwapsTheTwoBridgeCouplingsAndFixesThePhase.no_relabelling_swaps_the_assigned_legs`), while
the contravariant reversal carries `xDB` to `xBS` (`covariant_fails_contravariant_holds`).

## §3 — the three maps

Conjugation, `zUnifier` and `s ↦ 1 − s` are involutions, commute pairwise, and the product of any two
of them is the third (`the_three_maps_form_a_klein_four`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheReversalSwapsTheTwoBridgeCouplingsAndFixesThePhase
import RET.Convergence.TheClosureCycleActsOnThePlane
import RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
import RET.Convergence.CrossViewCompositionIsZUnifier
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheReversalActsContravariantlyOnTheCrossViewMaps

open Complex
open RET.Convergence.RHConverterFixedPointAssembly (feFull zUnifier zUnifier_fixed_locus)
open RET.Convergence.CrossViewCompositionIsZUnifier (xDB xBS dComparison crossview_composite_eq_zUnifier)
open RET.Convergence.TheClosureCycleActsOnThePlane
  (planeLegSwitch E E_values SamePresented switch_fixes_the_content_iff the_leg_switch_is_forced)
open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
  (Cell rev cellDegree legCell sourceCell sinkCell bridgeCell ambientCell closureAt
   rev_fixes_the_two_closures)
open RET.Convergence.TheReversalSwapsTheTwoBridgeCouplingsAndFixesThePhase
  (no_relabelling_swaps_the_assigned_legs)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)

/-! ## §1 — the exchanges on the plane -/

/-- **F — THE LEG SWITCH IS THE END REVERSAL AFTER THE DIRECTION REVERSAL.** `zUnifier` reverses the
depth and keeps the height; conjugation keeps the depth and reverses the height; the leg switch is the
first after the second. -/
theorem the_leg_switch_is_end_after_direction_reversal (s : ℂ) :
    planeLegSwitch s = zUnifier ((starRingEnd ℂ) s) ∧
    (zUnifier s).re = 1 - s.re ∧ (zUnifier s).im = s.im ∧
    ((starRingEnd ℂ) s).re = s.re ∧ ((starRingEnd ℂ) s).im = -s.im := by
  refine ⟨by simp [planeLegSwitch, zUnifier], by simp [zUnifier], by simp [zUnifier], by simp,
    by simp⟩

/-- **F — where the end reversal is trivial, and only there, the leg switch is the direction
reversal.** -/
theorem the_leg_switch_is_direction_reversal_iff (s : ℂ) :
    planeLegSwitch s = (starRingEnd ℂ) s ↔ s.re = 1 / 2 := by
  unfold planeLegSwitch
  constructor
  · intro h
    have := congrArg Complex.re h
    simp at this; linarith
  · intro h
    apply Complex.ext <;> simp
    linarith

/-- **F — an exchange that multiplies depth advances by `a`, reverses height advances, and carries
Nothing's forward presentation to its return one is `s ↦ (1 − a)/2 + a·Re s − i·Im s`.** -/
theorem the_exchange_with_depth_scalar (F : ℂ → ℂ) (a : ℝ)
    (hdepth : ∀ (s : ℂ) (x : ℝ), F (s + x) = F s + a * x)
    (hheight : ∀ (s : ℂ) (y : ℝ), F (s + y * I) = F s - y * I) (t : ℝ)
    (hc : F (E .equilibriumPrimal t) = E .equilibriumDual t) (s : ℂ) :
    F s = ⟨(1 - a) / 2 + a * s.re, -s.im⟩ := by
  have key : ∀ w : ℂ, F w = F 0 + a * w.re - w.im * I := fun w => by
    have h1 := hheight (w.re : ℂ) w.im
    rw [Complex.re_add_im] at h1
    have h2 := hdepth 0 w.re
    rw [zero_add] at h2
    rw [h1, h2]
  obtain ⟨h1, -, -, h4⟩ := E_values t
  rw [h1, h4, key] at hc
  have hre := congrArg Complex.re hc
  have him := congrArg Complex.im hc
  simp at hre him
  rw [key]
  apply Complex.ext <;> simp <;> linarith

/-- **F — with `a = −1` it is the leg switch.** -/
theorem the_depth_reversing_exchange_is_the_leg_switch (F : ℂ → ℂ)
    (hdepth : ∀ (s : ℂ) (x : ℝ), F (s + x) = F s - x)
    (hheight : ∀ (s : ℂ) (y : ℝ), F (s + y * I) = F s - y * I) (t : ℝ)
    (hc : F (E .equilibriumPrimal t) = E .equilibriumDual t) : F = planeLegSwitch := by
  funext s
  rw [the_exchange_with_depth_scalar F (-1) (fun s x => by rw [hdepth]; push_cast; ring) hheight t hc]
  apply Complex.ext <;> simp [planeLegSwitch]
  ring

/-- **F — THE DEPTH-KEEPING EXCHANGE IS FORCED.** A map that keeps every depth advance, reverses every
height advance, and carries Nothing's forward presentation `½ + it` to its return one `½ − it` is
conjugation. -/
theorem the_depth_keeping_exchange_is_forced (F : ℂ → ℂ)
    (hdepth : ∀ (s : ℂ) (x : ℝ), F (s + x) = F s + x)
    (hheight : ∀ (s : ℂ) (y : ℝ), F (s + y * I) = F s - y * I) (t : ℝ)
    (hc : F (E .equilibriumPrimal t) = E .equilibriumDual t) : F = starRingEnd ℂ := by
  funext s
  rw [the_exchange_with_depth_scalar F 1 (fun s x => by rw [hdepth]; push_cast; ring) hheight t hc]
  apply Complex.ext <;> simp

/-- **F — conjugation keeps every depth advance, reverses every height advance, and carries `½ + it`
to `½ − it`.** -/
theorem conj_is_depth_keeping (t : ℝ) :
    (∀ (s : ℂ) (x : ℝ), (starRingEnd ℂ) (s + x) = (starRingEnd ℂ) s + x) ∧
    (∀ (s : ℂ) (y : ℝ), (starRingEnd ℂ) (s + y * I) = (starRingEnd ℂ) s - y * I) ∧
    (starRingEnd ℂ) (E .equilibriumPrimal t) = E .equilibriumDual t := by
  obtain ⟨h1, -, -, h4⟩ := E_values t
  refine ⟨fun s x => by simp, fun s y => by simp [sub_eq_add_neg], ?_⟩
  rw [h1, h4]; apply Complex.ext <;> simp

/-- **F — THE CONTENT-KEEPING EXCHANGE IS FORCED.** A map that carries every point to a presentation of
its own content and reverses the height is conjugation. -/
theorem the_content_keeping_exchange_is_forced (F : ℂ → ℂ) (hc : ∀ s, SamePresented s (F s))
    (hh : ∀ s, (F s).im = -s.im) : F = starRingEnd ℂ := by
  funext s
  rcases hc s with h | h
  · have him := hh s
    rw [h] at him ⊢
    have : s.im = 0 := by linarith
    apply Complex.ext <;> simp [this]
  · exact h

/-- **F — on the cells, reversal exchanges the two leg cells and fixes the bridge cell, the closure at
the within end; the bridge cell's degree is `0`.** -/
theorem the_reversal_on_the_cells :
    rev sourceCell = sinkCell ∧ rev sinkCell = sourceCell ∧
    bridgeCell = closureAt true ∧ rev bridgeCell = bridgeCell ∧ cellDegree bridgeCell = 0 ∧
    (∀ c : Cell, rev c = c ↔ (c = ambientCell ∨ c = bridgeCell)) :=
  ⟨rfl, rfl, rfl, rfl, by decide, rev_fixes_the_two_closures⟩

/-- **F — the cell degree forces the depth scalar on the legs only.** A scalar `a` with
`a · deg c = deg (rev c)` is `−1` on each leg cell; on the bridge cell every `a` satisfies it. -/
theorem the_cell_degree_fixes_the_depth_scalar_on_the_legs_only :
    (∀ (l : Leg) (a : ℝ),
      a * (cellDegree (legCell l) : ℝ) = (cellDegree (rev (legCell l)) : ℝ) ↔ a = -1) ∧
    (∀ a : ℝ, a * (cellDegree bridgeCell : ℝ) = (cellDegree (rev bridgeCell) : ℝ)) := by
  refine ⟨fun l a => ?_, fun a => ?_⟩
  · cases l
    · simp [legCell, sourceCell, rev, cellDegree]
    · simp [legCell, sinkCell, rev, cellDegree]
      constructor <;> intro h <;> linarith
  · simp [bridgeCell, closureAt, rev, cellDegree]

/-- **F — THE BRIDGE EXCHANGE IS THE DIRECTION REVERSAL ALONE.**

(i) The leg switch is the end reversal `zUnifier` after the direction reversal `conj`.
(ii) The end reversal is trivial exactly on `Re = ½`, and the leg switch is the direction reversal
exactly there.
(iii) Reversal fixes the bridge cell, the closure at the within end, and exchanges the leg cells.
(iv) A map keeping every depth advance, reversing every height advance and carrying `½ + it` to `½ − it`
is conjugation; so is a map keeping every content and reversing the height. -/
theorem the_bridge_exchange_is_direction_reversal_alone :
    (∀ s : ℂ, planeLegSwitch s = zUnifier ((starRingEnd ℂ) s)) ∧
    (∀ s : ℂ, zUnifier s = s ↔ s.re = 1 / 2) ∧
    (∀ s : ℂ, planeLegSwitch s = (starRingEnd ℂ) s ↔ s.re = 1 / 2) ∧
    (rev bridgeCell = bridgeCell ∧ bridgeCell = closureAt true ∧ rev sourceCell = sinkCell) ∧
    (∀ F : ℂ → ℂ, (∀ (s : ℂ) (x : ℝ), F (s + x) = F s + x) →
      (∀ (s : ℂ) (y : ℝ), F (s + y * I) = F s - y * I) → ∀ t : ℝ,
      F (E .equilibriumPrimal t) = E .equilibriumDual t → F = starRingEnd ℂ) ∧
    (∀ F : ℂ → ℂ, (∀ s, SamePresented s (F s)) → (∀ s, (F s).im = -s.im) → F = starRingEnd ℂ) :=
  ⟨fun s => (the_leg_switch_is_end_after_direction_reversal s).1, zUnifier_fixed_locus,
   the_leg_switch_is_direction_reversal_iff, ⟨rfl, rfl, rfl⟩,
   the_depth_keeping_exchange_is_forced, the_content_keeping_exchange_is_forced⟩

/-! ## §2 — the contravariant reversal of maps -/

/-- The exchange at a pole: the leg switch. -/
def εPole : ℂ ≃ ℂ where
  toFun := planeLegSwitch
  invFun := planeLegSwitch
  left_inv s := by simp [planeLegSwitch]
  right_inv s := by simp [planeLegSwitch]

/-- The exchange at the bridge: the direction reversal. -/
def εBridge : ℂ ≃ ℂ where
  toFun := starRingEnd ℂ
  invFun := starRingEnd ℂ
  left_inv s := Complex.conj_conj s
  right_inv s := Complex.conj_conj s

/-- `xDB` as a bijection. -/
def xDBe : ℂ ≃ ℂ where
  toFun := xDB
  invFun := xDB
  left_inv s := by simp [xDB]
  right_inv s := by simp [xDB]

/-- `xBS` as a bijection. -/
def xBSe : ℂ ≃ ℂ where
  toFun := xBS
  invFun := xBS
  left_inv s := by simp [xBS, feFull]
  right_inv s := by simp [xBS, feFull]

/-- `dComparison` as a bijection. -/
def dComparisonE : ℂ ≃ ℂ where
  toFun := dComparison
  invFun := dComparison
  left_inv s := by simp [dComparison, xBS, xDB, feFull]
  right_inv s := by simp [dComparison, xBS, xDB, feFull]

/-- The **reversal** of a map `f : R u → R v`: `εu ∘ f⁻¹ ∘ εv⁻¹ : R (ex v) → R (ex u)`. -/
def legRev (εu εv f : ℂ ≃ ℂ) : ℂ ≃ ℂ := εv.symm.trans (f.symm.trans εu)

theorem legRev_apply (εu εv f : ℂ ≃ ℂ) (s : ℂ) : legRev εu εv f s = εu (f.symm (εv.symm s)) := rfl

theorem εPole_apply (s : ℂ) : εPole s = 1 - s := rfl
theorem εPole_symm_apply (s : ℂ) : εPole.symm s = 1 - s := rfl
theorem εBridge_apply (s : ℂ) : εBridge s = (starRingEnd ℂ) s := rfl
theorem εBridge_symm_apply (s : ℂ) : εBridge.symm s = (starRingEnd ℂ) s := rfl

/-- **F — REVERSAL REVERSES COMPOSITION.** For `f : R u → R v` and `g : R v → R w`, the reversal of
`g ∘ f` is the reversal of `f` after the reversal of `g`. -/
theorem legRev_trans (εu εv εw f g : ℂ ≃ ℂ) :
    legRev εu εw (f.trans g) = (legRev εv εw g).trans (legRev εu εv f) := by
  ext s; simp [legRev]

/-- **F — for involutive exchanges, reversal is involutive.** -/
theorem legRev_legRev (εu εv f : ℂ ≃ ℂ) (hu : ∀ s, εu (εu s) = s) (hv : ∀ s, εv (εv s) = s) :
    legRev εv εu (legRev εu εv f) = f := by
  have hu' : ∀ s, εu.symm s = εu s := fun s => by rw [Equiv.symm_apply_eq, hu]
  ext s
  simp only [legRev, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm, hu', hu, hv]

theorem εPole_involutive (s : ℂ) : εPole (εPole s) = s := by simp [εPole_apply]
theorem εBridge_involutive (s : ℂ) : εBridge (εBridge s) = s := Complex.conj_conj s

/-- **F — THE REVERSAL CARRIES `xDB` TO `xBS`.** -/
theorem legRev_xDB : ⇑(legRev εPole εBridge xDBe) = xBS := by
  funext s
  show 1 - xDB ((starRingEnd ℂ) s) = xBS s
  simp [xDB, xBS, feFull]

/-- **F — AND `xBS` TO `xDB`.** -/
theorem legRev_xBS : ⇑(legRev εBridge εPole xBSe) = xDB := by
  funext s
  show (starRingEnd ℂ) (xBS (1 - s)) = xDB s
  simp [xDB, xBS, feFull]

/-- **F — reversing twice returns each map.** -/
theorem legRev_involutive :
    legRev εBridge εPole (legRev εPole εBridge xDBe) = xDBe ∧
    legRev εPole εBridge (legRev εBridge εPole xBSe) = xBSe :=
  ⟨legRev_legRev _ _ _ εPole_involutive εBridge_involutive,
   legRev_legRev _ _ _ εBridge_involutive εPole_involutive⟩

/-- **F — THE REVERSAL FIXES THE COMPOSITE.** -/
theorem legRev_fixes_the_composite : ⇑(legRev εPole εPole dComparisonE) = zUnifier := by
  funext s
  show 1 - dComparison (1 - s) = zUnifier s
  simp [dComparison, xBS, xDB, feFull, zUnifier]

/-- **F — the composite is the composite of the reversals in the reversed order.** -/
theorem legRev_composite_through_the_legs :
    xDBe.trans xBSe = dComparisonE ∧
    legRev εPole εPole (xDBe.trans xBSe) =
      (legRev εBridge εPole xBSe).trans (legRev εPole εBridge xDBe) :=
  ⟨by ext s; rfl, legRev_trans _ _ _ _ _⟩

/-- **F — given the leg switch at the poles, the reversal carries `xDB` to `xBS` exactly when the
bridge exchange is conjugation.** -/
theorem legRev_xDB_iff (εB : ℂ ≃ ℂ) : ⇑(legRev εPole εB xDBe) = xBS ↔ ⇑εB = starRingEnd ℂ := by
  constructor
  · intro h
    have h' : ∀ s, εB.symm s = (starRingEnd ℂ) s := fun s => by
      have := congrFun h s
      change 1 - xDB (εB.symm s) = xBS s at this
      simp only [xDB, xBS, feFull, sub_right_inj] at this
      have := congrArg (starRingEnd ℂ) this
      rwa [Complex.conj_conj] at this
    funext s
    have := h' (εB s)
    rw [Equiv.symm_apply_apply] at this
    have := congrArg (starRingEnd ℂ) this
    rw [Complex.conj_conj] at this
    exact this.symm
  · intro h
    funext s
    have : εB.symm s = (starRingEnd ℂ) s := by
      rw [Equiv.symm_apply_eq, h, Complex.conj_conj]
    show 1 - xDB (εB.symm s) = xBS s
    rw [this]; simp [xDB, xBS, feFull]

/-- **F — THE COMPOSITE IS THE POLE EXCHANGE OVER THE BRIDGE EXCHANGE.** For `f` commuting with the
bridge exchange, `f` followed by its reversal is `εPole ∘ εB⁻¹`. -/
theorem composite_is_pole_over_bridge (εB f : ℂ ≃ ℂ) (hf : ∀ s, f (εB s) = εB (f s)) (s : ℂ) :
    legRev εPole εB f (f s) = εPole (εB.symm s) := by
  have hf' : εB.symm (f s) = f (εB.symm s) := by
    rw [Equiv.symm_apply_eq, ← hf, Equiv.apply_symm_apply]
  rw [legRev_apply, hf', Equiv.symm_apply_apply]

/-- **F — and it is `zUnifier` exactly when the bridge exchange is conjugation.** -/
theorem composite_is_zUnifier_iff (εB f : ℂ ≃ ℂ) (hf : ∀ s, f (εB s) = εB (f s)) :
    (∀ s, legRev εPole εB f (f s) = zUnifier s) ↔ ⇑εB = starRingEnd ℂ := by
  simp only [composite_is_pole_over_bridge εB f hf, εPole_apply, zUnifier, sub_right_inj]
  constructor
  · intro h
    funext s
    have := h (εB s)
    rw [Equiv.symm_apply_apply] at this
    have := congrArg (starRingEnd ℂ) this
    rw [Complex.conj_conj] at this
    exact this.symm
  · intro h s
    rw [Equiv.symm_apply_eq, h, Complex.conj_conj]

/-- **F — `xDB` commutes with the bridge exchange, and `xDB` followed by its reversal is `zUnifier`.** -/
theorem xDB_then_its_reversal :
    (∀ s, xDBe (εBridge s) = εBridge (xDBe s)) ∧
    (∀ s, legRev εPole εBridge xDBe (xDBe s) = zUnifier s) :=
  ⟨fun s => rfl, (composite_is_zUnifier_iff εBridge xDBe (fun s => rfl)).mpr rfl⟩

/-- **F — COVARIANTLY NO RELABELLING SWAPS THE LEGS; CONTRAVARIANTLY THE REVERSAL DOES.** -/
theorem covariant_fails_contravariant_holds :
    (¬ ∃ r : ℂ ≃ ℂ, ∀ s, r (xDB (r.symm s)) = xBS s) ∧ ⇑(legRev εPole εBridge xDBe) = xBS :=
  ⟨fun ⟨r, hr⟩ => no_relabelling_swaps_the_assigned_legs r hr, legRev_xDB⟩

/-! ## §3 — the three maps -/

/-- **F — CONJUGATION, `zUnifier` AND `s ↦ 1 − s` FORM A KLEIN FOUR.** Each is an involution, they
commute pairwise, and the product of any two is the third. -/
theorem the_three_maps_form_a_klein_four :
    (∀ s, (starRingEnd ℂ) ((starRingEnd ℂ) s) = s) ∧
    (∀ s, zUnifier (zUnifier s) = s) ∧
    (∀ s, feFull (feFull s) = s) ∧
    (∀ s, (starRingEnd ℂ) (zUnifier s) = zUnifier ((starRingEnd ℂ) s)) ∧
    (∀ s, (starRingEnd ℂ) (feFull s) = feFull ((starRingEnd ℂ) s)) ∧
    (∀ s, zUnifier (feFull s) = feFull (zUnifier s)) ∧
    (∀ s, feFull ((starRingEnd ℂ) s) = zUnifier s) ∧
    (∀ s, zUnifier ((starRingEnd ℂ) s) = feFull s) ∧
    (∀ s, zUnifier (feFull s) = (starRingEnd ℂ) s) ∧
    (∃ s, (starRingEnd ℂ) s ≠ s) ∧ (∃ s, zUnifier s ≠ s) ∧ (∃ s, feFull s ≠ s) := by
  refine ⟨fun s => by simp, fun s => by simp [zUnifier], fun s => by simp [feFull],
    fun s => by simp [zUnifier], fun s => by simp [feFull], fun s => by simp [zUnifier, feFull],
    fun s => rfl, fun s => by simp [zUnifier, feFull], fun s => by simp [zUnifier, feFull],
    ⟨I, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩⟩
  · intro h; have := congrArg Complex.im h; simp at this; linarith
  · simp [zUnifier]
  · simp [feFull]

/-! ## §4 — capstone -/

/-- **F (capstone) — the reversal acts contravariantly on the cross-view maps.**

(i) The leg switch is the end reversal after the direction reversal; the end reversal is trivial
exactly on `Re = ½`, where the leg switch is the direction reversal; reversal fixes the bridge cell and
exchanges the leg cells; a map keeping depth advances, reversing height advances and carrying `½ + it`
to `½ − it` is conjugation.
(ii) The reversal `εu ∘ f⁻¹ ∘ εv⁻¹` reverses composition; with the leg switch at the poles and
conjugation at the bridge it carries `xDB` to `xBS` and back, returns each map when applied twice, and
fixes the composite `zUnifier`.
(iii) The reversal carries `xDB` to `xBS` exactly when the bridge exchange is conjugation; for `f`
commuting with the bridge exchange, `f` followed by its reversal is `zUnifier` exactly then.
(iv) No relabelling carries `xDB` onto `xBS`.
(v) Conjugation, `zUnifier` and `1 − s` are commuting involutions, each the product of the other two. -/
theorem the_reversal_acts_contravariantly_on_the_cross_view_maps :
    (∀ s : ℂ, planeLegSwitch s = zUnifier ((starRingEnd ℂ) s)) ∧
    (∀ s : ℂ, planeLegSwitch s = (starRingEnd ℂ) s ↔ s.re = 1 / 2) ∧
    (rev bridgeCell = bridgeCell ∧ rev sourceCell = sinkCell) ∧
    (∀ F : ℂ → ℂ, (∀ (s : ℂ) (x : ℝ), F (s + x) = F s + x) →
      (∀ (s : ℂ) (y : ℝ), F (s + y * I) = F s - y * I) → ∀ t : ℝ,
      F (E .equilibriumPrimal t) = E .equilibriumDual t → F = starRingEnd ℂ) ∧
    (∀ εu εv εw f g : ℂ ≃ ℂ,
      legRev εu εw (f.trans g) = (legRev εv εw g).trans (legRev εu εv f)) ∧
    ⇑(legRev εPole εBridge xDBe) = xBS ∧
    ⇑(legRev εBridge εPole xBSe) = xDB ∧
    (legRev εBridge εPole (legRev εPole εBridge xDBe) = xDBe ∧
      legRev εPole εBridge (legRev εBridge εPole xBSe) = xBSe) ∧
    ⇑(legRev εPole εPole dComparisonE) = zUnifier ∧
    (∀ εB : ℂ ≃ ℂ, ⇑(legRev εPole εB xDBe) = xBS ↔ ⇑εB = starRingEnd ℂ) ∧
    (∀ εB f : ℂ ≃ ℂ, (∀ s, f (εB s) = εB (f s)) →
      ((∀ s, legRev εPole εB f (f s) = zUnifier s) ↔ ⇑εB = starRingEnd ℂ)) ∧
    (¬ ∃ r : ℂ ≃ ℂ, ∀ s, r (xDB (r.symm s)) = xBS s) ∧
    (∀ s, feFull ((starRingEnd ℂ) s) = zUnifier s ∧ zUnifier ((starRingEnd ℂ) s) = feFull s ∧
      zUnifier (feFull s) = (starRingEnd ℂ) s) :=
  ⟨fun s => (the_leg_switch_is_end_after_direction_reversal s).1,
   the_leg_switch_is_direction_reversal_iff, ⟨rfl, rfl⟩, the_depth_keeping_exchange_is_forced,
   legRev_trans, legRev_xDB, legRev_xBS, legRev_involutive, legRev_fixes_the_composite,
   legRev_xDB_iff, composite_is_zUnifier_iff, covariant_fails_contravariant_holds.1,
   fun s => ⟨the_three_maps_form_a_klein_four.2.2.2.2.2.2.1 s,
     the_three_maps_form_a_klein_four.2.2.2.2.2.2.2.1 s,
     the_three_maps_form_a_klein_four.2.2.2.2.2.2.2.2.1 s⟩⟩

/-! ## Axiom footprint -/

#print axioms the_leg_switch_is_end_after_direction_reversal
#print axioms the_leg_switch_is_direction_reversal_iff
#print axioms the_exchange_with_depth_scalar
#print axioms the_depth_reversing_exchange_is_the_leg_switch
#print axioms the_depth_keeping_exchange_is_forced
#print axioms conj_is_depth_keeping
#print axioms the_content_keeping_exchange_is_forced
#print axioms the_reversal_on_the_cells
#print axioms the_cell_degree_fixes_the_depth_scalar_on_the_legs_only
#print axioms the_bridge_exchange_is_direction_reversal_alone
#print axioms legRev_trans
#print axioms legRev_legRev
#print axioms legRev_xDB
#print axioms legRev_xBS
#print axioms legRev_involutive
#print axioms legRev_fixes_the_composite
#print axioms legRev_composite_through_the_legs
#print axioms legRev_xDB_iff
#print axioms composite_is_pole_over_bridge
#print axioms composite_is_zUnifier_iff
#print axioms xDB_then_its_reversal
#print axioms covariant_fails_contravariant_holds
#print axioms the_three_maps_form_a_klein_four
#print axioms the_reversal_acts_contravariantly_on_the_cross_view_maps

end RET.Convergence.TheReversalActsContravariantlyOnTheCrossViewMaps
