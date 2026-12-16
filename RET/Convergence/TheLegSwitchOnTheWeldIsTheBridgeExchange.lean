/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheLegSwitchOnTheWeldIsTheBridgeExchange — the leg switch keeps the weld and is conjugation there;
  the return's collapse carries the leg switch, and conjugation, to that one map; with the bridge's
  register on the plane the leg switch at the bridge fixes `xDB` instead of carrying it to `xBS`;
  with the bridge's register the weld, the two bridge couplings become the collapse after
  conjugation and `1 − s` on the weld, their composite is the return face of `zUnifier`, and the
  reversal carries each to the other exactly when the bridge's exchange is the leg switch

## §1 — the leg switch on the weld

`WeldPt` is `{s : ℂ // Re s = ½}` (`TheCollapseReinforcesExactlyOnTheWeld`). The leg switch
`s ↦ 1 − s` and conjugation both keep it (`the_leg_switch_keeps_the_weld`, `conj_keeps_the_weld`), and
on it they are one map (`the_leg_switch_on_the_weld_is_conjugation`); `zUnifier` is the identity
there (`zUnifier_on_the_weld_is_the_identity`).

`collapseW s = gccCollapse s`, read in `WeldPt`, is onto (`collapseW_surjective`) and the identity on
the weld (`collapseW_on_the_weld`). It carries the leg switch and conjugation on `ℂ` to `conjW` on
the weld, and is invariant under `zUnifier` (`collapseW_legSwitch`, `collapseW_conj`,
`collapseW_zUnifier`). A map `G` of the weld with `collapseW ∘ (1 − ·) = G ∘ collapseW` is `conjW`
(`the_induced_exchange_is_forced`), and likewise for conjugation
(`the_induced_exchange_of_conj_is_forced`).

## §2 — the bridge's register on the plane

With the leg switch at the bridge as at the poles, the reversal `legRev εPole εPole` fixes `xDB`
(`the_leg_switch_at_the_bridge_fixes_xDB`) and so does not carry it to `xBS`. The leg switch itself
agrees with the leg switch on the weld, keeps the weld, commutes with `xDB` and with `xBS`, and is not
conjugation (`agreeing_on_the_weld_does_not_force_conjugation`): on `ℂ` those four properties do not
determine the bridge's exchange, and `legRev_xDB_iff` needs it to be conjugation at every point.

## §3 — the bridge's register the weld

`xDBW s = collapseW (xDB s) : WeldPt` and `xBSW w = xBS w : ℂ`. Then `xDBW` is `conjW ∘ collapseW`,
and also `collapseW ∘ (1 − ·)` (`xDBW_eq`), and the composite is the collapse
(`the_composite_through_the_weld_is_the_collapse`), the return face of `zUnifier`
(`the_composite_through_the_weld_is_a_return_face`); the composite through the plane is `zUnifier`
itself (`CrossViewCompositionIsZUnifier.crossview_composite_eq_zUnifier`). The leg switch fixes the
collapsed composite: `1 − C(1 − s) = C(s)` (`the_leg_switch_fixes_the_collapsed_composite`).

`xDBW` has exactly one section landing in the weld, `conjW` (`the_section_into_the_weld_is_unique`,
`sectionDB_is_a_section`), and `xBSW` has exactly one left inverse factoring through the collapse,
`conjW ∘ collapseW` (`the_left_inverse_through_the_collapse_is_unique`, `retractBS_is_a_left_inverse`).
With these in place of the inverse, the reversal of `xDBW` with exchanges `εPole` and `εW` is
`εPole ∘ sectionDB ∘ εW⁻¹`, and of `xBSW` it is `εW ∘ retractBS ∘ εPole⁻¹`:

  > **`revDB_iff`**, **`revBS_iff`** — for an exchange `εW` of the weld, the reversal carries `xDBW`
  > to `xBSW`, and `xBSW` to `xDBW`, exactly when `εW` is the leg switch on the weld.

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheReversalActsContravariantlyOnTheCrossViewMaps
import RET.Convergence.TheCollapseReinforcesExactlyOnTheWeld
import RET.Convergence.ReturnFaceIsTheSymmetrization
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheLegSwitchOnTheWeldIsTheBridgeExchange

open Complex
open RET.Convergence.RHConverterFixedPointAssembly (feFull zUnifier zUnifier_fixed_locus)
open RET.Convergence.CrossViewCompositionIsZUnifier
  (xDB xBS dComparison crossview_composite_eq_zUnifier)
open RET.Convergence.TheClosureCycleActsOnThePlane (planeLegSwitch)
open RET.Convergence.TheReversalActsContravariantlyOnTheCrossViewMaps
  (εPole εBridge xDBe xBSe legRev legRev_apply εPole_apply εPole_symm_apply legRev_xDB_iff
   the_leg_switch_is_direction_reversal_iff)
open RET.Convergence.TheCollapseReinforcesExactlyOnTheWeld (WeldPt)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Convergence.ReturnFaceIsTheSymmetrization (IsReturnFace gccCollapse_is_the_returnFace)

/-! ## §1 — the leg switch on the weld -/

/-- **F — the leg switch keeps the weld.** -/
theorem the_leg_switch_keeps_the_weld (s : ℂ) (h : s.re = 1 / 2) :
    (planeLegSwitch s).re = 1 / 2 := by
  simp only [planeLegSwitch, Complex.sub_re, Complex.one_re, h]; norm_num

/-- **F — conjugation keeps the weld.** -/
theorem conj_keeps_the_weld (s : ℂ) (h : s.re = 1 / 2) : ((starRingEnd ℂ) s).re = 1 / 2 := by
  rw [Complex.conj_re, h]

/-- The leg switch on the weld. -/
def legSwitchW (w : WeldPt) : WeldPt := ⟨planeLegSwitch w.1, the_leg_switch_keeps_the_weld w.1 w.2⟩

/-- Conjugation on the weld. -/
def conjW (w : WeldPt) : WeldPt := ⟨(starRingEnd ℂ) w.1, conj_keeps_the_weld w.1 w.2⟩

@[simp] theorem conjW_val (w : WeldPt) : (conjW w).1 = (starRingEnd ℂ) w.1 := rfl

theorem conjW_conjW (w : WeldPt) : conjW (conjW w) = w :=
  Subtype.ext (Complex.conj_conj w.1)

/-- **F — ON THE WELD THE LEG SWITCH IS CONJUGATION.** -/
theorem the_leg_switch_on_the_weld_is_conjugation : legSwitchW = conjW := by
  funext w
  exact Subtype.ext ((the_leg_switch_is_direction_reversal_iff w.1).mpr w.2)

/-- The leg switch on the weld, as an exchange. -/
def legSwitchWe : WeldPt ≃ WeldPt where
  toFun := legSwitchW
  invFun := legSwitchW
  left_inv w := by rw [the_leg_switch_on_the_weld_is_conjugation]; exact conjW_conjW w
  right_inv w := by rw [the_leg_switch_on_the_weld_is_conjugation]; exact conjW_conjW w

theorem legSwitchWe_apply (w : WeldPt) : legSwitchWe w = conjW w := by
  show legSwitchW w = conjW w
  rw [the_leg_switch_on_the_weld_is_conjugation]

/-- **F — `zUnifier` is the identity on the weld.** -/
theorem zUnifier_on_the_weld_is_the_identity (w : WeldPt) : zUnifier w.1 = w.1 :=
  (zUnifier_fixed_locus w.1).mpr w.2

/-- The collapse, read in the weld. -/
noncomputable def collapseW (s : ℂ) : WeldPt := ⟨gccCollapse s, rfl⟩

theorem collapseW_val (s : ℂ) : (collapseW s).1 = gccCollapse s := rfl

/-- **F — the collapse is the identity on the weld.** -/
theorem collapseW_on_the_weld (w : WeldPt) : collapseW w.1 = w :=
  Subtype.ext ((RET.Convergence.GCCSpectralCollapse.gccCollapse_fixed_iff_onLine w.1).mpr w.2)

/-- **F — the collapse is onto the weld.** -/
theorem collapseW_surjective : Function.Surjective collapseW :=
  fun w => ⟨w.1, collapseW_on_the_weld w⟩

/-- **F — the collapse carries the leg switch to conjugation on the weld.** -/
theorem collapseW_legSwitch (s : ℂ) : collapseW (planeLegSwitch s) = conjW (collapseW s) := by
  apply Subtype.ext
  apply Complex.ext
  · show (1 / 2 : ℝ) = (1 / 2 : ℝ)
    rfl
  · show (planeLegSwitch s).im = -(gccCollapse s).im
    simp [planeLegSwitch, gccCollapse]

/-- **F — and conjugation to conjugation.** -/
theorem collapseW_conj (s : ℂ) : collapseW ((starRingEnd ℂ) s) = conjW (collapseW s) := by
  apply Subtype.ext
  apply Complex.ext
  · rfl
  · show ((starRingEnd ℂ) s).im = -(gccCollapse s).im
    simp [gccCollapse]

/-- **F — the collapse is invariant under `zUnifier`.** -/
theorem collapseW_zUnifier (s : ℂ) : collapseW (zUnifier s) = collapseW s :=
  Subtype.ext (RET.Convergence.ReturnFaceIsTheSymmetrization.gccCollapse_invariant s)

/-- **F — THE INDUCED EXCHANGE IS FORCED.** A map of the weld that the collapse intertwines with the
leg switch is conjugation. -/
theorem the_induced_exchange_is_forced (G : WeldPt → WeldPt)
    (hG : ∀ s, collapseW (planeLegSwitch s) = G (collapseW s)) : G = conjW := by
  funext w
  have h := hG w.1
  rw [collapseW_legSwitch, collapseW_on_the_weld] at h
  exact h.symm

/-- **F — and a map of the weld that the collapse intertwines with conjugation is conjugation.** -/
theorem the_induced_exchange_of_conj_is_forced (G : WeldPt → WeldPt)
    (hG : ∀ s, collapseW ((starRingEnd ℂ) s) = G (collapseW s)) : G = conjW := by
  funext w
  have h := hG w.1
  rw [collapseW_conj, collapseW_on_the_weld] at h
  exact h.symm

/-! ## §2 — the bridge's register on the plane -/

/-- **F — WITH THE LEG SWITCH AT THE BRIDGE, THE REVERSAL FIXES `xDB`.** -/
theorem the_leg_switch_at_the_bridge_fixes_xDB : ⇑(legRev εPole εPole xDBe) = xDB := by
  funext s
  show 1 - xDB (1 - s) = xDB s
  simp [xDB]

/-- **F — so it does not carry `xDB` to `xBS`.** -/
theorem the_leg_switch_at_the_bridge_does_not_swap : ⇑(legRev εPole εPole xDBe) ≠ xBS := by
  intro h
  have h0 := congrFun ((legRev_xDB_iff εPole).mp h) 0
  rw [εPole_apply] at h0
  simp at h0

/-- **F — AGREEING WITH THE LEG SWITCH ON THE WELD DOES NOT FORCE CONJUGATION.** The leg switch agrees
with itself on the weld, keeps the weld, commutes with `xDB` and with `xBS`, is not conjugation, and
as the bridge's exchange does not make the reversal carry `xDB` to `xBS`. -/
theorem agreeing_on_the_weld_does_not_force_conjugation :
    ∃ ε : ℂ ≃ ℂ,
      (∀ s, s.re = 1 / 2 → ε s = planeLegSwitch s) ∧
      (∀ s, s.re = 1 / 2 → (ε s).re = 1 / 2) ∧
      (∀ s, ε (xDB s) = xDB (ε s)) ∧
      (∀ s, ε (xBS s) = xBS (ε s)) ∧
      ⇑ε ≠ starRingEnd ℂ ∧
      ⇑(legRev εPole ε xDBe) ≠ xBS := by
  refine ⟨εPole, fun s _ => rfl, fun s h => the_leg_switch_keeps_the_weld s h, ?_, ?_, ?_,
    the_leg_switch_at_the_bridge_does_not_swap⟩
  · intro s
    rw [εPole_apply, εPole_apply]
    simp [xDB]
  · intro s
    rw [εPole_apply, εPole_apply]
    simp [xBS, feFull]
  · intro h
    have h0 := congrFun h 0
    rw [εPole_apply] at h0
    simp at h0

/-- **F — on the plane the bridge's exchange is forced at every point**: given the leg switch at the
poles, the reversal carries `xDB` to `xBS` exactly when the bridge's exchange is conjugation, and the
leg switch and conjugation agree exactly on the weld. -/
theorem on_the_plane_the_bridge_exchange_is_forced_everywhere :
    (∀ εB : ℂ ≃ ℂ, ⇑(legRev εPole εB xDBe) = xBS ↔ ⇑εB = starRingEnd ℂ) ∧
    (∀ s : ℂ, planeLegSwitch s = (starRingEnd ℂ) s ↔ s.re = 1 / 2) :=
  ⟨legRev_xDB_iff, the_leg_switch_is_direction_reversal_iff⟩

/-! ## §3 — the bridge's register the weld -/

/-- The coupling into the bridge, landing in the weld. -/
noncomputable def xDBW (s : ℂ) : WeldPt := collapseW (xDB s)

/-- The coupling out of the bridge, from the weld. -/
def xBSW (w : WeldPt) : ℂ := xBS w.1

/-- **F — `xDBW` is the collapse followed by conjugation, and the collapse after the leg switch.** -/
theorem xDBW_eq (s : ℂ) :
    xDBW s = conjW (collapseW s) ∧ xDBW s = collapseW (planeLegSwitch s) :=
  ⟨collapseW_conj s, (collapseW_conj s).trans (collapseW_legSwitch s).symm⟩

/-- **F — THE COMPOSITE THROUGH THE WELD IS THE COLLAPSE.** -/
theorem the_composite_through_the_weld_is_the_collapse (s : ℂ) : xBSW (xDBW s) = gccCollapse s := by
  apply Complex.ext
  · show (1 - gccCollapse ((starRingEnd ℂ) s)).re = (gccCollapse s).re
    simp [gccCollapse]; norm_num
  · show (1 - gccCollapse ((starRingEnd ℂ) s)).im = (gccCollapse s).im
    simp [gccCollapse]

/-- **F — so the composite through the weld is a return face of `zUnifier`, the composite through the
plane.** -/
theorem the_composite_through_the_weld_is_a_return_face :
    IsReturnFace zUnifier (fun s => xBSW (xDBW s)) ∧ (∀ s, dComparison s = zUnifier s) := by
  have h : (fun s => xBSW (xDBW s)) = gccCollapse :=
    funext the_composite_through_the_weld_is_the_collapse
  rw [h]
  exact ⟨gccCollapse_is_the_returnFace, crossview_composite_eq_zUnifier⟩

/-- **F — THE LEG SWITCH FIXES THE COLLAPSED COMPOSITE**: `1 − C(1 − s) = C(s)`. -/
theorem the_leg_switch_fixes_the_collapsed_composite (s : ℂ) :
    planeLegSwitch (gccCollapse (planeLegSwitch s)) = gccCollapse s := by
  apply Complex.ext
  · simp [planeLegSwitch, gccCollapse]; norm_num
  · simp [planeLegSwitch, gccCollapse]

/-- The section of `xDBW` into the weld. -/
def sectionDB (w : WeldPt) : ℂ := (conjW w).1

/-- **F — `sectionDB` is a section of `xDBW` landing in the weld.** -/
theorem sectionDB_is_a_section :
    (∀ w, xDBW (sectionDB w) = w) ∧ (∀ w, (sectionDB w).re = 1 / 2) := by
  refine ⟨fun w => ?_, fun w => (conjW w).2⟩
  show collapseW (xDB (conjW w).1) = w
  rw [show xDB (conjW w).1 = w.1 from Complex.conj_conj w.1, collapseW_on_the_weld]

/-- **F — THE SECTION INTO THE WELD IS UNIQUE.** -/
theorem the_section_into_the_weld_is_unique (σ : WeldPt → ℂ) (hs : ∀ w, xDBW (σ w) = w)
    (hw : ∀ w, (σ w).re = 1 / 2) : ∀ w, σ w = sectionDB w := by
  intro w
  have h := hs w
  rw [(xDBW_eq (σ w)).1] at h
  have hv : collapseW (σ w) = ⟨σ w, hw w⟩ := collapseW_on_the_weld ⟨σ w, hw w⟩
  rw [hv] at h
  have h2 := congrArg conjW h
  rw [conjW_conjW] at h2
  exact congrArg Subtype.val h2

/-- The left inverse of `xBSW` through the collapse. -/
noncomputable def retractBS (s : ℂ) : WeldPt := conjW (collapseW s)

/-- **F — `retractBS` is a left inverse of `xBSW` factoring through the collapse.** -/
theorem retractBS_is_a_left_inverse :
    (∀ w, retractBS (xBSW w) = w) ∧ (∃ h : WeldPt → WeldPt, ∀ s, retractBS s = h (collapseW s)) := by
  refine ⟨fun w => ?_, ⟨conjW, fun s => rfl⟩⟩
  show conjW (collapseW (planeLegSwitch w.1)) = w
  rw [collapseW_legSwitch, collapseW_on_the_weld, conjW_conjW]

/-- **F — THE LEFT INVERSE THROUGH THE COLLAPSE IS UNIQUE.** -/
theorem the_left_inverse_through_the_collapse_is_unique (L : ℂ → WeldPt)
    (hL : ∀ w, L (xBSW w) = w) (hf : ∃ h : WeldPt → WeldPt, ∀ s, L s = h (collapseW s)) :
    ∀ s, L s = retractBS s := by
  obtain ⟨h, hh⟩ := hf
  have hconj : ∀ v, h v = conjW v := by
    intro v
    have e := hL (conjW v)
    rw [hh] at e
    have e2 : collapseW (xBSW (conjW v)) = v := by
      show collapseW (planeLegSwitch (conjW v).1) = v
      rw [collapseW_legSwitch, collapseW_on_the_weld, conjW_conjW]
    rw [e2] at e
    exact e
  intro s
  rw [hh, hconj]
  rfl

/-- The reversal of `xDBW` with the exchange `εW` at the bridge. -/
def revDB (εW : WeldPt ≃ WeldPt) (w : WeldPt) : ℂ := εPole (sectionDB (εW.symm w))

/-- The reversal of `xBSW` with the exchange `εW` at the bridge. -/
noncomputable def revBS (εW : WeldPt ≃ WeldPt) (s : ℂ) : WeldPt := εW (retractBS (εPole.symm s))

/-- **F — THE REVERSAL CARRIES `xDBW` TO `xBSW` EXACTLY WHEN THE BRIDGE'S EXCHANGE IS THE LEG
SWITCH.** -/
theorem revDB_iff (εW : WeldPt ≃ WeldPt) : revDB εW = xBSW ↔ εW = legSwitchWe := by
  constructor
  · intro h
    have key : ∀ w, εW.symm w = conjW w := by
      intro w
      have e := congrFun h w
      change 1 - (conjW (εW.symm w)).1 = 1 - w.1 at e
      have e2 : conjW (εW.symm w) = w := Subtype.ext (sub_right_injective e)
      have e3 := congrArg conjW e2
      rw [conjW_conjW] at e3
      exact e3
    ext w
    rw [legSwitchWe_apply]
    have h1 := key (εW w)
    rw [Equiv.symm_apply_apply] at h1
    have h2 := congrArg conjW h1
    rw [conjW_conjW] at h2
    exact congrArg Subtype.val h2.symm
  · rintro rfl
    funext w
    have hs : legSwitchWe.symm w = conjW w := by
      rw [Equiv.symm_apply_eq, legSwitchWe_apply, conjW_conjW]
    show 1 - (conjW (legSwitchWe.symm w)).1 = 1 - w.1
    rw [hs, conjW_conjW]

/-- **F — AND `xBSW` TO `xDBW` EXACTLY THEN.** -/
theorem revBS_iff (εW : WeldPt ≃ WeldPt) : revBS εW = xDBW ↔ εW = legSwitchWe := by
  have hr : ∀ s, retractBS (εPole.symm s) = collapseW s := by
    intro s
    show conjW (collapseW (planeLegSwitch s)) = collapseW s
    rw [collapseW_legSwitch, conjW_conjW]
  constructor
  · intro h
    ext w
    have e := congrFun h w.1
    simp only [revBS, hr, collapseW_on_the_weld] at e
    rw [legSwitchWe_apply, e, (xDBW_eq w.1).1, collapseW_on_the_weld]
  · rintro rfl
    funext s
    simp only [revBS, hr, legSwitchWe_apply]
    exact ((xDBW_eq s).1).symm

/-- **F — WITH ONE LEG SWITCH AT ALL THREE REGISTERS.** With the leg switch at the poles and its
restriction at the weld, the reversal carries `xDBW` to `xBSW` and back. -/
theorem one_leg_switch_swaps_the_couplings_through_the_weld :
    revDB legSwitchWe = xBSW ∧ revBS legSwitchWe = xDBW :=
  ⟨(revDB_iff _).mpr rfl, (revBS_iff _).mpr rfl⟩

/-! ## §4 — capstone -/

/-- **F (capstone) — the leg switch on the weld is the bridge's exchange.**

(i) The leg switch keeps the weld and is conjugation there; `zUnifier` is the identity there.
(ii) The collapse is onto the weld, the identity on it, invariant under `zUnifier`, and carries the leg
switch and conjugation to conjugation on the weld; a map of the weld it intertwines with the leg switch
is conjugation.
(iii) On the plane, the leg switch at the bridge fixes `xDB`; agreeing with the leg switch on the
weld, keeping the weld and commuting with `xDB` and `xBS` do not make an exchange conjugation; and the
reversal carries `xDB` to `xBS` exactly when the bridge's exchange is conjugation at every point.
(iv) Through the weld, `xDBW` is the collapse followed by conjugation; the composite is the collapse,
a return face of `zUnifier`; the leg switch fixes it; `xDBW` has one section into the weld and `xBSW`
one left inverse through the collapse; and with these the reversal carries `xDBW` to `xBSW`, and
`xBSW` to `xDBW`, exactly when the bridge's exchange is the leg switch on the weld. -/
theorem the_leg_switch_on_the_weld_is_the_bridge_exchange :
    (legSwitchW = conjW ∧ ∀ w : WeldPt, zUnifier w.1 = w.1) ∧
    (Function.Surjective collapseW ∧ (∀ w : WeldPt, collapseW w.1 = w) ∧
      (∀ s, collapseW (zUnifier s) = collapseW s) ∧
      (∀ s, collapseW (planeLegSwitch s) = conjW (collapseW s)) ∧
      (∀ s, collapseW ((starRingEnd ℂ) s) = conjW (collapseW s)) ∧
      (∀ G : WeldPt → WeldPt, (∀ s, collapseW (planeLegSwitch s) = G (collapseW s)) → G = conjW)) ∧
    (⇑(legRev εPole εPole xDBe) = xDB ∧
      (∃ ε : ℂ ≃ ℂ, (∀ s, s.re = 1 / 2 → ε s = planeLegSwitch s) ∧
        (∀ s, s.re = 1 / 2 → (ε s).re = 1 / 2) ∧ (∀ s, ε (xDB s) = xDB (ε s)) ∧
        (∀ s, ε (xBS s) = xBS (ε s)) ∧ ⇑ε ≠ starRingEnd ℂ ∧ ⇑(legRev εPole ε xDBe) ≠ xBS) ∧
      (∀ εB : ℂ ≃ ℂ, ⇑(legRev εPole εB xDBe) = xBS ↔ ⇑εB = starRingEnd ℂ)) ∧
    ((∀ s, xDBW s = conjW (collapseW s)) ∧
      (∀ s, xBSW (xDBW s) = gccCollapse s) ∧
      IsReturnFace zUnifier (fun s => xBSW (xDBW s)) ∧
      (∀ s, planeLegSwitch (gccCollapse (planeLegSwitch s)) = gccCollapse s) ∧
      (∀ σ : WeldPt → ℂ, (∀ w, xDBW (σ w) = w) → (∀ w, (σ w).re = 1 / 2) →
        ∀ w, σ w = sectionDB w) ∧
      (∀ L : ℂ → WeldPt, (∀ w, L (xBSW w) = w) →
        (∃ h : WeldPt → WeldPt, ∀ s, L s = h (collapseW s)) → ∀ s, L s = retractBS s) ∧
      (∀ εW : WeldPt ≃ WeldPt, revDB εW = xBSW ↔ εW = legSwitchWe) ∧
      (∀ εW : WeldPt ≃ WeldPt, revBS εW = xDBW ↔ εW = legSwitchWe)) :=
  ⟨⟨the_leg_switch_on_the_weld_is_conjugation, zUnifier_on_the_weld_is_the_identity⟩,
   ⟨collapseW_surjective, collapseW_on_the_weld, collapseW_zUnifier, collapseW_legSwitch,
    collapseW_conj, the_induced_exchange_is_forced⟩,
   ⟨the_leg_switch_at_the_bridge_fixes_xDB, agreeing_on_the_weld_does_not_force_conjugation,
    legRev_xDB_iff⟩,
   ⟨fun s => (xDBW_eq s).1, the_composite_through_the_weld_is_the_collapse,
    the_composite_through_the_weld_is_a_return_face.1,
    the_leg_switch_fixes_the_collapsed_composite, the_section_into_the_weld_is_unique,
    the_left_inverse_through_the_collapse_is_unique, revDB_iff, revBS_iff⟩⟩

/-! ## Axiom footprint -/

#print axioms the_leg_switch_keeps_the_weld
#print axioms conj_keeps_the_weld
#print axioms the_leg_switch_on_the_weld_is_conjugation
#print axioms zUnifier_on_the_weld_is_the_identity
#print axioms collapseW_on_the_weld
#print axioms collapseW_surjective
#print axioms collapseW_legSwitch
#print axioms collapseW_conj
#print axioms collapseW_zUnifier
#print axioms the_induced_exchange_is_forced
#print axioms the_induced_exchange_of_conj_is_forced
#print axioms the_leg_switch_at_the_bridge_fixes_xDB
#print axioms the_leg_switch_at_the_bridge_does_not_swap
#print axioms agreeing_on_the_weld_does_not_force_conjugation
#print axioms on_the_plane_the_bridge_exchange_is_forced_everywhere
#print axioms xDBW_eq
#print axioms the_composite_through_the_weld_is_the_collapse
#print axioms the_composite_through_the_weld_is_a_return_face
#print axioms the_leg_switch_fixes_the_collapsed_composite
#print axioms sectionDB_is_a_section
#print axioms the_section_into_the_weld_is_unique
#print axioms retractBS_is_a_left_inverse
#print axioms the_left_inverse_through_the_collapse_is_unique
#print axioms revDB_iff
#print axioms revBS_iff
#print axioms one_leg_switch_swaps_the_couplings_through_the_weld
#print axioms the_leg_switch_on_the_weld_is_the_bridge_exchange

end RET.Convergence.TheLegSwitchOnTheWeldIsTheBridgeExchange
