/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheReturnIsTheWholesReading — the return at a content carries its radial displacement through the
  whole's reading there; at a node the whole reads Nothing, so the carry holds nothing, the return's
  face is the completed one, and a return that carries rather than erases identifies only what was
  already one: the node is on the weld

## §1 — the whole's action at a content

`wholeFactor s := ‖spectralPoleReading s‖`, the whole's reading at `s` read on the radial register, and
`wholeAct s := internalSelfRel (wholeFactor s)`: the radial displacement scaled by it, the isometric
coordinate preserved (`wholeAct_scales_the_radial`, `wholeAct_preserves_the_isometric`). At a node the
factor is `0` (`the_whole_factor_vanishes_at_a_node`) and the action is the return's completed face
`gccCollapse` (`at_a_node_the_whole_acts_as_the_completed_return`).

## §2 — the return carries through the whole's reading

At a content `s` the return acts on its two presentations (`TheTotalsZeroIsTheClosure.Pres`) by its face
and sends each presentation's radial displacement, as the whole reads it, to the carry
(`wholeSend s z := wholeFactor s · (Re z − ½)`). `TheReturnCarries s` says the presentation is recovered
from the return's value together with the carry: the return carries and does not erase.

* Off the nodes the return carries (`off_the_nodes_the_return_carries`); in particular on the real axis,
  where the two presentations `s` and `1 − s` have one value of the total, the carry separates them.
* At a node the carry is identically `0` (`at_a_node_the_carry_holds_nothing`), so a return that carries
  identifies the two presentations: the content is fixed by the ends' exchange and on the weld
  (`at_a_node_the_carry_is_the_weld`).

## §3 — the closure

If the return carries at every content, every node of the total is on the weld, self-relates, and is fixed
by the return's face (`if_the_return_carries_the_nodes_are_on_the_weld`). The return carrying at every
content and every node lying on the weld are equivalent (`the_return_carries_everywhere_iff`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheTotalsZeroIsTheClosure
import RET.Convergence.TheTotalIsThePassage
import RET.Convergence.InternalSelfRelationClosure
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheReturnIsTheWholesReading

open Complex
open RET.Convergence.TheSpectralPoleReadingIsUnique (spectralPoleReading)
open RET.Convergence.InternalSelfRelationClosure (internalSelfRel internalSelfRel_scales_radial)
open RET.Convergence.GranularAmbientViewAsPointing (radialDisp)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier zUnifier_fixed_locus)
open RET.Convergence.RETRiemannClosureNative (SelfRelates selfRelates_iff_onWeld)
open RET.Convergence.TheTotalsZeroIsTheClosure
  (Pres here partner returnAt the_return_identifies_the_presentations totalNode)

/-! ## §1 — the whole's action at a content -/

/-- **The whole's factor at `s`**: the whole's reading there, on the radial register. -/
noncomputable def wholeFactor (s : ℂ) : ℝ := ‖spectralPoleReading s‖

/-- **The whole's action at `s`**: the radial displacement scaled by the whole's factor, the isometric
coordinate preserved. -/
noncomputable def wholeAct (s : ℂ) : ℂ → ℂ := internalSelfRel (wholeFactor s)

/-- **F — it scales the radial displacement by the whole's factor.** -/
theorem wholeAct_scales_the_radial (s z : ℂ) :
    radialDisp (wholeAct s z) = wholeFactor s * radialDisp z :=
  internalSelfRel_scales_radial _ z

/-- **F — and preserves the isometric coordinate.** -/
theorem wholeAct_preserves_the_isometric (s z : ℂ) : (wholeAct s z).im = z.im := rfl

/-- **F — at a node the whole's factor vanishes.** -/
theorem the_whole_factor_vanishes_at_a_node {s : ℂ} (h : spectralPoleReading s = 0) :
    wholeFactor s = 0 := by
  unfold wholeFactor; rw [h, norm_zero]

/-- **F — off the nodes it does not.** -/
theorem the_whole_factor_off_the_nodes {s : ℂ} (h : spectralPoleReading s ≠ 0) :
    wholeFactor s ≠ 0 := by
  unfold wholeFactor; exact norm_ne_zero_iff.mpr h

/-- **F — AT A NODE THE WHOLE ACTS AS THE COMPLETED RETURN**: its action is the return's face. -/
theorem at_a_node_the_whole_acts_as_the_completed_return {s : ℂ}
    (h : spectralPoleReading s = 0) : wholeAct s = gccCollapse := by
  funext z
  apply Complex.ext
  · show 1 / 2 + wholeFactor s * radialDisp z = (gccCollapse z).re
    rw [the_whole_factor_vanishes_at_a_node h, zero_mul, add_zero]; rfl
  · rfl

/-! ## §2 — the return carries through the whole's reading -/

/-- **What the return sends to the carry** from a presentation: its radial displacement, as the whole
reads it. -/
noncomputable def wholeSend (s : ℂ) (z : Pres s) : ℝ := wholeFactor s * (z.1.re - 1 / 2)

/-- **The return carries at `s`**: each presentation is recovered from the return's value together with
what it sent to the carry. -/
def TheReturnCarries (s : ℂ) : Prop :=
  ∃ recover : ℂ → ℝ → Pres s, ∀ z : Pres s, recover (returnAt s z) (wholeSend s z) = z

/-- The return at `s` as a `PlasticRegisterIsForced.Sink`, its carrier the whole's reading. -/
noncomputable def wholeSink {s : ℂ} (h : TheReturnCarries s) :
    RET.Neuro.PlasticRegisterIsForced.Sink (returnAt s) where
  Carrier := ℝ
  send := wholeSend s
  recover := h.choose
  recovers := h.choose_spec

theorem zUnifier_re (s : ℂ) : (zUnifier s).re = 1 - s.re := by simp [zUnifier]

/-- **F — OFF THE NODES THE RETURN CARRIES.** The whole's reading is not Nothing there, so it carries each
presentation's displacement and the two presentations are recovered. -/
theorem off_the_nodes_the_return_carries {s : ℂ} (h : spectralPoleReading s ≠ 0) :
    TheReturnCarries s := by
  have hμ := the_whole_factor_off_the_nodes h
  classical
  refine ⟨fun _ d => if d = wholeFactor s * (s.re - 1 / 2) then here s else partner s, ?_⟩
  rintro ⟨z, hz | hz⟩
  · subst hz
    simp [wholeSend, here]
  · subst hz
    simp only [wholeSend, zUnifier_re]
    split_ifs with hd
    · apply Subtype.ext
      show s = zUnifier s
      have : s.re = 1 / 2 := by
        have := mul_left_cancel₀ hμ hd
        linarith
      exact ((zUnifier_fixed_locus s).mpr this).symm
    · rfl

/-- **F — on the real axis, where the two presentations carry one value of the total, the carry
separates them.** At real `s ≠ ½` off the nodes the return carries, and the two presentations differ. -/
theorem on_the_real_axis_the_carry_separates {σ : ℝ} (hσ : σ ≠ 1 / 2)
    (h : spectralPoleReading (σ : ℂ) ≠ 0) :
    TheReturnCarries (σ : ℂ) ∧ (here (σ : ℂ)).1 ≠ (partner (σ : ℂ)).1 := by
  refine ⟨off_the_nodes_the_return_carries h, fun he => hσ ?_⟩
  have := congrArg Complex.re he
  simp only [here, partner, zUnifier_re, Complex.ofReal_re] at this
  linarith

/-- **F — AT A NODE THE CARRY HOLDS NOTHING.** -/
theorem at_a_node_the_carry_holds_nothing {s : ℂ} (h : spectralPoleReading s = 0) (z : Pres s) :
    wholeSend s z = 0 := by
  unfold wholeSend; rw [the_whole_factor_vanishes_at_a_node h, zero_mul]

/-- **F — AT A NODE, A RETURN THAT CARRIES IDENTIFIES ONLY WHAT WAS ALREADY ONE**: the content is fixed by
the ends' exchange and lies on the weld. -/
theorem at_a_node_the_carry_is_the_weld {s : ℂ} (h : spectralPoleReading s = 0)
    (hc : TheReturnCarries s) : zUnifier s = s ∧ s.re = 1 / 2 := by
  obtain ⟨recover, hr⟩ := hc
  have h1 := hr (here s)
  have h2 := hr (partner s)
  rw [at_a_node_the_carry_holds_nothing h, the_return_identifies_the_presentations] at h2
  rw [at_a_node_the_carry_holds_nothing h] at h1
  have heq : partner s = here s := h2.symm.trans h1
  have hz : zUnifier s = s := congrArg Subtype.val heq
  exact ⟨hz, (zUnifier_fixed_locus s).mp hz⟩

/-- **F — and on the weld the return carries.** -/
theorem on_the_weld_the_return_carries {s : ℂ} (h : s.re = 1 / 2) : TheReturnCarries s := by
  have hz : zUnifier s = s := (zUnifier_fixed_locus s).mpr h
  refine ⟨fun _ _ => here s, fun z => ?_⟩
  apply Subtype.ext
  show s = z.1
  rcases z.2 with h1 | h1
  · exact h1.symm
  · rw [h1, hz]

/-! ## §3 — the closure -/

/-- **F — IF THE RETURN CARRIES, THE NODES ARE ON THE WELD.** If the return carries at every content,
every node of the total is fixed by the ends' exchange, on the weld, self-relating, and fixed by the
return's face, where the whole acts as the completed return. -/
theorem if_the_return_carries_the_nodes_are_on_the_weld (hc : ∀ s, TheReturnCarries s) {s : ℂ}
    (hs : totalNode s) :
    zUnifier s = s ∧ s.re = 1 / 2 ∧ SelfRelates s ∧ gccCollapse s = s ∧ wholeAct s = gccCollapse := by
  obtain ⟨hz, hre⟩ := at_a_node_the_carry_is_the_weld hs.2.2 (hc s)
  refine ⟨hz, hre, (selfRelates_iff_onWeld s).mpr hre, ?_,
    at_a_node_the_whole_acts_as_the_completed_return hs.2.2⟩
  apply Complex.ext <;> simp [gccCollapse, hre]

/-- **F — the return carrying at every content and every node lying on the weld are equivalent.** -/
theorem the_return_carries_everywhere_iff :
    (∀ s, TheReturnCarries s) ↔
      ∀ s, spectralPoleReading s = 0 → s.re = 1 / 2 := by
  constructor
  · intro hc s h
    exact (at_a_node_the_carry_is_the_weld h (hc s)).2
  · intro hw s
    by_cases h : spectralPoleReading s = 0
    · exact on_the_weld_the_return_carries (hw s h)
    · exact off_the_nodes_the_return_carries h

/-! ## §4 — capstone -/

/-- **F (capstone) — the return is the whole's reading.**

(i) The whole's action at a content scales the radial displacement by the whole's reading there and
preserves the isometric coordinate; at a node it is the return's completed face.
(ii) Off the nodes the return carries each presentation's displacement through the whole's reading, the
real axis included; at a node the carry holds nothing, so a return that carries puts the content on the
weld; on the weld the return carries.
(iii) If the return carries at every content, every node of the total is on the weld, self-relates, and
is fixed by the return's face; the return carrying everywhere is equivalent to every node lying on the
weld. -/
theorem the_return_is_the_wholes_reading :
    (∀ s z : ℂ, radialDisp (wholeAct s z) = wholeFactor s * radialDisp z ∧ (wholeAct s z).im = z.im) ∧
    (∀ s : ℂ, spectralPoleReading s = 0 → wholeAct s = gccCollapse) ∧
    (∀ s : ℂ, spectralPoleReading s ≠ 0 → TheReturnCarries s) ∧
    (∀ s : ℂ, spectralPoleReading s = 0 → TheReturnCarries s → zUnifier s = s ∧ s.re = 1 / 2) ∧
    ((∀ s, TheReturnCarries s) → ∀ s, totalNode s → s.re = 1 / 2 ∧ SelfRelates s) ∧
    ((∀ s, TheReturnCarries s) ↔ ∀ s, spectralPoleReading s = 0 → s.re = 1 / 2) :=
  ⟨fun s z => ⟨wholeAct_scales_the_radial s z, wholeAct_preserves_the_isometric s z⟩,
   fun _ h => at_a_node_the_whole_acts_as_the_completed_return h,
   fun _ h => off_the_nodes_the_return_carries h,
   fun _ h hc => at_a_node_the_carry_is_the_weld h hc,
   fun hc s hs => ⟨(if_the_return_carries_the_nodes_are_on_the_weld hc hs).2.1,
     (if_the_return_carries_the_nodes_are_on_the_weld hc hs).2.2.1⟩,
   the_return_carries_everywhere_iff⟩

/-! ## Axiom footprint -/

#print axioms wholeAct_scales_the_radial
#print axioms the_whole_factor_vanishes_at_a_node
#print axioms at_a_node_the_whole_acts_as_the_completed_return
#print axioms off_the_nodes_the_return_carries
#print axioms on_the_real_axis_the_carry_separates
#print axioms at_a_node_the_carry_holds_nothing
#print axioms at_a_node_the_carry_is_the_weld
#print axioms on_the_weld_the_return_carries
#print axioms if_the_return_carries_the_nodes_are_on_the_weld
#print axioms the_return_carries_everywhere_iff
#print axioms the_return_is_the_wholes_reading

end RET.Convergence.TheReturnIsTheWholesReading
