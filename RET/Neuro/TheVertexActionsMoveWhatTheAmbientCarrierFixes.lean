/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheVertexActionsMoveWhatTheAmbientCarrierFixes — the four actions on `ℂ` of
  `IRCVertexSelfRelations` (`isoSelfRel`, `bridgeSelfRel`, `radSelfRel`, `ambientFace`) each have a
  fixed point and a point they do not fix, while every endomorphism of the IRC's ambient carrier fixes
  every point

## The four actions

`the_four_actions_have_fixed_points`: the origin is fixed by `isoSelfRel`, and the point `½` by
`bridgeSelfRel`, `radSelfRel` and `ambientFace` (from the shipped `*_fixed_iff` lemmas).
`the_four_actions_are_proper`: a quarter-pitch off the deck lattice is not fixed by `isoSelfRel`,
`bridgeSelfRel` or `ambientFace`, and the origin is not fixed by `radSelfRel`; so no fixed-point set of
the four is the whole of `ℂ`.

## The contrast

`RET.Convergence.IntrinsicRecursiveCoupling.every_endomorphism_fixes_everything`: on the IRC's ambient carrier,
Nothing's arrow, every endomorphism fixes every point. The four actions above are not endomorphisms of
that carrier; `IntrinsicRecursiveCoupling.every_endomorphism_assigned_to_an_irc_is_the_ambients` proves that every
endomorphism of the ambient carrier assigned to an IRC is the ambient's self-relation. Assembled:
`the_four_actions_and_the_ambient_carrier`.

0-sorry, standard trio, no `native_decide`. No domain term occurs in any statement.
-/

import RET.Convergence.IntrinsicRecursiveCoupling
import RET.Neuro.TheFaceFamilyIsClosed
import Mathlib

namespace RET.Neuro.TheVertexActionsMoveWhatTheAmbientCarrierFixes

open Complex
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch pitch_pos)
open RET.Neuro.IRCVertexSelfRelations
  (isoSelfRel radSelfRel bridgeSelfRel ambientFace
   isoSelfRel_fixed_iff radSelfRel_fixed_iff bridgeSelfRel_fixed_iff)
open RET.Neuro.IdempotenceSeparatesAmbientFromBridge (ambientFace_fixed_iff)
open RET.Convergence.IntrinsicRecursiveCoupling (ircCarrier every_endomorphism_fixes_everything)

/-- **F — each of the four actions has a fixed point**: the origin for `isoSelfRel`, the point `½` for
the other three. -/
theorem the_four_actions_have_fixed_points :
    (0 : ℂ) = isoSelfRel 0 ∧ (⟨1 / 2, 0⟩ : ℂ) = bridgeSelfRel ⟨1 / 2, 0⟩ ∧
    (⟨1 / 2, 0⟩ : ℂ) = radSelfRel ⟨1 / 2, 0⟩ ∧ (⟨1 / 2, 0⟩ : ℂ) = ambientFace ⟨1 / 2, 0⟩ := by
  have hl : ∃ n : ℤ, ((⟨1 / 2, 0⟩ : ℂ)).im = (n : ℝ) * pitch := ⟨0, by simp⟩
  refine ⟨((isoSelfRel_fixed_iff 0).mpr ⟨0, by simp⟩).symm,
    ((bridgeSelfRel_fixed_iff _).mpr ⟨rfl, hl⟩).symm,
    ((radSelfRel_fixed_iff _).mpr rfl).symm, ((ambientFace_fixed_iff _).mpr ⟨rfl, hl⟩).symm⟩

/-- **F — and each has a point it does not fix**, so no fixed-point set of the four is the whole of
`ℂ`. -/
theorem the_four_actions_are_proper :
    (∃ z : ℂ, z ≠ isoSelfRel z) ∧ (∃ z : ℂ, z ≠ bridgeSelfRel z) ∧
    (∃ z : ℂ, z ≠ radSelfRel z) ∧ (∃ z : ℂ, z ≠ ambientFace z) := by
  have hpitch : pitch ≠ 0 := ne_of_gt pitch_pos
  have hoff : ¬ ∃ n : ℤ, ((⟨0, pitch / 4⟩ : ℂ)).im = (n : ℝ) * pitch := by
    rintro ⟨n, hn⟩
    have h4 : pitch / 4 = (n : ℝ) * pitch := hn
    have hz : (4 * (n : ℝ) - 1) * pitch = 0 := by linarith
    rcases mul_eq_zero.mp hz with h1 | h2
    · have : (4 * n - 1 : ℤ) = 0 := by exact_mod_cast h1
      omega
    · exact hpitch h2
  refine ⟨⟨⟨0, pitch / 4⟩, ?_⟩, ⟨⟨0, pitch / 4⟩, ?_⟩, ⟨0, ?_⟩, ⟨⟨0, pitch / 4⟩, ?_⟩⟩
  · intro h; exact hoff ((isoSelfRel_fixed_iff _).mp h.symm)
  · intro h; exact hoff ((bridgeSelfRel_fixed_iff _).mp h.symm).2
  · intro h
    have := (radSelfRel_fixed_iff (0 : ℂ)).mp h.symm
    norm_num at this
  · intro h; exact hoff ((ambientFace_fixed_iff _).mp h.symm).2

/-- **F (capstone) — the four actions and the ambient carrier.** Each of the four actions on `ℂ` has a
fixed point and a point it does not fix; every endomorphism of the IRC's ambient carrier fixes every
point. -/
theorem the_four_actions_and_the_ambient_carrier :
    ((0 : ℂ) = isoSelfRel 0 ∧ (⟨1 / 2, 0⟩ : ℂ) = bridgeSelfRel ⟨1 / 2, 0⟩ ∧
      (⟨1 / 2, 0⟩ : ℂ) = radSelfRel ⟨1 / 2, 0⟩ ∧ (⟨1 / 2, 0⟩ : ℂ) = ambientFace ⟨1 / 2, 0⟩) ∧
    ((∃ z : ℂ, z ≠ isoSelfRel z) ∧ (∃ z : ℂ, z ≠ bridgeSelfRel z) ∧
      (∃ z : ℂ, z ≠ radSelfRel z) ∧ (∃ z : ℂ, z ≠ ambientFace z)) ∧
    (∀ (f : ircCarrier → ircCarrier) (x : ircCarrier), x = f x) :=
  ⟨the_four_actions_have_fixed_points, the_four_actions_are_proper,
   every_endomorphism_fixes_everything⟩

/-! ## Axiom footprint -/

#print axioms the_four_actions_have_fixed_points
#print axioms the_four_actions_are_proper
#print axioms the_four_actions_and_the_ambient_carrier

end RET.Neuro.TheVertexActionsMoveWhatTheAmbientCarrierFixes
