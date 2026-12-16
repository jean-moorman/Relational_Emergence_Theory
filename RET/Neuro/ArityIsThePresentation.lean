/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.ArityIsThePresentation — the within/between arity binary and the ground/antipodal
  presentation binary are one binary, and the difference between them is a lift artifact

`ConnectionIsAPair` proves a `Pair` never required its two coordinates to belong to one element, so
a closure is borne at exactly two arities: **within** one element, or **between** two.
`WeldSetIsTheFixedLocus` proves, independently and about the radial exchange rather than about
bearers, that the weld locus carries exactly **two** presentations per period — `GroundPresentation`
(`D ≡ 0`) and `AntipodalPresentation` (`D ≡ base/2`) — half a modulus apart and exchanged by the
half-turn, with the single-presentation picture diagnosed as a cover artifact.

Two binaries, derived from different things. This module shows they are the same binary, and the
argument is arithmetic rather than structural.

**A within-element gap is a whole multiple of the modulus.** `cover_minus_level_is_carry`: an
element's own cover minus its level is exactly `base × carried`. That is the definition of the
ground class (`within_gap_is_ground`).

**And it can never be the antipodal one, because a carry is a WHOLE multiple and the antipodal
offset is a HALF one.** `base·c = base·p + base/2` forces `2(c − p) = 1` over `ℤ`
(`within_gap_is_never_antipodal`). So the arity-1 case is confined to the ground class, exactly.

**The antipodal class is level-visible; the ground class is not.** A ground gap sits in the level
lattice (`ground_is_level_invisible`) and an antipodal gap provably does not
(`antipodal_is_level_visible`) — again because `p + ½ ∉ ℤ`. Combined with
`gap_invisible_iff_counts_agree`, which makes level-visibility of a *between*-element gap exactly
the failure of count congruence, the two binaries line up on the locus:

  > **on the weld locus, a gap is antipodal exactly when the level can see it**
  > (`antipodal_iff_level_visible_on_locus`),

and a within-element gap is never level-visible. So at the level's own resolution the arity binary
IS the presentation binary.

**The residual is a lift artifact, and that is the honest part.** A *between*-element gap that
happens to be a whole multiple of the modulus is ground, not antipodal — so arity and presentation
do not agree pointwise on the cover. But such a gap is precisely the one the level cannot see
(`ground_between_is_indistinguishable_from_within`): at the level it is the same content as a
within-element weld. The disagreement lives only on the lift, which is the shape
`GenerationWeldReflection` already gives for the `1`-vs-`φ`
presentations — indistinguishable on the circle, distinguished only by their lifts.

**Neither is privileged.** The half-turn exchanges the two classes
(`halfTurn_exchanges_the_arities`), so no arity is the real one; they are two presentations of one
locus, which is what `MirrorFaceReconciliation` says about every weld in the program.

## Scope

Everything below is 0-sorry in this module or re-exported from a named shipped theorem. No domain
term occurs in any theorem.

**The modulus.** Statements here are at the modulus `base` (or its powers), the per-rung count of
non-reinforcing cells. Among moduli that count closures, the carry whose firing on the rungs is derived
is the one-rung carry (`TheCarryBetweenLevelsHasModulusOneRung.derivedOnRungs_carryFires_iff`).
-/

import RET.Neuro.ConnectionIsAPair
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.ArityIsThePresentation

open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch)
open RET.Neuro.WeldIsCarryNotErasure (base base_eq_three residue carried carry_conserves)
open RET.Neuro.WeldSetIsTheFixedLocus
  (GroundPresentation AntipodalPresentation base_real base_real_pos
   halfTurn_ground_to_antipodal halfTurn_antipodal_to_ground presentations_split)
open RET.Neuro.WhatOpensTheRadialGap (cover_minus_level_is_carry)
open RET.Neuro.LevelLatticeIsBothRegisters (InLevelLattice)
open RET.Neuro.LocusDrivenCycle (gap_invisible_iff_counts_agree)
open RET.Neuro.DrivenUnit (ClearAt)

/-! ## §1 — arity 1 is the ground class, exactly -/

/-- **F — a within-element gap is a whole multiple of the modulus, hence ground.** An element's own
cover minus its level is exactly the carry, and the carry is `base × (an integer)`. -/
theorem within_gap_is_ground (x : ℝ) :
    GroundPresentation (x - residue ((base : ℕ) : ℝ) x) := by
  refine ⟨carried ((base : ℕ) : ℝ) x, ?_⟩
  exact cover_minus_level_is_carry ((base : ℕ) : ℝ) x

/-- **F — and it is never antipodal.** THE LOAD-BEARING STEP: a carry is a *whole* multiple of the
modulus while the antipodal offset is a *half* one, and `2(c − p) = 1` has no integer solution. So
the arity-1 case is confined to one presentation class — not typically, but always. -/
theorem within_gap_is_never_antipodal (x : ℝ) :
    ¬ AntipodalPresentation (x - residue ((base : ℕ) : ℝ) x) := by
  rintro ⟨p, hp⟩
  rw [cover_minus_level_is_carry ((base : ℕ) : ℝ) x] at hp
  -- `b·c = b·p + b/2` with `b > 0`  ⟹  `c − p = ½`  ⟹  `2(c − p) = 1`, unsolvable over `ℤ`
  have hbpos : (0 : ℝ) < ((base : ℕ) : ℝ) := base_real_pos
  have h0 : ((base : ℕ) : ℝ) *
      (((carried ((base : ℕ) : ℝ) x : ℤ) : ℝ) - ((p : ℤ) : ℝ) - 1 / 2) = 0 := by
    linear_combination hp
  have h1 : ((carried ((base : ℕ) : ℝ) x : ℤ) : ℝ) - ((p : ℤ) : ℝ) - 1 / 2 = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (ne_of_gt hbpos)
    · exact h
  have h2 : ((2 * (carried ((base : ℕ) : ℝ) x - p) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have h3 : (2 : ℤ) * (carried ((base : ℕ) : ℝ) x - p) = 1 := by exact_mod_cast h2
  omega

/-! ## §2 — the presentation classes are exactly the level's blind spot and its sight -/

/-- **F — a ground gap lies in the level lattice**, so the level cannot see it. -/
theorem ground_is_level_invisible {D : ℝ} (h : GroundPresentation D) :
    InLevelLattice (⟨D, 0⟩ : ℂ) := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨⟨p, by show ((base : ℕ) : ℝ) * (p : ℝ) = (p : ℝ) * ((base : ℕ) : ℝ); ring⟩, ⟨0, by simp⟩⟩

/-- **F — an antipodal gap provably does not**, so the level does see it. Same arithmetic as §1:
`p + ½ ∉ ℤ`. -/
theorem antipodal_is_level_visible {D : ℝ} (h : AntipodalPresentation D) :
    ¬ InLevelLattice (⟨D, 0⟩ : ℂ) := by
  obtain ⟨p, rfl⟩ := h
  rintro ⟨⟨n, hn⟩, -⟩
  have hbpos : (0 : ℝ) < ((base : ℕ) : ℝ) := base_real_pos
  have hn' : ((base : ℕ) : ℝ) * ((p : ℤ) : ℝ) + ((base : ℕ) : ℝ) / 2
      = ((n : ℤ) : ℝ) * ((base : ℕ) : ℝ) := hn
  have h0 : ((base : ℕ) : ℝ) * (((p : ℤ) : ℝ) + 1 / 2 - ((n : ℤ) : ℝ)) = 0 := by
    linear_combination hn'
  have h1 : ((p : ℤ) : ℝ) + 1 / 2 - ((n : ℤ) : ℝ) = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (ne_of_gt hbpos)
    · exact h
  have h2 : ((2 * (p - n) : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
  have h3 : (2 : ℤ) * (p - n) = -1 := by exact_mod_cast h2
  omega

/-- **F — so on the locus, the presentation IS the level's visibility.** A welded gap is antipodal
exactly when the level can see it. The two classes are not two labels on one lattice; they are the
blind spot and the sight. -/
theorem antipodal_iff_level_visible_on_locus {D : ℝ}
    (hloc : GroundPresentation D ∨ AntipodalPresentation D) :
    AntipodalPresentation D ↔ ¬ InLevelLattice (⟨D, 0⟩ : ℂ) := by
  constructor
  · exact antipodal_is_level_visible
  · intro hv
    rcases hloc with hg | ha
    · exact absurd (ground_is_level_invisible hg) hv
    · exact ha

/-! ## §3 — the arity binary, at the level's resolution -/

/-- **F — a between-element gap is level-visible exactly when the counts fail to agree.**
Re-exported: this is what makes the arity-2 case able to reach the visible class at all. -/
theorem between_visible_iff_counts_disagree (a b : ℤ) :
    ¬ InLevelLattice (⟨(a : ℝ) - (b : ℝ), 0⟩ : ℂ) ↔ ¬ ClearAt ((RET.Neuro.WeldIsCarryNotErasure.base : ℕ) : ℤ) a b := by
  rw [RET.Neuro.ConnectionIsAPair.radial_conjunct_is_count_congruence a b]

/-- **F — a within-element weld is never level-visible.** Immediate from §1 and §2, and it is the
half of the correspondence that holds pointwise rather than only at the level. -/
theorem within_is_never_visible (x : ℝ) :
    InLevelLattice (⟨x - residue ((base : ℕ) : ℝ) x, 0⟩ : ℂ) :=
  ground_is_level_invisible (within_gap_is_ground x)

/-- **F — the residual, named rather than hidden.** A *between*-element gap at a whole multiple of
the modulus is ground, not antipodal — so arity and presentation disagree pointwise on the cover.
But that gap is exactly the one the level cannot see, so at the level it is the same content as a
within-element weld. The disagreement lives only on the lift. -/
theorem ground_between_is_indistinguishable_from_within (a b : ℤ)
    (h : GroundPresentation ((a : ℝ) - (b : ℝ))) (x : ℝ) :
    InLevelLattice (⟨(a : ℝ) - (b : ℝ), 0⟩ : ℂ) ∧
      InLevelLattice (⟨x - residue ((base : ℕ) : ℝ) x, 0⟩ : ℂ) :=
  ⟨ground_is_level_invisible h, within_is_never_visible x⟩

/-! ## §4 — neither arity is privileged -/

/-- **F (re-exported) — the half-turn exchanges the two classes in both directions.** So neither
presentation is the real one and neither arity is the real one: they are two presentations of a
single locus, which is what `MirrorFaceReconciliation` establishes for every weld in the program. -/
theorem halfTurn_exchanges_the_arities {D : ℝ} :
    (GroundPresentation D → AntipodalPresentation (D + ((base : ℕ) : ℝ) / 2)) ∧
    (AntipodalPresentation D → GroundPresentation (D + ((base : ℕ) : ℝ) / 2)) :=
  ⟨halfTurn_ground_to_antipodal, halfTurn_antipodal_to_ground⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — the arity binary and the presentation binary are one binary.**

(i) A within-element gap is exactly the carry, hence in the ground class, and it can never be
antipodal — a carry is a whole multiple of the modulus and the antipodal offset is a half one, and
`2(c − p) = 1` is unsolvable over `ℤ`.
(ii) The ground class lies in the level lattice and the antipodal class provably does not, so on the
locus the presentation is precisely the level's visibility.
(iii) A between-element gap is level-visible exactly when the counts fail to agree, so arity 2 is
what reaches the visible class; arity 1 never does.
(iv) The one disagreement — a between-element gap at a whole modulus — is invisible to the level and
is therefore the same content there as a within-element weld: the difference is a lift artifact.
(v) The half-turn exchanges the classes both ways, so neither arity is privileged. -/
theorem arity_is_the_presentation :
    (∀ x : ℝ, GroundPresentation (x - residue ((base : ℕ) : ℝ) x)) ∧
    (∀ x : ℝ, ¬ AntipodalPresentation (x - residue ((base : ℕ) : ℝ) x)) ∧
    (∀ {D : ℝ}, GroundPresentation D → InLevelLattice (⟨D, 0⟩ : ℂ)) ∧
    (∀ {D : ℝ}, AntipodalPresentation D → ¬ InLevelLattice (⟨D, 0⟩ : ℂ)) ∧
    (∀ a b : ℤ, ¬ InLevelLattice (⟨(a : ℝ) - (b : ℝ), 0⟩ : ℂ) ↔ ¬ ClearAt ((RET.Neuro.WeldIsCarryNotErasure.base : ℕ) : ℤ) a b) ∧
    (∀ x : ℝ, InLevelLattice (⟨x - residue ((base : ℕ) : ℝ) x, 0⟩ : ℂ)) ∧
    (∀ {D : ℝ}, GroundPresentation D → AntipodalPresentation (D + ((base : ℕ) : ℝ) / 2)) :=
  ⟨within_gap_is_ground, within_gap_is_never_antipodal,
   fun {_} h => ground_is_level_invisible h,
   fun {_} h => antipodal_is_level_visible h,
   between_visible_iff_counts_disagree, within_is_never_visible,
   fun {_} h => halfTurn_ground_to_antipodal h⟩

/-! ## Axiom footprint -/

#print axioms within_gap_is_ground
#print axioms within_gap_is_never_antipodal
#print axioms ground_is_level_invisible
#print axioms antipodal_is_level_visible
#print axioms antipodal_iff_level_visible_on_locus
#print axioms between_visible_iff_counts_disagree
#print axioms within_is_never_visible
#print axioms ground_between_is_indistinguishable_from_within
#print axioms halfTurn_exchanges_the_arities
#print axioms arity_is_the_presentation

end RET.Neuro.ArityIsThePresentation
