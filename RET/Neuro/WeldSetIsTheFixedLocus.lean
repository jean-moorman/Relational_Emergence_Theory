/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.WeldSetIsTheFixedLocus — the weld set is not selected: it is the fixed locus of the
  closed radial exchange, there are exactly two presentations per level-period, and a fixed subset
  of indices is the wrong shape for it

`WaveCycleClosure.cycle m S` welds a subset `S : Set ι` supplied from outside, and that module's own
retraction note records that nothing derives it — "whatever forces selection, it is not this."
`WhatOpensTheRadialGap` then showed the weld's partiality is the *only* thing that opens the radial
register. So the underived `S` carries the whole plastic sector, which makes it the load-bearing
open rather than a detail.

It is not open. Every worked weld in the substrate is a **fixed locus**, never a chosen subset:

  * RH — welded content is `SelfRelates ρ`, i.e. `feScale ρ.re = ρ.re`: fixed by the source↔sink
    reflection (`RETRiemannClosureNative.selfRelates_iff_onWeld`);
  * the mirror — `reconcile zUnifier s = s ↔ s.re = ½` (`MirrorFaceReconciliation`).

In each case the *operation* is the idempotent collapse and the *locus* is the fixed set of the
involution the collapse symmetrises (`gccCollapse = ½(id + swap)`). **The neuro tree shipped the
collapse and never constructed the exchange** — `weldRadial` is the residue, which is the collapse —
so it had no locus, and the locus had to be handed in as `S`. That is the whole gap.

This module builds the missing exchange and reads off the locus.

  * `radialSwap D = base − D` is the level's own exchange (its endpoints are `0` and `base`, the
    span the two-level step runs at modulus `base`, `WaveCycleClosure.the_modulus_closures_carry_once`);
  * closed by the GCC identification mod `base`, it becomes the pure reflection `D ↦ −D`
    (`closed_exchange_is_reflection`);
  * its fixed set is `D ∈ (base/2)·ℤ` (`closed_fixed_iff_presentation`), splitting into **exactly
    two** antipodal classes per period — the **ground** presentation `D ≡ 0` and the **antipodal**
    one `D ≡ base/2` (`presentations_split`, `presentations_are_half_modulus_apart`);
  * on the *open* axis the same exchange has a single fixed point (`open_axis_sees_only_one`), so
    the one-presentation picture is a cover artifact;
  * the collapse is the symmetrisation of this exchange, and it is constant
    (`symmetrisation_is_constant`), which is why the collapse alone cannot locate anything.

**The consequence for the model.** The weld locus is a condition on the *coordinate*, so weld
membership is state-dependent: `weld_membership_is_not_a_fixed_subset` exhibits one element that
welds at one depth and not at another. A fixed `S : Set ι` therefore cannot express it, and
`cycle m S`'s parametrisation is the wrong shape — not a missing value but a missing argument.

## Honest scope

F (0-sorry, this module): the exchange, its closure, the fixed set and its two-class split, the
half-modulus separation, the open-axis artifact, the constancy of the symmetrisation, and the
state-dependence of membership.

IDENTIFIED (not proved): that the level's exchange is the one through its own endpoints `0` and
`base`, the span the two-level step runs at modulus `base`. No domain term occurs in any theorem.

**The modulus.** Statements here are at the modulus `base` (or its powers), the per-rung count of
non-reinforcing cells. Among moduli that count closures, the carry whose firing on the rungs is derived
is the one-rung carry (`TheCarryBetweenLevelsHasModulusOneRung.derivedOnRungs_carryFires_iff`).
-/

import RET.Neuro.WhatOpensTheRadialGap
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.WeldSetIsTheFixedLocus

open RET.Neuro.WeldIsCarryNotErasure (base base_eq_three residue carried carry_conserves)

theorem base_real : ((base : ℕ) : ℝ) = 3 := by rw [base_eq_three]; norm_num

theorem base_real_pos : (0 : ℝ) < ((base : ℕ) : ℝ) := by rw [base_real]; norm_num

/-! ## §1 — the GCC identification on the radial axis -/

/-- **The GCC identification of radial depths**: two depths are the same content when they differ
by whole level-periods. This is `weldRadial`'s modulus read as an identification rather than as a
truncation — "each cap is the next bedrock" at the level. -/
def GCCIdentified (D D' : ℝ) : Prop := ∃ n : ℤ, D - D' = ((base : ℕ) : ℝ) * (n : ℝ)

theorem gccIdentified_refl (D : ℝ) : GCCIdentified D D := ⟨0, by simp⟩

theorem gccIdentified_symm {D D' : ℝ} : GCCIdentified D D' → GCCIdentified D' D :=
  fun ⟨n, h⟩ => ⟨-n, by push_cast; linarith⟩

/-- **F — the carry is a GCC identification.** What the level shows and what was there differ by a
whole number of periods, so the collapse never leaves the identification class. -/
theorem carry_is_gccIdentified (x : ℝ) : GCCIdentified x (residue ((base : ℕ) : ℝ) x) :=
  ⟨carried ((base : ℕ) : ℝ) x, by
    have h := carry_conserves ((base : ℕ) : ℝ) x
    linarith⟩

/-! ## §2 — the exchange, and its closure -/

/-- The **radial exchange** of the level: the reflection through its own endpoints `0` and `base`.
This is the object the neuro tree never built — `weldRadial` is the collapse, not this. -/
def radialSwap (D : ℝ) : ℝ := ((base : ℕ) : ℝ) - D

/-- **F — the exchange swaps the level's endpoints.** -/
theorem radialSwap_swaps_endpoints :
    radialSwap 0 = ((base : ℕ) : ℝ) ∧ radialSwap ((base : ℕ) : ℝ) = 0 := by
  constructor <;> · unfold radialSwap; ring

/-- **F — the exchange is an involution.** -/
theorem radialSwap_involutive (D : ℝ) : radialSwap (radialSwap D) = D := by
  unfold radialSwap; ring

/-- **F — on the closed axis the exchange is the pure reflection `D ↦ −D`.** The open-axis form
`base − D` and the closed form `−D` are one map. -/
theorem closed_exchange_is_reflection (D : ℝ) : GCCIdentified (radialSwap D) (-D) :=
  ⟨1, by unfold radialSwap; push_cast; ring⟩

/-! ## §3 — the fixed locus: exactly two presentations per period -/

/-- **F — the closed fixed set is the half-modulus lattice.** `radialSwap D ≡ D` (mod the closure)
iff `D` is an integer multiple of `base/2`: a reflection of the closed circle is fixed where
`2D ≡ 0`. -/
theorem closed_fixed_iff_presentation (D : ℝ) :
    GCCIdentified (radialSwap D) D ↔ ∃ n : ℤ, D = ((base : ℕ) : ℝ) * (n : ℝ) / 2 := by
  unfold GCCIdentified radialSwap
  constructor
  · rintro ⟨n, h⟩
    refine ⟨1 - n, ?_⟩
    push_cast
    linear_combination -h / 2
  · rintro ⟨n, rfl⟩
    refine ⟨1 - n, ?_⟩
    push_cast
    ring

/-- The **ground presentation**: the level's own zero, `D ≡ 0`. -/
def GroundPresentation (D : ℝ) : Prop := ∃ p : ℤ, D = ((base : ℕ) : ℝ) * (p : ℝ)

/-- The **antipodal presentation**: half a period away, `D ≡ base/2`. -/
def AntipodalPresentation (D : ℝ) : Prop :=
  ∃ p : ℤ, D = ((base : ℕ) : ℝ) * (p : ℝ) + ((base : ℕ) : ℝ) / 2

/-- **F — the fixed set splits into exactly the two presentation classes.** Two per period, not
one: a circle reflection cannot have a single fixed point. -/
theorem presentations_split (D : ℝ) :
    (∃ n : ℤ, D = ((base : ℕ) : ℝ) * (n : ℝ) / 2) ↔
      GroundPresentation D ∨ AntipodalPresentation D := by
  constructor
  · rintro ⟨n, rfl⟩
    rcases Int.even_or_odd n with ⟨p, hp⟩ | ⟨p, hp⟩
    · exact Or.inl ⟨p, by rw [hp]; push_cast; ring⟩
    · exact Or.inr ⟨p, by rw [hp]; push_cast; ring⟩
  · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · exact ⟨2 * p, by push_cast; ring⟩
    · exact ⟨2 * p + 1, by push_cast; ring⟩

/-- **F — the two presentations are exactly half a period apart.** -/
theorem presentations_are_half_modulus_apart (p : ℤ) :
    (((base : ℕ) : ℝ) * (p : ℝ) + ((base : ℕ) : ℝ) / 2) - ((base : ℕ) : ℝ) * (p : ℝ)
      = ((base : ℕ) : ℝ) / 2 := by ring

/-- **F — the half-turn exchanges the two classes**, so neither is privileged (Principle XI). -/
theorem halfTurn_ground_to_antipodal {D : ℝ} (h : GroundPresentation D) :
    AntipodalPresentation (D + ((base : ℕ) : ℝ) / 2) := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨p, rfl⟩

theorem halfTurn_antipodal_to_ground {D : ℝ} (h : AntipodalPresentation D) :
    GroundPresentation (D + ((base : ℕ) : ℝ) / 2) := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨p + 1, by push_cast; ring⟩

/-! ## §4 — the open axis is the cover artifact -/

/-- **F — on the OPEN axis the exchange has a single fixed point.** The one-presentation picture is
the cover artifact; the second presentation is restored by the closure. -/
theorem open_axis_sees_only_one (D : ℝ) : radialSwap D = D ↔ D = ((base : ℕ) : ℝ) / 2 := by
  unfold radialSwap
  constructor <;> intro h <;> linarith

/-! ## §5 — why the collapse alone cannot locate anything -/

/-- **F — the symmetrisation of the exchange is constant.** `½(D + radialSwap D) = base/2` for
every `D`: the collapse sends everything to the one midpoint and so distinguishes nothing. This is
why the tree's `weldRadial` — the collapse — could not supply a locus, and why the exchange had to
be built to get one. -/
theorem symmetrisation_is_constant (D : ℝ) :
    (D + radialSwap D) / 2 = ((base : ℕ) : ℝ) / 2 := by
  unfold radialSwap; ring

/-! ## §6 — weld membership is state-dependent, so a fixed index set is the wrong shape -/

/-- **F — one and the same element welds at one depth and not at another.** The ground presentation
is on the locus and the quarter-period point is not, so membership is a function of the coordinate,
not of the index. A fixed `S : Set ι` cannot express it: `cycle m S` is missing an argument, not a
value. -/
theorem weld_membership_is_not_a_fixed_subset :
    GCCIdentified (radialSwap 0) 0 ∧
    ¬ GCCIdentified (radialSwap (((base : ℕ) : ℝ) / 4)) (((base : ℕ) : ℝ) / 4) := by
  constructor
  · rw [closed_fixed_iff_presentation]
    exact ⟨0, by simp⟩
  · rw [closed_fixed_iff_presentation]
    rintro ⟨n, hn⟩
    rw [base_real] at hn
    have h2 : (3 : ℝ) / 4 = 3 * (n : ℝ) / 2 := hn
    have h3 : (2 : ℤ) * n * 2 = 1 * 2 := by
      have : (3 : ℝ) * (2 * (n : ℝ) * 2) = (3 : ℝ) * (1 * 2) := by linarith
      have h4 : (2 : ℝ) * (n : ℝ) * 2 = 1 * 2 := by linarith
      exact_mod_cast h4
    omega

/-! ## §7 — capstone -/

/-- **F (capstone) — the weld set is the fixed locus of the closed exchange.**

(i) The level's exchange is the reflection through its own endpoints; closed by the GCC it is
`D ↦ −D`.
(ii) Its fixed set is the half-modulus lattice, splitting into exactly two antipodal presentation
classes per period, half a period apart, exchanged by the half-turn.
(iii) On the open axis it has one fixed point — the cover artifact the closure corrects.
(iv) The collapse alone is constant, hence locates nothing: the exchange is what supplies the
locus, and the neuro tree had only the collapse.
(v) Membership in the locus is a condition on the coordinate, so it is state-dependent and a fixed
subset of indices cannot express it. -/
theorem weld_set_is_the_fixed_locus :
    (∀ D : ℝ, radialSwap (radialSwap D) = D) ∧
    (∀ D : ℝ, GCCIdentified (radialSwap D) (-D)) ∧
    (∀ D : ℝ, GCCIdentified (radialSwap D) D ↔
      GroundPresentation D ∨ AntipodalPresentation D) ∧
    (∀ D : ℝ, radialSwap D = D ↔ D = ((base : ℕ) : ℝ) / 2) ∧
    (∀ D : ℝ, (D + radialSwap D) / 2 = ((base : ℕ) : ℝ) / 2) ∧
    (GCCIdentified (radialSwap 0) 0 ∧
      ¬ GCCIdentified (radialSwap (((base : ℕ) : ℝ) / 4)) (((base : ℕ) : ℝ) / 4)) :=
  ⟨radialSwap_involutive, closed_exchange_is_reflection,
   fun D => (closed_fixed_iff_presentation D).trans (presentations_split D),
   open_axis_sees_only_one, symmetrisation_is_constant,
   weld_membership_is_not_a_fixed_subset⟩

/-! ## Axiom footprint -/

#print axioms carry_is_gccIdentified
#print axioms radialSwap_involutive
#print axioms closed_exchange_is_reflection
#print axioms closed_fixed_iff_presentation
#print axioms presentations_split
#print axioms presentations_are_half_modulus_apart
#print axioms halfTurn_ground_to_antipodal
#print axioms halfTurn_antipodal_to_ground
#print axioms open_axis_sees_only_one
#print axioms symmetrisation_is_constant
#print axioms weld_membership_is_not_a_fixed_subset
#print axioms weld_set_is_the_fixed_locus

end RET.Neuro.WeldSetIsTheFixedLocus
