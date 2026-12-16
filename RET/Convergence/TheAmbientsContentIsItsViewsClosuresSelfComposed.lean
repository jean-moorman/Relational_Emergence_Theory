/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheAmbientsContentIsItsViewsClosuresSelfComposed — a content carried on a view's position composes
  with itself to minus its square, on the ambient's own position to plus it; the winding reading's
  energy clause is exactly the self-composition on any view's position; carried on the three views at
  once the cross-compositions cancel and the self-composition is minus the sum of the views' squares; a
  view's cycle closes exactly at a whole winding, so an equal split of one passage over the views closes
  at none; with every view closed, none privileged and the content non-zero, the least content is three
  unit windings, `3π`

## §1 — the positions

`atView T c` carries the content `c` on the position of `T`: for the views on `carry`'s three slots
(`TheGranularCouplingCarriesTheLegsOnTheirPositions.carry`; `D ↦ iH`, `B ↦ kH`, `S ↦ jH` there), for the
ambient on the real unit. On a view the self-composition is `−c²` (`view_self_composition`); on the
ambient it is `+c²` (`ambient_self_composition`). The unit content squares to `−1` exactly on the views
(`squares_to_minus_one_iff_view`). These are declared in `TheViewsContentsComposeOnTheirPositions`, which
this module imports.

## §2 — the energy clause is the self-composition

For a view `T`, `log R 1 y = −(μ y)²` holds exactly when `log R 1 y` is the real part of the
self-composition of `μ y` carried on `T` (`bridge_squared_iff_self_composition`). So a ruler reading
whose unit-scale log is that self-composition, carried to itself by the exchange, is a winding reading
(`winding_reading_of_self_composition`), and its unit energy is `π`
(`self_composed_unit_energy_is_pi`). For a winding views reading — a family of bridge readings of the
contents' closures (a content followed by its reversal), composing along the ruler and carried to itself at
unit scale by the exchange — the unit-scale log *is* `π` times the self-composition
(`TheEnergyIsTheSelfCompositionOfTheViewsContent.the_energy_of_a_winding_views_reading_is_the_self_composition`,
cited by name).

## §3 — the three views at once

`ambientCarry c` carries `c T` on every view at once; it is the sum of the three single carries
(`ambientCarry_eq_sum`). Two distinct views' carries anticommute (`distinct_views_anticommute`), and the
self-composition of `ambientCarry c` is minus the sum over the views of `(c T)²`
(`ambient_self_composition_is_the_sum`). These too are declared in
`TheViewsContentsComposeOnTheirPositions`.

## §4 — closures, no privilege, the least content

A view's cycle at real winding `y` returns on the phase circle exactly when `y` is whole
(`closes_iff_whole`); the equal split `1/3` of one passage does not return
(`split_passage_does_not_close`). Under a winding reading, the content of whole windings `n` is
`π · ∑ (n T)²` (`content_of_windings`). Windings unchanged by every relabelling fixing the ambient are
equal on the views (`uniform_of_unprivileged`), and then the content is `3π (n D)²`
(`content_of_unprivileged`). The least non-zero such content is `3π`, attained at unit windings
(`isLeast_content`). `forwardK`, the content of unit windings under the reading `firstOrder π`, is `3π`
(`forwardK_eq`), and every winding reading gives it (`every_reading_gives_forwardK`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheLegsCloseOnThePhaseCircleAndNotOnItsCover
import RET.Convergence.TheViewsContentsComposeOnTheirPositions
import RET.Convergence.TheAmbientsViewsAreTheOtherThreeVertices
import Mathlib

namespace RET.Convergence.TheAmbientsContentIsItsViewsClosuresSelfComposed

open Real
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Convergence.RotationFlowEigenvalue (PhaseCircle)
open RET.Convergence.TheViewsContentsComposeOnTheirPositions
  (atView view_self_composition ambient_self_composition squares_to_minus_one_iff_view ambientCarry
   ambientCarry_eq_sum distinct_views_anticommute ambient_self_composition_is_the_sum)
open RET.Convergence.TheAmbientsViewsAreTheOtherThreeVertices (views views_eq viewCount_real mem_views_iff)
open RET.Convergence.TheCircleForcesTheWindingReading
  (WindingReading RulerReading the_energy_is_pi firstOrder readingAt a_winding_reading_exists)
open RET.Convergence.TheWindingEnergyIsTheBridgeSquared (energy)
open RET.Convergence.TheFourPiIsTheEnergyOfTheTwoLegClosure (onTheDeck unit_energy energy_of_winding)

/-! ## §2 — the energy clause is the self-composition -/

/-- **F — THE ENERGY CLAUSE IS THE SELF-COMPOSITION ON ANY VIEW'S POSITION.** -/
theorem bridge_squared_iff_self_composition (T : Vertex) (hT : T ≠ Vertex.A) (μ : ℝ →+ ℝ)
    (R : ℝ → ℝ → ℝ) :
    (∀ y, Real.log (R 1 y) = -(μ y) ^ 2) ↔
      ∀ y, Real.log (R 1 y) = (atView T (μ y) * atView T (μ y)).re.re := by
  simp only [view_self_composition T hT]

open FourierTransform in
/-- **F — a ruler reading whose unit-scale log is the self-composition on a view, carried to itself by
the exchange, is a winding reading.** -/
theorem winding_reading_of_self_composition (T : Vertex) (hT : T ≠ Vertex.A) {μ : ℝ →+ ℝ}
    {R : ℝ → ℝ → ℝ}
    (hdir : Monotone μ ∨ Antitone μ) (hμ : μ 1 ≠ 0) (hpos : ∀ x y, 0 < R x y)
    (hgrp : ∀ x x' y, R (x + x') y = R x y * R x' y)
    (hrdir : ∀ y, Monotone (fun x => R x y) ∨ Antitone (fun x => R x y))
    (hself : ∀ y, Real.log (R 1 y) = (atView T (μ y) * atView T (μ y)).re.re)
    (hex : 𝓕 (fun y => ((R 1 y : ℝ) : ℂ)) = fun y => ((R 1 y : ℝ) : ℂ)) :
    WindingReading μ R :=
  { first_order_direction := hdir
    a_winding_is_read := hμ
    positive := hpos
    along_the_ruler := hgrp
    ruler_direction := hrdir
    energy_is_the_bridge_squared := (bridge_squared_iff_self_composition T hT μ R).mpr hself
    the_exchange_carries_it_to_itself := hex }

open FourierTransform in
/-- **F — and its unit energy is `π`.** -/
theorem self_composed_unit_energy_is_pi (T : Vertex) (hT : T ≠ Vertex.A) {μ : ℝ →+ ℝ}
    {R : ℝ → ℝ → ℝ}
    (hdir : Monotone μ ∨ Antitone μ) (hμ : μ 1 ≠ 0) (hpos : ∀ x y, 0 < R x y)
    (hgrp : ∀ x x' y, R (x + x') y = R x y * R x' y)
    (hrdir : ∀ y, Monotone (fun x => R x y) ∨ Antitone (fun x => R x y))
    (hself : ∀ y, Real.log (R 1 y) = (atView T (μ y) * atView T (μ y)).re.re)
    (hex : 𝓕 (fun y => ((R 1 y : ℝ) : ℂ)) = fun y => ((R 1 y : ℝ) : ℂ)) :
    -(atView T (μ 1) * atView T (μ 1)).re.re = π := by
  rw [view_self_composition T hT]
  have := the_energy_is_pi
    (winding_reading_of_self_composition T hT hdir hμ hpos hgrp hrdir hself hex)
  simpa using this

/-! ## §4 — closures, no privilege, the least content -/

/-- **F — a cycle at real winding `y` returns on the phase circle exactly when `y` is whole.** -/
theorem closes_iff_whole (y : ℝ) : ((y : ℝ) : PhaseCircle) = 0 ↔ ∃ n : ℤ, y = n := by
  rw [AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by rw [← hn, zsmul_eq_mul, mul_one]⟩
  · rintro ⟨n, rfl⟩; exact ⟨n, by rw [zsmul_eq_mul, mul_one]⟩

/-- **F — an equal split of one passage over the three views closes at none.** -/
theorem split_passage_does_not_close : ((1 / 3 : ℝ) : PhaseCircle) ≠ 0 := by
  rw [Ne, closes_iff_whole]
  rintro ⟨n, hn⟩
  have h3 : (3 : ℝ) * n = 1 := by rw [← hn]; norm_num
  have : (3 : ℤ) * n = 1 := by exact_mod_cast h3
  omega

/-- **F — under a winding reading the content of whole windings is `π · ∑ (n T)²`.** -/
theorem content_of_windings {μ : ℝ →+ ℝ} {R : ℝ → ℝ → ℝ} (h : WindingReading μ R) (n : Vertex → ℤ) :
    -(ambientCarry (fun T => onTheDeck μ (n T)) * ambientCarry (fun T => onTheDeck μ (n T))).re.re
      = π * ∑ T ∈ views, ((n T : ℤ) : ℝ) ^ 2 := by
  rw [ambient_self_composition_is_the_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  have := energy_of_winding h (n T)
  unfold energy at this
  rw [this]; ring

/-- Windings are **unprivileged** when every relabelling of the vertices fixing the ambient leaves them
unchanged. -/
def Unprivileged (n : Vertex → ℤ) : Prop :=
  ∀ σ : Equiv.Perm Vertex, σ Vertex.A = Vertex.A → ∀ T, n (σ T) = n T

/-- **F — unprivileged windings are equal on the views.** -/
theorem uniform_of_unprivileged {n : Vertex → ℤ} (h : Unprivileged n) (u v : Vertex)
    (hu : u ≠ Vertex.A) (hv : v ≠ Vertex.A) : n u = n v := by
  have hfix : Equiv.swap u v Vertex.A = Vertex.A := Equiv.swap_apply_of_ne_of_ne hu.symm hv.symm
  have hs := h (Equiv.swap u v) hfix u
  rw [Equiv.swap_apply_left] at hs
  exact hs.symm

/-- **F — the content of unprivileged windings is `3π (n D)²`.** -/
theorem content_of_unprivileged {μ : ℝ →+ ℝ} {R : ℝ → ℝ → ℝ} (h : WindingReading μ R)
    {n : Vertex → ℤ} (hn : Unprivileged n) :
    -(ambientCarry (fun T => onTheDeck μ (n T)) * ambientCarry (fun T => onTheDeck μ (n T))).re.re
      = 3 * π * ((n .D : ℤ) : ℝ) ^ 2 := by
  rw [content_of_windings h, Finset.sum_congr rfl (fun T hT => by
    rw [uniform_of_unprivileged hn T Vertex.D ((mem_views_iff T).mp hT) (by decide)]),
    Finset.sum_const, nsmul_eq_mul, viewCount_real]
  ring

/-- **F — constant windings are unprivileged.** -/
theorem const_unprivileged (m : ℤ) : Unprivileged (fun _ => m) := fun _ _ _ => rfl

/-- **F — THE LEAST NON-ZERO CONTENT OF UNPRIVILEGED WHOLE WINDINGS IS `3π`.** -/
theorem isLeast_content {μ : ℝ →+ ℝ} {R : ℝ → ℝ → ℝ} (h : WindingReading μ R) :
    IsLeast {k : ℝ | ∃ n : Vertex → ℤ, Unprivileged n ∧ n .D ≠ 0 ∧
      k = -(ambientCarry (fun T => onTheDeck μ (n T)) *
        ambientCarry (fun T => onTheDeck μ (n T))).re.re} (3 * π) := by
  refine ⟨⟨fun _ => 1, const_unprivileged 1, one_ne_zero, ?_⟩, ?_⟩
  · rw [content_of_unprivileged h (const_unprivileged 1)]; norm_num
  · rintro k ⟨n, hn, h0, rfl⟩
    rw [content_of_unprivileged h hn]
    have h1 : (1 : ℝ) ≤ ((n .D : ℤ) : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ n .D ^ 2 := by
        rcases lt_trichotomy (n .D) 0 with hl | he | hg
        · nlinarith
        · exact absurd he h0
        · nlinarith
      exact_mod_cast this
    have hπ : 0 < 3 * π := by positivity
    nlinarith

/-- The **forward content**: unit windings on the three views, under the reading `firstOrder π`. -/
noncomputable def forwardK : ℝ :=
  -(ambientCarry (fun T => onTheDeck (firstOrder π) ((fun _ => (1 : ℤ)) T)) *
    ambientCarry (fun T => onTheDeck (firstOrder π) ((fun _ => (1 : ℤ)) T))).re.re

/-- **F — every winding reading gives the same content at unit windings, `3π`.** -/
theorem every_reading_gives_three_pi {μ : ℝ →+ ℝ} {R : ℝ → ℝ → ℝ} (h : WindingReading μ R) :
    -(ambientCarry (fun T => onTheDeck μ ((fun _ => (1 : ℤ)) T)) *
      ambientCarry (fun T => onTheDeck μ ((fun _ => (1 : ℤ)) T))).re.re = 3 * π := by
  rw [content_of_unprivileged h (const_unprivileged 1)]; norm_num

/-- **F — THE FORWARD CONTENT IS `3π`.** -/
theorem forwardK_eq : forwardK = 3 * π := every_reading_gives_three_pi a_winding_reading_exists

/-- **F — and every winding reading gives it.** -/
theorem every_reading_gives_forwardK {μ : ℝ →+ ℝ} {R : ℝ → ℝ → ℝ} (h : WindingReading μ R) :
    -(ambientCarry (fun T => onTheDeck μ ((fun _ => (1 : ℤ)) T)) *
      ambientCarry (fun T => onTheDeck μ ((fun _ => (1 : ℤ)) T))).re.re = forwardK := by
  rw [every_reading_gives_three_pi h, forwardK_eq]

/-! ## §5 — capstone -/

/-- **F (capstone) — the ambient's content is its views' closures self-composed.**
(i) On a view a content self-composes to minus its square, on the ambient's position to plus it; the unit
squares to `−1` exactly on the views.
(ii) The winding reading's energy clause is exactly the self-composition on any view.
(iii) Carried on the three views at once, distinct views anticommute and the self-composition is minus
the sum of the views' squares.
(iv) A cycle returns exactly at a whole winding; the equal split of one passage over the views does not
return; the least non-zero content of unprivileged whole windings is `3π`, and `forwardK = 3π`. -/
theorem the_ambients_content_is_its_views_closures_self_composed :
    (∀ T : Vertex, T ≠ Vertex.A → ∀ c : ℝ,
      atView T c * atView T c = (⟨⟨-(c ^ 2), 0⟩, 0⟩ : CD (CD ℝ))) ∧
    (∀ c : ℝ, atView Vertex.A c * atView Vertex.A c = (⟨⟨c ^ 2, 0⟩, 0⟩ : CD (CD ℝ))) ∧
    (∀ T : Vertex, atView T 1 * atView T 1 = (⟨⟨-1, 0⟩, 0⟩ : CD (CD ℝ)) ↔ T ≠ Vertex.A) ∧
    (∀ (T : Vertex), T ≠ Vertex.A → ∀ (μ : ℝ →+ ℝ) (R : ℝ → ℝ → ℝ),
      (∀ y, Real.log (R 1 y) = -(μ y) ^ 2) ↔
        ∀ y, Real.log (R 1 y) = (atView T (μ y) * atView T (μ y)).re.re) ∧
    (∀ c : Vertex → ℝ, -(ambientCarry c * ambientCarry c).re.re = ∑ T ∈ views, c T ^ 2) ∧
    (∀ y : ℝ, ((y : ℝ) : PhaseCircle) = 0 ↔ ∃ n : ℤ, y = n) ∧
    ((1 / 3 : ℝ) : PhaseCircle) ≠ 0 ∧
    (∀ (μ : ℝ →+ ℝ) (R : ℝ → ℝ → ℝ), WindingReading μ R →
      IsLeast {k : ℝ | ∃ n : Vertex → ℤ, Unprivileged n ∧ n .D ≠ 0 ∧
        k = -(ambientCarry (fun T => onTheDeck μ (n T)) *
          ambientCarry (fun T => onTheDeck μ (n T))).re.re} (3 * π)) ∧
    forwardK = 3 * π :=
  ⟨view_self_composition, ambient_self_composition, squares_to_minus_one_iff_view,
   bridge_squared_iff_self_composition, ambient_self_composition_is_the_sum, closes_iff_whole,
   split_passage_does_not_close, fun _ _ h => isLeast_content h, forwardK_eq⟩

/-! ## Axiom footprint -/

#print axioms bridge_squared_iff_self_composition
#print axioms winding_reading_of_self_composition
#print axioms self_composed_unit_energy_is_pi
#print axioms closes_iff_whole
#print axioms split_passage_does_not_close
#print axioms content_of_windings
#print axioms uniform_of_unprivileged
#print axioms content_of_unprivileged
#print axioms isLeast_content
#print axioms every_reading_gives_three_pi
#print axioms forwardK_eq
#print axioms every_reading_gives_forwardK
#print axioms the_ambients_content_is_its_views_closures_self_composed

end RET.Convergence.TheAmbientsContentIsItsViewsClosuresSelfComposed
