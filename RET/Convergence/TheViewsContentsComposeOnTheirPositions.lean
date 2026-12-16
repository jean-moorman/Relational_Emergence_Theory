/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheViewsContentsComposeOnTheirPositions — `atView T c` carries `c` on the position of `T`; on a view
  it composes with itself to `−c²`, on the ambient's position to `+c²`; `ambientCarry` carries a content on
  each of the three views at once, is the sum of the three single carries, distinct views' carries
  anticommute, and its self-composition is minus the sum of the views' squares; `readAt` recovers what
  `atView` and `ambientCarry` carried

## §1 — the positions

`atView T c` carries the content `c` on the position of `T`: for the views on `carry`'s three slots
(`TheGranularCouplingCarriesTheLegsOnTheirPositions.carry`; `D ↦ iH`, `B ↦ kH`, `S ↦ jH` there), for the
ambient on the real unit. On a view the self-composition is `−c²` (`view_self_composition`); on the
ambient it is `+c²` (`ambient_self_composition`). The unit content squares to `−1` exactly on the views
(`squares_to_minus_one_iff_view`).

## §2 — the three views at once

`ambientCarry c` carries `c T` on every view at once; it is the sum of the three single carries
(`ambientCarry_eq_sum`). Two distinct views' carries anticommute (`distinct_views_anticommute`), and the
self-composition of `ambientCarry c` is minus the sum over the views of `(c T)²`
(`ambient_self_composition_is_the_sum`).

These declarations were §1 and §3 of `TheAmbientsContentIsItsViewsClosuresSelfComposed`, which imports
this module.

## §3 — reading a position

`readAt x T` is **defined** as the coordinate of `x` in the slot `atView T` occupies; it recovers what
`atView` carried (`readAt_atView`) and, at every view, what `ambientCarry` carried there
(`readAt_ambientCarry`). These declarations were in `EachCouplingActsOnItsPredecessorsOutput`.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheGranularCouplingCarriesTheLegsOnTheirPositions
import RET.Convergence.TheAmbientsViewsAreTheOtherThreeVertices
import Mathlib

namespace RET.Convergence.TheViewsContentsComposeOnTheirPositions

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Convergence.ThePositionsAreTheAnticommutingUnits
  (pureQ conj_CD conjR square_is_minus_the_norm anticommute_iff_perp)
open RET.Convergence.TheGranularCouplingCarriesTheLegsOnTheirPositions (carry)
open RET.Convergence.TheAmbientsViewsAreTheOtherThreeVertices (views views_eq)

/-! ## §1 — the positions -/

/-- The content `c` carried on the position of `T`: the views on `carry`'s slots, the ambient on the
real unit. -/
noncomputable def atView : Vertex → ℝ → CD (CD ℝ)
  | .A, c => ⟨⟨c, 0⟩, 0⟩
  | .D, c => carry c 0 0
  | .B, c => carry 0 c 0
  | .S, c => carry 0 0 c

/-- **F — on a view the self-composition is `−c²`.** -/
theorem view_self_composition (T : Vertex) (hT : T ≠ Vertex.A) (c : ℝ) :
    atView T c * atView T c = (⟨⟨-(c ^ 2), 0⟩, 0⟩ : CD (CD ℝ)) := by
  cases T with
  | A => exact absurd rfl hT
  | D =>
    show pureQ c 0 0 * pureQ c 0 0 = _
    rw [square_is_minus_the_norm conjR]; congr 2; ring
  | B =>
    show pureQ 0 0 c * pureQ 0 0 c = _
    rw [square_is_minus_the_norm conjR]; congr 2; ring
  | S =>
    show pureQ 0 c 0 * pureQ 0 c 0 = _
    rw [square_is_minus_the_norm conjR]; congr 2; ring

/-- **F — on the ambient's own position the self-composition is `+c²`.** -/
theorem ambient_self_composition (c : ℝ) :
    atView Vertex.A c * atView Vertex.A c = (⟨⟨c ^ 2, 0⟩, 0⟩ : CD (CD ℝ)) := by
  show (⟨⟨c, 0⟩, 0⟩ : CD (CD ℝ)) * ⟨⟨c, 0⟩, 0⟩ = _
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [re_mul, im_mul, conj_CD, conjR, re_zero, im_zero, sub_eq_add_neg] <;> simp; ring

/-- **F — the unit content squares to `−1` exactly on the views.** -/
theorem squares_to_minus_one_iff_view (T : Vertex) :
    atView T 1 * atView T 1 = (⟨⟨-1, 0⟩, 0⟩ : CD (CD ℝ)) ↔ T ≠ Vertex.A := by
  constructor
  · intro h hT
    subst hT
    rw [ambient_self_composition] at h
    have := congrArg (fun z : CD (CD ℝ) => z.re.re) h
    norm_num at this
  · intro hT
    rw [view_self_composition T hT]; norm_num

/-! ## §2 — the three views at once -/

/-- The contents `c T` carried on every view at once. -/
noncomputable def ambientCarry (c : Vertex → ℝ) : CD (CD ℝ) := carry (c .D) (c .B) (c .S)

/-- **F — it is the sum of the three single carries.** -/
theorem ambientCarry_eq_sum (c : Vertex → ℝ) :
    ambientCarry c = atView .D (c .D) + atView .B (c .B) + atView .S (c .S) := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp [ambientCarry, atView, carry, pureQ]

/-- **F — two distinct views' carries anticommute**, so their cross-compositions cancel. -/
theorem distinct_views_anticommute (T U : Vertex) (hT : T ≠ Vertex.A) (hU : U ≠ Vertex.A)
    (hTU : T ≠ U) (a b : ℝ) :
    atView T a * atView U b = -(atView U b * atView T a) := by
  cases T <;> cases U <;> first
    | exact absurd rfl hT | exact absurd rfl hU | exact absurd rfl hTU
    | (simp only [atView, carry]; rw [anticommute_iff_perp conjR]; ring)

/-- **F — THE SELF-COMPOSITION OVER THE THREE VIEWS IS MINUS THE SUM OF THEIR SQUARES.** -/
theorem ambient_self_composition_is_the_sum (c : Vertex → ℝ) :
    -(ambientCarry c * ambientCarry c).re.re = ∑ T ∈ views, c T ^ 2 := by
  rw [views_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  show -(pureQ (c .D) (c .S) (c .B) * pureQ (c .D) (c .S) (c .B)).re.re = _
  rw [square_is_minus_the_norm conjR]
  show -(-(c .D * c .D + c .S * c .S + c .B * c .B)) = _
  ring

/-! ## §3 — reading a position -/

/-- **Definition.** `readAt x T` is the coordinate of `x` in the slot that `atView T` occupies: the real
unit's for `A`, and `carry`'s three slots for `D`, `B`, `S`. -/
def readAt (x : CD (CD ℝ)) : Vertex → ℝ
  | .A => x.re.re
  | .D => x.re.im
  | .B => x.im.im
  | .S => x.im.re

/-- **F — `readAt` recovers what `atView` carried.** -/
theorem readAt_atView (T : Vertex) (c : ℝ) : readAt (atView T c) T = c := by
  cases T <;> simp [readAt, atView, carry, pureQ]

/-- **F — at every view, `readAt` recovers what `ambientCarry` carried there.** -/
theorem readAt_ambientCarry (c : Vertex → ℝ) (T : Vertex) (hT : T ≠ Vertex.A) :
    readAt (ambientCarry c) T = c T := by
  cases T with
  | A => exact absurd rfl hT
  | _ => simp [readAt, ambientCarry, carry, pureQ]

/-! ## §4 — capstone -/

/-- **F (capstone) — the views' contents compose on their positions.**
(i) On a view a content self-composes to minus its square, on the ambient's position to plus it; the unit
squares to `−1` exactly on the views.
(ii) `ambientCarry` is the sum of the three single carries; distinct views' carries anticommute; and the
self-composition of `ambientCarry c` is minus the sum of the views' squares. -/
theorem the_views_contents_compose_on_their_positions :
    (∀ T : Vertex, T ≠ Vertex.A → ∀ c : ℝ,
      atView T c * atView T c = (⟨⟨-(c ^ 2), 0⟩, 0⟩ : CD (CD ℝ))) ∧
    (∀ c : ℝ, atView Vertex.A c * atView Vertex.A c = (⟨⟨c ^ 2, 0⟩, 0⟩ : CD (CD ℝ))) ∧
    (∀ T : Vertex, atView T 1 * atView T 1 = (⟨⟨-1, 0⟩, 0⟩ : CD (CD ℝ)) ↔ T ≠ Vertex.A) ∧
    (∀ c : Vertex → ℝ, ambientCarry c = atView .D (c .D) + atView .B (c .B) + atView .S (c .S)) ∧
    (∀ (T U : Vertex), T ≠ Vertex.A → U ≠ Vertex.A → T ≠ U → ∀ a b : ℝ,
      atView T a * atView U b = -(atView U b * atView T a)) ∧
    (∀ c : Vertex → ℝ, -(ambientCarry c * ambientCarry c).re.re = ∑ T ∈ views, c T ^ 2) :=
  ⟨view_self_composition, ambient_self_composition, squares_to_minus_one_iff_view,
   ambientCarry_eq_sum, distinct_views_anticommute, ambient_self_composition_is_the_sum⟩

/-! ## Axiom footprint -/

#print axioms view_self_composition
#print axioms ambient_self_composition
#print axioms squares_to_minus_one_iff_view
#print axioms ambientCarry_eq_sum
#print axioms distinct_views_anticommute
#print axioms ambient_self_composition_is_the_sum
#print axioms readAt_atView
#print axioms readAt_ambientCarry
#print axioms the_views_contents_compose_on_their_positions

end RET.Convergence.TheViewsContentsComposeOnTheirPositions
