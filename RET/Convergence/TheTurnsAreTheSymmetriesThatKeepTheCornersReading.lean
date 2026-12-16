/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheTurnsAreTheSymmetriesThatKeepTheCornersReading — a corner's three legs, composed in any order of the
  trinary, give the same composite at every corner of a half and its negative in the other half; so
  reading the order reversed in the odd half, every corner reads alike; the maps of the subsets keeping
  their distances are exactly the turns and the turns followed by the mirror; the turns keep every
  corner's reading and the mirrored turns reverse it; a crossing reverses it

## §0 — a vertex is named by its relating's two end values

A cell's two end values name a vertex (`vertexOfCell`), inverse to the vertex's profile
(`profile_vertexOfCell`, `vertexOfCell_profile`), so the profile is injective (`profile_injective`) and the
null profile is the ambient's alone (`profile_eq_null_iff`).

## §1 — the corners and their legs

A subset is a corner, its members the vertices at their negative end; its position is the sum, over the
trinary's vertices, of each vertex's axis signed by membership (`pos`). A corner's leg along a vertex is the
step to the corner differing there, the difference of the two positions (`legVec`); it is twice the vertex's
axis, toward the positive end exactly when the corner holds the vertex (`legVec_eq`). An axis has no real
part and its imaginary coordinates mark its vertex's profile (`axis_eq`), so a leg is an edge with
coordinates `±2` times the axis's (`legVec_edge`); distinct vertices' axes are orthogonal
(`axc_orthogonal`) and each has unit length (`axc_unit`). Composing a corner's three legs in an order gives
its composite (`cornerComp`). The orders are a list of six with three distinct entries each and no repeat
(`orders_are_the_arrangements`).

## §2 — one reading in both halves

For every order in `orders` the composite is the same at every even corner and its negative at every
odd one (`composite_by_half`), and it closes onto the real unit (`every_corner_closes`). Reversing the
order negates it (`reversing_the_order_negates`). So reading the order reversed in the odd half, every
corner reads alike (`every_corner_reads_alike`). Over the six orders the readings take two values,
`±8` times the real unit, three orders each (`two_readings`).

## §3 — the maps keeping the distances

A map of the subsets keeping their distances (`KeepsDistance`) is a turn or a turn followed by the mirror
(`keeps_distance_iff`): its values at the empty subset and the three singletons are those of such a map
(`the_four_values`), and those four values determine a subset by its distances to them
(`the_four_separate`).

## §4 — the turns keep the reading

A map carries each corner's legs to legs of its image (`imgComp`). It **keeps the reading** when at every
corner and in every order the carried legs compose as the corner's own do (`KeepsTheReading`). Every turn
keeps it (`the_turns_keep_the_reading`); every mirrored turn negates it at every corner and in every order
(`the_mirrored_turns_reverse_it`); so a map keeping the distances keeps the reading exactly when it is a
turn (`keeps_the_reading_iff_turn`). Crossing a face, the step to the corner differing at one vertex,
negates it (`a_crossing_reverses_it`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheCornerClosesOntoTheRealUnit
import Mathlib

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace RET.Convergence.TheTurnsAreTheSymmetriesThatKeepTheCornersReading

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (HH)
open RET.Convergence.ElementaryOperationsAreTheTrinarySubsets (TrinaryVertex)
open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves (Sub dist parity mirror null axor)
open RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels
  (mk sAxis axis levelElements act vD vS vB eq_mk mk_ext)
open RET.Convergence.TheCornerClosesOntoTheRealUnit (Closes)

/-! ## §0 — a vertex is named by its relating's two end values -/

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Neuro.DualScopeIsTheRegisterExchange (profile)

/-- The vertex a cell names: the vertex whose relating has the cell's two end values. -/
def vertexOfCell : Bool × Bool → Vertex
  | (false, false) => Vertex.A
  | (false, true) => Vertex.D
  | (true, true) => Vertex.B
  | (true, false) => Vertex.S

/-- **F — a cell's vertex has the cell as its profile.** -/
theorem profile_vertexOfCell : ∀ c : Bool × Bool, profile (vertexOfCell c) = c := by
  rintro ⟨_ | _, _ | _⟩ <;> rfl

/-- **F — a vertex is the vertex of its profile.** -/
theorem vertexOfCell_profile : ∀ v : Vertex, vertexOfCell (profile v) = v := by
  intro v; cases v <;> rfl

theorem profile_injective : Function.Injective profile := fun v w h => by
  rw [← vertexOfCell_profile v, h, vertexOfCell_profile]

/-- **F — the null profile is the ambient's alone.** -/
theorem profile_eq_null_iff (v : Vertex) : profile v = null ↔ v = Vertex.A :=
  ⟨fun h => by rw [← vertexOfCell_profile v, h]; rfl, fun h => by rw [h]; rfl⟩


/-! ## §1 — the corners and their legs -/

/-- The **position** of a corner: the signed axes of the trinary's vertices, each at its negative end when
the corner relates it. -/
def pos (S : Sub) : HH := ∑ v : TrinaryVertex, sAxis v (decide (v ∈ S))

/-- A corner's **leg** along a vertex: from it to the corner differing at that vertex. -/
def legVec (S : Sub) (v : TrinaryVertex) : HH := pos (symmDiff S {v}) - pos S

/-- **F — A LEG IS TWICE ITS VERTEX'S AXIS**, toward the positive end when the corner relates the vertex and
toward the negative end when it does not. -/
theorem legVec_eq (S : Sub) (v : TrinaryVertex) :
    legVec S v = if v ∈ S then axis v + axis v else -(axis v + axis v) := by
  unfold legVec pos
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single v]
  · by_cases hv : v ∈ S
    · have h1 : (v ∈ symmDiff S {v}) = False := by
        simp [Finset.mem_symmDiff, hv]
      simp only [sAxis, h1, hv, decide_false, decide_true, if_true, Bool.false_eq_true, if_false]
      exact sub_neg_eq_add _ _
    · have h1 : (v ∈ symmDiff S {v}) = True := by
        simp [Finset.mem_symmDiff, hv]
      simp only [sAxis, h1, hv, decide_false, decide_true, if_true, Bool.false_eq_true, if_false]
      rw [neg_add, sub_eq_add_neg]
  · intro w _ hw
    have : (w ∈ symmDiff S {v}) ↔ (w ∈ S) := by
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, hw, false_and, or_false, not_false_eq_true,
        and_true]
    simp only [this, sub_self]
  · intro h; exact absurd (Finset.mem_univ v) h

/-- An axis's coordinate at an imaginary address: one where the vertex's profile is that address. -/
def axc (v : TrinaryVertex) (r : Bool × Bool) : ℤ :=
  if RET.Neuro.DualScopeIsTheRegisterExchange.profile v.val = r then 1 else 0

theorem profile_ne_null (v : TrinaryVertex) : profile v.val ≠ (false, false) := fun h =>
  v.property ((profile_eq_null_iff v.val).mp h)

/-- **F — an axis has no real part, and its imaginary coordinates mark its profile.** -/
theorem axis_eq (v : TrinaryVertex) :
    axis v = mk 0 (axc v (false, true)) (axc v (true, false)) (axc v (true, true)) := by
  have h0 := RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels.coef_addrOf
    (RET.Neuro.DualScopeIsTheRegisterExchange.profile v.val)
  rw [eq_mk (axis v)]
  unfold axc
  have e : ∀ r : Bool × Bool,
      RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels.coef (axis v) r =
        if RET.Neuro.DualScopeIsTheRegisterExchange.profile v.val = r then 1 else 0 := h0
  have e0 := e (false, false)
  rw [if_neg (profile_ne_null v)] at e0
  exact (mk_ext _ _ _ _ _ _ _ _).mpr ⟨e0, e (false, true), e (true, false), e (true, true)⟩

theorem add_mk (a b c d a' b' c' d' : ℤ) :
    mk a b c d + mk a' b' c' d' = mk (a + a') (b + b') (c + c') (d + d') := rfl

theorem neg_mk (a b c d : ℤ) : -mk a b c d = mk (-a) (-b) (-c) (-d) := rfl

/-- A leg's sign: toward the positive end when the corner relates the vertex. -/
def legSign (S : Sub) (v : TrinaryVertex) : ℤ := if v ∈ S then 2 else -2

/-- **F — A LEG IS AN EDGE**: no real part, its imaginary coordinates its axis's at twice the sign. -/
theorem legVec_edge (S : Sub) (v : TrinaryVertex) :
    legVec S v = RET.Convergence.TheCornerClosesOntoTheRealUnit.edge
      (legSign S v * axc v (false, true)) (legSign S v * axc v (true, false))
      (legSign S v * axc v (true, true)) := by
  rw [legVec_eq, axis_eq]
  unfold legSign RET.Convergence.TheCornerClosesOntoTheRealUnit.edge
  by_cases hv : v ∈ S
  · rw [if_pos hv, if_pos hv, add_mk]
    exact (mk_ext _ _ _ _ _ _ _ _).mpr ⟨by ring, by ring, by ring, by ring⟩
  · rw [if_neg hv, if_neg hv, add_mk, neg_mk]
    exact (mk_ext _ _ _ _ _ _ _ _).mpr ⟨by ring, by ring, by ring, by ring⟩

/-- **F — distinct vertices' axes are orthogonal.** -/
theorem axc_orthogonal {e f : TrinaryVertex} (h : e ≠ f) :
    axc e (false, true) * axc f (false, true) + axc e (true, false) * axc f (true, false) +
      axc e (true, true) * axc f (true, true) = 0 := by
  have hp : RET.Neuro.DualScopeIsTheRegisterExchange.profile e.val ≠
      RET.Neuro.DualScopeIsTheRegisterExchange.profile f.val := fun hpf =>
    h (Subtype.ext (profile_injective hpf))
  unfold axc
  split_ifs <;> simp_all

/-- **F — an axis has unit length.** -/
theorem axc_unit (v : TrinaryVertex) :
    axc v (false, true) ^ 2 + axc v (true, false) ^ 2 + axc v (true, true) ^ 2 = 1 := by
  have hn := profile_ne_null v
  unfold axc
  generalize RET.Neuro.DualScopeIsTheRegisterExchange.profile v.val = p at *
  obtain ⟨_ | _, _ | _⟩ := p <;> simp_all

/-- An **order** of the trinary: three vertices. -/
abbrev Order : Type := TrinaryVertex × TrinaryVertex × TrinaryVertex

/-- The orders of the trinary: the arrangements of its three vertices. -/
def orders : List Order :=
  [(vD, vS, vB), (vD, vB, vS), (vS, vD, vB), (vS, vB, vD), (vB, vD, vS), (vB, vS, vD)]

/-- **F — the orders are the six arrangements**: each has three distinct entries, and there are six. -/
theorem orders_are_the_arrangements :
    (∀ o ∈ orders, o.1 ≠ o.2.1 ∧ o.1 ≠ o.2.2 ∧ o.2.1 ≠ o.2.2) ∧ orders.Nodup ∧ orders.length = 6 := by
  refine ⟨by decide, by decide, rfl⟩

/-- The order reversed. -/
def reverse (o : Order) : Order := (o.2.2, o.2.1, o.1)

/-- A corner's **composite** in an order: its three legs composed in that order. -/
def cornerComp (S : Sub) (o : Order) : HH := (legVec S o.1 * legVec S o.2.1) * legVec S o.2.2

/-! ## §2 — one reading in both halves -/

/-- **F — THE COMPOSITE BY HALF.** In every order, the composite at a corner is the empty corner's in the
even half and its negative in the odd half. -/
theorem composite_by_half : ∀ o ∈ orders, ∀ S : Sub,
    cornerComp S o = if parity S then -cornerComp ∅ o else cornerComp ∅ o := by
  decide +kernel

/-- **F — every corner closes onto the real unit, in every order.** -/
theorem every_corner_closes : ∀ o ∈ orders, ∀ S : Sub,
    Closes (legVec S o.1) (legVec S o.2.1) (legVec S o.2.2) := by
  unfold Closes; decide +kernel

/-- **F — reversing the order negates the composite.** -/
theorem reversing_the_order_negates : ∀ o ∈ orders, ∀ S : Sub,
    cornerComp S (reverse o) = -cornerComp S o := by
  decide +kernel

/-- A corner's **reading** in an order: the order itself in the even half, reversed in the odd half. -/
def reading (S : Sub) (o : Order) : HH := if parity S then cornerComp S (reverse o) else cornerComp S o

/-- **F — EVERY CORNER READS ALIKE.** -/
theorem every_corner_reads_alike : ∀ o ∈ orders, ∀ S : Sub, reading S o = reading ∅ o := by
  decide +kernel

/-- **F — over the six orders the readings take two values, each the other's negative, three orders
each.** -/
theorem two_readings :
    (∀ o ∈ orders, reading ∅ o = mk 8 0 0 0 ∨ reading ∅ o = mk (-8) 0 0 0) ∧
    (orders.filter (fun o => reading ∅ o = mk 8 0 0 0)).length = 3 ∧
    (orders.filter (fun o => reading ∅ o = mk (-8) 0 0 0)).length = 3 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## §3 — the maps keeping the distances -/

/-- A map of the subsets **keeps the distances**. -/
def KeepsDistance (f : Sub → Sub) : Prop := ∀ S T : Sub, dist (f S) (f T) = dist S T

/-- The four points: the empty corner and the three singletons. -/
def s0 : Sub := ∅
def sD : Sub := {vD}
def sS : Sub := {vS}
def sB : Sub := {vB}

/-- **F — every turn keeps the distances.** -/
theorem the_turns_keep_distance : ∀ x ∈ levelElements, KeepsDistance (act x) := by
  unfold KeepsDistance; decide +kernel

/-- **F — so does every turn followed by the mirror.** -/
theorem the_mirrored_turns_keep_distance :
    ∀ x ∈ levelElements, KeepsDistance (fun S => mirror (act x S)) := by
  unfold KeepsDistance; decide +kernel

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 10000 in
/-- **F — the values of a distance-keeping map at the four points are those of a turn or a mirrored
turn.** Decided over the possible values: the image of the empty corner, and three corners at distance
one from it and two from each other. -/
theorem the_four_values_search : ∀ a b c d : Sub,
    dist a b = 1 → dist a c = 1 → dist a d = 1 → dist b c = 2 → dist b d = 2 → dist c d = 2 →
    levelElements.any (fun x =>
      decide ((act x s0 = a ∧ act x sD = b ∧ act x sS = c ∧ act x sB = d) ∨
        (mirror (act x s0) = a ∧ mirror (act x sD) = b ∧ mirror (act x sS) = c ∧
          mirror (act x sB) = d))) = true := by
  decide +kernel

theorem the_four_values (a b c d : Sub)
    (h1 : dist a b = 1) (h2 : dist a c = 1) (h3 : dist a d = 1) (h4 : dist b c = 2)
    (h5 : dist b d = 2) (h6 : dist c d = 2) :
    ∃ x ∈ levelElements,
      (act x s0 = a ∧ act x sD = b ∧ act x sS = c ∧ act x sB = d) ∨
      (mirror (act x s0) = a ∧ mirror (act x sD) = b ∧ mirror (act x sS) = c ∧
        mirror (act x sB) = d) := by
  obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp (the_four_values_search a b c d h1 h2 h3 h4 h5 h6)
  exact ⟨x, hx, of_decide_eq_true hp⟩

/-- **F — the images of the four points separate the subsets**, for every turn and mirrored turn. -/
theorem the_four_separate : ∀ x ∈ levelElements, ∀ a b : Sub,
    (dist a (act x s0) = dist b (act x s0) ∧ dist a (act x sD) = dist b (act x sD) ∧
      dist a (act x sS) = dist b (act x sS) ∧ dist a (act x sB) = dist b (act x sB) → a = b) ∧
    (dist a (mirror (act x s0)) = dist b (mirror (act x s0)) ∧
      dist a (mirror (act x sD)) = dist b (mirror (act x sD)) ∧
      dist a (mirror (act x sS)) = dist b (mirror (act x sS)) ∧
      dist a (mirror (act x sB)) = dist b (mirror (act x sB)) → a = b) := by
  decide +kernel

theorem four_distances : dist s0 sD = 1 ∧ dist s0 sS = 1 ∧ dist s0 sB = 1 ∧ dist sD sS = 2 ∧
    dist sD sB = 2 ∧ dist sS sB = 2 := by decide

/-- Two distance-keeping maps agreeing at the four points, the second separating by its images there,
agree everywhere. -/
theorem agree_of_four (f g : Sub → Sub) (hf : KeepsDistance f) (hg : KeepsDistance g)
    (hsep : ∀ a b : Sub, dist a (g s0) = dist b (g s0) ∧ dist a (g sD) = dist b (g sD) ∧
      dist a (g sS) = dist b (g sS) ∧ dist a (g sB) = dist b (g sB) → a = b)
    (h0 : g s0 = f s0) (h1 : g sD = f sD) (h2 : g sS = f sS) (h3 : g sB = f sB) : f = g := by
  funext S
  apply hsep
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hg, h0, hf]
  · rw [hg, h1, hf]
  · rw [hg, h2, hf]
  · rw [hg, h3, hf]

/-- **F — THE MAPS KEEPING THE DISTANCES ARE THE TURNS AND THE MIRRORED TURNS.** -/
theorem keeps_distance_iff (f : Sub → Sub) :
    KeepsDistance f ↔ ∃ x ∈ levelElements, f = act x ∨ f = fun S => mirror (act x S) := by
  constructor
  · intro hf
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := four_distances
    obtain ⟨x, hx, h | h⟩ := the_four_values (f s0) (f sD) (f sS) (f sB)
      (by rw [hf]; exact d1) (by rw [hf]; exact d2) (by rw [hf]; exact d3)
      (by rw [hf]; exact d4) (by rw [hf]; exact d5) (by rw [hf]; exact d6)
    · exact ⟨x, hx, Or.inl (agree_of_four f (act x) hf (the_turns_keep_distance x hx)
        (fun a b hab => (the_four_separate x hx a b).1 hab) h.1 h.2.1 h.2.2.1 h.2.2.2)⟩
    · exact ⟨x, hx, Or.inr (agree_of_four f _ hf (the_mirrored_turns_keep_distance x hx)
        (fun a b hab => (the_four_separate x hx a b).2 hab) h.1 h.2.1 h.2.2.1 h.2.2.2)⟩
  · rintro ⟨x, hx, rfl | rfl⟩
    · exact the_turns_keep_distance x hx
    · exact the_mirrored_turns_keep_distance x hx

/-! ## §4 — the turns keep the reading -/

/-- The legs a map carries a corner's legs to: from the image of the corner to the image of each
neighbour. -/
def imgLeg (f : Sub → Sub) (S : Sub) (v : TrinaryVertex) : HH := pos (f (symmDiff S {v})) - pos (f S)

/-- The carried legs composed in the corner's reading order. -/
def imgComp (f : Sub → Sub) (S : Sub) (o : Order) : HH :=
  let o' := if parity S then reverse o else o
  (imgLeg f S o'.1 * imgLeg f S o'.2.1) * imgLeg f S o'.2.2

/-- A map **keeps the reading**: at every corner and in every order, the carried legs compose as the
corner's own. -/
def KeepsTheReading (f : Sub → Sub) : Prop := ∀ o ∈ orders, ∀ S : Sub, imgComp f S o = reading S o

/-- **F — the identity keeps the reading.** -/
theorem the_identity_keeps_it : KeepsTheReading id := by
  intro o _ S
  unfold imgComp reading cornerComp imgLeg legVec
  cases parity S <;> rfl

/-- **F — EVERY TURN KEEPS THE READING.** -/
theorem the_turns_keep_the_reading : ∀ x ∈ levelElements, KeepsTheReading (act x) := by
  unfold KeepsTheReading; decide +kernel

/-- **F — EVERY MIRRORED TURN REVERSES IT**, at every corner and in every order. -/
theorem the_mirrored_turns_reverse_it : ∀ x ∈ levelElements, ∀ o ∈ orders, ∀ S : Sub,
    imgComp (fun T => mirror (act x T)) S o = -reading S o := by
  decide +kernel

theorem reading_ne_neg : ∀ o ∈ orders, ∀ S : Sub, reading S o ≠ -reading S o := by
  decide +kernel

/-- **F — A MAP KEEPING THE DISTANCES KEEPS THE READING EXACTLY WHEN IT IS A TURN.** -/
theorem keeps_the_reading_iff_turn (f : Sub → Sub) (hf : KeepsDistance f) :
    KeepsTheReading f ↔ ∃ x ∈ levelElements, f = act x := by
  constructor
  · intro hk
    obtain ⟨x, hx, h | h⟩ := (keeps_distance_iff f).mp hf
    · exact ⟨x, hx, h⟩
    · exfalso
      have e1 := hk (vD, vS, vB) (by decide) ∅
      have e2 := the_mirrored_turns_reverse_it x hx (vD, vS, vB) (by decide) ∅
      rw [← h] at e2
      rw [e1] at e2
      exact reading_ne_neg (vD, vS, vB) (by decide) ∅ e2
  · rintro ⟨x, hx, rfl⟩
    exact the_turns_keep_the_reading x hx

/-- The **crossing** at a vertex: the step to the corner differing there. -/
def crossing (v : TrinaryVertex) (S : Sub) : Sub := symmDiff S {v}

/-- **F — a crossing keeps the distances.** -/
theorem a_crossing_keeps_distance (v : TrinaryVertex) : KeepsDistance (crossing v) := by
  unfold KeepsDistance crossing; revert v; decide

/-- **F — A CROSSING REVERSES THE READING**, at every corner and in every order. -/
theorem a_crossing_reverses_it : ∀ v : TrinaryVertex, ∀ o ∈ orders, ∀ S : Sub,
    imgComp (crossing v) S o = -reading S o := by
  decide +kernel

/-- **F — so a crossing is a mirrored turn and not a turn.** -/
theorem a_crossing_is_a_mirrored_turn (v : TrinaryVertex) :
    (∃ x ∈ levelElements, crossing v = fun S => mirror (act x S)) ∧
    ¬ ∃ x ∈ levelElements, crossing v = act x := by
  constructor
  · obtain ⟨x, hx, h | h⟩ := (keeps_distance_iff (crossing v)).mp (a_crossing_keeps_distance v)
    · exfalso
      have e1 := a_crossing_reverses_it v (vD, vS, vB) (by decide) ∅
      have e2 := the_turns_keep_the_reading x hx (vD, vS, vB) (by decide) ∅
      rw [← h, e1] at e2
      exact reading_ne_neg (vD, vS, vB) (by decide) ∅ e2.symm
    · exact ⟨x, hx, h⟩
  · rintro ⟨x, hx, h⟩
    have e1 := a_crossing_reverses_it v (vD, vS, vB) (by decide) ∅
    have e2 := the_turns_keep_the_reading x hx (vD, vS, vB) (by decide) ∅
    rw [← h, e1] at e2
    exact reading_ne_neg (vD, vS, vB) (by decide) ∅ e2.symm

/-! ## §5 — capstone -/

/-- **F (capstone) — the turns are the symmetries that keep the corners' reading.**

(i) In every order of the trinary a corner's legs compose to the empty corner's composite in the even half
and its negative in the odd half; every corner closes onto the real unit; reversing the order negates;
so reading the order reversed in the odd half, every corner reads alike, and over the six orders the
readings are two, each the other's negative.
(ii) The maps of the subsets keeping their distances are exactly the turns and the turns followed by the
mirror.
(iii) The turns keep every corner's reading, the mirrored turns reverse it, so a distance-keeping map keeps
the reading exactly when it is a turn; a crossing reverses it and is a mirrored turn. -/
theorem the_turns_are_the_symmetries_that_keep_the_corners_reading :
    (∀ o ∈ orders, ∀ S : Sub,
      cornerComp S o = if parity S then -cornerComp ∅ o else cornerComp ∅ o) ∧
    (∀ o ∈ orders, ∀ S : Sub, cornerComp S (reverse o) = -cornerComp S o) ∧
    (∀ o ∈ orders, ∀ S : Sub, reading S o = reading ∅ o) ∧
    (∀ f : Sub → Sub, KeepsDistance f ↔
      ∃ x ∈ levelElements, f = act x ∨ f = fun S => mirror (act x S)) ∧
    (∀ f : Sub → Sub, KeepsDistance f → (KeepsTheReading f ↔ ∃ x ∈ levelElements, f = act x)) ∧
    (∀ v : TrinaryVertex, ∀ o ∈ orders, ∀ S : Sub, imgComp (crossing v) S o = -reading S o) :=
  ⟨composite_by_half, reversing_the_order_negates, every_corner_reads_alike, keeps_distance_iff,
   keeps_the_reading_iff_turn, a_crossing_reverses_it⟩

/-! ## Axiom footprint -/

#print axioms composite_by_half
#print axioms every_corner_closes
#print axioms reversing_the_order_negates
#print axioms every_corner_reads_alike
#print axioms two_readings
#print axioms the_turns_keep_distance
#print axioms the_four_values
#print axioms the_four_separate
#print axioms keeps_distance_iff
#print axioms the_turns_keep_the_reading
#print axioms the_mirrored_turns_reverse_it
#print axioms keeps_the_reading_iff_turn
#print axioms a_crossing_reverses_it
#print axioms a_crossing_is_a_mirrored_turn
#print axioms the_turns_are_the_symmetries_that_keep_the_corners_reading

end RET.Convergence.TheTurnsAreTheSymmetriesThatKeepTheCornersReading
