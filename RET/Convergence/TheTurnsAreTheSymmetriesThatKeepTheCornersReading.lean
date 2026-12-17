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

None of this is decided over the corners. A leg is its axis scaled by `±2` (`legVec_nsc`), so a corner's
composite is the product of its legs' signs times the axes composed in the order (`cornerComp_eq`). In
every order the signs multiply to the corner's own sign (`signProd_eq`), which is `−8` in the even half and
`8` in the odd (`sg_eq`); the axes composed in an order give `±1`, and reversing the order negates them
(`axesComp_arr`, six products of `i, j, k`).

## §3 — the maps keeping the distances

A map of the subsets keeping their distances (`KeepsDistance`) is a turn or a turn followed by the mirror
(`keeps_distance_iff`): its values at the empty subset and the three singletons are those of such a map
(`the_four_values`), and those four values determine a subset by its distances to them
(`the_four_separate`).

These are proved, not searched. A turn sends each axis to a signed axis (`rotOn_eq`), the vertex part a
permutation (`pr_bijective`), so it acts on the subsets as an exchange with the image of the empty corner
after permuting the vertices (`act_affine`); composing turns composes these actions (`act_comp`). So the
turns and mirrored turns keep distances (`dist_affine`), and a subset is fixed by its distances to a
point and its three neighbours, since a vertex lies in the difference exactly when toggling it brings the
subset closer (`mem_iff_closer`, `separate`). Every arrangement of the vertices is a turn's (`permutation`:
the identity, three quarter turns, two third turns) and every even exchange is a turn (`translation`: the
identity and three half turns), so composing them reaches any prescribed four values, the mirror covering
the odd exchanges (`the_four_values`).

## §4 — the turns keep the reading

A map carries each corner's legs to legs of its image (`imgComp`). It **keeps the reading** when at every
corner and in every order the carried legs compose as the corner's own do (`KeepsTheReading`). Every turn
keeps it (`the_turns_keep_the_reading`); every mirrored turn negates it at every corner and in every order
(`the_mirrored_turns_reverse_it`); so a map keeping the distances keeps the reading exactly when it is a
turn (`keeps_the_reading_iff_turn`). A turn's leg is the turned axis with the corner's own sign
(`imgLeg_act`), and a turn carries the composite of the axes to the composite of the turned axes
(`rot_axesComp`); the mirror negates all three legs and a crossing one (`imgLeg_mirror`, `sg_toggle`). Crossing a face, the step to the corner differing at one vertex,
negates it (`a_crossing_reverses_it`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheCornerClosesOntoTheRealUnit
import RET.Convergence.TheWholeLevelsDoubleCoverTheTurns
import Mathlib

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace RET.Convergence.TheTurnsAreTheSymmetriesThatKeepTheCornersReading

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (HH conj)
open RET.Convergence.ElementaryOperationsAreTheTrinarySubsets (TrinaryVertex)
open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves
  (Sub dist parity mirror null axor mirror_eq_compl)
open RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels
  (mk sAxis axis levelElements act vD vS vB eq_mk mk_ext rotOn turn nsc normOf nsc_injective unitCoeffs
   supportSize mul_mk conj_mk nsc_mk normOf_mk nsc_nsc turn_mk)
open RET.Convergence.TheWholeLevelsDoubleCoverTheTurns
  (comp comp_closed rotOn_comp carries_of_mem rotOn_of turn_eq_of_carries conj_turn_self turn_neg
   nsc_neg normOf_pos mem_levelElements_iff)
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

/-! ### legs are signed axes -/

theorem nsc_mul_nsc (a b : ℤ) (x y : HH) : nsc a x * nsc b y = nsc (a * b) (x * y) := by
  rw [eq_mk x, eq_mk y, nsc_mk, nsc_mk, mul_mk, mul_mk, nsc_mk, mk_ext]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem nsc_neg_left (a : ℤ) (x : HH) : nsc (-a) x = -nsc a x := by
  rw [eq_mk x, nsc_mk, nsc_mk, neg_mk, mk_ext]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **A leg is its axis, scaled by the leg's sign.** -/
theorem legVec_nsc (S : Sub) (v : TrinaryVertex) : legVec S v = nsc (legSign S v) (axis v) := by
  rw [legVec_eq]
  unfold legSign
  split_ifs
  · rw [eq_mk (axis v), add_mk, nsc_mk, mk_ext]; refine ⟨by ring, by ring, by ring, by ring⟩
  · rw [eq_mk (axis v), add_mk, neg_mk, nsc_mk, mk_ext]; refine ⟨by ring, by ring, by ring, by ring⟩

/-- The axes of an order, composed. -/
def axesComp (o : TrinaryVertex × TrinaryVertex × TrinaryVertex) : HH :=
  (axis o.1 * axis o.2.1) * axis o.2.2

/-- The signs of an order's legs, multiplied. -/
def signProd (S : Sub) (o : TrinaryVertex × TrinaryVertex × TrinaryVertex) : ℤ :=
  legSign S o.1 * legSign S o.2.1 * legSign S o.2.2

theorem cornerComp_eq (S : Sub) (o : TrinaryVertex × TrinaryVertex × TrinaryVertex) :
    cornerComp S o = nsc (signProd S o) (axesComp o) := by
  unfold cornerComp axesComp signProd
  rw [legVec_nsc, legVec_nsc, legVec_nsc, nsc_mul_nsc, nsc_mul_nsc]

/-! ### the three axes, composed in an order -/

/-- **The three axes composed in any arrangement give plus or minus the real unit**, and reversing the
arrangement negates it. These are six products of the units `i, j, k`. -/
theorem axesComp_arr : ∀ o ∈ orders,
    (axesComp o = mk 1 0 0 0 ∨ axesComp o = mk (-1) 0 0 0) ∧ axesComp (reverse o) = -axesComp o ∧
      reverse o ∈ orders := by
  decide

/-- The sign of a corner: one leg's sign per vertex. -/
def sg (S : Sub) : ℤ := legSign S vD * legSign S vS * legSign S vB

theorem signProd_eq : ∀ o ∈ orders, ∀ S : Sub, signProd S o = sg S := by
  intro o ho S
  simp only [orders, List.mem_cons, List.not_mem_nil, or_false] at ho
  unfold signProd sg
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> ring

theorem univ_trinary : (Finset.univ : Finset TrinaryVertex) = {vD, vS, vB} := by decide

theorem card_eq (S : Sub) :
    S.card = (if vD ∈ S then 1 else 0) + (if vS ∈ S then 1 else 0) + (if vB ∈ S then 1 else 0) := by
  have h : S = Finset.univ.filter (· ∈ S) := by ext; simp
  conv_lhs => rw [h]
  rw [Finset.card_filter, univ_trinary, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ring

/-- **The sign of a corner is the parity of its size**: `−8` in the even half, `8` in the odd. -/
theorem sg_eq (S : Sub) : sg S = if parity S then 8 else -8 := by
  unfold sg legSign parity
  rw [card_eq]
  by_cases hD : vD ∈ S <;> by_cases hS : vS ∈ S <;> by_cases hB : vB ∈ S <;> simp [hD, hS, hB] <;>
    decide

theorem cornerComp_order {o} (ho : o ∈ orders) (S : Sub) :
    cornerComp S o = nsc (sg S) (axesComp o) := by
  rw [cornerComp_eq, signProd_eq o ho]

/-- **F — THE COMPOSITE BY HALF.** In every order, the composite at a corner is the empty corner's in the
even half and its negative in the odd half. -/
theorem composite_by_half : ∀ o ∈ orders, ∀ S : Sub,
    cornerComp S o = if parity S then -cornerComp ∅ o else cornerComp ∅ o := by
  intro o ho S
  have h0 : parity (∅ : Sub) = false := by decide
  rw [cornerComp_order ho, cornerComp_order ho, sg_eq, sg_eq, h0]
  by_cases hp : parity S = true
  · simp only [hp, if_true, Bool.false_eq_true, if_false]
    rw [← nsc_neg_left]; norm_num
  · simp only [hp, Bool.false_eq_true, if_false]

/-- **F — every corner closes onto the real unit, in every order.** -/
theorem every_corner_closes : ∀ o ∈ orders, ∀ S : Sub,
    Closes (legVec S o.1) (legVec S o.2.1) (legVec S o.2.2) := by
  intro o ho S
  have e : (legVec S o.1 * legVec S o.2.1) * legVec S o.2.2 = cornerComp S o := rfl
  unfold Closes
  rw [e, cornerComp_order ho]
  rcases (axesComp_arr o ho).1 with h | h <;> rw [h, nsc_mk] <;> simp [mk]

/-- **F — reversing the order negates the composite.** -/
theorem reversing_the_order_negates : ∀ o ∈ orders, ∀ S : Sub,
    cornerComp S (reverse o) = -cornerComp S o := by
  intro o ho S
  obtain ⟨-, hrev, hmem⟩ := axesComp_arr o ho
  rw [cornerComp_order hmem, cornerComp_order ho, hrev, ← nsc_neg]

/-- A corner's **reading** in an order: the order itself in the even half, reversed in the odd half. -/
def reading (S : Sub) (o : Order) : HH := if parity S then cornerComp S (reverse o) else cornerComp S o

/-- **F — EVERY CORNER READS ALIKE.** -/
theorem every_corner_reads_alike : ∀ o ∈ orders, ∀ S : Sub, reading S o = reading ∅ o := by
  intro o ho S
  have h0 : parity (∅ : Sub) = false := by decide
  unfold reading
  rw [h0]
  by_cases hp : parity S = true
  · rw [if_pos hp, reversing_the_order_negates o ho, composite_by_half o ho, if_pos hp, neg_neg]
    rfl
  · rw [if_neg hp, composite_by_half o ho, if_neg hp]
    rfl

theorem reading_empty {o} (ho : o ∈ orders) : reading ∅ o = nsc (-8) (axesComp o) := by
  have h0 : parity (∅ : Sub) = false := by decide
  unfold reading
  rw [h0, if_neg (by decide), cornerComp_order ho, sg_eq, h0]
  rfl

/-- **F — over the six orders the readings take two values, each the other's negative, three orders
each.** -/
theorem two_readings :
    (∀ o ∈ orders, reading ∅ o = mk 8 0 0 0 ∨ reading ∅ o = mk (-8) 0 0 0) ∧
    (orders.filter (fun o => reading ∅ o = mk 8 0 0 0)).length = 3 ∧
    (orders.filter (fun o => reading ∅ o = mk (-8) 0 0 0)).length = 3 := by
  refine ⟨fun o ho => ?_, ?_, ?_⟩
  · rw [reading_empty ho]
    rcases (axesComp_arr o ho).1 with h | h <;> rw [h, nsc_mk]
    · right; norm_num
    · left; norm_num
  · rw [List.filter_congr (q := fun o => decide (nsc (-8) (axesComp o) = mk 8 0 0 0))
      (fun o ho => by rw [reading_empty ho])]
    decide
  · rw [List.filter_congr (q := fun o => decide (nsc (-8) (axesComp o) = mk (-8) 0 0 0))
      (fun o ho => by rw [reading_empty ho])]
    decide

/-! ## §3 — the maps keeping the distances -/

/-- A map of the subsets **keeps the distances**. -/
def KeepsDistance (f : Sub → Sub) : Prop := ∀ S T : Sub, dist (f S) (f T) = dist S T

/-- The four points: the empty corner and the three singletons. -/
def s0 : Sub := ∅
def sD : Sub := {vD}
def sS : Sub := {vS}
def sB : Sub := {vB}

/-! ### the three axes -/

theorem trinary_cases (v : TrinaryVertex) : v = vD ∨ v = vS ∨ v = vB := by
  revert v; decide

theorem axis_injective {v w : TrinaryVertex} (h : axis v = axis w) : v = w := by
  revert v w; decide

theorem axis_ne_neg (v w : TrinaryVertex) : axis v ≠ -axis w := by
  revert v w; decide

/-- A signed axis names its vertex and its sign. -/
theorem sAxis_inj {w w' : TrinaryVertex} {b b' : Bool} (h : sAxis w b = sAxis w' b') :
    w = w' ∧ b = b' := by
  cases b <;> cases b' <;> simp only [sAxis, if_true, if_false, Bool.false_eq_true] at h
  · exact ⟨axis_injective h, rfl⟩
  · exact absurd h (axis_ne_neg _ _)
  · exact absurd h.symm (axis_ne_neg _ _)
  · exact ⟨axis_injective (neg_injective h), rfl⟩

/-! ### a turn is a signed permutation of the axes -/

/-- The vertex a turn sends `v`'s axis to, up to sign. -/
def pr (x : HH) (v : TrinaryVertex) : TrinaryVertex :=
  if rotOn x (axis v) = axis vD ∨ rotOn x (axis v) = -axis vD then vD
  else if rotOn x (axis v) = axis vS ∨ rotOn x (axis v) = -axis vS then vS else vB

/-- Whether it lands at the negative end. -/
def ng (x : HH) (v : TrinaryVertex) : Bool := decide (rotOn x (axis v) = -axis (pr x v))

theorem rotOn_signed {x : HH} (hx : x ∈ levelElements) (v : TrinaryVertex) :
    ∃ w : TrinaryVertex, rotOn x (axis v) = axis w ∨ rotOn x (axis v) = -axis w := by
  obtain ⟨w, σ, e⟩ := (carries_of_mem hx).2 v
  refine ⟨w, ?_⟩
  rw [rotOn_of (carries_of_mem hx).1 e]
  cases σ
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **A turn sends each axis to a signed axis**: `pr` names it, `ng` its sign. -/
theorem rotOn_eq {x : HH} (hx : x ∈ levelElements) (v : TrinaryVertex) :
    rotOn x (axis v) = sAxis (pr x v) (ng x v) := by
  have hpr : rotOn x (axis v) = axis (pr x v) ∨ rotOn x (axis v) = -axis (pr x v) := by
    obtain ⟨w, hw⟩ := rotOn_signed hx v
    unfold pr
    split_ifs with h1 h2
    · exact h1
    · exact h2
    · rcases trinary_cases w with rfl | rfl | rfl
      · exact absurd hw h1
      · exact absurd hw h2
      · exact hw
  unfold ng sAxis
  by_cases hn : rotOn x (axis v) = -axis (pr x v)
  · rw [decide_eq_true hn, if_pos rfl]; exact hn
  · rw [decide_eq_false hn]; exact hpr.resolve_right hn

theorem turn_injective {x : HH} (hx : x ≠ 0) {y y' : HH} (h : turn x y = turn x y') : y = y' := by
  have hN := (normOf_pos hx).ne'
  have e := congrArg (fun z => conj x * (z * x)) h
  simp only [conj_turn_self] at e
  exact nsc_injective (mul_ne_zero hN hN) e

theorem rotOn_neg {x : HH} (hx : x ∈ levelElements) (u : TrinaryVertex) :
    rotOn x (-axis u) = -rotOn x (axis u) := by
  have hc := carries_of_mem hx
  apply rotOn_of hc.1
  rw [turn_neg, turn_eq_of_carries hc, nsc_neg]

theorem rotOn_sAxis {x : HH} (hx : x ∈ levelElements) (u : TrinaryVertex) (b : Bool) :
    rotOn x (sAxis u b) = sAxis (pr x u) (xor b (ng x u)) := by
  cases b
  · show rotOn x (axis u) = _
    rw [rotOn_eq hx, Bool.false_xor]
  · show rotOn x (-axis u) = _
    rw [rotOn_neg hx, rotOn_eq hx]
    cases ng x u <;> simp [sAxis]

/-- **The vertex part is a permutation.** -/
theorem pr_injective {x : HH} (hx : x ∈ levelElements) : Function.Injective (pr x) := by
  intro v v' h
  have hc := carries_of_mem hx
  have e1 := rotOn_eq hx v
  have e2 := rotOn_eq hx v'
  rw [h] at e1
  have key : turn x (axis v) = turn x (sAxis v' (xor (ng x v) (ng x v'))) := by
    rw [turn_eq_of_carries hc v, e1]
    cases hb : ng x v <;> cases hb' : ng x v' <;>
      simp only [sAxis, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, if_true,
        if_false, Bool.false_eq_true, turn_neg] <;>
      rw [turn_eq_of_carries hc v', e2, hb'] <;> simp [sAxis, nsc_neg]
  have := turn_injective hc.1 key
  exact (sAxis_inj (b := false) (show sAxis v false = _ from this)).1

theorem pr_bijective {x : HH} (hx : x ∈ levelElements) : Function.Bijective (pr x) :=
  Finite.injective_iff_bijective.mp (pr_injective hx)

/-! ### the action is affine -/

theorem mem_act {x : HH} (hx : x ∈ levelElements) (S : Sub) (w : TrinaryVertex) :
    w ∈ act x S ↔ ∃ v, pr x v = w ∧ (v ∈ S ↔ ng x v = false) := by
  unfold act
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine exists_congr fun v => ?_
  rw [rotOn_eq hx]
  have h1 : sAxis (pr x v) (ng x v) = axis w ↔ pr x v = w ∧ ng x v = false := by
    rw [show axis w = sAxis w false from rfl]
    exact ⟨sAxis_inj, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  have h2 : sAxis (pr x v) (ng x v) = -axis w ↔ pr x v = w ∧ ng x v = true := by
    rw [show -axis w = sAxis w true from rfl]
    exact ⟨sAxis_inj, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  rw [h1, h2]
  cases ng x v <;> simp

/-- **F — A TURN ACTS AFFINELY**: the image of the empty corner, exchanged with the image of the corner
under the vertex permutation. -/
theorem act_affine {x : HH} (hx : x ∈ levelElements) (S : Sub) :
    act x S = symmDiff (act x ∅) (S.image (pr x)) := by
  ext w
  obtain ⟨v0, rfl⟩ := (pr_bijective hx).2 w
  have one : ∀ P : TrinaryVertex → Prop, (∃ v, pr x v = pr x v0 ∧ P v) ↔ P v0 := fun P =>
    ⟨fun ⟨v, hv, hP⟩ => pr_injective hx hv ▸ hP, fun h => ⟨v0, rfl, h⟩⟩
  rw [Finset.mem_symmDiff, mem_act hx, mem_act hx, one, one, Finset.mem_image]
  have himg : (∃ v ∈ S, pr x v = pr x v0) ↔ v0 ∈ S :=
    ⟨fun ⟨v, hv, h⟩ => pr_injective hx h ▸ hv, fun h => ⟨v0, h, rfl⟩⟩
  rw [himg]
  simp only [Finset.notMem_empty, false_iff]
  cases ng x v0 <;> simp

theorem act_singleton {x : HH} (hx : x ∈ levelElements) (v : TrinaryVertex) :
    act x {v} = symmDiff (act x ∅) {pr x v} := by
  rw [act_affine hx, Finset.image_singleton]

/-! ### distances -/

theorem symmDiff_shared_cancel (P A B : Sub) : symmDiff (symmDiff P A) (symmDiff P B) = symmDiff A B := by
  ext w; simp only [Finset.mem_symmDiff]; tauto

theorem dist_affine {P : Sub} {π : TrinaryVertex → TrinaryVertex} (hπ : Function.Injective π)
    (S T : Sub) : dist (symmDiff P (S.image π)) (symmDiff P (T.image π)) = dist S T := by
  unfold RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves.dist
  rw [symmDiff_shared_cancel, ← Finset.image_symmDiff _ _ hπ, Finset.card_image_of_injective _ hπ]

/-- **F — every turn keeps the distances.** -/
theorem the_turns_keep_distance : ∀ x ∈ levelElements, KeepsDistance (act x) := by
  intro x hx S T
  rw [act_affine hx S, act_affine hx T]
  exact dist_affine (pr_injective hx) S T

theorem dist_compl (A B : Sub) : dist Aᶜ Bᶜ = dist A B := by
  unfold RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves.dist; rw [compl_symmDiff_compl]

/-- **F — so does every turn followed by the mirror.** -/
theorem the_mirrored_turns_keep_distance :
    ∀ x ∈ levelElements, KeepsDistance (fun S => mirror (act x S)) := by
  intro x hx S T
  show dist (mirror (act x S)) (mirror (act x T)) = dist S T
  rw [mirror_eq_compl, mirror_eq_compl, dist_compl]
  exact the_turns_keep_distance x hx S T

/-! ### four points separate -/

theorem card_toggle (D : Sub) (u : TrinaryVertex) :
    (symmDiff D {u}).card = if u ∈ D then D.card - 1 else D.card + 1 := by
  split_ifs with hu
  · have : symmDiff D {u} = D.erase u := by
      ext w; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨rfl, h2⟩)
        · exact ⟨h2, h1⟩
        · exact absurd hu h2
      · rintro ⟨h1, h2⟩; exact Or.inl ⟨h2, h1⟩
    rw [this, Finset.card_erase_of_mem hu]
  · have : symmDiff D {u} = insert u D := by
      ext w; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro (⟨h1, -⟩ | ⟨rfl, -⟩)
        · exact Or.inr h1
        · exact Or.inl rfl
      · rintro (rfl | h1)
        · exact Or.inr ⟨rfl, hu⟩
        · exact Or.inl ⟨h1, fun h => hu (h ▸ h1)⟩
    rw [this, Finset.card_insert_of_notMem hu]

/-- A vertex lies in the difference from `P` exactly when toggling it there brings `a` closer. -/
theorem mem_iff_closer (a P : Sub) (u : TrinaryVertex) :
    u ∈ symmDiff a P ↔ dist a (symmDiff P {u}) < dist a P := by
  unfold RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves.dist
  rw [← symmDiff_assoc, card_toggle]
  split_ifs with hu
  · have : 0 < (symmDiff a P).card := Finset.card_pos.mpr ⟨u, hu⟩
    simp only [hu, true_iff]; omega
  · simp only [hu, false_iff]; omega

/-- **F — the distances to `P` and to its three neighbours determine a subset.** -/
theorem separate {P : Sub} {π : TrinaryVertex → TrinaryVertex} (hπ : Function.Surjective π)
    {a b : Sub} (h0 : dist a P = dist b P)
    (h : ∀ v, dist a (symmDiff P {π v}) = dist b (symmDiff P {π v})) : a = b := by
  have hD : symmDiff a P = symmDiff b P := by
    ext u
    obtain ⟨v, rfl⟩ := hπ u
    rw [mem_iff_closer, mem_iff_closer, h0, h]
  rw [← symmDiff_symmDiff_cancel_right P a, hD, symmDiff_symmDiff_cancel_right]

theorem compl_symmDiff_single (P : Sub) (u : TrinaryVertex) :
    (symmDiff P {u})ᶜ = symmDiff Pᶜ {u} := by
  ext w; simp only [Finset.mem_compl, Finset.mem_symmDiff]; tauto

/-- **F — the images of the four points separate the subsets**, for every turn and mirrored turn. -/
theorem the_four_separate : ∀ x ∈ levelElements, ∀ a b : Sub,
    (dist a (act x s0) = dist b (act x s0) ∧ dist a (act x sD) = dist b (act x sD) ∧
      dist a (act x sS) = dist b (act x sS) ∧ dist a (act x sB) = dist b (act x sB) → a = b) ∧
    (dist a (mirror (act x s0)) = dist b (mirror (act x s0)) ∧
      dist a (mirror (act x sD)) = dist b (mirror (act x sD)) ∧
      dist a (mirror (act x sS)) = dist b (mirror (act x sS)) ∧
      dist a (mirror (act x sB)) = dist b (mirror (act x sB)) → a = b) := by
  intro x hx a b
  have e0 : act x s0 = act x ∅ := rfl
  have eD : act x sD = symmDiff (act x ∅) {pr x vD} := act_singleton hx vD
  have eS : act x sS = symmDiff (act x ∅) {pr x vS} := act_singleton hx vS
  have eB : act x sB = symmDiff (act x ∅) {pr x vB} := act_singleton hx vB
  simp only [mirror_eq_compl, e0, eD, eS, eB, compl_symmDiff_single]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    refine separate (pr_bijective hx).2 h0 fun v => ?_
    rcases trinary_cases v with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  · rintro ⟨h0, h1, h2, h3⟩
    refine separate (pr_bijective hx).2 h0 fun v => ?_
    rcases trinary_cases v with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3

/-! ### composing turns composes their actions -/

theorem pr_comp {s t : HH} (hs : s ∈ levelElements) (ht : t ∈ levelElements) (v : TrinaryVertex) :
    pr (comp s t) v = pr s (pr t v) ∧ ng (comp s t) v = xor (ng t v) (ng s (pr t v)) := by
  have e := rotOn_comp hs ht v
  rw [rotOn_eq (comp_closed s hs t ht), rotOn_eq ht, rotOn_sAxis hs] at e
  exact sAxis_inj e

/-- **F — the composite acts as the two actions composed.** -/
theorem act_comp {s t : HH} (hs : s ∈ levelElements) (ht : t ∈ levelElements) (S : Sub) :
    act (comp s t) S = act s (act t S) := by
  have hc := comp_closed s hs t ht
  have one : ∀ {x : HH}, x ∈ levelElements → ∀ (v0 : TrinaryVertex) (P : TrinaryVertex → Prop),
      (∃ v, pr x v = pr x v0 ∧ P v) ↔ P v0 := fun hx v0 P =>
    ⟨fun ⟨v, hv, hP⟩ => pr_injective hx hv ▸ hP, fun h => ⟨v0, rfl, h⟩⟩
  ext w
  obtain ⟨u0, rfl⟩ := (pr_bijective hs).2 w
  obtain ⟨v0, rfl⟩ := (pr_bijective ht).2 u0
  obtain ⟨hp, hn⟩ := pr_comp hs ht v0
  rw [mem_act hc, ← hp, one hc, mem_act hs, hp, one hs, mem_act ht, one ht, hn]
  cases ng t v0 <;> cases ng s (pr t v0) <;> simp

/-! ### the translations and the permutations -/

theorem card_trinary : Fintype.card TrinaryVertex = 3 := by decide

theorem even_subsets : ∀ T : Sub, T.card % 2 = 0 →
    T = ∅ ∨ T = {vS, vB} ∨ T = {vD, vB} ∨ T = {vD, vS} := by
  decide

theorem act_of_id {y : HH} (hy : y ∈ levelElements) (h : ∀ v, pr y v = v) (S : Sub) :
    act y S = symmDiff (act y ∅) S := by
  rw [act_affine hy, show pr y = id from funext h, Finset.image_id]

/-- **F — every even exchange is a turn**: the identity, and the half turns about the three axes. -/
theorem translation (T : Sub) (hT : T.card % 2 = 0) :
    ∃ y ∈ levelElements, ∀ S, act y S = symmDiff T S := by
  have m : ∀ a b c d : ℤ, a ∈ unitCoeffs →
      b ∈ unitCoeffs →
      c ∈ unitCoeffs →
      d ∈ unitCoeffs →
      mk a b c d ≠ 0 → supportSize
        (mk a b c d) ≠ 3 → mk a b c d ∈ levelElements := fun a b c d ha hb hc hd h0 h3 =>
    (mem_levelElements_iff _).mpr ⟨⟨ha, hb, hc, hd⟩, h0, h3⟩
  rcases even_subsets T hT with rfl | rfl | rfl | rfl
  · have hy := m 1 0 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h0 : act (mk 1 0 0 0) ∅ = (∅ : Sub) := by decide
    exact ⟨_, hy, fun S => by rw [act_of_id hy (by decide), h0]⟩
  · have hy := m 0 1 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h0 : act (mk 0 1 0 0) ∅ = ({vS, vB} : Sub) := by decide
    exact ⟨_, hy, fun S => by rw [act_of_id hy (by decide), h0]⟩
  · have hy := m 0 0 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h0 : act (mk 0 0 1 0) ∅ = ({vD, vB} : Sub) := by decide
    exact ⟨_, hy, fun S => by rw [act_of_id hy (by decide), h0]⟩
  · have hy := m 0 0 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h0 : act (mk 0 0 0 1) ∅ = ({vD, vS} : Sub) := by decide
    exact ⟨_, hy, fun S => by rw [act_of_id hy (by decide), h0]⟩

/-- **F — every arrangement of the three vertices is a turn's**: the identity, the quarter turns about
the three axes, and the third turns about the two diagonals. -/
theorem permutation {β γ δ : TrinaryVertex} (h1 : β ≠ γ) (h2 : β ≠ δ) (h3 : γ ≠ δ) :
    ∃ x ∈ levelElements, pr x vD = β ∧ pr x vS = γ ∧ pr x vB = δ := by
  have m : ∀ a b c d : ℤ, a ∈ unitCoeffs →
      b ∈ unitCoeffs →
      c ∈ unitCoeffs →
      d ∈ unitCoeffs →
      mk a b c d ≠ 0 → supportSize
        (mk a b c d) ≠ 3 → mk a b c d ∈ levelElements := fun a b c d ha hb hc hd h0 h3 =>
    (mem_levelElements_iff _).mpr ⟨⟨ha, hb, hc, hd⟩, h0, h3⟩
  rcases trinary_cases β with rfl | rfl | rfl <;> rcases trinary_cases γ with rfl | rfl | rfl <;>
    rcases trinary_cases δ with rfl | rfl | rfl <;>
    first
    | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3
    | exact ⟨mk 1 0 0 0, m _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        by decide, by decide, by decide⟩
    | exact ⟨mk 1 1 0 0, m _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        by decide, by decide, by decide⟩
    | exact ⟨mk 1 0 1 0, m _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        by decide, by decide, by decide⟩
    | exact ⟨mk 1 0 0 1, m _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        by decide, by decide, by decide⟩
    | exact ⟨mk 1 1 1 1, m _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        by decide, by decide, by decide⟩
    | exact ⟨mk 1 (-1) (-1) (-1), m _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), by decide, by decide, by decide⟩

/-! ### the four values -/

theorem one_step {a b : Sub} (h : dist a b = 1) : ∃ β, b = symmDiff a {β} := by
  unfold RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves.dist at h
  obtain ⟨β, hβ⟩ := Finset.card_eq_one.mp h
  exact ⟨β, by rw [← hβ, symmDiff_symmDiff_cancel_left]⟩

theorem ne_of_two {a : Sub} {β γ : TrinaryVertex}
    (h : dist (symmDiff a {β}) (symmDiff a {γ}) = 2) : β ≠ γ := by
  rintro rfl
  unfold RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves.dist at h
  rw [symmDiff_self] at h
  exact absurd h (by decide)

theorem compl_left_symmDiff (X Y : Sub) : symmDiff Xᶜ Y = (symmDiff X Y)ᶜ := by
  ext w; simp only [Finset.mem_compl, Finset.mem_symmDiff]; tauto

/-- **F — the values of a distance-keeping map at the four points are those of a turn or a mirrored
turn.** The three neighbours of the image of the empty corner name an arrangement of the vertices; a
turn realizes the arrangement, and a half turn, or a half turn and the mirror, moves its empty corner's
image into place. -/
theorem the_four_values (a b c d : Sub)
    (h1 : dist a b = 1) (h2 : dist a c = 1) (h3 : dist a d = 1) (h4 : dist b c = 2)
    (h5 : dist b d = 2) (h6 : dist c d = 2) :
    ∃ x ∈ levelElements,
      (act x s0 = a ∧ act x sD = b ∧ act x sS = c ∧ act x sB = d) ∨
      (mirror (act x s0) = a ∧ mirror (act x sD) = b ∧ mirror (act x sS) = c ∧
        mirror (act x sB) = d) := by
  obtain ⟨β, rfl⟩ := one_step h1
  obtain ⟨γ, rfl⟩ := one_step h2
  obtain ⟨δ, rfl⟩ := one_step h3
  obtain ⟨x, hx, hβ, hγ, hδ⟩ := permutation (ne_of_two h4) (ne_of_two h5) (ne_of_two h6)
  have hxS := act_affine hx
  have fin : ∀ f : Sub → Sub, (∀ S, f S = symmDiff a (S.image (pr x))) →
      f s0 = a ∧ f sD = symmDiff a {β} ∧ f sS = symmDiff a {γ} ∧ f sB = symmDiff a {δ} :=
    fun f hf => by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf]; simp [s0]
      · rw [hf, show sD = ({vD} : Sub) from rfl, Finset.image_singleton, hβ]
      · rw [hf, show sS = ({vS} : Sub) from rfl, Finset.image_singleton, hγ]
      · rw [hf, show sB = ({vB} : Sub) from rfl, Finset.image_singleton, hδ]
  by_cases hpar : (symmDiff a (act x ∅)).card % 2 = 0
  · obtain ⟨y, hy, hyS⟩ := translation _ hpar
    refine ⟨comp y x, comp_closed y hy x hx, Or.inl (fin _ fun S => ?_)⟩
    rw [act_comp hy hx, hyS, hxS S, ← symmDiff_assoc, symmDiff_symmDiff_cancel_right]
  · have hpar' : (symmDiff a (act x ∅))ᶜ.card % 2 = 0 := by
      have hle := Finset.card_le_univ (symmDiff a (act x ∅))
      rw [card_trinary] at hle
      rw [Finset.card_compl, card_trinary]
      omega
    obtain ⟨y, hy, hyS⟩ := translation _ hpar'
    refine ⟨comp y x, comp_closed y hy x hx, Or.inr (fin (fun S => mirror (act (comp y x) S)) fun S => ?_)⟩
    show mirror (act (comp y x) S) = _
    rw [act_comp hy hx, hyS, hxS S, mirror_eq_compl, compl_left_symmDiff, compl_compl, ← symmDiff_assoc,
      symmDiff_symmDiff_cancel_right]

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 10000 in
/-- **F — the same, as a search over the forty-eight**, now a consequence of `the_four_values`. -/
theorem the_four_values_search : ∀ a b c d : Sub,
    dist a b = 1 → dist a c = 1 → dist a d = 1 → dist b c = 2 → dist b d = 2 → dist c d = 2 →
    levelElements.any (fun x =>
      decide ((act x s0 = a ∧ act x sD = b ∧ act x sS = c ∧ act x sB = d) ∨
        (mirror (act x s0) = a ∧ mirror (act x sD) = b ∧ mirror (act x sS) = c ∧
          mirror (act x sB) = d))) = true := by
  intro a b c d h1 h2 h3 h4 h5 h6
  obtain ⟨x, hx, h⟩ := the_four_values a b c d h1 h2 h3 h4 h5 h6
  exact List.any_eq_true.mpr ⟨x, hx, decide_eq_true h⟩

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

/-! ### a turn composes the axes it turns as the axes compose -/

theorem turn_mul_turn (x a b : HH) : turn x a * turn x b = nsc (normOf x) (turn x (a * b)) := by
  rw [eq_mk x, eq_mk a, eq_mk b]
  simp only [turn, conj_mk, mul_mk, nsc_mk, normOf_mk, mk_ext]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem turn_real (x : HH) (r : ℤ) : turn x (mk r 0 0 0) = nsc (normOf x) (mk r 0 0 0) := by
  rw [eq_mk x, turn_mk, mul_mk, mul_mk, nsc_mk, normOf_mk, mk_ext]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem nsc_mul_left (n : ℤ) (x y : HH) : nsc n x * y = nsc n (x * y) := by
  rw [eq_mk x, eq_mk y, nsc_mk, mul_mk, mul_mk, nsc_mk, mk_ext]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **A turn carries the composite of three axes to the composite of their turns**, when the axes compose
to a real. -/
theorem rot_axesComp {x : HH} (hx : x ∈ levelElements) (o : TrinaryVertex × TrinaryVertex × TrinaryVertex)
    {r : ℤ} (h : axesComp o = mk r 0 0 0) :
    (rotOn x (axis o.1) * rotOn x (axis o.2.1)) * rotOn x (axis o.2.2) = axesComp o := by
  have hc := carries_of_mem hx
  have hN : normOf x ≠ 0 := (normOf_pos hc.1).ne'
  apply nsc_injective (mul_ne_zero (mul_ne_zero hN hN) hN)
  rw [← nsc_mul_nsc, ← nsc_mul_nsc, ← turn_eq_of_carries hc, ← turn_eq_of_carries hc,
    ← turn_eq_of_carries hc, turn_mul_turn, nsc_mul_left, turn_mul_turn]
  unfold axesComp at h ⊢
  rw [h, turn_real, nsc_nsc, nsc_nsc]

/-! ### the turns keep the reading -/

theorem act_toggle {x : HH} (hx : x ∈ levelElements) (S : Sub) (v : TrinaryVertex) :
    act x (symmDiff S {v}) = symmDiff (act x S) {pr x v} := by
  rw [act_affine hx, act_affine hx S, Finset.image_symmDiff _ _ (pr_injective hx), Finset.image_singleton,
    symmDiff_assoc]

theorem legSign_act {x : HH} (hx : x ∈ levelElements) (S : Sub) (v : TrinaryVertex) :
    legSign (act x S) (pr x v) = if ng x v then -legSign S v else legSign S v := by
  have hm : pr x v ∈ act x S ↔ (v ∈ S ↔ ng x v = false) := by
    rw [mem_act hx]
    exact ⟨fun ⟨w, hw, h⟩ => pr_injective hx hw ▸ h, fun h => ⟨v, rfl, h⟩⟩
  unfold legSign
  by_cases hS : v ∈ S <;> cases hn : ng x v <;> simp_all

theorem axis_pr {x : HH} (hx : x ∈ levelElements) (v : TrinaryVertex) :
    axis (pr x v) = if ng x v then -rotOn x (axis v) else rotOn x (axis v) := by
  rw [rotOn_eq hx]; cases ng x v <;> simp [sAxis]

/-- **A turn's leg is the turned axis, with the corner's own sign.** -/
theorem imgLeg_act {x : HH} (hx : x ∈ levelElements) (S : Sub) (v : TrinaryVertex) :
    imgLeg (act x) S v = nsc (legSign S v) (rotOn x (axis v)) := by
  have e : imgLeg (act x) S v = legVec (act x S) (pr x v) := by
    unfold imgLeg legVec; rw [act_toggle hx]
  rw [e, legVec_nsc, legSign_act hx, axis_pr hx]
  cases ng x v <;> simp [nsc_neg, nsc_neg_left]

theorem legs_act {x : HH} (hx : x ∈ levelElements) (S : Sub) (o : TrinaryVertex × TrinaryVertex × TrinaryVertex)
    (ho : o ∈ orders) :
    (imgLeg (act x) S o.1 * imgLeg (act x) S o.2.1) * imgLeg (act x) S o.2.2 = cornerComp S o := by
  rw [imgLeg_act hx, imgLeg_act hx, imgLeg_act hx, nsc_mul_nsc, nsc_mul_nsc, cornerComp_eq]
  rcases (axesComp_arr o ho).1 with h | h <;> rw [rot_axesComp hx o h] <;> rfl

theorem imgComp_eq (f : Sub → Sub) (S : Sub) (o : TrinaryVertex × TrinaryVertex × TrinaryVertex) :
    imgComp f S o = if parity S then
      (imgLeg f S (reverse o).1 * imgLeg f S (reverse o).2.1) * imgLeg f S (reverse o).2.2
    else (imgLeg f S o.1 * imgLeg f S o.2.1) * imgLeg f S o.2.2 := by
  unfold imgComp; split_ifs <;> rfl

/-- **F — EVERY TURN KEEPS THE READING.** -/
theorem the_turns_keep_the_reading : ∀ x ∈ levelElements, KeepsTheReading (act x) := by
  intro x hx o ho S
  rw [imgComp_eq]
  unfold reading
  split_ifs
  · exact legs_act hx S _ (axesComp_arr o ho).2.2
  · exact legs_act hx S o ho

/-! ### the mirror and a crossing reverse it -/

theorem neg3 (a b c : HH) : (-a * -b) * -c = -((a * b) * c) := by rw [neg_mul_neg, mul_neg]

theorem legSign_compl (X : Sub) (u : TrinaryVertex) : legSign Xᶜ u = -legSign X u := by
  unfold legSign; by_cases h : u ∈ X <;> simp [h]

theorem imgLeg_mirror {x : HH} (hx : x ∈ levelElements) (S : Sub) (v : TrinaryVertex) :
    imgLeg (fun T => mirror (act x T)) S v = -imgLeg (act x) S v := by
  have e1 : imgLeg (fun T => mirror (act x T)) S v = legVec (act x S)ᶜ (pr x v) := by
    unfold imgLeg legVec
    simp only [mirror_eq_compl, act_toggle hx, compl_symmDiff_single]
  have e2 : imgLeg (act x) S v = legVec (act x S) (pr x v) := by
    unfold imgLeg legVec; rw [act_toggle hx]
  rw [e1, e2, legVec_nsc, legVec_nsc, legSign_compl, nsc_neg_left]

/-- **F — EVERY MIRRORED TURN REVERSES IT**, at every corner and in every order. -/
theorem the_mirrored_turns_reverse_it : ∀ x ∈ levelElements, ∀ o ∈ orders, ∀ S : Sub,
    imgComp (fun T => mirror (act x T)) S o = -reading S o := by
  intro x hx o ho S
  rw [← the_turns_keep_the_reading x hx o ho S, imgComp_eq, imgComp_eq]
  simp only [imgLeg_mirror hx, neg3]
  split_ifs <;> rfl

/-- The reading is never its own negative. -/
theorem reading_ne_neg : ∀ o ∈ orders, ∀ S : Sub, reading S o ≠ -reading S o := by
  intro o ho S h
  rw [every_corner_reads_alike o ho S, reading_empty ho] at h
  rcases (axesComp_arr o ho).1 with e | e <;> rw [e, nsc_mk, neg_mk, mk_ext] at h <;> omega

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
  intro S T
  show dist (symmDiff S {v}) (symmDiff T {v}) = dist S T
  rw [symmDiff_comm S, symmDiff_comm T]
  unfold RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves.dist
  rw [symmDiff_shared_cancel]

theorem legSign_toggle (S : Sub) (v w : TrinaryVertex) :
    legSign (symmDiff S {v}) w = if w = v then -legSign S w else legSign S w := by
  unfold legSign
  by_cases hw : w = v
  · subst hw; by_cases h : w ∈ S <;> simp [h, Finset.mem_symmDiff]
  · by_cases h : w ∈ S <;> simp [h, hw, Finset.mem_symmDiff]

theorem sg_toggle (S : Sub) (v : TrinaryVertex) : sg (symmDiff S {v}) = -sg S := by
  unfold sg
  rw [legSign_toggle, legSign_toggle, legSign_toggle]
  rcases trinary_cases v with rfl | rfl | rfl <;> simp only [if_true, if_false, show vS ≠ vD by decide,
    show vB ≠ vD by decide, show vD ≠ vS by decide, show vB ≠ vS by decide, show vD ≠ vB by decide,
    show vS ≠ vB by decide] <;> ring

/-- **F — A CROSSING REVERSES THE READING**, at every corner and in every order. -/
theorem a_crossing_reverses_it : ∀ v : TrinaryVertex, ∀ o ∈ orders, ∀ S : Sub,
    imgComp (crossing v) S o = -reading S o := by
  intro v o ho S
  have hleg : ∀ w, imgLeg (crossing v) S w = legVec (symmDiff S {v}) w := fun w => by
    unfold imgLeg crossing legVec; rw [symmDiff_right_comm]
  have hrev := (axesComp_arr o ho).2.2
  rw [imgComp_eq]
  simp only [hleg]
  unfold reading
  have key : ∀ o' ∈ orders, (legVec (symmDiff S {v}) o'.1 * legVec (symmDiff S {v}) o'.2.1) *
      legVec (symmDiff S {v}) o'.2.2 = -cornerComp S o' := fun o' ho' => by
    show cornerComp (symmDiff S {v}) o' = _
    rw [cornerComp_order ho', cornerComp_order ho', sg_toggle, nsc_neg_left]
  split_ifs
  · exact key _ hrev
  · exact key o ho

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
