/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheEdgeCyclesCloseOrEndOnTheBoundary — a flag of a cell is a corner, a leg of it and a face holding the
  leg; within the cell two involutions exchange the face and the leg; across a glued face the corners
  correspond by a mirrored turn carrying the face onto the face across, and the flags follow; that
  gluing of flags is an involution, fixing exactly the flags on boundary faces and commuting with the
  exchange of legs within a face; so the cycles of flags around an edge, alternating the exchange of
  faces and the gluing, hold two boundary flags or none

## §1 — the flags of a cell

**The third vertex is the composite of the other two.** The trinary's vertices carry the three non-null
depth-2 addresses, and composing addresses is the bitwise exchange (`axor`): two addresses compose to the
null one exactly when they are equal (`axor_eq_null_iff`), and two distinct non-null addresses span all
four, so a non-null address other than both is their composite (`axor_span`). The third of two vertices is
the vertex at the composite of their addresses (`third`, `third_is_the_composite`), and of one vertex with
itself is that vertex (`third_self`). For distinct vertices it is neither and is the only such
(`third_spec`); it is symmetric (`third_comm'`), and the third of a vertex and the third is the other
(`third_third_right`, `third_third_left`).

A **flag** is a corner `S`, a vertex `e` of the trinary and a different vertex `n`: the leg from `S` to the
corner differing at `e`, in the face of `S` whose crossing is at `n` (`Flag`, `flagFace`). The leg lies in
that face (`the_leg_lies_in_its_face`). There are `8 · 6` flags (`card_flag`). Exchanging the face about
the leg (`sEdge`) and the leg within the face (`sFace`) are involutions with no fixed flag, from the
third's laws (`sEdge_involutive`, `sEdge_no_fixed`, `sFace_involutive`, `sFace_no_fixed`).

## §2 — the corner correspondence across a face

The correspondence a mesh gluing carries across a face is a mirrored turn (`cmap`); by
`TheTurnsAreTheSymmetriesThatKeepTheCornersReading` the mirrored turns are the distance-keeping maps that
are not turns, and each reverses every corner's reading. A crossing is one: the mirror after the turn by
its own axis (`a_crossing_is_the_mirror_after_its_axis`). A mirrored turn carrying one face's corners into another's
carries the corners off the first face off the second (`carries_off_the_face`). Adjacent corners differ
at one vertex (`diffAt`, `adjacent_is_one_crossing`); a leg off a face differs at the face's crossing
vertex (`off_the_face_is_its_vertex`), a leg within it at another (`within_the_face_is_not`).

## §3 — the gluing of flags

A **mesh gluing** (`MeshGluing`) is a gluing of the cells' faces with, for each glued face, a mirrored turn
carrying the face's corners onto the face across, the face across carrying them back. The flags follow
(`glueFlag`): the corner goes to its correspondent, the leg to the leg between the correspondents, the face
to the face across. The flag gluing is an involution (`glueFlag_involutive`), fixes exactly the flags on
boundary faces (`glueFlag_fixed_iff`), and commutes with the exchange of legs within a face
(`glueFlag_sFace`).

## §4 — the edge cycles

The **edge cycle** of a flag is what the exchange of faces and the gluing reach from it (`edgeCycle`). Each
holds two boundary flags or none (`two_boundary_flags_or_none`), and each boundary flag has exactly one
other in its cycle (`each_boundary_flag_has_one_partner`). An edge cycle holds an even number of flags
(`edgeCycle_even`); its **valence** is half that number (`valence`).

## §5 — the regular block

Eight cells, one per octant, each glued across the faces at the shared corner by the crossing there,
frame the crossing's own axis (`regular`). At the shared corner every flag's passage — the exchange of faces
and then the gluing — returns after four steps and not after two (`regular_passage_has_period_four`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheTurnsAreTheSymmetriesThatKeepTheCornersReading
import RET.Convergence.EveryChordHasTwoBoundaryFacesOrNone
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (HH)
open RET.Convergence.ElementaryOperationsAreTheTrinarySubsets (TrinaryVertex)
open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves
  (Sub Face dist mirror onFace opposite)
open RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels
  (mk axis levelElements act vD vS vB)
open RET.Convergence.TheTurnsAreTheSymmetriesThatKeepTheCornersReading
  (crossing the_mirrored_turns_keep_distance)
open RET.Convergence.TheChordsCloseOrEndOnTheBoundaryInPairs
  (Gluing even_card_of_fixedPointFree card_mod_two_eq_fixed)
open RET.Convergence.EveryChordHasTwoBoundaryFacesOrNone (at_most_two_fixed_faces)
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Neuro.DualScopeIsTheRegisterExchange (profile)
open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves (axor null)
open RET.Convergence.TheTurnsAreTheSymmetriesThatKeepTheCornersReading
  (vertexOfCell profile_vertexOfCell vertexOfCell_profile profile_injective profile_eq_null_iff)

/-! ## §1 — the flags of a cell -/

/-! ### the third vertex is the composite of the other two

A vertex is named by its relating's two end values, its profile; reading a cell's two end values back
gives the vertex whose relating has them (`vertexOfCell`, inverse to `profile`). The trinary's three
vertices carry the three non-null depth-2 addresses, and composing addresses is the bitwise exchange. Two
distinct non-null addresses span all four, so the one non-null address other than both is their
composite (`axor_span`). The third vertex is the vertex at that composite (`third`,
`third_is_the_composite`). -/

theorem xor_eq_false_iff (a c : Bool) : xor a c = false ↔ a = c := by cases a <;> cases c <;> simp

theorem xor_eq_left_iff (a c : Bool) : xor a c = a ↔ c = false := by cases a <;> cases c <;> simp

theorem xor_eq_right_iff (a c : Bool) : xor a c = c ↔ a = false := by cases a <;> cases c <;> simp

/-- **F — two addresses compose to the null one exactly when they are equal.** -/
theorem axor_eq_null_iff (p q : Bool × Bool) : axor p q = null ↔ p = q := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
  simp only [axor, null, Prod.mk.injEq, xor_eq_false_iff]

/-- **F — composing with an address leaves another in place exactly when the first is null.** -/
theorem axor_eq_left_iff (p q : Bool × Bool) : axor p q = p ↔ q = null := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
  simp only [axor, null, Prod.mk.injEq, xor_eq_left_iff]

theorem axor_eq_right_iff (p q : Bool × Bool) : axor p q = q ↔ p = null := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
  simp only [axor, null, Prod.mk.injEq, xor_eq_right_iff]

/-- **F — TWO DISTINCT NON-NULL ADDRESSES SPAN ALL FOUR**, so a non-null address other than both is
their composite. -/
theorem axor_span {p q w : Bool × Bool} (hp : p ≠ null) (hq : q ≠ null) (hpq : p ≠ q)
    (hw : w ≠ null) (hwp : w ≠ p) (hwq : w ≠ q) : w = axor p q := by
  have h1 : null ∉ ({p, q, axor p q} : Finset (Bool × Bool)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hp, Ne.symm hq, fun h => hpq ((axor_eq_null_iff p q).mp h.symm)⟩
  have h2 : p ∉ ({q, axor p q} : Finset (Bool × Bool)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hpq, fun h => hq ((axor_eq_left_iff p q).mp h.symm)⟩
  have h3 : q ≠ axor p q := fun h => hp ((axor_eq_right_iff p q).mp h.symm)
  have hcard : ({null, p, q, axor p q} : Finset (Bool × Bool)).card = Fintype.card (Bool × Bool) := by
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_pair h3,
      Fintype.card_prod, Fintype.card_bool]
  have hw' : w ∈ ({null, p, q, axor p q} : Finset (Bool × Bool)) := by
    rw [Finset.eq_univ_of_card _ hcard]; exact Finset.mem_univ w
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
  rcases hw' with h | h | h | h
  · exact absurd h hw
  · exact absurd h hwp
  · exact absurd h hwq
  · exact h

/-- **The third vertex**: the vertex at the composite of the two given ones' addresses. Where the two are
one vertex the composite is the null address, the ambient's, and the value is that vertex. -/
def third (a b : TrinaryVertex) : TrinaryVertex :=
  if h : vertexOfCell (axor (profile a.val) (profile b.val)) ≠ Vertex.A then
    ⟨vertexOfCell (axor (profile a.val) (profile b.val)), h⟩
  else a

theorem trinary_profile_ne_null (a : TrinaryVertex) : profile a.val ≠ null := fun h =>
  a.property ((profile_eq_null_iff a.val).mp h)

theorem composite_ne_ambient {a b : TrinaryVertex} (h : a ≠ b) :
    vertexOfCell (axor (profile a.val) (profile b.val)) ≠ Vertex.A := by
  intro hA
  have := congrArg profile hA
  rw [profile_vertexOfCell] at this
  exact h (Subtype.ext (profile_injective ((axor_eq_null_iff _ _).mp this)))

/-- **F — THE THIRD VERTEX IS THE COMPOSITE OF THE OTHER TWO.** -/
theorem third_is_the_composite {a b : TrinaryVertex} (h : a ≠ b) :
    profile (third a b).val = axor (profile a.val) (profile b.val) := by
  unfold third
  rw [dif_pos (composite_ne_ambient h), profile_vertexOfCell]

/-- **F — at one vertex the composite is null and the value is that vertex.** -/
theorem third_self (a : TrinaryVertex) : third a a = a := by
  unfold third
  rw [dif_neg]
  rw [not_not, (axor_eq_null_iff _ _).mpr rfl]
  rfl

/-- **F — for distinct vertices, the third is neither and is the only such.** -/
theorem third_spec : ∀ a b : TrinaryVertex, a ≠ b →
    third a b ≠ a ∧ third a b ≠ b ∧ ∀ w, w ≠ a → w ≠ b → w = third a b := by
  intro a b h
  have hc := third_is_the_composite h
  have hp := trinary_profile_ne_null a
  have hq := trinary_profile_ne_null b
  have hpq : profile a.val ≠ profile b.val := fun e => h (Subtype.ext (profile_injective e))
  refine ⟨fun e => ?_, fun e => ?_, fun w hwa hwb => ?_⟩
  · rw [e] at hc; exact hq ((axor_eq_left_iff _ _).mp hc.symm)
  · rw [e] at hc; exact hp ((axor_eq_right_iff _ _).mp hc.symm)
  · apply Subtype.ext
    apply profile_injective
    rw [hc]
    exact axor_span hp hq hpq (trinary_profile_ne_null w)
      (fun e => hwa (Subtype.ext (profile_injective e)))
      (fun e => hwb (Subtype.ext (profile_injective e)))

/-- **F — the third of a vertex and the third is the other one.** -/
theorem third_third_right {e n : TrinaryVertex} (h : e ≠ n) : third e (third e n) = n := by
  have hm := third_spec e n h
  exact ((third_spec e (third e n) (fun h' => hm.1 h'.symm)).2.2 n (fun h' => h h'.symm)
    (fun h' => hm.2.1 h'.symm)).symm

/-- **F — and the third of the third and a vertex is the remaining one.** -/
theorem third_third_left {e n : TrinaryVertex} (h : e ≠ n) : third (third e n) n = e := by
  have hm := third_spec e n h
  exact ((third_spec (third e n) n hm.2.1).2.2 e (fun h' => hm.1 h'.symm) h).symm

/-- **F — the third is symmetric in the two given vertices.** -/
theorem third_comm' {a b : TrinaryVertex} (h : a ≠ b) : third a b = third b a :=
  (third_spec b a (fun h' => h h'.symm)).2.2 _ (third_spec a b h).2.1 (third_spec a b h).1

/-- A leg vertex and a face vertex, different. -/
abbrev EN : Type := {p : TrinaryVertex × TrinaryVertex // p.1 ≠ p.2}

/-- A **flag** of a cell: a corner, the vertex its leg crosses, the vertex its face's crossing is at. -/
abbrev Flag : Type := Sub × EN

/-- The face of a flag: the face of its corner whose crossing is at the flag's face vertex. -/
def flagFace (x : Flag) : Face := (x.2.1.2, decide (x.2.1.2 ∈ x.1))

theorem card_flag : Fintype.card Flag = 8 * 6 := by decide

/-- **F — the leg lies in its face**: the corner and the corner across the leg are both on it. -/
theorem the_leg_lies_in_its_face : ∀ x : Flag,
    onFace (flagFace x) x.1 = true ∧ onFace (flagFace x) (symmDiff x.1 {x.2.1.1}) = true := by
  decide

/-- **Exchanging the face** about the leg. -/
def sEdge (x : Flag) : Flag :=
  (x.1, ⟨(x.2.1.1, third x.2.1.1 x.2.1.2), fun h => (third_spec _ _ x.2.2).1 h.symm⟩)

/-- **Exchanging the leg** within the face. -/
def sFace (x : Flag) : Flag :=
  (x.1, ⟨(third x.2.1.1 x.2.1.2, x.2.1.2), (third_spec _ _ x.2.2).2.1⟩)

theorem sEdge_involutive : Function.Involutive sEdge := by
  intro x
  refine Prod.ext rfl (Subtype.ext (Prod.ext rfl ?_))
  exact third_third_right x.2.2

theorem sEdge_no_fixed : ∀ x : Flag, sEdge x ≠ x := fun x h =>
  (third_spec _ _ x.2.2).2.1 (congrArg (fun y : Flag => y.2.1.2) h)

theorem sFace_involutive : Function.Involutive sFace := by
  intro x
  refine Prod.ext rfl (Subtype.ext (Prod.ext ?_ rfl))
  exact third_third_left x.2.2

theorem sFace_no_fixed : ∀ x : Flag, sFace x ≠ x := fun x h =>
  (third_spec _ _ x.2.2).1 (congrArg (fun y : Flag => y.2.1.1) h)

theorem sFace_face : ∀ x : Flag, flagFace (sFace x) = flagFace x ∧ (sFace x).1 = x.1 :=
  fun _ => ⟨rfl, rfl⟩

/-! ## §2 — the corner correspondence across a face -/

/-- The corner correspondence by a mirrored turn. -/
def cmap (x : HH) (S : Sub) : Sub := mirror (act x S)

/-- **F — a crossing is the mirror after the turn by its own axis.** -/
theorem a_crossing_is_the_mirror_after_its_axis :
    ∀ v : TrinaryVertex, axis v ∈ levelElements ∧ ∀ S : Sub, cmap (axis v) S = crossing v S := by
  decide +kernel

/-- **F — a mirrored turn carrying one face's corners into another's carries the corners off the first
face off the second.** -/
theorem carries_off_the_face : ∀ x ∈ levelElements, ∀ F F' : Face,
    (∀ S : Sub, onFace F S = true → onFace F' (cmap x S) = true) →
    ∀ S : Sub, onFace F' (cmap x S) = onFace F S := by
  decide +kernel

/-- The vertex at which two corners differ (the first one, if several). -/
def diffAt (A B : Sub) : TrinaryVertex :=
  if vD ∈ symmDiff A B then vD else if vS ∈ symmDiff A B then vS else vB

/-- **F — adjacent corners differ by one crossing**, at `diffAt`. -/
theorem adjacent_is_one_crossing : ∀ A B : Sub, dist A B = 1 → B = symmDiff A {diffAt A B} := by
  decide

theorem diffAt_crossing : ∀ (S : Sub) (v : TrinaryVertex), diffAt S (symmDiff S {v}) = v := by
  decide

theorem dist_crossing : ∀ (S : Sub) (v : TrinaryVertex), dist S (symmDiff S {v}) = 1 := by decide

theorem dist_two_crossings : ∀ (S : Sub) (v w : TrinaryVertex), v ≠ w →
    dist (symmDiff S {v}) (symmDiff S {w}) = 2 := by decide

/-- **F — a leg off a face differs at the face's vertex.** -/
theorem off_the_face_is_its_vertex : ∀ (A B : Sub) (F : Face), dist A B = 1 →
    onFace F A = true → onFace F B = false → diffAt A B = F.1 := by decide

/-- **F — a leg within a face differs elsewhere.** -/
theorem within_the_face_is_not : ∀ (A B : Sub) (F : Face), dist A B = 1 →
    onFace F A = true → onFace F B = true → diffAt A B ≠ F.1 := by decide

/-- **F — a corner on a face determines the face's side.** -/
theorem onFace_iff : ∀ (F : Face) (S : Sub), onFace F S = true ↔ F = (F.1, decide (F.1 ∈ S)) := by
  decide

/-- **F — a corner's crossing at its face's vertex is off that face.** -/
theorem off_its_own_face : ∀ x : Flag, onFace (flagFace x) (symmDiff x.1 {x.2.1.2}) = false := by
  decide

theorem cmap_dist (x : HH) (hx : x ∈ levelElements) (A B : Sub) : dist (cmap x A) (cmap x B) = dist A B :=
  the_mirrored_turns_keep_distance x hx A B

/-- The leg vertex a correspondence carries a leg to. -/
def legImage (x : HH) (S : Sub) (v : TrinaryVertex) : TrinaryVertex :=
  diffAt (cmap x S) (cmap x (symmDiff S {v}))

theorem legImage_spec (x : HH) (hx : x ∈ levelElements) (S : Sub) (v : TrinaryVertex) :
    cmap x (symmDiff S {v}) = symmDiff (cmap x S) {legImage x S v} := by
  apply adjacent_is_one_crossing
  rw [cmap_dist x hx]; exact dist_crossing S v

/-- **F — distinct legs go to distinct legs.** -/
theorem legImage_injective (x : HH) (hx : x ∈ levelElements) (S : Sub) (v w : TrinaryVertex)
    (h : v ≠ w) : legImage x S v ≠ legImage x S w := by
  intro he
  have h1 := legImage_spec x hx S v
  have h2 := legImage_spec x hx S w
  rw [he] at h1
  have hd := cmap_dist x hx (symmDiff S {v}) (symmDiff S {w})
  rw [h1, h2, dist_two_crossings S v w h] at hd
  have : dist (symmDiff (cmap x S) {legImage x S w}) (symmDiff (cmap x S) {legImage x S w}) = 0 := by
    simp [RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves.dist]
  omega

/-! ## §3 — the gluing of flags -/

/-- A **mesh gluing**: a gluing of the cells' faces, and for each glued face a mirrored turn carrying its
corners onto the face across, the face across carrying them back. -/
structure MeshGluing (M : Type) extends Gluing M where
  frame : M × Face → HH
  frame_mem : ∀ z, frame z ∈ levelElements
  carries : ∀ z, glue z ≠ z → ∀ S, onFace z.2 S = true → onFace (glue z).2 (cmap (frame z) S) = true
  back : ∀ z, glue z ≠ z → ∀ S, onFace z.2 S = true → cmap (frame (glue z)) (cmap (frame z) S) = S

variable {M : Type} [Fintype M] [DecidableEq M]

/-- The face across, at a glued face, carries the off-face corners off. -/
theorem MeshGluing.off (G : MeshGluing M) (z : M × Face) (hz : G.glue z ≠ z) (S : Sub) :
    onFace (G.glue z).2 (cmap (G.frame z) S) = onFace z.2 S :=
  carries_off_the_face _ (G.frame_mem z) z.2 _ (G.carries z hz) S

/-- At a glued face, the leg vertex of a flag's image is never the face's vertex. -/
theorem MeshGluing.leg_ne (G : MeshGluing M) (c : M) (x : Flag) (hz : G.glue (c, flagFace x) ≠ (c, flagFace x)) :
    legImage (G.frame (c, flagFace x)) x.1 x.2.1.1 ≠ (G.glue (c, flagFace x)).2.1 := by
  have hx := G.frame_mem (c, flagFace x)
  apply within_the_face_is_not _ _ (G.glue (c, flagFace x)).2
  · rw [cmap_dist _ hx]; exact dist_crossing _ _
  · exact G.carries _ hz _ (the_leg_lies_in_its_face x).1
  · exact G.carries _ hz _ (the_leg_lies_in_its_face x).2

/-- **The gluing of flags.** At a boundary face a flag stays; at a glued face the corner goes to its
correspondent, the leg to the leg between the correspondents, the face to the face across. -/
noncomputable def glueFlag (G : MeshGluing M) (p : M × Flag) : M × Flag :=
  if hz : G.glue (p.1, flagFace p.2) = (p.1, flagFace p.2) then p
  else ((G.glue (p.1, flagFace p.2)).1,
    (cmap (G.frame (p.1, flagFace p.2)) p.2.1,
      ⟨(legImage (G.frame (p.1, flagFace p.2)) p.2.1 p.2.2.1.1, (G.glue (p.1, flagFace p.2)).2.1),
        G.leg_ne p.1 p.2 hz⟩))

theorem glueFlag_of_fixed (G : MeshGluing M) (p : M × Flag)
    (hz : G.glue (p.1, flagFace p.2) = (p.1, flagFace p.2)) : glueFlag G p = p := dif_pos hz

theorem glueFlag_of_ne (G : MeshGluing M) (p : M × Flag)
    (hz : G.glue (p.1, flagFace p.2) ≠ (p.1, flagFace p.2)) :
    glueFlag G p = ((G.glue (p.1, flagFace p.2)).1,
      (cmap (G.frame (p.1, flagFace p.2)) p.2.1,
        ⟨(legImage (G.frame (p.1, flagFace p.2)) p.2.1 p.2.2.1.1, (G.glue (p.1, flagFace p.2)).2.1),
          G.leg_ne p.1 p.2 hz⟩)) := dif_neg hz

/-- The image flag's cell and face are the face across. -/
theorem glueFlag_face (G : MeshGluing M) (p : M × Flag)
    (hz : G.glue (p.1, flagFace p.2) ≠ (p.1, flagFace p.2)) :
    ((glueFlag G p).1, flagFace (glueFlag G p).2) = G.glue (p.1, flagFace p.2) := by
  have hon := G.carries _ hz _ (the_leg_lies_in_its_face p.2).1
  rw [onFace_iff] at hon
  rw [glueFlag_of_ne G p hz]
  exact Prod.ext rfl hon.symm

/-- **F — THE GLUING OF FLAGS IS AN INVOLUTION.** -/
theorem glueFlag_involutive (G : MeshGluing M) : Function.Involutive (glueFlag G) := by
  intro p
  by_cases hz : G.glue (p.1, flagFace p.2) = (p.1, flagFace p.2)
  · rw [glueFlag_of_fixed G p hz, glueFlag_of_fixed G p hz]
  · set z := (p.1, flagFace p.2) with hzdef
    have hz' : G.glue (G.glue z) ≠ G.glue z := by
      rw [G.involutive z]; exact fun h => hz h.symm
    have hpair := glueFlag_face G p hz
    set y := glueFlag G p with hy
    have hy' : G.glue (y.1, flagFace y.2) ≠ (y.1, flagFace y.2) := by rw [hpair]; exact hz'
    have hS : y.2.1 = cmap (G.frame z) p.2.1 := by rw [hy, glueFlag_of_ne G p hz]
    have he : y.2.2.1.1 = legImage (G.frame z) p.2.1 p.2.2.1.1 := by rw [hy, glueFlag_of_ne G p hz]
    have hback1 : cmap (G.frame (G.glue z)) (cmap (G.frame z) p.2.1) = p.2.1 :=
      G.back z hz p.2.1 (the_leg_lies_in_its_face p.2).1
    have hback2 : cmap (G.frame (G.glue z)) (cmap (G.frame z) (symmDiff p.2.1 {p.2.2.1.1})) =
        symmDiff p.2.1 {p.2.2.1.1} :=
      G.back z hz _ (the_leg_lies_in_its_face p.2).2
    have hspec := legImage_spec (G.frame z) (G.frame_mem z) p.2.1 p.2.2.1.1
    rw [glueFlag_of_ne G y hy']
    refine Prod.ext ?_ (Prod.ext ?_ (Subtype.ext (Prod.ext ?_ ?_)))
    · show (G.glue (y.1, flagFace y.2)).1 = p.1
      rw [hpair, G.involutive z]
    · show cmap (G.frame (y.1, flagFace y.2)) y.2.1 = p.2.1
      rw [hpair, hS, hback1]
    · show legImage (G.frame (y.1, flagFace y.2)) y.2.1 y.2.2.1.1 = p.2.2.1.1
      rw [hpair, hS, he]
      show diffAt (cmap (G.frame (G.glue z)) (cmap (G.frame z) p.2.1))
        (cmap (G.frame (G.glue z)) (symmDiff (cmap (G.frame z) p.2.1)
          {legImage (G.frame z) p.2.1 p.2.2.1.1})) = p.2.2.1.1
      rw [← hspec, hback1, hback2, diffAt_crossing]
    · show (G.glue (y.1, flagFace y.2)).2.1 = p.2.2.1.2
      rw [hpair, G.involutive z, hzdef]; rfl

/-- **F — THE GLUING OF FLAGS FIXES EXACTLY THE FLAGS ON BOUNDARY FACES.** -/
theorem glueFlag_fixed_iff (G : MeshGluing M) (c : M) (x : Flag) :
    glueFlag G (c, x) = (c, x) ↔ G.glue (c, flagFace x) = (c, flagFace x) := by
  constructor
  · intro h
    by_contra hz
    have hpair := glueFlag_face G (c, x) hz
    rw [h] at hpair
    exact hz hpair.symm
  · intro hz; exact glueFlag_of_fixed G (c, x) hz

/-- **F — THE GLUING OF FLAGS COMMUTES WITH THE EXCHANGE OF LEGS WITHIN A FACE.** -/
theorem glueFlag_sFace (G : MeshGluing M) (c : M) (x : Flag) :
    glueFlag G (c, sFace x) = (((glueFlag G (c, x)).1, sFace (glueFlag G (c, x)).2)) := by
  obtain ⟨hf, hSf⟩ := sFace_face x
  by_cases hz : G.glue (c, flagFace x) = (c, flagFace x)
  · have hz2 : G.glue ((c, sFace x).1, flagFace (c, sFace x).2) = ((c, sFace x).1, flagFace (c, sFace x).2) := by
      show G.glue (c, flagFace (sFace x)) = (c, flagFace (sFace x)); rw [hf]; exact hz
    rw [glueFlag_of_fixed G _ hz2, glueFlag_of_fixed G (c, x) hz]
  · have hz2 : G.glue ((c, sFace x).1, flagFace (c, sFace x).2) ≠ ((c, sFace x).1, flagFace (c, sFace x).2) := by
      show G.glue (c, flagFace (sFace x)) ≠ (c, flagFace (sFace x)); rw [hf]; exact hz
    set z := (c, flagFace x) with hzdef
    have hx := G.frame_mem z
    have hnorm : legImage (G.frame z) x.1 x.2.1.2 = (G.glue z).2.1 := by
      apply off_the_face_is_its_vertex _ _ (G.glue z).2
      · rw [cmap_dist _ hx]; exact dist_crossing _ _
      · exact G.carries _ hz _ (the_leg_lies_in_its_face x).1
      · rw [G.off z hz]
        exact off_its_own_face x
    have hthird : legImage (G.frame z) x.1 (third x.2.1.1 x.2.1.2) =
        third (legImage (G.frame z) x.1 x.2.1.1) (G.glue z).2.1 := by
      have hne := (third_spec _ _ x.2.2)
      apply (third_spec _ _ (G.leg_ne c x hz)).2.2
      · exact legImage_injective _ hx _ _ _ hne.1
      · rw [← hnorm]; exact legImage_injective _ hx _ _ _ hne.2.1
    have hpz : ((c, sFace x).1, flagFace (c, sFace x).2) = z := by
      show (c, flagFace (sFace x)) = z; rw [hf]
    rw [glueFlag_of_ne G _ hz2, glueFlag_of_ne G (c, x) hz]
    refine Prod.ext ?_ (Prod.ext ?_ (Subtype.ext (Prod.ext ?_ ?_)))
    · show (G.glue ((c, sFace x).1, flagFace (c, sFace x).2)).1 = (G.glue z).1
      rw [hpz]
    · show cmap (G.frame ((c, sFace x).1, flagFace (c, sFace x).2)) (sFace x).1 =
        cmap (G.frame z) x.1
      rw [hpz, hSf]
    · show legImage (G.frame ((c, sFace x).1, flagFace (c, sFace x).2)) (sFace x).1 (sFace x).2.1.1 =
        third (legImage (G.frame z) x.1 x.2.1.1) (G.glue z).2.1
      rw [hpz, hSf]; exact hthird
    · show (G.glue ((c, sFace x).1, flagFace (c, sFace x).2)).2.1 = (G.glue z).2.1
      rw [hpz]

/-! ## §4 — the edge cycles -/

/-- The exchange of faces, on the mesh's flags. -/
def sEdgeM (p : M × Flag) : M × Flag := (p.1, sEdge p.2)

theorem sEdgeM_involutive : Function.Involutive (sEdgeM (M := M)) := by
  intro p; simp [sEdgeM, sEdge_involutive p.2]

theorem sEdgeM_no_fixed (p : M × Flag) : sEdgeM p ≠ p := fun h =>
  sEdge_no_fixed p.2 (congrArg Prod.snd h)

/-- The **edge cycle** of a flag: what the exchange of faces and the gluing reach from it. -/
noncomputable def edgeCycle (G : MeshGluing M) (p : M × Flag) : Finset (M × Flag) := by
  classical
  exact Finset.univ.filter (fun q => Relation.EqvGen
    (RET.Convergence.EveryChordHasTwoBoundaryFacesOrNone.Step sEdgeM (glueFlag G)) p q)

theorem mem_edgeCycle (G : MeshGluing M) (p q : M × Flag) :
    q ∈ edgeCycle G p ↔
      Relation.EqvGen (RET.Convergence.EveryChordHasTwoBoundaryFacesOrNone.Step sEdgeM (glueFlag G)) p q := by
  classical
  simp [edgeCycle]

theorem edgeCycle_closed (G : MeshGluing M) (p : M × Flag) {q : M × Flag} (hq : q ∈ edgeCycle G p) :
    sEdgeM q ∈ edgeCycle G p ∧ glueFlag G q ∈ edgeCycle G p := by
  have hq' := (mem_edgeCycle G p q).mp hq
  exact ⟨(mem_edgeCycle G p _).mpr (Relation.EqvGen.trans _ _ _ hq' (Relation.EqvGen.rel _ _ (Or.inl rfl))),
    (mem_edgeCycle G p _).mpr (Relation.EqvGen.trans _ _ _ hq' (Relation.EqvGen.rel _ _ (Or.inr rfl)))⟩

/-- **F — an edge cycle holds an even number of flags.** -/
theorem edgeCycle_even (G : MeshGluing M) (p : M × Flag) : Even (edgeCycle G p).card :=
  even_card_of_fixedPointFree sEdgeM sEdgeM_involutive _ (fun q hq => (edgeCycle_closed G p hq).1)
    (fun q _ => sEdgeM_no_fixed q)

/-- The **valence** of an edge cycle: half its flags. -/
noncomputable def valence (G : MeshGluing M) (p : M × Flag) : ℕ := (edgeCycle G p).card / 2

/-- **F — EVERY EDGE CYCLE HOLDS TWO BOUNDARY FLAGS OR NONE.** -/
theorem two_boundary_flags_or_none (G : MeshGluing M) (p : M × Flag) :
    ((edgeCycle G p).filter (fun q => glueFlag G q = q)).card = 0 ∨
    ((edgeCycle G p).filter (fun q => glueFlag G q = q)).card = 2 := by
  have hle := at_most_two_fixed_faces sEdgeM (glueFlag G) sEdgeM_involutive (glueFlag_involutive G)
    (edgeCycle G p) (fun x hx _ y hy => by
      rw [mem_edgeCycle] at hx hy
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hx) hy)
  have hev := edgeCycle_even G p
  have hmod := card_mod_two_eq_fixed (glueFlag G) (glueFlag_involutive G) (edgeCycle G p)
    (fun q hq => (edgeCycle_closed G p hq).2)
  obtain ⟨k, hk⟩ := hev
  omega

/-- **F — each boundary flag has exactly one other boundary flag in its edge cycle.** -/
theorem each_boundary_flag_has_one_partner (G : MeshGluing M) (p : M × Flag)
    (hp : glueFlag G p = p) : ∃! q, q ∈ edgeCycle G p ∧ glueFlag G q = q ∧ q ≠ p := by
  classical
  have hpmem : p ∈ (edgeCycle G p).filter (fun q => glueFlag G q = q) :=
    Finset.mem_filter.mpr ⟨(mem_edgeCycle G p p).mpr (Relation.EqvGen.refl _), hp⟩
  have hcard : ((edgeCycle G p).filter (fun q => glueFlag G q = q)).card = 2 := by
    rcases two_boundary_flags_or_none G p with h | h
    · rw [Finset.card_eq_zero] at h; rw [h] at hpmem; simp at hpmem
    · exact h
  obtain ⟨u, v, huv, hfe⟩ := Finset.card_eq_two.mp hcard
  have hmem : ∀ y, (y ∈ edgeCycle G p ∧ glueFlag G y = y) ↔ (y = u ∨ y = v) := by
    intro y
    have := Finset.ext_iff.mp hfe y
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at this
    exact this
  rcases (hmem p).mp ⟨(Finset.mem_filter.mp hpmem).1, hp⟩ with rfl | rfl
  · refine ⟨v, ⟨((hmem v).mpr (Or.inr rfl)).1, ((hmem v).mpr (Or.inr rfl)).2, huv.symm⟩, ?_⟩
    rintro y ⟨hy1, hy2, hy3⟩
    rcases (hmem y).mp ⟨hy1, hy2⟩ with rfl | rfl
    · exact absurd rfl hy3
    · rfl
  · refine ⟨u, ⟨((hmem u).mpr (Or.inl rfl)).1, ((hmem u).mpr (Or.inl rfl)).2, huv⟩, ?_⟩
    rintro y ⟨hy1, hy2, hy3⟩
    rcases (hmem y).mp ⟨hy1, hy2⟩ with rfl | rfl
    · rfl
    · exact absurd rfl hy3

/-! ## §5 — the regular block -/

/-- The cells' faces around the shared corner glued across it: cell `T`'s face at `v` toward the shared
corner meets cell `T ∆ {v}`'s. -/
def regularGlue (z : Sub × Face) : Sub × Face :=
  if z.2.2 = !decide (z.2.1 ∈ z.1) then (symmDiff z.1 {z.2.1}, (z.2.1, !z.2.2)) else z

/-- **The regular block**: eight cells glued across the shared corner, each glued face's frame the axis of
its crossing. -/
def regular : MeshGluing Sub where
  glue := regularGlue
  involutive := by unfold Function.Involutive regularGlue; decide
  frame z := axis z.2.1
  frame_mem z := (a_crossing_is_the_mirror_after_its_axis z.2.1).1
  carries := by
    intro z hz S hS
    rw [(a_crossing_is_the_mirror_after_its_axis z.2.1).2]
    revert z S; unfold regularGlue crossing; decide
  back := by
    intro z hz S hS
    rw [(a_crossing_is_the_mirror_after_its_axis z.2.1).2,
      (a_crossing_is_the_mirror_after_its_axis (regularGlue z).2.1).2]
    revert z S; unfold regularGlue crossing; decide

/-- The flag gluing of the regular block, computed: every glued face's correspondence is its crossing. -/
def regularFlag (p : Sub × Flag) : Sub × Flag :=
  if regularGlue (p.1, flagFace p.2) = (p.1, flagFace p.2) then p
  else ((regularGlue (p.1, flagFace p.2)).1,
    (crossing p.2.2.1.2 p.2.1, ⟨(p.2.2.1.1, p.2.2.1.2), p.2.2.2⟩))

theorem regularGlue_vertex : ∀ p : Sub × Flag,
    regularGlue (p.1, flagFace p.2) ≠ (p.1, flagFace p.2) →
      (regularGlue (p.1, flagFace p.2)).2.1 = p.2.2.1.2 := by
  unfold regularGlue flagFace; decide

theorem crossing_keeps_the_leg : ∀ (S : Sub) (e n : TrinaryVertex),
    diffAt (crossing n S) (crossing n (symmDiff S {e})) = e := by
  unfold crossing; decide

theorem regularFlag_eq (p : Sub × Flag) : glueFlag regular p = regularFlag p := by
  by_cases hz : regularGlue (p.1, flagFace p.2) = (p.1, flagFace p.2)
  · rw [glueFlag_of_fixed regular p hz]
    unfold regularFlag; rw [if_pos hz]
  · rw [glueFlag_of_ne regular p hz]
    unfold regularFlag; rw [if_neg hz]
    have hc := (a_crossing_is_the_mirror_after_its_axis p.2.2.1.2).2
    refine Prod.ext rfl (Prod.ext ?_ (Subtype.ext (Prod.ext ?_ ?_)))
    · show cmap (axis p.2.2.1.2) p.2.1 = crossing p.2.2.1.2 p.2.1
      rw [hc]
    · show legImage (axis p.2.2.1.2) p.2.1 p.2.2.1.1 = p.2.2.1.1
      unfold legImage; rw [hc, hc]; exact crossing_keeps_the_leg _ _ _
    · exact regularGlue_vertex p hz

/-- The passage at a flag: exchange the face, then glue. -/
def regularPassage (p : Sub × Flag) : Sub × Flag := regularFlag (sEdgeM p)

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 10000 in
/-- **F — AT THE SHARED CORNER EVERY FLAG'S PASSAGE HAS PERIOD FOUR**: it returns after four steps and
not after two, and no step there meets a boundary face. -/
theorem regular_passage_has_period_four : ∀ (T : Sub) (en : EN),
    regularPassage^[4] (T, (Tᶜ, en)) = (T, (Tᶜ, en)) ∧
    regularPassage^[2] (T, (Tᶜ, en)) ≠ (T, (Tᶜ, en)) ∧
    ∀ k ∈ [0, 1, 2, 3], regularFlag (sEdgeM (regularPassage^[k] (T, (Tᶜ, en)))) ≠
      sEdgeM (regularPassage^[k] (T, (Tᶜ, en))) := by
  decide +kernel

/-! ## §6 — capstone -/

/-- **F (capstone) — the edge cycles close or end on the boundary.**

(i) A cell's flags are its corners with a leg and a face holding it, `8 · 6` of them; exchanging the face
and exchanging the leg are involutions fixing no flag.
(ii) A crossing is the mirror after the turn by its own axis; a mirrored turn carrying a face's corners
into another's carries the off-face corners off; distinct legs go to distinct legs.
(iii) For any mesh gluing, the flags follow the corner correspondence; the gluing of flags is an
involution, fixes exactly the flags on boundary faces, and commutes with the exchange of legs within a
face.
(iv) Every edge cycle holds an even number of flags, and two boundary flags or none; each boundary flag
has exactly one other in its cycle.
(v) In the regular block every flag at the shared corner has passage period four. -/
theorem the_edge_cycles_close_or_end_on_the_boundary :
    Fintype.card Flag = 8 * 6 ∧
    (Function.Involutive sEdge ∧ ∀ x, sEdge x ≠ x) ∧
    (Function.Involutive sFace ∧ ∀ x, sFace x ≠ x) ∧
    (∀ v : TrinaryVertex, ∀ S : Sub, cmap (axis v) S = crossing v S) ∧
    (∀ (N : Type) [Fintype N] [DecidableEq N] (G : MeshGluing N),
      Function.Involutive (glueFlag G) ∧
      (∀ c x, glueFlag G (c, x) = (c, x) ↔ G.glue (c, flagFace x) = (c, flagFace x)) ∧
      (∀ c x, glueFlag G (c, sFace x) = ((glueFlag G (c, x)).1, sFace (glueFlag G (c, x)).2)) ∧
      (∀ p, Even (edgeCycle G p).card) ∧
      (∀ p, ((edgeCycle G p).filter (fun q => glueFlag G q = q)).card = 0 ∨
        ((edgeCycle G p).filter (fun q => glueFlag G q = q)).card = 2)) ∧
    (∀ (T : Sub) (en : EN), regularPassage^[4] (T, (Tᶜ, en)) = (T, (Tᶜ, en)) ∧
      regularPassage^[2] (T, (Tᶜ, en)) ≠ (T, (Tᶜ, en))) :=
  ⟨card_flag, ⟨sEdge_involutive, sEdge_no_fixed⟩, ⟨sFace_involutive, sFace_no_fixed⟩,
   fun v => (a_crossing_is_the_mirror_after_its_axis v).2,
   fun N _ _ G => ⟨glueFlag_involutive G, glueFlag_fixed_iff G, glueFlag_sFace G, edgeCycle_even G,
     two_boundary_flags_or_none G⟩,
   fun T en => ⟨(regular_passage_has_period_four T en).1, (regular_passage_has_period_four T en).2.1⟩⟩

/-! ## Axiom footprint -/

#print axioms third_spec
#print axioms the_leg_lies_in_its_face
#print axioms a_crossing_is_the_mirror_after_its_axis
#print axioms carries_off_the_face
#print axioms legImage_injective
#print axioms glueFlag_involutive
#print axioms glueFlag_fixed_iff
#print axioms glueFlag_sFace
#print axioms edgeCycle_even
#print axioms two_boundary_flags_or_none
#print axioms each_boundary_flag_has_one_partner
#print axioms regularFlag_eq
#print axioms regular_passage_has_period_four
#print axioms the_edge_cycles_close_or_end_on_the_boundary

end RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary
