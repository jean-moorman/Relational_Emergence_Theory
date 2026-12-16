/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheTransitionsAroundAnEdgeComposeToItsQuarterTurns — each flag of a cell is reached from one reference
  flag by exactly one distance-keeping map, its frame; the passage carries a flag's frame to the next
  flag's frame through the gluing and the exchange of faces at the reference; the transition across a
  glued face is the gluing after the crossing there; around an edge cycle of valence `d` the transitions
  compose to the frame of the starting flag after `d` steps of the exchange of faces and the crossing at
  the reference, which is the turn by `1 + i`; so they compose to the turn of `holLift d`, conjugated by
  the starting frame

## §1 — the frames of the flags

A map of the subsets carries a flag to the flag at the image corner whose leg and face vertices are where
the images of the leg's and the face's crossings differ (`flagMap`). For a distance-keeping map this
respects composition (`flagMap_comp`) and the exchange of faces (`flagMap_sEdge`). Every flag is reached
from the reference flag `ref` by a turn or a mirrored turn (`frame`, `frame_spec`), and every
distance-keeping map is the frame of the flag it carries `ref` to (`eq_frame`).

## §2 — the passage on frames

The frame of a flag's exchanged face is its frame after `r₀`, the frame of the reference's exchanged face
(`frame_sEdge`); the frame of a carried flag is the carrying map after its frame (`frame_flagMap`); the
crossing at a flag's exchanged face is its frame's image of `c₀`, the crossing at the reference's
exchanged face (`crossing_through_the_frame`). At a glued face the gluing of flags is the corner
correspondence acting on flags (`glueFlag_is_flagMap`).

## §3 — the transitions compose to quarter-turns

The **transition** at a flag (`trans`) is the gluing across its exchanged face after the crossing there.
Composing the transitions along the passage (`hol`), where the faces met are glued, the composite after
the starting frame is the reached flag's frame after `k` steps of `κ = r₀ ∘ c₀` (`hol_frame`).
`κ` is the turn by `1 + i` (`kappa_is_the_turn_by_one_plus_i`).

## §4 — around an edge

Around an edge cycle with no boundary flag, of valence `d`, the transitions compose to the starting frame
after the turn of `holLift d` (`around_an_edge`); they compose to the identity exactly when `d` is a
multiple of four (`around_an_edge_is_identity_iff`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheValenceIsThePassagesPeriod
import RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace RET.Convergence.TheTransitionsAroundAnEdgeComposeToItsQuarterTurns

open Function
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (HH)
open RET.Convergence.ElementaryOperationsAreTheTrinarySubsets (TrinaryVertex)
open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves (Sub Face dist mirror onFace)
open RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels
  (mk levelElements act vD vS vB)
open RET.Convergence.TheTurnsAreTheSymmetriesThatKeepTheCornersReading
  (crossing KeepsDistance keeps_distance_iff the_turns_keep_distance the_mirrored_turns_keep_distance)
open RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary
open RET.Convergence.TheValenceIsThePassagesPeriod (pass valence_is_the_period)
open RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce (holLift)

/-! ## §1 — the frames of the flags -/

/-- A map **carries a flag**: to the image corner, with leg and face vertices where the images of the
leg's and the face's crossings differ from it. -/
def flagMap (h : Sub → Sub) (φ : Flag) : Flag :=
  if hne : diffAt (h φ.1) (h (symmDiff φ.1 {φ.2.1.1})) ≠ diffAt (h φ.1) (h (symmDiff φ.1 {φ.2.1.2}))
  then (h φ.1, ⟨(diffAt (h φ.1) (h (symmDiff φ.1 {φ.2.1.1})),
    diffAt (h φ.1) (h (symmDiff φ.1 {φ.2.1.2}))), hne⟩)
  else φ

/-- A distance-keeping map carries adjacent corners to adjacent corners. -/
theorem keeps_adjacent (h : Sub → Sub) (hk : KeepsDistance h) (S : Sub) (v : TrinaryVertex) :
    h (symmDiff S {v}) = symmDiff (h S) {diffAt (h S) (h (symmDiff S {v}))} := by
  apply adjacent_is_one_crossing
  rw [hk]; exact dist_crossing S v

/-- A distance-keeping map carries distinct legs to distinct legs. -/
theorem keeps_distinct (h : Sub → Sub) (hk : KeepsDistance h) (S : Sub) (v w : TrinaryVertex)
    (hvw : v ≠ w) :
    diffAt (h S) (h (symmDiff S {v})) ≠ diffAt (h S) (h (symmDiff S {w})) := by
  have h1 := keeps_adjacent h hk S v
  have h2 := keeps_adjacent h hk S w
  set dv := diffAt (h S) (h (symmDiff S {v}))
  set dw := diffAt (h S) (h (symmDiff S {w}))
  intro he
  have hd := hk (symmDiff S {v}) (symmDiff S {w})
  rw [h1, h2, he, dist_two_crossings S v w hvw] at hd
  simp [RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves.dist] at hd

theorem flagMap_keeps (h : Sub → Sub) (hk : KeepsDistance h) (φ : Flag) :
    flagMap h φ = (h φ.1, ⟨(diffAt (h φ.1) (h (symmDiff φ.1 {φ.2.1.1})),
      diffAt (h φ.1) (h (symmDiff φ.1 {φ.2.1.2}))), keeps_distinct h hk _ _ _ φ.2.2⟩) :=
  dif_pos (keeps_distinct h hk _ _ _ φ.2.2)

/-- **F — carrying flags respects composition.** -/
theorem flagMap_comp (g h : Sub → Sub) (hg : KeepsDistance g) (hh : KeepsDistance h) (φ : Flag) :
    flagMap (g ∘ h) φ = flagMap g (flagMap h φ) := by
  have hgh : KeepsDistance (g ∘ h) := fun S T => by simp only [comp_apply]; rw [hg, hh]
  rw [flagMap_keeps _ hgh, flagMap_keeps h hh, flagMap_keeps g hg]
  refine Prod.ext rfl (Subtype.ext (Prod.ext ?_ ?_))
  · show diffAt (g (h φ.1)) (g (h (symmDiff φ.1 {φ.2.1.1}))) =
      diffAt (g (h φ.1)) (g (symmDiff (h φ.1) {diffAt (h φ.1) (h (symmDiff φ.1 {φ.2.1.1}))}))
    rw [← keeps_adjacent h hh]
  · show diffAt (g (h φ.1)) (g (h (symmDiff φ.1 {φ.2.1.2}))) =
      diffAt (g (h φ.1)) (g (symmDiff (h φ.1) {diffAt (h φ.1) (h (symmDiff φ.1 {φ.2.1.2}))}))
    rw [← keeps_adjacent h hh]

/-- The turns and the mirrored turns. -/
def isoList : List (Sub → Sub) :=
  levelElements.map act ++ levelElements.map (fun x S => mirror (act x S))

theorem isoList_keeps : ∀ h ∈ isoList, KeepsDistance h := by
  intro h hh
  simp only [isoList, List.mem_append, List.mem_map] at hh
  rcases hh with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · exact the_turns_keep_distance x hx
  · exact the_mirrored_turns_keep_distance x hx

/-- **F — carrying flags commutes with the exchange of faces**, for every distance-keeping map. -/
theorem flagMap_sEdge (h : Sub → Sub) (hk : KeepsDistance h) (ψ : Flag) :
    flagMap h (sEdge ψ) = sEdge (flagMap h ψ) := by
  rw [flagMap_keeps h hk, flagMap_keeps h hk]
  have hne := third_spec _ _ ψ.2.2
  have ht : diffAt (h ψ.1) (h (symmDiff ψ.1 {third ψ.2.1.1 ψ.2.1.2})) =
      third (diffAt (h ψ.1) (h (symmDiff ψ.1 {ψ.2.1.1})))
        (diffAt (h ψ.1) (h (symmDiff ψ.1 {ψ.2.1.2}))) :=
    (third_spec _ _ (keeps_distinct h hk _ _ _ ψ.2.2)).2.2 _
      (keeps_distinct h hk _ _ _ hne.1) (keeps_distinct h hk _ _ _ hne.2.1)
  exact Prod.ext rfl (Subtype.ext (Prod.ext rfl ht))

theorem keeps_mem (h : Sub → Sub) (hk : KeepsDistance h) : ∃ h' ∈ isoList, h = h' := by
  obtain ⟨x, hx, rfl | rfl⟩ := (keeps_distance_iff h).mp hk
  · exact ⟨act x, List.mem_append_left _ (List.mem_map_of_mem hx), rfl⟩
  · exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem (f := fun x S => mirror (act x S)) hx), rfl⟩

/-- The **reference flag**. -/
def ref : Flag := (∅, ⟨(vD, vS), by decide⟩)

/-- The **frame** of a flag: the turn or mirrored turn carrying the reference flag to it. -/
def frame (φ : Flag) : Sub → Sub :=
  (isoList.find? (fun h => decide (flagMap h ref = φ))).getD id

/-- **F — the turns and mirrored turns carry the reference flag to every flag.** -/
theorem images_cover : ∀ φ : Flag, φ ∈ isoList.map (fun h => flagMap h ref) := by
  unfold isoList; decide +kernel

theorem frame_found (φ : Flag) : (isoList.find? (fun h => decide (flagMap h ref = φ))).isSome := by
  obtain ⟨h, hm, he⟩ := List.mem_map.mp (images_cover φ)
  exact List.find?_isSome.mpr ⟨h, hm, decide_eq_true he⟩

theorem frame_mem (φ : Flag) : frame φ ∈ isoList := by
  obtain ⟨h, hh⟩ := Option.isSome_iff_exists.mp (frame_found φ)
  unfold frame; rw [hh]; exact List.mem_of_find?_eq_some hh

theorem frame_keeps (φ : Flag) : KeepsDistance (frame φ) := isoList_keeps _ (frame_mem φ)

/-- **F — a flag's frame carries the reference flag to it.** -/
theorem frame_spec (φ : Flag) : flagMap (frame φ) ref = φ := by
  obtain ⟨h, hh⟩ := Option.isSome_iff_exists.mp (frame_found φ)
  have := List.find?_some hh
  unfold frame; rw [hh]; exact of_decide_eq_true this

open RET.Convergence.TheTurnsAreTheSymmetriesThatKeepTheCornersReading
  (s0 sD sS sB agree_of_four the_four_separate)

/-- **F — a distance-keeping map is fixed by the flag it carries the reference to**: two such maps
carrying it to the same flag agree, given the second separates by its images at the four points. -/
theorem agree_of_ref (g h : Sub → Sub) (hg : KeepsDistance g) (hh : KeepsDistance h)
    (hsep : ∀ a b : Sub, dist a (g s0) = dist b (g s0) ∧ dist a (g sD) = dist b (g sD) ∧
      dist a (g sS) = dist b (g sS) ∧ dist a (g sB) = dist b (g sB) → a = b)
    (he : flagMap g ref = flagMap h ref) : h = g := by
  rw [flagMap_keeps g hg, flagMap_keeps h hh] at he
  have h0 : g ∅ = h ∅ := congrArg Prod.fst he
  have hD : diffAt (g ∅) (g (symmDiff ∅ {vD})) = diffAt (h ∅) (h (symmDiff ∅ {vD})) := by
    have := congrArg (fun φ : Flag => φ.2.1.1) he; exact this
  have hS : diffAt (g ∅) (g (symmDiff ∅ {vS})) = diffAt (h ∅) (h (symmDiff ∅ {vS})) := by
    have := congrArg (fun φ : Flag => φ.2.1.2) he; exact this
  have hsD : (symmDiff (∅ : Sub) {vD}) = sD := by decide
  have hsS : (symmDiff (∅ : Sub) {vS}) = sS := by decide
  have hsB : (symmDiff (∅ : Sub) {vB}) = sB := by decide
  rw [hsD] at hD; rw [hsS] at hS
  have hthird : ∀ k : Sub → Sub, KeepsDistance k →
      diffAt (k ∅) (k sB) = third (diffAt (k ∅) (k sD)) (diffAt (k ∅) (k sS)) := by
    intro k hk
    rw [← hsD, ← hsS, ← hsB]
    exact (third_spec _ _ (keeps_distinct k hk _ vD vS (by decide))).2.2 _
      (keeps_distinct k hk _ vB vD (by decide)) (keeps_distinct k hk _ vB vS (by decide))
  have adj : ∀ k : Sub → Sub, KeepsDistance k → ∀ (v : TrinaryVertex) (T : Sub),
      symmDiff (∅ : Sub) {v} = T → k T = symmDiff (k ∅) {diffAt (k ∅) (k T)} := by
    intro k hk v T hT; rw [← hT]; exact keeps_adjacent k hk ∅ v
  apply agree_of_four h g hh hg hsep h0
  · rw [adj g hg vD sD hsD, adj h hh vD sD hsD, hD, h0]
  · rw [adj g hg vS sS hsS, adj h hh vS sS hsS, hS, h0]
  · rw [adj g hg vB sB hsB, adj h hh vB sB hsB, hthird g hg, hthird h hh, hD, hS, h0]

/-- **F — every distance-keeping map is the frame of the flag it carries the reference to.** -/
theorem eq_frame (h : Sub → Sub) (hk : KeepsDistance h) (S : Sub) : h S = frame (flagMap h ref) S := by
  have hm := frame_mem (flagMap h ref)
  have hsep : ∀ a b : Sub, dist a (frame (flagMap h ref) s0) = dist b (frame (flagMap h ref) s0) ∧
      dist a (frame (flagMap h ref) sD) = dist b (frame (flagMap h ref) sD) ∧
      dist a (frame (flagMap h ref) sS) = dist b (frame (flagMap h ref) sS) ∧
      dist a (frame (flagMap h ref) sB) = dist b (frame (flagMap h ref) sB) → a = b := by
    intro a b hab
    simp only [isoList, List.mem_append, List.mem_map] at hm
    rcases hm with ⟨x, hx, hxe⟩ | ⟨x, hx, hxe⟩
    · rw [← hxe] at hab; exact (the_four_separate x hx a b).1 hab
    · rw [← hxe] at hab; exact (the_four_separate x hx a b).2 hab
  have := agree_of_ref (frame (flagMap h ref)) h (frame_keeps _) hk hsep (frame_spec _)
  exact congrFun this S

/-! ## §2 — the passage on frames -/

/-- `r₀`: the frame of the reference's exchanged face. -/
def r0 : Sub → Sub := frame (sEdge ref)

/-- `c₀`: the crossing at the reference's exchanged face. -/
def c0 : Sub → Sub := crossing (sEdge ref).2.1.2

/-- The exchange of the reference's two face vertices, on the subsets. -/
def swapSB (S : Sub) : Sub := S.map (Equiv.swap vS vB).toEmbedding

theorem swapSB_keeps : KeepsDistance swapSB := by unfold KeepsDistance swapSB; decide

/-- **F — `r₀` is the exchange of the reference's two face vertices.** -/
theorem r0_eq (S : Sub) : r0 S = swapSB S := by
  have h := eq_frame swapSB swapSB_keeps S
  have hr : flagMap swapSB ref = sEdge ref := by
    rw [flagMap_keeps _ swapSB_keeps]; unfold swapSB ref sEdge; decide
  rw [hr] at h; exact h.symm

theorem c0_eq (S : Sub) : c0 S = crossing vB S := by
  have h : (sEdge ref).2.1.2 = vB := by decide
  unfold c0; rw [h]

theorem r0_involutive (S : Sub) : r0 (r0 S) = S := by
  rw [r0_eq, r0_eq]; revert S; unfold swapSB; decide

/-- **F — opposite sides of a square of corners cross at the same vertex.** -/
theorem square_sides : ∀ A B C D : Sub, dist A B = 1 → dist B C = 1 → dist C D = 1 → dist D A = 1 →
    dist A C = 2 → dist B D = 2 → diffAt A B = diffAt D C := by
  decide

theorem diffAt_comm : ∀ A B : Sub, dist A B = 1 → diffAt A B = diffAt B A := by decide

theorem square_distances : ∀ (S : Sub) (v a : TrinaryVertex), a ≠ v →
    dist (symmDiff S {v}) (symmDiff (symmDiff S {a}) {v}) = 1 ∧
    dist (symmDiff (symmDiff S {a}) {v}) (symmDiff S {a}) = 1 ∧
    dist (symmDiff S {a}) S = 1 ∧
    dist S (symmDiff (symmDiff S {a}) {v}) = 2 ∧
    dist (symmDiff S {v}) (symmDiff S {a}) = 2 := by
  decide

/-- **F — a distance-keeping map crosses at one vertex for each crossing, whatever the corner.** -/
theorem keeps_one_vertex (h : Sub → Sub) (hk : KeepsDistance h) (v : TrinaryVertex) (S : Sub) :
    diffAt (h S) (h (symmDiff S {v})) = diffAt (h ∅) (h {v}) := by
  have step : ∀ (s : Sub) (a : TrinaryVertex),
      diffAt (h s) (h (symmDiff s {v})) = diffAt (h ∅) (h {v}) →
      diffAt (h (symmDiff s {a})) (h (symmDiff (symmDiff s {a}) {v})) = diffAt (h ∅) (h {v}) := by
    intro s a ih
    by_cases hav : a = v
    · subst hav
      rw [show symmDiff (symmDiff s {a}) {a} = s by rw [symmDiff_assoc, symmDiff_self, symmDiff_bot]]
      rw [← diffAt_comm _ _ (by rw [hk]; exact dist_crossing s a)]; exact ih
    · obtain ⟨d1, d2, d3, d4, d5⟩ := square_distances s v a hav
      rw [← ih]
      exact (square_sides (h s) (h (symmDiff s {v})) (h (symmDiff (symmDiff s {a}) {v}))
        (h (symmDiff s {a})) (by rw [hk]; exact dist_crossing s v) (by rw [hk]; exact d1)
        (by rw [hk]; exact d2) (by rw [hk]; exact d3) (by rw [hk]; exact d4)
        (by rw [hk]; exact d5)).symm
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
      rw [RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves.insert_eq_symmDiff ha,
        symmDiff_comm]
      exact step s a ih

/-- **F — so it carries each crossing to the crossing at the image of its vertex.** -/
theorem keeps_conj_crossing (h : Sub → Sub) (hk : KeepsDistance h) (v : TrinaryVertex) (S : Sub) :
    h (crossing v S) = crossing (diffAt (h ∅) (h {v})) (h S) := by
  unfold crossing
  rw [keeps_adjacent h hk S v, keeps_one_vertex h hk v S]

/-- **F — the frame of a flag's exchanged face is its frame after `r₀`.** -/
theorem frame_sEdge (φ : Flag) (S : Sub) : frame (sEdge φ) S = frame φ (r0 S) := by
  unfold r0
  have hk : KeepsDistance (frame φ ∘ frame (sEdge ref)) := fun S T => by
    simp only [comp_apply]; rw [frame_keeps, frame_keeps]
  have hc : flagMap (frame φ ∘ frame (sEdge ref)) ref = sEdge φ := by
    rw [flagMap_comp _ _ (frame_keeps φ) (frame_keeps _), frame_spec,
      flagMap_sEdge _ (frame_keeps φ), frame_spec]
  have := eq_frame (frame φ ∘ frame (sEdge ref)) hk S
  rw [hc] at this
  exact this.symm

/-- **F — the frame of a carried flag is the carrying map after the flag's frame.** -/
theorem frame_flagMap (τ : Sub → Sub) (hτ : KeepsDistance τ) (φ : Flag) (S : Sub) :
    frame (flagMap τ φ) S = τ (frame φ S) := by
  have hk : KeepsDistance (τ ∘ frame φ) := fun S T => by
    simp only [comp_apply]; rw [hτ, frame_keeps]
  have hc : flagMap (τ ∘ frame φ) ref = flagMap τ φ := by
    rw [flagMap_comp _ _ hτ (frame_keeps φ), frame_spec]
  have := eq_frame (τ ∘ frame φ) hk S
  rw [hc] at this
  exact this.symm

/-- **F — the crossing at a flag's exchanged face is its frame's image of `c₀`.** -/
theorem crossing_through_the_frame (φ : Flag) (S : Sub) :
    crossing (sEdge φ).2.1.2 (frame φ S) = frame φ (c0 S) := by
  have hk := frame_keeps φ
  rw [c0_eq, keeps_conj_crossing _ hk]
  congr 1
  have hs := frame_spec φ
  rw [flagMap_keeps _ hk] at hs
  have hD : φ.2.1.1 = diffAt (frame φ ∅) (frame φ (symmDiff ∅ {vD})) := by
    have := congrArg (fun ψ : Flag => ψ.2.1.1) hs; exact this.symm
  have hS : φ.2.1.2 = diffAt (frame φ ∅) (frame φ (symmDiff ∅ {vS})) := by
    have := congrArg (fun ψ : Flag => ψ.2.1.2) hs; exact this.symm
  have hsB : (symmDiff (∅ : Sub) {vB}) = {vB} := by decide
  have ht := (third_spec _ _ (keeps_distinct (frame φ) hk ∅ vD vS (by decide))).2.2 _
      (keeps_distinct (frame φ) hk ∅ vB vD (by decide)) (keeps_distinct (frame φ) hk ∅ vB vS (by decide))
  rw [hsB] at ht
  show third φ.2.1.1 φ.2.1.2 = _
  rw [hD, hS, ht]

variable {M : Type} [Fintype M] [DecidableEq M]

/-- **F — at a glued face the gluing of flags is the corner correspondence acting on flags.** -/
theorem glueFlag_is_flagMap (G : MeshGluing M) (c : M) (φ : Flag)
    (hz : G.glue (c, flagFace φ) ≠ (c, flagFace φ)) :
    glueFlag G (c, φ) = ((G.glue (c, flagFace φ)).1, flagMap (cmap (G.frame (c, flagFace φ))) φ) := by
  set z := (c, flagFace φ)
  have hx := G.frame_mem z
  have hk : KeepsDistance (cmap (G.frame z)) := the_mirrored_turns_keep_distance _ hx
  have hnorm : diffAt (cmap (G.frame z) φ.1) (cmap (G.frame z) (symmDiff φ.1 {φ.2.1.2})) =
      (G.glue z).2.1 := by
    apply off_the_face_is_its_vertex _ _ (G.glue z).2
    · rw [hk]; exact dist_crossing _ _
    · exact G.carries _ hz _ (the_leg_lies_in_its_face φ).1
    · rw [G.off z hz]; exact off_its_own_face φ
  rw [glueFlag_of_ne G (c, φ) hz, flagMap_keeps _ hk]
  refine Prod.ext rfl (Prod.ext rfl (Subtype.ext (Prod.ext rfl hnorm.symm)))

/-! ## §3 — the transitions compose to quarter-turns -/

/-- The **transition** at a flag: the gluing across its exchanged face, after the crossing there. -/
noncomputable def trans (G : MeshGluing M) (p : M × Flag) (S : Sub) : Sub :=
  cmap (G.frame (p.1, flagFace (sEdge p.2))) (crossing (sEdge p.2).2.1.2 S)

/-- The transitions composed along the passage. -/
noncomputable def hol (G : MeshGluing M) (p : M × Flag) : ℕ → Sub → Sub
  | 0 => id
  | k + 1 => trans G ((pass sEdgeM (glueFlag G))^[k] p) ∘ hol G p k

/-- `κ = r₀ ∘ c₀`. -/
def kappa (S : Sub) : Sub := r0 (c0 S)

/-- **F — the transitions, after the starting frame, are the reached frame after `k` steps of `κ`.** -/
theorem hol_frame (G : MeshGluing M) (p : M × Flag) (k : ℕ)
    (hglued : ∀ i < k, G.glue (((pass sEdgeM (glueFlag G))^[i] p).1,
        flagFace (sEdge ((pass sEdgeM (glueFlag G))^[i] p).2)) ≠
      (((pass sEdgeM (glueFlag G))^[i] p).1, flagFace (sEdge ((pass sEdgeM (glueFlag G))^[i] p).2)))
    (S : Sub) :
    hol G p k (frame p.2 S) = frame ((pass sEdgeM (glueFlag G))^[k] p).2 (kappa^[k] S) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      set q := (pass sEdgeM (glueFlag G))^[k] p
      have hz := hglued k (Nat.lt_succ_self k)
      have ih' := ih (fun i hi => hglued i (Nat.lt_succ_of_lt hi))
      have hstep : (pass sEdgeM (glueFlag G))^[k + 1] p = glueFlag G (q.1, sEdge q.2) := by
        rw [iterate_succ_apply']; rfl
      have hx := G.frame_mem (q.1, flagFace (sEdge q.2))
      have hk : KeepsDistance (cmap (G.frame (q.1, flagFace (sEdge q.2)))) :=
        the_mirrored_turns_keep_distance _ hx
      show trans G q (hol G p k (frame p.2 S)) = _
      rw [ih', hstep, glueFlag_is_flagMap G q.1 (sEdge q.2) hz, iterate_succ_apply']
      simp only
      rw [frame_flagMap _ hk, frame_sEdge]
      unfold trans
      rw [crossing_through_the_frame]
      unfold kappa
      rw [r0_involutive]

/-- **F — `κ` IS THE TURN BY `1 + i`.** -/
theorem kappa_is_the_turn_by_one_plus_i (S : Sub) : kappa S = act (mk 1 1 0 0) S := by
  unfold kappa; rw [r0_eq, c0_eq]; revert S; unfold swapSB crossing; decide +kernel

/-- **F — `κ` has period four**, and returns nothing earlier. -/
theorem kappa_eq : kappa = act (mk 1 1 0 0) := funext kappa_is_the_turn_by_one_plus_i

theorem kappa_period : (∀ S : Sub, kappa^[4] S = S) ∧ ¬ (∀ S : Sub, kappa^[2] S = S) ∧
    ¬ (∀ S : Sub, kappa^[1] S = S) ∧ ¬ (∀ S : Sub, kappa^[3] S = S) := by
  rw [kappa_eq]; refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem kappa_iterate_mod (n : ℕ) (S : Sub) : kappa^[n] S = kappa^[n % 4] S := by
  conv_lhs => rw [← Nat.mod_add_div n 4]
  rw [iterate_add_apply]
  congr 1
  induction n / 4 with
  | zero => rfl
  | succ m ih => rw [mul_add, mul_one, iterate_add_apply, kappa_period.1, ih]

/-- **F — `κ` taken `d` times is the turn of `holLift d`.** -/
theorem kappa_is_holLift (d : ℕ) (S : Sub) : kappa^[d] S = act (holLift d) S := by
  rw [RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce.holLift_period d]
  have h8 : d % 8 % 4 = d % 4 := Nat.mod_mod_of_dvd d (by norm_num)
  rw [kappa_iterate_mod, ← h8]
  have hlt : d % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize d % 8 = m at hlt ⊢
  revert S
  rw [kappa_eq]
  interval_cases m <;> decide +kernel

/-! ## §4 — around an edge -/

/-- **F — AROUND AN EDGE THE TRANSITIONS COMPOSE TO THE TURN OF `holLift d`, CONJUGATED BY THE STARTING
FRAME.** For an edge cycle with no boundary flag, of valence `d`. -/
theorem around_an_edge (G : MeshGluing M) (p : M × Flag)
    (hclosed : ∀ q ∈ edgeCycle G p, glueFlag G q ≠ q) (S : Sub) :
    hol G p (valence G p) (frame p.2 S) = frame p.2 (act (holLift (valence G p)) S) := by
  have hglued : ∀ i, G.glue (((pass sEdgeM (glueFlag G))^[i] p).1,
        flagFace (sEdge ((pass sEdgeM (glueFlag G))^[i] p).2)) ≠
      (((pass sEdgeM (glueFlag G))^[i] p).1, flagFace (sEdge ((pass sEdgeM (glueFlag G))^[i] p).2)) := by
    intro i hfix
    have hmem : sEdgeM ((pass sEdgeM (glueFlag G))^[i] p) ∈ edgeCycle G p := by
      rw [mem_edgeCycle, RET.Convergence.TheValenceIsThePassagesPeriod.reach_iff sEdgeM_involutive
        (glueFlag_involutive G)]
      exact ⟨i, Or.inr rfl⟩
    exact hclosed _ hmem ((glueFlag_fixed_iff G _ _).mpr hfix)
  rw [hol_frame G p _ (fun i _ => hglued i), valence_is_the_period G p hclosed,
    iterate_minimalPeriod, kappa_is_holLift]

/-- **F — so they compose to the identity exactly when the valence is a multiple of four.** -/
theorem around_an_edge_is_identity_iff (G : MeshGluing M) (p : M × Flag)
    (hclosed : ∀ q ∈ edgeCycle G p, glueFlag G q ≠ q) :
    (∀ S, hol G p (valence G p) S = S) ↔ valence G p % 4 = 0 := by
  have hf := frame_keeps p.2
  have hsurj : Surjective (frame p.2) := by
    have hinj : Injective (frame p.2) := fun A B hAB => by
      have := hf A B; rw [hAB] at this
      simpa [RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves.dist] using this.symm
    exact Finite.injective_iff_surjective.mp hinj
  have hinj : Injective (frame p.2) := Finite.injective_iff_surjective.mpr hsurj
  constructor
  · intro h
    have hk : ∀ S, kappa^[valence G p] S = S := by
      intro S
      apply hinj
      rw [kappa_is_holLift, ← around_an_edge G p hclosed, h]
    by_contra hne
    have hk' : ∀ S, kappa^[valence G p % 4] S = S := fun S =>
      (kappa_iterate_mod _ S).symm.trans (hk S)
    have hlt := Nat.mod_lt (valence G p) (show 0 < 4 by norm_num)
    interval_cases h4 : valence G p % 4
    · exact hne rfl
    · exact kappa_period.2.2.1 hk'
    · exact kappa_period.2.1 hk'
    · exact kappa_period.2.2.2 hk'
  · intro h4 S
    obtain ⟨T, rfl⟩ := hsurj S
    rw [around_an_edge G p hclosed, ← kappa_is_holLift, kappa_iterate_mod, h4]; rfl

/-! ## §5 — capstone -/

/-- **F (capstone) — the transitions around an edge compose to its quarter-turns.**

(i) Every distance-keeping map is the frame of the flag it carries the reference to; carrying flags
respects composition and the exchange of faces.
(ii) The passage carries frames through the gluing and `r₀`; the crossing at a flag's exchanged face is its
frame's image of `c₀`; `κ = r₀ ∘ c₀` is the turn by `1 + i`.
(iii) Around an edge cycle with no boundary flag, of valence `d`, the transitions compose to the starting
frame after the turn of `holLift d`, and to the identity exactly when `d` is a multiple of four. -/
theorem the_transitions_around_an_edge_compose_to_its_quarter_turns :
    (∀ (h : Sub → Sub), KeepsDistance h → ∀ S, h S = frame (flagMap h ref) S) ∧
    (∀ S : Sub, kappa S = act (mk 1 1 0 0) S) ∧
    (∀ (G : MeshGluing M) (p : M × Flag), (∀ q ∈ edgeCycle G p, glueFlag G q ≠ q) →
      ∀ S, hol G p (valence G p) (frame p.2 S) = frame p.2 (act (holLift (valence G p)) S)) ∧
    (∀ (G : MeshGluing M) (p : M × Flag), (∀ q ∈ edgeCycle G p, glueFlag G q ≠ q) →
      ((∀ S, hol G p (valence G p) S = S) ↔ valence G p % 4 = 0)) :=
  ⟨eq_frame, kappa_is_the_turn_by_one_plus_i, around_an_edge, around_an_edge_is_identity_iff⟩

/-! ## Axiom footprint -/

#print axioms flagMap_comp
#print axioms flagMap_sEdge
#print axioms frame_spec
#print axioms eq_frame
#print axioms frame_sEdge
#print axioms frame_flagMap
#print axioms crossing_through_the_frame
#print axioms glueFlag_is_flagMap
#print axioms hol_frame
#print axioms kappa_is_the_turn_by_one_plus_i
#print axioms kappa_is_holLift
#print axioms around_an_edge
#print axioms around_an_edge_is_identity_iff
#print axioms the_transitions_around_an_edge_compose_to_its_quarter_turns

end RET.Convergence.TheTransitionsAroundAnEdgeComposeToItsQuarterTurns
