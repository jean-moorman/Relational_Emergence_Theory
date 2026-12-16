/-
Copyright (c) 2026 RET program. GPL-3.0.

# AMeshGluedOneFacePairAtATimeIsCoherentlyBuilt — a mesh is constructed from its unglued cells by gluing
  one face pair at a time, both faces still reaching the outside, by one crossing whose crossing back is
  its conjugate; each step takes the crossings at the glued face's corners, each where it joins what the
  stage has not joined or where it deposits a closure; every stage is a mesh gluing that reads back
  through the conjugate; and every constructed mesh is coherently built, so every vertex has at most one
  boundary closure and its composed content counts two

## §1 — a stage, from its letters

On a carrier with a turn `ρ` and an involutive crossing back `σ`: the **toggle** of letters `act` crosses
each point whose pair holds a letter and leaves the rest (`toggle`); where the letters are closed under the
crossing back it crosses exactly the letters (`toggle_eq`). Two points are **joined at the stage** when the
turn and the letters' crossings connect them (`JoinedAt`). A coherent generation's state is the turn after
the toggle (`coherent_state_eq`), its recorded pairs are letters with their crossings back
(`coherent_pairs`), and what it has joined is what the stage joins (`conn_iff_joinedAt`). So a step is
stated on the stage alone (`Takes`): a non-letter, moved by the crossing back, either not joined to its
crossing back, or on one orbit with it and depositing a closure; and a coherent generation takes it
(`coherent_takes`), and a list of such steps (`coherent_takesAll`). A coherent generation stays coherent
under any crossing back agreeing with its own on the recorded pairs (`coherent_transport`).

## §2 — gluing one face pair

From a mesh gluing and two distinct faces it leaves unglued, and a whole-level element carrying the first
face's corners onto the second's: the gluing exchanging the two faces (`glue2`), with the element on the
first and its conjugate on the second (`frame2`), is a mesh gluing (`glueAlong`). Off the two faces it is the
gluing it came from, so every flag crossing a face glued before crosses back as before
(`crossBack_glueAlong_off`). Its letters are the old letters, the positive flags crossing the first face,
and their crossings back, which are the positive flags crossing the second (`lettersOf_glueAlong_iff`).

## §3 — the construction

`Constructed G`: from the unglued cells (`unglued`), each step glues one face pair along a whole-level
element, the positive flags crossing the first face listed and taken one at a time on the stage. The two
faces are unglued at the stage, which is stepping into the outside
(`TheMeshHasOneOutside.steps_out_iff_boundary`). Every
constructed gluing reads back through the conjugate (`constructed_reverse`), and is coherently built
(`constructed_is_coherently_built`): every vertex has at most one boundary closure and its composed content
counts two (`constructed_vertex_law`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.EveryReturnStepDepositsAClosure
import RET.Convergence.EachGluedPairCarriesOneCrossing
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace RET.Convergence.AMeshGluedOneFacePairAtATimeIsCoherentlyBuilt

open Equiv Equiv.Perm
open RET.Convergence.TheExchangesThatConnectMustReturn (Conn conn_equivalence cyc parts)
open RET.Convergence.TheStarsExchangesArrangeItsEdgeCycles (withPair letters)
open RET.Convergence.TheGeneratedStarReturnsAsTheArrow (turnPairs mem_turnPairs mem_turnPairs_iff)
open RET.Convergence.CoherentGenerationKeepsOneReturnLegPerVertex
  (Coherent Boundary coherent_joined CoherentlyBuilt at_most_one_boundary_closure composed_counts_two)
open RET.Convergence.AMeshBuiltByItsTwoLegsReturnsAsTheArrow
  (generated_spec turnInvG crossBackF crossBackPerm crossBackF_involutive crossBackF_of_glued lettersOf)
open RET.Convergence.EveryReturnStepDepositsAClosure (DepositsClosure back_condition_iff_deposits)

/-! ## §1 — a stage, from its letters -/

section stage

variable {X : Type} [Fintype X] [DecidableEq X] {ρ σ : Perm X}

/-- The **toggle** of letters: cross each point whose pair holds a letter, leave the rest. -/
def toggle (σ : Perm X) (hσ2 : ∀ x, σ (σ x) = x) (act : X → Bool) : Perm X where
  toFun x := if (act x || act (σ x)) = true then σ x else x
  invFun x := if (act x || act (σ x)) = true then σ x else x
  left_inv x := by
    by_cases h : (act x || act (σ x)) = true
    · have h' : (act (σ x) || act x) = true := by rw [Bool.or_comm]; exact h
      simp only [h, h', ↓reduceIte, hσ2]
    · simp only [h, ↓reduceIte, Bool.false_eq_true]
  right_inv x := by
    by_cases h : (act x || act (σ x)) = true
    · have h' : (act (σ x) || act x) = true := by rw [Bool.or_comm]; exact h
      simp only [h, h', ↓reduceIte, hσ2]
    · simp only [h, ↓reduceIte, Bool.false_eq_true]

/-- **F — with the letters closed under the crossing back, the toggle crosses exactly the letters.** -/
theorem toggle_eq (hσ2 : ∀ x, σ (σ x) = x) {act : X → Bool} (hsymm : ∀ x, act (σ x) = act x) (x : X) :
    toggle σ hσ2 act x = if act x = true then σ x else x := by
  show (if (act x || act (σ x)) = true then σ x else x) = _
  rw [hsymm, Bool.or_self]

/-- Two points are **joined at the stage**: the turn and the letters' crossings connect them. -/
def JoinedAt (ρ σ : Perm X) (act : X → Bool) : X → X → Prop :=
  Relation.EqvGen (fun u v => v = ρ u ∨ (act u = true ∧ v = σ u))

variable (hσ2 : ∀ x, σ (σ x) = x)
include hσ2

/-- **F — a coherent generation's state is the turn after the toggle.** -/
theorem coherent_state_eq {P : Perm X} {act : X → Bool} {L : List (X × X)} (hc : Coherent ρ σ P act L) :
    P = ρ * toggle σ hσ2 act := by
  obtain ⟨hspec, hsymm⟩ := generated_spec hσ2 hc.toGenerated
  ext x
  rw [hspec, Perm.mul_apply, toggle_eq hσ2 hsymm]

omit hσ2 in
/-- **F — a coherent generation's recorded pairs are letters with their crossings back.** -/
theorem coherent_pairs {P : Perm X} {act : X → Bool} {L : List (X × X)} (hc : Coherent ρ σ P act L) :
    ∀ p ∈ L, p.2 = σ p.1 ∧ act p.1 = true := by
  induction hc with
  | start => intro p hp; simp at hp
  | @forward P act L a _ _ _ ih =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨rfl, by simp [withPair]⟩
      · obtain ⟨h1, h2⟩ := ih p hp
        exact ⟨h1, by simp [withPair, h2]⟩
  | @back P act L a _ _ _ _ ih =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨rfl, by simp [withPair]⟩
      · obtain ⟨h1, h2⟩ := ih p hp
        exact ⟨h1, by simp [withPair, h2]⟩

/-- **F — WHAT A COHERENT GENERATION HAS JOINED IS WHAT ITS STAGE JOINS.** -/
theorem conn_iff_joinedAt {P : Perm X} {act : X → Bool} {L : List (X × X)} (hc : Coherent ρ σ P act L)
    (x y : X) : Conn (L ++ turnPairs ρ) x y ↔ JoinedAt ρ σ act x y := by
  constructor
  · intro h
    induction h with
    | rel u v huv =>
        rcases List.mem_append.mp huv with h | h
        · obtain ⟨h1, h2⟩ := coherent_pairs hc _ h
          exact Relation.EqvGen.rel _ _ (Or.inr ⟨h2, h1⟩)
        · rw [mem_turnPairs_iff] at h
          exact Relation.EqvGen.rel _ _ (Or.inl h)
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  · intro h
    induction h with
    | rel u v huv =>
        rcases huv with h | ⟨ha, h⟩
        · subst h
          exact Relation.EqvGen.rel _ _ (List.mem_append_right _ (mem_turnPairs ρ u))
        · subst h; exact coherent_joined hσ2 hc u ha
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

omit hσ2 in
/-- A **step at the stage**: a non-letter, moved by the crossing back, either not joined to its crossing
back, or on one orbit with it and depositing a closure. -/
def Takes (ρ σ : Perm X) (hσ2 : ∀ x, σ (σ x) = x) (act : X → Bool) (a : X) : Prop :=
  act a = false ∧ σ a ≠ a ∧
    (¬ JoinedAt ρ σ act a (σ a) ∨
      (SameCycle (ρ * toggle σ hσ2 act) a (σ a) ∧ DepositsClosure σ (ρ * toggle σ hσ2 act) act a))

/-- **F — A COHERENT GENERATION TAKES A STEP STATED AT ITS STAGE.** -/
theorem coherent_takes {P : Perm X} {act : X → Bool} {L : List (X × X)} (hc : Coherent ρ σ P act L)
    {a : X} (ht : Takes ρ σ hσ2 act a) :
    Coherent ρ σ (P * swap a (σ a)) (withPair act a (σ a)) ((a, σ a) :: L) := by
  obtain ⟨ha, -, hf | ⟨hs, hd⟩⟩ := ht
  · exact Coherent.forward hc ha (fun h => hf ((conn_iff_joinedAt hσ2 hc a (σ a)).mp h))
  · rw [← coherent_state_eq hσ2 hc] at hs hd
    exact Coherent.back hc ha hs ((back_condition_iff_deposits σ P act a).mpr hd)

omit hσ2 in
/-- The letters after a list of steps. -/
def actAfter (σ : Perm X) : (X → Bool) → List X → X → Bool
  | act, [] => act
  | act, a :: l => actAfter σ (withPair act a (σ a)) l

omit hσ2 in
/-- A **list of steps at the stage**, each taken at the stage the previous ones leave. -/
def TakesAll (ρ σ : Perm X) (hσ2 : ∀ x, σ (σ x) = x) : (X → Bool) → List X → Prop
  | _, [] => True
  | act, a :: l => Takes ρ σ hσ2 act a ∧ TakesAll ρ σ hσ2 (withPair act a (σ a)) l

/-- **F — A COHERENT GENERATION TAKES A LIST OF STEPS STATED AT ITS STAGES.** -/
theorem coherent_takesAll : ∀ (l : List X) {P : Perm X} {act : X → Bool} {L : List (X × X)},
    Coherent ρ σ P act L → TakesAll ρ σ hσ2 act l →
    ∃ (P' : Perm X) (L' : List (X × X)), Coherent ρ σ P' (actAfter σ act l) L'
  | [], P, act, L, hc, _ => ⟨P, L, hc⟩
  | a :: l, P, act, L, hc, ⟨ht, hl⟩ => coherent_takesAll l (coherent_takes hσ2 hc ht) hl

omit hσ2 in
/-- **F — the letters after a list of steps: the old ones, the steps, and their crossings back.** -/
theorem actAfter_iff : ∀ (l : List X) (act : X → Bool) (p : X),
    actAfter σ act l p = true ↔ act p = true ∨ ∃ a ∈ l, p = a ∨ p = σ a
  | [], act, p => by simp [actAfter]
  | a :: l, act, p => by
      rw [actAfter, actAfter_iff l]
      simp only [withPair, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro ((⟨h | h⟩ | h) | ⟨b, hb, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨a, Or.inl rfl, Or.inl h⟩
        · exact Or.inr ⟨a, Or.inl rfl, Or.inr h⟩
        · exact Or.inr ⟨b, Or.inr hb, h⟩
      · rintro (h | ⟨b, rfl | hb, h⟩)
        · exact Or.inl (Or.inl (Or.inl h))
        · rcases h with h | h
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨b, hb, h⟩

omit hσ2 in
/-- **F — A COHERENT GENERATION STAYS COHERENT UNDER A CROSSING BACK AGREEING ON ITS RECORDED PAIRS.** -/
theorem coherent_transport {σ' : Perm X} {P : Perm X} {act : X → Bool} {L : List (X × X)}
    (hc : Coherent ρ σ P act L) : (∀ p ∈ L, σ' p.1 = σ p.1) → Coherent ρ σ' P act L := by
  induction hc with
  | start => intro _; exact Coherent.start
  | @forward P act L a hc' ha hn ih =>
      intro h
      have ha' : σ' a = σ a := h (a, σ a) List.mem_cons_self
      have hnew := Coherent.forward (σ := σ') (ih (fun p hp => h p (List.mem_cons_of_mem _ hp))) ha
        (by rw [ha']; exact hn)
      rwa [ha'] at hnew
  | @back P act L a hc' ha hs hcoh ih =>
      intro h
      have ha' : σ' a = σ a := h (a, σ a) List.mem_cons_self
      have hnew := Coherent.back (σ := σ') (ih (fun p hp => h p (List.mem_cons_of_mem _ hp))) ha
        (by rw [ha']; exact hs) (by rw [ha']; exact hcoh)
      rwa [ha'] at hnew

end stage

/-! ## §2 — gluing one face pair -/

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (HH)
open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves (Sub Face onFace)
open RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels (levelElements mk)
open RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce (inv)
open RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary
  (MeshGluing Flag flagFace sEdge sFace glueFlag glueFlag_of_fixed glueFlag_of_ne cmap legImage)
open RET.Convergence.TheGluingReadsBackThroughTheConjugate
  (Positive crossTok crossed_from_both_sides reading_back_undoes_it)
open RET.Convergence.EachGluedPairCarriesOneCrossing (inv_mem inv_inv' cmap_inv_right inv_carries)

variable {M : Type} [Fintype M] [DecidableEq M]

theorem one_mem : mk 1 0 0 0 ∈ levelElements := by decide

/-- **The unglued cells**: no face glued. -/
def unglued : MeshGluing M where
  glue := id
  involutive := fun _ => rfl
  frame := fun _ => mk 1 0 0 0
  frame_mem := fun _ => one_mem
  carries := fun z hz => absurd rfl hz
  back := fun z hz => absurd rfl hz

/-- The gluing exchanging two faces, the gluing it came from elsewhere. -/
def glue2 (G : MeshGluing M) (z z' w : M × Face) : M × Face :=
  if w = z then z' else if w = z' then z else G.glue w

/-- The element on the first face, its conjugate on the second, the old frames elsewhere. -/
def frame2 (G : MeshGluing M) (z z' : M × Face) (x : HH) (w : M × Face) : HH :=
  if w = z then x else if w = z' then inv x else G.frame w

section glueAlong

variable (G : MeshGluing M) {z z' : M × Face} (hz : G.glue z = z) (hz' : G.glue z' = z') (hne : z ≠ z')

theorem glue2_z : glue2 G z z' z = z' := by simp [glue2]

include hne in
theorem glue2_z' : glue2 G z z' z' = z := by simp [glue2, hne.symm]

theorem glue2_off {w : M × Face} (h1 : w ≠ z) (h2 : w ≠ z') : glue2 G z z' w = G.glue w := by
  simp [glue2, h1, h2]

theorem frame2_z (x : HH) : frame2 G z z' x z = x := by simp [frame2]

include hne in
theorem frame2_z' (x : HH) : frame2 G z z' x z' = inv x := by simp [frame2, hne.symm]

theorem frame2_off (x : HH) {w : M × Face} (h1 : w ≠ z) (h2 : w ≠ z') :
    frame2 G z z' x w = G.frame w := by simp [frame2, h1, h2]

include hz hz' in
/-- A face glued before is neither of the two. -/
theorem glued_off {w : M × Face} (hw : G.glue w ≠ w) : w ≠ z ∧ w ≠ z' :=
  ⟨fun h => hw (by rw [h, hz]), fun h => hw (by rw [h, hz'])⟩

include hz hz' in
/-- Nor is the face across from one glued before. -/
theorem glued_across_off {w : M × Face} (hw : G.glue w ≠ w) : G.glue w ≠ z ∧ G.glue w ≠ z' :=
  ⟨fun h => hw (by
      have e : w = z := by
        calc w = G.glue (G.glue w) := (G.involutive w).symm
          _ = G.glue z := by rw [h]
          _ = z := hz
      rw [h, e]),
   fun h => hw (by
      have e : w = z' := by
        calc w = G.glue (G.glue w) := (G.involutive w).symm
          _ = G.glue z' := by rw [h]
          _ = z' := hz'
      rw [h, e])⟩

include hz hz' hne in
theorem glue2_involutive : Function.Involutive (glue2 G z z') := by
  intro w
  by_cases h1 : w = z
  · subst h1; rw [glue2_z, glue2_z' G hne]
  · by_cases h2 : w = z'
    · subst h2; rw [glue2_z' G hne, glue2_z]
    · by_cases hw : G.glue w = w
      · rw [glue2_off G h1 h2, hw, glue2_off G h1 h2, hw]
      · obtain ⟨g1, g2⟩ := glued_across_off G hz hz' hw
        rw [glue2_off G h1 h2, glue2_off G g1 g2, G.involutive]

/-- **The gluing along one face pair**: a mesh gluing. -/
def glueAlong (x : HH) (hx : x ∈ levelElements)
    (hcarry : ∀ S, onFace z.2 S = true → onFace z'.2 (cmap x S) = true) : MeshGluing M where
  glue := glue2 G z z'
  involutive := glue2_involutive G hz hz' hne
  frame := frame2 G z z' x
  frame_mem := by
    intro w
    by_cases h1 : w = z
    · subst h1; rw [frame2_z]; exact hx
    · by_cases h2 : w = z'
      · subst h2; rw [frame2_z' G hne]; exact inv_mem x hx
      · rw [frame2_off G x h1 h2]; exact G.frame_mem w
  carries := by
    intro w hw S hS
    by_cases h1 : w = z
    · subst h1; rw [glue2_z, frame2_z]; exact hcarry S hS
    · by_cases h2 : w = z'
      · subst h2; rw [glue2_z' G hne, frame2_z' G hne]
        exact inv_carries x hx z.2 w.2 hcarry S hS
      · rw [glue2_off G h1 h2] at hw ⊢
        rw [frame2_off G x h1 h2]
        exact G.carries w hw S hS
  back := by
    intro w hw S hS
    by_cases h1 : w = z
    · subst h1; rw [glue2_z, frame2_z, frame2_z' G hne]; exact reading_back_undoes_it x hx S
    · by_cases h2 : w = z'
      · subst h2; rw [glue2_z' G hne, frame2_z, frame2_z' G hne]; exact cmap_inv_right x hx S
      · rw [glue2_off G h1 h2] at hw ⊢
        obtain ⟨g1, g2⟩ := glued_across_off G hz hz' hw
        rw [frame2_off G x h1 h2, frame2_off G x g1 g2]
        exact G.back w hw S hS

end glueAlong

/-- **F — a flag's gluing depends only on its face's gluing and frame.** -/
theorem glueFlag_congr {G G' : MeshGluing M} (p : M × Flag)
    (hg : G.glue (p.1, flagFace p.2) = G'.glue (p.1, flagFace p.2))
    (hf : G.frame (p.1, flagFace p.2) = G'.frame (p.1, flagFace p.2)) :
    glueFlag G p = glueFlag G' p := by
  by_cases hw : G.glue (p.1, flagFace p.2) = (p.1, flagFace p.2)
  · rw [glueFlag_of_fixed G p hw, glueFlag_of_fixed G' p (by rw [← hg]; exact hw)]
  · have hw' : G'.glue (p.1, flagFace p.2) ≠ (p.1, flagFace p.2) := by rw [← hg]; exact hw
    rw [glueFlag_of_ne G p hw, glueFlag_of_ne G' p hw']
    refine Prod.ext ?_ (Prod.ext ?_ (Subtype.ext (Prod.ext ?_ ?_)))
    · show (G.glue _).1 = (G'.glue _).1; rw [hg]
    · show cmap (G.frame _) p.2.1 = cmap (G'.frame _) p.2.1; rw [hf]
    · show legImage (G.frame _) p.2.1 p.2.2.1.1 = legImage (G'.frame _) p.2.1 p.2.2.1.1; rw [hf]
    · show (G.glue _).2.1 = (G'.glue _).2.1; rw [hg]

/-- **F — a flag's crossing back depends only on its crossed face's gluing and frame.** -/
theorem crossBackF_congr {G G' : MeshGluing M} (p : M × Flag)
    (hg : G.glue (crossTok p) = G'.glue (crossTok p))
    (hf : G.frame (crossTok p) = G'.frame (crossTok p)) :
    crossBackF G p = crossBackF G' p := by
  have e := glueFlag_congr (G := G) (G' := G') (p.1, sEdge p.2) hg hf
  unfold crossBackF
  have hg' : G.glue (p.1, flagFace (sEdge p.2)) = G'.glue (p.1, flagFace (sEdge p.2)) := hg
  rw [hg', e]

section glueAlongFlags

variable (G : MeshGluing M) {z z' : M × Face} (hz : G.glue z = z) (hz' : G.glue z' = z') (hne : z ≠ z')
  (x : HH) (hx : x ∈ levelElements)
  (hcarry : ∀ S, onFace z.2 S = true → onFace z'.2 (cmap x S) = true)

include hz hz' in
/-- **F — EVERY FLAG CROSSING A FACE GLUED BEFORE CROSSES BACK AS BEFORE.** -/
theorem crossBack_glueAlong_off (p : M × Flag) (hp : G.glue (crossTok p) ≠ crossTok p) :
    crossBackF (glueAlong G hz hz' hne x hx hcarry) p = crossBackF G p := by
  obtain ⟨h1, h2⟩ := glued_off G hz hz' hp
  refine crossBackF_congr p ?_ ?_
  · exact glue2_off G h1 h2
  · exact frame2_off G x h1 h2

/-- The flags crossing the first face, positive. -/
def OnFirst (z : M × Face) (p : M × Flag) : Prop := Positive p.2 ∧ crossTok p = z

include hz hz' hne in
/-- **F — a positive flag crossing the first face crosses back to a positive flag crossing the
second.** -/
theorem crossBack_first (q : M × Flag) (hq : OnFirst z q) :
    Positive (crossBackF (glueAlong G hz hz' hne x hx hcarry) q).2 ∧
    crossTok (crossBackF (glueAlong G hz hz' hne x hx hcarry) q) = z' := by
  set G' := glueAlong G hz hz' hne x hx hcarry
  have hzz : G'.glue (crossTok q) ≠ crossTok q := by
    rw [hq.2]; show glue2 G z z' z ≠ z; rw [glue2_z]; exact hne.symm
  obtain ⟨-, hpos, htok⟩ := crossed_from_both_sides G' q hq.1 hzz
  rw [crossBackF_of_glued G' q hzz]
  refine ⟨hpos, ?_⟩
  show crossTok ((glueFlag G' (q.1, sEdge q.2)).1, sEdge (sFace (glueFlag G' (q.1, sEdge q.2)).2)) = z'
  rw [htok, hq.2]
  show glue2 G z z' z = z'
  exact glue2_z G

include hz hz' hne in
/-- **F — and a positive flag crossing the second face crosses back to one crossing the first.** -/
theorem crossBack_second (p : M × Flag) (hpos : Positive p.2) (hp : crossTok p = z') :
    OnFirst z (crossBackF (glueAlong G hz hz' hne x hx hcarry) p) := by
  set G' := glueAlong G hz hz' hne x hx hcarry
  have hzz : G'.glue (crossTok p) ≠ crossTok p := by
    rw [hp]; show glue2 G z z' z' ≠ z'; rw [glue2_z' G hne]; exact hne
  obtain ⟨-, hpos', htok⟩ := crossed_from_both_sides G' p hpos hzz
  rw [crossBackF_of_glued G' p hzz]
  refine ⟨hpos', ?_⟩
  show crossTok ((glueFlag G' (p.1, sEdge p.2)).1, sEdge (sFace (glueFlag G' (p.1, sEdge p.2)).2)) = z
  rw [htok, hp]
  show glue2 G z z' z' = z
  exact glue2_z' G hne

include hz hz' hne in
/-- **F — THE LETTERS AFTER THE STEP: the old letters, the positive flags crossing the first face, and
their crossings back.** -/
theorem lettersOf_glueAlong_iff (l : List (M × Flag)) (hl : ∀ p, p ∈ l ↔ OnFirst z p) (p : M × Flag) :
    lettersOf (glueAlong G hz hz' hne x hx hcarry) p = true ↔
      lettersOf G p = true ∨
        ∃ a ∈ l, p = a ∨ p = crossBackF (glueAlong G hz hz' hne x hx hcarry) a := by
  set G' := glueAlong G hz hz' hne x hx hcarry
  have hσ2 := crossBackF_involutive G'
  unfold lettersOf
  simp only [decide_eq_true_eq]
  have hg : ∀ w, G'.glue w ≠ w ↔ (G.glue w ≠ w ∨ w = z ∨ w = z') := by
    intro w
    show glue2 G z z' w ≠ w ↔ _
    by_cases h1 : w = z
    · subst h1; rw [glue2_z]; exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => hne.symm⟩
    · by_cases h2 : w = z'
      · subst h2; rw [glue2_z' G hne]; exact ⟨fun _ => Or.inr (Or.inr rfl), fun _ => hne⟩
      · rw [glue2_off G h1 h2]
        exact ⟨Or.inl, fun h => by rcases h with h | h | h; exacts [h, absurd h h1, absurd h h2]⟩
  constructor
  · rintro ⟨hpos, hglued⟩
    rcases (hg _).mp hglued with h | h | h
    · exact Or.inl ⟨hpos, h⟩
    · exact Or.inr ⟨p, (hl p).mpr ⟨hpos, h⟩, Or.inl rfl⟩
    · refine Or.inr ⟨crossBackF G' p, (hl _).mpr (crossBack_second G hz hz' hne x hx hcarry p hpos h),
        Or.inr (hσ2 p).symm⟩
  · rintro (⟨hpos, h⟩ | ⟨a, ha, hpa | hpa⟩)
    · exact ⟨hpos, (hg _).mpr (Or.inl h)⟩
    · obtain ⟨hpos, hfa⟩ := (hl a).mp ha
      have htok : crossTok p = z := by rw [hpa]; exact hfa
      exact ⟨by rw [hpa]; exact hpos, (hg (crossTok p)).mpr (Or.inr (Or.inl htok))⟩
    · obtain ⟨hpos, hfa⟩ := crossBack_first G hz hz' hne x hx hcarry a ((hl a).mp ha)
      have htok : crossTok p = z' := by rw [hpa]; exact hfa
      exact ⟨by rw [hpa]; exact hpos, (hg (crossTok p)).mpr (Or.inr (Or.inr htok))⟩

end glueAlongFlags

/-! ## §3 — the construction -/

/-- A mesh is **constructed** from its unglued cells by gluing one face pair at a time: both faces still
unglued, a whole-level element carrying the first face's corners onto the second's, and the positive flags
crossing the first face taken one at a time, each a step at the stage. -/
inductive Constructed : MeshGluing M → Prop
  | start : Constructed unglued
  | step {G : MeshGluing M} {z z' : M × Face} {x : HH} (hc : Constructed G) (hz : G.glue z = z)
      (hz' : G.glue z' = z') (hne : z ≠ z') (hx : x ∈ levelElements)
      (hcarry : ∀ S, onFace z.2 S = true → onFace z'.2 (cmap x S) = true)
      (l : List (M × Flag)) (hl : ∀ p, p ∈ l ↔ OnFirst z p)
      (hadm : TakesAll (turnInvG (M := M)) (crossBackPerm (glueAlong G hz hz' hne x hx hcarry))
        (crossBackF_involutive _) (lettersOf G) l) :
      Constructed (glueAlong G hz hz' hne x hx hcarry)

/-- **F — EVERY CONSTRUCTED GLUING READS BACK THROUGH THE CONJUGATE.** -/
theorem constructed_reverse {G : MeshGluing M} (hc : Constructed G) :
    ∀ w, G.glue w ≠ w → G.frame (G.glue w) = inv (G.frame w) := by
  induction hc with
  | start => intro w hw; exact absurd rfl hw
  | @step G z z' x _ hz hz' hne hx hcarry l hl hadm ih =>
      intro w hw
      show frame2 G z z' x (glue2 G z z' w) = inv (frame2 G z z' x w)
      by_cases h1 : w = z
      · subst h1; rw [glue2_z, frame2_z, frame2_z' G hne]
      · by_cases h2 : w = z'
        · subst h2; rw [glue2_z' G hne, frame2_z, frame2_z' G hne, inv_inv' x hx]
        · have hw' : G.glue w ≠ w := by
            have : glue2 G z z' w ≠ w := hw
            rwa [glue2_off G h1 h2] at this
          obtain ⟨g1, g2⟩ := glued_across_off G hz hz' hw'
          rw [glue2_off G h1 h2, frame2_off G x g1 g2, frame2_off G x h1 h2]
          exact ih w hw'

theorem lettersOf_unglued : lettersOf (unglued (M := M)) = fun _ => false := by
  funext p
  unfold lettersOf
  simp [unglued]

/-- **F — EVERY CONSTRUCTED GLUING IS COHERENTLY BUILT.** -/
theorem constructed_is_coherently_built {G : MeshGluing M} (hc : Constructed G) : CoherentlyBuilt G := by
  induction hc with
  | start =>
      refine ⟨turnInvG, [], ?_⟩
      rw [lettersOf_unglued]
      exact Coherent.start
  | @step G z z' x _ hz hz' hne hx hcarry l hl hadm ih =>
      obtain ⟨P, L, hco⟩ := ih
      set G' := glueAlong G hz hz' hne x hx hcarry
      have hσ2 : ∀ p, crossBackPerm G (crossBackPerm G p) = p := crossBackF_involutive G
      have htr : Coherent turnInvG (crossBackPerm G') P (lettersOf G) L := by
        apply coherent_transport hco
        intro p hp
        obtain ⟨-, hlet⟩ := coherent_pairs hco p hp
        unfold lettersOf at hlet
        simp only [decide_eq_true_eq] at hlet
        exact crossBack_glueAlong_off G hz hz' hne x hx hcarry p.1 hlet.2
      obtain ⟨P', L', hfin⟩ := coherent_takesAll (crossBackF_involutive G') l htr hadm
      refine ⟨P', L', ?_⟩
      have hact : actAfter (crossBackPerm G') (lettersOf G) l = lettersOf G' := by
        funext p
        apply Bool.eq_iff_iff.mpr
        rw [actAfter_iff, lettersOf_glueAlong_iff G hz hz' hne x hx hcarry l hl]
        rfl
      rwa [hact] at hfin

/-- **F — SO EVERY VERTEX OF A CONSTRUCTED GLUING HAS AT MOST ONE BOUNDARY CLOSURE, AND ITS COMPOSED
CONTENT COUNTS TWO.** -/
theorem constructed_vertex_law {G : MeshGluing M} (hc : Constructed G) (v : M × Sub) :
    RET.Convergence.AVertexsBoundaryClosuresAreItsOneReturnLeg.kOf
        (RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo.rho (G := G) v)⁻¹
        (RET.Convergence.EveryVertexOfABuiltMeshCountsTwo.crossBackV v) ≤ 1 ∧
    ((2 * cyc (RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo.rho (G := G) v)
        : ℤ) -
      letters (fun x : RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo.StarFlag
        G v => lettersOf G x.1) +
      2 * parts (RET.Convergence.AVertexsBoundaryClosuresAreItsOneReturnLeg.Composed
        (RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo.rho (G := G) v)⁻¹
        (RET.Convergence.EveryVertexOfABuiltMeshCountsTwo.crossBackV v)) = 4) :=
  ⟨at_most_one_boundary_closure (constructed_is_coherently_built hc) v,
   composed_counts_two (constructed_is_coherently_built hc) v⟩

/-! ## §4 — capstone -/

/-- **F (capstone) — a mesh glued one face pair at a time is coherently built.**

(i) A coherent generation takes every step stated at its stage — a non-letter not joined to its crossing
back, or on one orbit with it depositing a closure — and stays coherent under a crossing back agreeing on
its recorded pairs.
(ii) Gluing two unglued faces along a whole-level element is a mesh gluing, which keeps every earlier
crossing back, and whose letters are the old ones, the positive flags crossing the first face, and their
crossings back.
(iii) Every gluing constructed one face pair at a time reads back through the conjugate and is coherently
built, so every vertex has at most one boundary closure and its composed content counts two. -/
theorem a_mesh_glued_one_face_pair_at_a_time_is_coherently_built :
    (∀ {N : Type} [Fintype N] [DecidableEq N] {G : MeshGluing N}, Constructed G →
      ∀ w, G.glue w ≠ w → G.frame (G.glue w) = inv (G.frame w)) ∧
    (∀ {N : Type} [Fintype N] [DecidableEq N] {G : MeshGluing N}, Constructed G → CoherentlyBuilt G) :=
  ⟨fun hc => constructed_reverse hc, fun hc => constructed_is_coherently_built hc⟩

/-! ## Axiom footprint -/

#print axioms toggle_eq
#print axioms coherent_state_eq
#print axioms coherent_pairs
#print axioms conn_iff_joinedAt
#print axioms coherent_takes
#print axioms coherent_takesAll
#print axioms actAfter_iff
#print axioms coherent_transport
#print axioms glueAlong
#print axioms crossBack_glueAlong_off
#print axioms crossBack_first
#print axioms crossBack_second
#print axioms lettersOf_glueAlong_iff
#print axioms constructed_reverse
#print axioms constructed_is_coherently_built
#print axioms constructed_vertex_law
#print axioms a_mesh_glued_one_face_pair_at_a_time_is_coherently_built

end RET.Convergence.AMeshGluedOneFacePairAtATimeIsCoherentlyBuilt
