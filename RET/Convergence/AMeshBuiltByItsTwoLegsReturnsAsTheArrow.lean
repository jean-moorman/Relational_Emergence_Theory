/-
Copyright (c) 2026 RET program. GPL-3.0.

# AMeshBuiltByItsTwoLegsReturnsAsTheArrow — a mesh is built when its corners' crossings, each taken with
  its crossing back, can be taken one at a time, each where the pair joins two points not yet joined or
  where both lie on one closure; a generation restricts to every part its turn and crossing back keep;
  so in a built mesh every interior vertex's star is generated and returns as the arrow, and a built mesh
  is a returning gluing

## §1 — restriction

For a part `V` of the carrier kept by the turn and by the crossing back: a generation's state keeps it
(`preserves_of_spec`), what the restricted pairs join is joined in the carrier (`conn_restrict`), and a
generation restricts to `V` (`generated_restrict`): a pair taken inside `V` is a step of the restricted
generation of the same kind, and a pair taken outside `V` leaves the restricted state as it was.

## §2 — the mesh's flags

On all flags of a mesh: the **turn back** at each corner (`turnInvG`); the **crossing back**
(`crossBackF`), which at a flag whose crossed face is glued is the flag of the cell across that crosses the
same face back, and elsewhere the flag itself; it is an involution (`crossBackF_involutive`). The
**letters** of a mesh are the flags of positive reading whose crossed face is glued (`lettersOf`).

## §3 — a built mesh

`Built G`: the mesh's letters are generated from the turn back by the crossing back — every glued
corner's crossing is taken in some order, each where it joins two points not yet joined or where both lie
on one closure.

## §4 — every interior vertex returns as the arrow

At an interior vertex the vertex's flags are kept by the turn back and the crossing back
(`vertex_kept_by_turn`, `vertex_kept_by_crossBack`), where they are the vertex's inverse turn and crossing
back (`restrict_turn`, `restrict_crossBack`), and every one is a letter. So a built mesh's interior stars
are generated (`built_star_generated`), every interior vertex returns as the arrow
(`built_returns_as_the_arrow`), and a built mesh is a returning gluing (`Built.toReturningGluing`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheGeneratedStarReturnsAsTheArrow
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.AMeshBuiltByItsTwoLegsReturnsAsTheArrow

open Equiv Equiv.Perm
open RET.Convergence.TheExchangesThatConnectMustReturn (Conn conn_equivalence)
open RET.Convergence.TheStarsExchangesArrangeItsEdgeCycles (withPair withPair_off spec_step symm_step)
open RET.Convergence.TheGeneratedStarReturnsAsTheArrow
  (turnPairs mem_turnPairs mem_turnPairs_iff Generated StarGenerated returns_as_the_arrow_iff_generated)

/-! ## §1 — restriction -/

section restrict

variable {X : Type*} [Fintype X] [DecidableEq X] {ρ σ : Perm X}

/-- **F — a generation's state turns after crossing each letter's face, and its letters are closed under
the crossing back.** -/
theorem generated_spec (hσ2 : ∀ x, σ (σ x) = x) {P : Perm X} {act : X → Bool} {L : List (X × X)}
    (hg : Generated ρ σ P act L) :
    (∀ x, P x = ρ (if act x then σ x else x)) ∧ (∀ x, act (σ x) = act x) := by
  induction hg with
  | start => exact ⟨fun x => by simp, fun x => rfl⟩
  | @forward P act L a _ ha _ ih =>
      have hb : act (σ a) = false := by rw [ih.2]; exact ha
      exact ⟨spec_step hσ2 ih.1 ha hb, symm_step hσ2 ih.2 a⟩
  | @back P act L a _ ha _ ih =>
      have hb : act (σ a) = false := by rw [ih.2]; exact ha
      exact ⟨spec_step hσ2 ih.1 ha hb, symm_step hσ2 ih.2 a⟩

variable (V : X → Prop) [DecidablePred V]
  (hρ : ∀ x, V (ρ x) ↔ V x) (hσ : ∀ x, V (σ x) ↔ V x)
include hρ hσ

/-- **F — a state turning after crossing each letter's face keeps every part the turn and the crossing back
keep.** -/
theorem preserves_of_spec {P : Perm X} {act : X → Bool}
    (hspec : ∀ x, P x = ρ (if act x then σ x else x)) : ∀ x, V (P x) ↔ V x := by
  intro x
  rw [hspec]
  split_ifs
  · rw [hρ, hσ]
  · rw [hρ]

/-- The recorded pairs inside the part. -/
def restrictList (L : List (X × X)) : List ({x // V x} × {x // V x}) :=
  L.filterMap fun p => if h : V p.1 ∧ V p.2 then some (⟨p.1, h.1⟩, ⟨p.2, h.2⟩) else none

/-- **F — what the restricted pairs join is joined in the carrier.** -/
theorem conn_restrict (L : List (X × X)) {x y : {x // V x}}
    (h : Conn (restrictList V L ++ turnPairs (ρ.subtypePerm hρ)) x y) :
    Conn (L ++ turnPairs ρ) x.1 y.1 := by
  induction h with
  | rel u w huw =>
      rcases List.mem_append.mp huw with h | h
      · unfold restrictList at h
        rw [List.mem_filterMap] at h
        obtain ⟨p, hp, hpe⟩ := h
        split_ifs at hpe with hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hpe
        obtain ⟨rfl, rfl⟩ := hpe
        exact Relation.EqvGen.rel _ _ (List.mem_append_left _ hp)
      · rw [mem_turnPairs_iff] at h
        subst h
        exact Relation.EqvGen.rel _ _ (List.mem_append_right _ (mem_turnPairs ρ u.1))
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

theorem swap_val {a b : X} (ha : V a) (hb : V b) (x : {x // V x}) :
    (swap (⟨a, ha⟩ : {x // V x}) ⟨b, hb⟩ x).1 = swap a b x.1 := by
  have := (Subtype.val_injective (p := V)).swap_apply ⟨a, ha⟩ ⟨b, hb⟩ x
  exact this.symm

/-- **F — A GENERATION RESTRICTS TO EVERY PART THE TURN AND THE CROSSING BACK KEEP.** -/
theorem generated_restrict (hσ2 : ∀ x, σ (σ x) = x) {P : Perm X} {act : X → Bool}
    {L : List (X × X)} (hg : Generated ρ σ P act L) (hP : ∀ x, V (P x) ↔ V x) :
    Generated (ρ.subtypePerm hρ) (σ.subtypePerm hσ) (P.subtypePerm hP) (fun x => act x.1)
      (restrictList V L) := by
  revert hP
  induction hg with
  | start => intro hP; exact Generated.start
  | @forward P act L a hg' ha hn ih =>
      intro hP
      have hP0 := preserves_of_spec V hρ hσ (generated_spec hσ2 hg').1
      by_cases hV : V a
      · have hVb : V (σ a) := (hσ a).mpr hV
        have e1 : (P * swap a (σ a)).subtypePerm hP =
            P.subtypePerm hP0 * swap ⟨a, hV⟩ (σ.subtypePerm hσ ⟨a, hV⟩) := by
          ext x
          simp only [subtypePerm_apply, Perm.mul_apply]
          rw [swap_val V hρ hσ hV hVb]
        have e2 : (fun x : {x // V x} => withPair act a (σ a) x.1) =
            withPair (fun x => act x.1) ⟨a, hV⟩ (σ.subtypePerm hσ ⟨a, hV⟩) := by
          funext x
          simp only [withPair, subtypePerm_apply, Subtype.ext_iff]
        have e3 : restrictList V ((a, σ a) :: L) =
            (⟨a, hV⟩, σ.subtypePerm hσ ⟨a, hV⟩) :: restrictList V L := by
          rw [restrictList, List.filterMap_cons, dif_pos ⟨hV, hVb⟩]; rfl
        rw [e1, e2, e3]
        exact Generated.forward (ih hP0) ha (fun hc => hn (conn_restrict V hρ hσ L hc))
      · have hVb : ¬ V (σ a) := fun h => hV ((hσ a).mp h)
        have e1 : (P * swap a (σ a)).subtypePerm hP = P.subtypePerm hP0 := by
          ext x
          simp only [subtypePerm_apply, Perm.mul_apply]
          rw [swap_apply_of_ne_of_ne (fun h => hV (by rw [← h]; exact x.2)) (fun h => hVb (by rw [← h]; exact x.2))]
        have e2 : (fun x : {x // V x} => withPair act a (σ a) x.1) = fun x => act x.1 := by
          funext x
          exact withPair_off act (fun h => hV (by rw [← h]; exact x.2)) (fun h => hVb (by rw [← h]; exact x.2))
        have e3 : restrictList V ((a, σ a) :: L) = restrictList V L := by
          rw [restrictList, List.filterMap_cons, dif_neg (fun h => hV h.1)]; rfl
        rw [e1, e2, e3]
        exact ih hP0
  | @back P act L a hg' ha hs ih =>
      intro hP
      have hP0 := preserves_of_spec V hρ hσ (generated_spec hσ2 hg').1
      by_cases hV : V a
      · have hVb : V (σ a) := (hσ a).mpr hV
        have e1 : (P * swap a (σ a)).subtypePerm hP =
            P.subtypePerm hP0 * swap ⟨a, hV⟩ (σ.subtypePerm hσ ⟨a, hV⟩) := by
          ext x
          simp only [subtypePerm_apply, Perm.mul_apply]
          rw [swap_val V hρ hσ hV hVb]
        have e2 : (fun x : {x // V x} => withPair act a (σ a) x.1) =
            withPair (fun x => act x.1) ⟨a, hV⟩ (σ.subtypePerm hσ ⟨a, hV⟩) := by
          funext x
          simp only [withPair, subtypePerm_apply, Subtype.ext_iff]
        have e3 : restrictList V ((a, σ a) :: L) =
            (⟨a, hV⟩, σ.subtypePerm hσ ⟨a, hV⟩) :: restrictList V L := by
          rw [restrictList, List.filterMap_cons, dif_pos ⟨hV, hVb⟩]; rfl
        rw [e1, e2, e3]
        exact Generated.back (ih hP0) ha (sameCycle_subtypePerm.mpr hs)
      · have hVb : ¬ V (σ a) := fun h => hV ((hσ a).mp h)
        have e1 : (P * swap a (σ a)).subtypePerm hP = P.subtypePerm hP0 := by
          ext x
          simp only [subtypePerm_apply, Perm.mul_apply]
          rw [swap_apply_of_ne_of_ne (fun h => hV (by rw [← h]; exact x.2)) (fun h => hVb (by rw [← h]; exact x.2))]
        have e2 : (fun x : {x // V x} => withPair act a (σ a) x.1) = fun x => act x.1 := by
          funext x
          exact withPair_off act (fun h => hV (by rw [← h]; exact x.2)) (fun h => hVb (by rw [← h]; exact x.2))
        have e3 : restrictList V ((a, σ a) :: L) = restrictList V L := by
          rw [restrictList, List.filterMap_cons, dif_neg (fun h => hV h.1)]; rfl
        rw [e1, e2, e3]
        exact ih hP0

end restrict

/-! ## §2 — the mesh's flags -/

open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves (Sub)
open RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary
  (MeshGluing Flag flagFace sEdge sFace glueFlag glueFlag_of_ne glueFlag_involutive glueFlag_sFace
   glueFlag_face sEdge_involutive sFace_involutive sFace_face)
open RET.Convergence.TheGluingReadsBackThroughTheConjugate
  (Positive flagSign refSign sEdge_negates sFace_negates glueFlag_negates)
open RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo
  (rhoF rhoInvF rhoF_rhoInvF rhoInvF_rhoF rhoF_positive rhoInvF_positive CornerStep SameVertex Interior
   StarFlag rho sigma sigma_val glued_at corner_steps)
open RET.Convergence.TheVertexsReturnIsOnePassageOfTheArrow (ReturnsAsTheArrow ReturningGluing)

variable {M : Type} [Fintype M] [DecidableEq M] (G : MeshGluing M)

/-- The **turn back** at each corner, on all flags. -/
def turnInvG : Perm (M × Flag) where
  toFun p := (p.1, rhoInvF p.2)
  invFun p := (p.1, rhoF p.2)
  left_inv p := Prod.ext rfl (rhoF_rhoInvF _)
  right_inv p := Prod.ext rfl (rhoInvF_rhoF _)

/-- The **crossing back**, on all flags: across a glued crossed face, the flag of the cell across that
crosses it back; elsewhere the flag itself. -/
noncomputable def crossBackF (p : M × Flag) : M × Flag :=
  if G.glue (p.1, flagFace (sEdge p.2)) = (p.1, flagFace (sEdge p.2)) then p
  else ((glueFlag G (p.1, sEdge p.2)).1, rhoF (glueFlag G (p.1, sEdge p.2)).2)

theorem sEdge_rhoF (φ : Flag) : sEdge (rhoF φ) = sFace φ := by
  unfold rhoF; rw [sEdge_involutive]

/-- **F — across a glued face the crossing back's own crossed face is glued.** -/
theorem crossBack_glued (p : M × Flag)
    (hz : G.glue (p.1, flagFace (sEdge p.2)) ≠ (p.1, flagFace (sEdge p.2))) :
    G.glue ((crossBackF G p).1, flagFace (sEdge (crossBackF G p).2)) ≠
      ((crossBackF G p).1, flagFace (sEdge (crossBackF G p).2)) := by
  unfold crossBackF
  rw [if_neg hz]
  dsimp only
  rw [sEdge_rhoF, (sFace_face _).1, glueFlag_face G (p.1, sEdge p.2) hz, G.involutive]
  exact fun h => hz h.symm

/-- The crossing back across a glued face. -/
theorem crossBackF_of_glued (p : M × Flag)
    (hz : G.glue (p.1, flagFace (sEdge p.2)) ≠ (p.1, flagFace (sEdge p.2))) :
    crossBackF G p = ((glueFlag G (p.1, sEdge p.2)).1, rhoF (glueFlag G (p.1, sEdge p.2)).2) := by
  unfold crossBackF; rw [if_neg hz]

/-- **F — THE CROSSING BACK IS AN INVOLUTION.** -/
theorem crossBackF_involutive (p : M × Flag) : crossBackF G (crossBackF G p) = p := by
  by_cases hz : G.glue (p.1, flagFace (sEdge p.2)) = (p.1, flagFace (sEdge p.2))
  · unfold crossBackF; rw [if_pos hz, if_pos hz]
  · rw [crossBackF_of_glued G _ (crossBack_glued G p hz), crossBackF_of_glued G p hz]
    dsimp only
    rw [sEdge_rhoF, glueFlag_sFace, Prod.mk.eta, glueFlag_involutive G]
    show (p.1, rhoF (sFace (sEdge p.2))) = p
    unfold rhoF
    rw [sFace_involutive, sEdge_involutive]

/-- The crossing back, as a permutation. -/
noncomputable def crossBackPerm : Perm (M × Flag) :=
  ⟨crossBackF G, crossBackF G, crossBackF_involutive G, crossBackF_involutive G⟩

/-- The **letters** of a mesh: the flags of positive reading whose crossed face is glued. -/
noncomputable def lettersOf (p : M × Flag) : Bool :=
  decide (Positive p.2 ∧ G.glue (p.1, flagFace (sEdge p.2)) ≠ (p.1, flagFace (sEdge p.2)))

/-! ## §3 — a built mesh -/

/-- A mesh is **built** when its letters are generated from the turn back by the crossing back: every
glued corner's crossing is taken, with its crossing back, in some order, each where the pair joins two
points not yet joined or where both lie on one closure. -/
def Built : Prop :=
  ∃ (P : Perm (M × Flag)) (L : List ((M × Flag) × (M × Flag))),
    Generated (turnInvG (M := M)) (crossBackPerm G) P (lettersOf G) L

/-! ## §4 — every interior vertex returns as the arrow -/

variable {G}

/-- A vertex's flags, as a part of all flags. -/
def AtVertex (v : M × Sub) (p : M × Flag) : Prop := Positive p.2 ∧ SameVertex G v (p.1, p.2.1)

/-- **F — the turn back keeps a vertex's flags.** -/
theorem vertex_kept_by_turn (v : M × Sub) (p : M × Flag) :
    AtVertex (G := G) v (turnInvG p) ↔ AtVertex (G := G) v p := by
  show (Positive (rhoInvF p.2) ∧ SameVertex G v (p.1, (rhoInvF p.2).1)) ↔ _
  have hc : (rhoInvF p.2).1 = p.2.1 := rfl
  rw [hc]
  refine and_congr_left' ⟨fun h => ?_, rhoInvF_positive _⟩
  have := rhoF_positive _ h
  rwa [rhoF_rhoInvF] at this

/-- **F — so does the crossing back.** -/
theorem vertex_kept_by_crossBack (v : M × Sub) (p : M × Flag) :
    AtVertex (G := G) v (crossBackPerm G p) ↔ AtVertex (G := G) v p := by
  show AtVertex (G := G) v (crossBackF G p) ↔ _
  by_cases hz : G.glue (p.1, flagFace (sEdge p.2)) = (p.1, flagFace (sEdge p.2))
  · unfold crossBackF; rw [if_pos hz]
  · have hq : crossBackF G p =
        ((glueFlag G (p.1, sEdge p.2)).1, rhoF (glueFlag G (p.1, sEdge p.2)).2) := by
      unfold crossBackF; rw [if_neg hz]
    rw [hq]
    unfold AtVertex
    have hpos : flagSign (rhoF (glueFlag G (p.1, sEdge p.2)).2) = flagSign p.2 := by
      unfold rhoF
      rw [sEdge_negates, sFace_negates, neg_neg, glueFlag_negates G p.1 (sEdge p.2) hz,
        sEdge_negates, neg_neg]
    have hstep := corner_steps (G := G) (p.1, sEdge p.2) hz
    have hcorner : (rhoF (glueFlag G (p.1, sEdge p.2)).2).1 = (glueFlag G (p.1, sEdge p.2)).2.1 := rfl
    unfold Positive
    rw [hpos, hcorner]
    refine and_congr_right' ⟨fun h => ?_, fun h => ?_⟩
    · exact Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hstep))
    · exact Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.rel _ _ hstep)

/-- **F — on a vertex's flags the turn back is the vertex's inverse turn.** -/
theorem restrict_turn (v : M × Sub) :
    (turnInvG (M := M)).subtypePerm (vertex_kept_by_turn (G := G) v) = (rho (G := G) v)⁻¹ :=
  Equiv.ext fun x => Subtype.ext rfl

/-- At an interior vertex the crossing back is the vertex's crossing back, flag by flag. -/
theorem crossBack_eq_sigma {v : M × Sub} (hI : Interior G v) (x : StarFlag G v) :
    crossBackF G x.1 = (sigma hI x).1 := by
  rw [sigma_val, crossBackF_of_glued G _ (glued_at hI x (sEdge x.1.2) rfl)]

/-- **F — and at an interior vertex the crossing back is the vertex's crossing back.** -/
theorem restrict_crossBack {v : M × Sub} (hI : Interior G v) :
    (crossBackPerm G).subtypePerm (vertex_kept_by_crossBack v) = sigma hI :=
  Equiv.ext fun x => Subtype.ext (crossBack_eq_sigma hI x)

/-- **F — IN A BUILT MESH EVERY INTERIOR STAR IS GENERATED.** -/
theorem built_star_generated (hB : Built G) {v : M × Sub} (hI : Interior G v) : StarGenerated hI := by
  classical
  obtain ⟨P, L, hg⟩ := hB
  have hσ2 : ∀ x, crossBackPerm G (crossBackPerm G x) = x := crossBackF_involutive G
  have hspec := (generated_spec hσ2 hg).1
  have hP := preserves_of_spec (AtVertex (G := G) v) (vertex_kept_by_turn v)
    (vertex_kept_by_crossBack v) hspec
  have hr := generated_restrict (AtVertex (G := G) v) (vertex_kept_by_turn v)
    (vertex_kept_by_crossBack v) hσ2 hg hP
  rw [restrict_turn, restrict_crossBack hI] at hr
  have hletter : ∀ x : StarFlag G v, lettersOf G x.1 = true := by
    intro x
    unfold lettersOf
    exact decide_eq_true ⟨x.2.1, glued_at hI x (sEdge x.1.2) rfl⟩
  have eact : (fun x : {p : M × Flag // AtVertex (G := G) v p} => lettersOf G x.1) =
      fun _ => true := funext hletter
  have eP : P.subtypePerm hP = (rho (G := G) v)⁻¹ * sigma hI := by
    refine Equiv.ext fun x => Subtype.ext ?_
    have h := hspec x.1
    rw [if_pos (hletter x)] at h
    show P x.1 = turnInvG (sigma hI x).1
    rw [h, ← crossBack_eq_sigma hI x]
    rfl
  rw [eact, eP] at hr
  exact ⟨_, by convert hr⟩

/-- **F — IN A BUILT MESH EVERY INTERIOR VERTEX RETURNS AS THE ARROW.** -/
theorem built_returns_as_the_arrow (hB : Built G) {v : M × Sub} (hI : Interior G v) :
    ReturnsAsTheArrow (rho (G := G) v) (sigma hI) :=
  (returns_as_the_arrow_iff_generated hI).mpr (built_star_generated hB hI)

/-- **A built mesh is a returning gluing.** -/
noncomputable def Built.toReturningGluing (hB : Built G) : ReturningGluing M where
  toMeshGluing := G
  returns_as_the_arrow := fun v hI => built_returns_as_the_arrow hB hI

/-! ## §5 — capstone -/

/-- **F (capstone) — a mesh built by its two legs returns as the arrow.**

(i) A generation restricts to every part its turn and crossing back keep.
(ii) On all flags of a mesh the crossing back is an involution.
(iii) In a built mesh every interior star is generated and every interior vertex returns as the arrow. -/
theorem a_mesh_built_by_its_two_legs_returns_as_the_arrow :
    (∀ {X : Type} [Fintype X] [DecidableEq X] {ρ σ : Perm X} (V : X → Prop) [DecidablePred V]
      (hρ : ∀ x, V (ρ x) ↔ V x) (hσ : ∀ x, V (σ x) ↔ V x), (∀ x, σ (σ x) = x) →
      ∀ {P : Perm X} {act : X → Bool} {L : List (X × X)}, Generated ρ σ P act L →
      ∀ hP : (∀ x, V (P x) ↔ V x),
        Generated (ρ.subtypePerm hρ) (σ.subtypePerm hσ) (P.subtypePerm hP) (fun x => act x.1)
          (restrictList V L)) ∧
    (∀ {N : Type} [Fintype N] [DecidableEq N] (G : MeshGluing N) (p : N × Flag),
      crossBackF G (crossBackF G p) = p) ∧
    (∀ {N : Type} [Fintype N] [DecidableEq N] (G : MeshGluing N), Built G →
      ∀ (w : N × Sub) (hI : Interior G w), StarGenerated hI ∧
        ReturnsAsTheArrow (rho (G := G) w) (sigma hI)) :=
  ⟨fun V _ hρ hσ hσ2 _ _ _ hg hP => generated_restrict V hρ hσ hσ2 hg hP,
   fun G p => crossBackF_involutive G p,
   fun G hB w hI => ⟨built_star_generated hB hI, built_returns_as_the_arrow hB hI⟩⟩

/-! ## Axiom footprint -/

#print axioms generated_spec
#print axioms conn_restrict
#print axioms generated_restrict
#print axioms crossBackF_involutive
#print axioms vertex_kept_by_turn
#print axioms vertex_kept_by_crossBack
#print axioms restrict_turn
#print axioms restrict_crossBack
#print axioms built_star_generated
#print axioms built_returns_as_the_arrow
#print axioms a_mesh_built_by_its_two_legs_returns_as_the_arrow

end RET.Convergence.AMeshBuiltByItsTwoLegsReturnsAsTheArrow
