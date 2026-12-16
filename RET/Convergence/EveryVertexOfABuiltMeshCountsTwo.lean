/-
Copyright (c) 2026 RET program. GPL-3.0.

# EveryVertexOfABuiltMeshCountsTwo — in a built mesh every vertex, interior or on the boundary, has its
  corners less its crossing-back pairs plus its passages equal to two; at an interior vertex this is the
  return as the arrow; and the count does not fix how many closures the passage makes through the
  flags whose face is not glued

## §1 — generation with fixed points

A generation keeps its count whenever its letters are moved by the crossing back
(`generated_inv_of_letters`): the crossing back may fix the points never taken. If the letters are exactly
the points the crossing back moves, the turn and the crossing back connect the carrier, and every point
is generated, the state is the turn after the crossing back and

  > `2·(passage) + 2·(turn) = 4 + letters`  (`count_with_fixed_points`).

## §2 — the flags at any vertex

At any vertex of a mesh, interior or not, the turn back and the crossing back connect the vertex's flags
(`vertex_connected`), and a flag's crossing back moves it exactly when its crossed face is glued
(`crossBack_moves_iff`).

## §3 — every vertex counts two

In a built mesh, at every vertex, with `C` the turn's orbits, `F` the crossing-back pairs and `E` the
passage's orbits — the passage being the turn back after the crossing back, which fixes the flags whose
crossed face is not glued — `2E + 2C = 4 + 2F` (`every_vertex_counts_two`), that is `C − F + E = 2`
(`closure_count_two`). At an interior vertex every flag is a letter and this is the count
`2E + 2C = N + 4`.

## §4 — what the count leaves open

Two corners, glued along two pairs of faces: the first pair is taken forward, the second back
(`two_closure_example_generated`). Its count is two (`two_closure_example_counts_two`), and the two flags
whose face is not glued lie on two different passage orbits
(`two_closure_example_has_two_boundary_closures`). So a generated star counting two can carry its
unglued flags on more than one closure.

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.AMeshBuiltByItsTwoLegsReturnsAsTheArrow
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.EveryVertexOfABuiltMeshCountsTwo

open Equiv Equiv.Perm
open RET.Convergence.TheExchangesThatConnectMustReturn
  (cyc Conn comps conn_equivalence conn_mono comps_cons parts_of_total)
open RET.Convergence.TheStarsExchangesArrangeItsEdgeCycles
  (withPair withPair_off letters spec_step symm_step letters_step merge_count all_letters cyc_inv')
open RET.Convergence.EachExchangeMovesTheClosuresByOne (split_count)
open RET.Convergence.TheGeneratedStarReturnsAsTheArrow
  (turnPairs mem_turnPairs comps_turnPairs Generated Inv orbit_joined cons_append_eq letters_none
   conn_turnPairs_iff)
open RET.Convergence.AMeshBuiltByItsTwoLegsReturnsAsTheArrow
  (generated_spec preserves_of_spec generated_restrict turnInvG crossBackF crossBackPerm
   crossBackF_involutive crossBackF_of_glued lettersOf Built AtVertex vertex_kept_by_turn
   vertex_kept_by_crossBack restrict_turn)

/-! ## §1 — generation with fixed points -/

section generic

variable {X : Type*} [Fintype X] [DecidableEq X] {ρ σ : Perm X} (hσ2 : ∀ x, σ (σ x) = x)
include hσ2

theorem joined_step' {P : Perm X} {act : X → Bool} {L : List (X × X)} (I : Inv ρ σ P act L) {a : X} :
    ∀ x, withPair act a (σ a) x = true → Conn (((a, σ a) :: L) ++ turnPairs ρ) x (σ x) := by
  intro x hx
  have E := conn_equivalence (((a, σ a) :: L) ++ turnPairs ρ)
  have eab : Conn (((a, σ a) :: L) ++ turnPairs ρ) a (σ a) :=
    Relation.EqvGen.rel _ _ List.mem_cons_self
  by_cases hxa : x = a
  · subst hxa; exact eab
  · by_cases hxb : x = σ a
    · rw [hxb, hσ2]; exact E.symm eab
    · rw [withPair_off act hxa hxb] at hx
      exact conn_mono (fun s hs => List.mem_cons_of_mem _ hs) (I.joined x hx)

/-- **F — A GENERATION KEEPS ITS COUNT WHENEVER ITS LETTERS ARE MOVED BY THE CROSSING BACK.** -/
theorem generated_inv_of_letters {P : Perm X} {act : X → Bool} {L : List (X × X)}
    (hg : Generated ρ σ P act L) (hmove : ∀ x, act x = true → σ x ≠ x) : Inv ρ σ P act L := by
  induction hg with
  | start =>
      refine ⟨fun x => by simp, fun x => rfl, fun x h => absurd h (by simp), ?_⟩
      rw [List.nil_append, comps_turnPairs, letters_none]
      omega
  | @forward P act L a hg' ha hn ih =>
      have hab : a ≠ σ a := fun h => hmove a (by simp [withPair]) h.symm
      have ih := ih (fun x hx => hmove x (by simp [withPair, hx]))
      have hb : act (σ a) = false := by rw [ih.symm]; exact ha
      have hns : ¬ SameCycle P a (σ a) := fun h => hn (orbit_joined ih h)
      have hm := merge_count hab hns
      have hc := comps_cons a (σ a) (L ++ turnPairs ρ)
      rw [if_neg hn] at hc
      have hl := letters_step ha hb hab
      refine ⟨spec_step hσ2 ih.spec ha hb, symm_step hσ2 ih.symm a, joined_step' hσ2 ih, ?_⟩
      rw [cons_append_eq, hl]
      have := ih.count
      omega
  | @back P act L a hg' ha hs ih =>
      have hab : a ≠ σ a := fun h => hmove a (by simp [withPair]) h.symm
      have ih := ih (fun x hx => hmove x (by simp [withPair, hx]))
      have hb : act (σ a) = false := by rw [ih.symm]; exact ha
      have hsc := split_count hab hs
      have hc := comps_cons a (σ a) (L ++ turnPairs ρ)
      rw [if_pos (orbit_joined ih hs)] at hc
      have hl := letters_step ha hb hab
      refine ⟨spec_step hσ2 ih.spec ha hb, symm_step hσ2 ih.symm a, joined_step' hσ2 ih, ?_⟩
      rw [cons_append_eq, hl, hsc]
      have := ih.count
      omega

/-- **F — THE COUNT WITH FIXED POINTS.** With the letters exactly the points the crossing back moves,
and the turn and the crossing back connecting the carrier, a generation's state is the turn after the
crossing back, and `2·(passage) + 2·(turn) = 4 + letters`. -/
theorem count_with_fixed_points [Nonempty X]
    (hconn : ∀ x y, Relation.EqvGen (fun u v => v = ρ u ∨ v = σ u) x y)
    {P : Perm X} {act : X → Bool} {L : List (X × X)} (hg : Generated ρ σ P act L)
    (hlet : ∀ x, act x = true ↔ σ x ≠ x) :
    P = ρ * σ ∧ 2 * cyc (ρ * σ) + 2 * cyc ρ = 4 + letters act := by
  have I := generated_inv_of_letters hσ2 hg (fun x hx => (hlet x).mp hx)
  have hP : P = ρ * σ := by
    ext x
    rw [I.spec]
    split_ifs with h
    · rfl
    · have hfix : σ x = x := by
        by_contra hne; exact absurd ((hlet x).mpr hne) (by simp [h])
      show ρ x = ρ (σ x); rw [hfix]
  have hall : ∀ x y, Conn (L ++ turnPairs ρ) x y := by
    intro x y
    have E := conn_equivalence (L ++ turnPairs ρ)
    induction hconn x y with
    | rel u v h =>
        rcases h with rfl | rfl
        · exact Relation.EqvGen.rel _ _ (List.mem_append_right _ (mem_turnPairs ρ u))
        · cases hu : act u
          · have hfix : σ u = u := by
              by_contra hne; exact absurd ((hlet u).mpr hne) (by simp [hu])
            rw [hfix]; exact E.refl u
          · exact I.joined u hu
    | refl u => exact E.refl u
    | symm _ _ _ ih => exact E.symm ih
    | trans _ _ _ _ _ ih1 ih2 => exact E.trans ih1 ih2
  have h1 : comps (L ++ turnPairs ρ) = 1 := by unfold comps; exact parts_of_total hall
  have := I.count
  rw [h1, hP] at this
  exact ⟨hP, by omega⟩

end generic

/-! ## §2 — the flags at any vertex -/

open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves (Sub onFace)
open RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary
  (MeshGluing Flag flagFace sEdge glueFlag glueFlag_of_ne the_leg_lies_in_its_face)
open RET.Convergence.TheGluingReadsBackThroughTheConjugate
  (Positive each_face_crossed_once_at_its_corner crossed_from_both_sides)
open RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo
  (rhoF CornerStep SameVertex StarFlag rho the_positive_flags_at_a_corner flag_at)

variable {M : Type} [Fintype M] [DecidableEq M] {G : MeshGluing M}

/-- The crossing back on a vertex's flags. -/
noncomputable def crossBackV (v : M × Sub) : Perm (StarFlag G v) :=
  (crossBackPerm G).subtypePerm (vertex_kept_by_crossBack v)

theorem crossBackV_val (v : M × Sub) (x : StarFlag G v) : (crossBackV v x).1 = crossBackF G x.1 := rfl

/-- **F — a flag's crossing back moves it exactly when its crossed face is glued.** -/
theorem crossBack_moves_iff (v : M × Sub) (x : StarFlag G v) :
    crossBackV v x ≠ x ↔ G.glue (x.1.1, flagFace (sEdge x.1.2)) ≠ (x.1.1, flagFace (sEdge x.1.2)) := by
  constructor
  · intro h hz
    apply h
    apply Subtype.ext
    rw [crossBackV_val]
    unfold crossBackF
    rw [if_pos hz]
  · intro hz h
    have hv := congrArg Subtype.val h
    rw [crossBackV_val, crossBackF_of_glued G _ hz] at hv
    obtain ⟨-, -, hc⟩ := crossed_from_both_sides G x.1 x.2.1 hz
    have h1 : ((glueFlag G (x.1.1, sEdge x.1.2)).1,
        sEdge (RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary.sFace
          (glueFlag G (x.1.1, sEdge x.1.2)).2)) = x.1 := hv
    rw [h1] at hc
    exact hz hc.symm

/-- What the turn back and the crossing back connect at a vertex. -/
def LinkedV (v : M × Sub) : StarFlag G v → StarFlag G v → Prop :=
  Relation.EqvGen (fun u w => w = (rho (G := G) v)⁻¹ u ∨ w = crossBackV v u)

theorem linkedV_equivalence (v : M × Sub) : Equivalence (LinkedV (G := G) v) :=
  Relation.EqvGen.is_equivalence _

theorem linkedV_rho (v : M × Sub) (x : StarFlag G v) : LinkedV v x (rho (G := G) v x) :=
  Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (by simp)))

theorem linkedV_within (v : M × Sub) (x y : StarFlag G v) (hc : y.1.1 = x.1.1)
    (hs : y.1.2.1 = x.1.2.1) : LinkedV v x y := by
  have E := linkedV_equivalence (G := G) v
  rcases the_positive_flags_at_a_corner x.1.2 y.1.2 hs x.2.1 y.2.1 with h | h | h
  · have : y = x := Subtype.ext (Prod.ext hc h)
    rw [this]; exact E.refl x
  · have : y = rho (G := G) v x := Subtype.ext (Prod.ext hc h)
    rw [this]; exact linkedV_rho v x
  · have : y = rho (G := G) v (rho (G := G) v x) := Subtype.ext (Prod.ext hc h)
    rw [this]; exact E.trans (linkedV_rho v x) (linkedV_rho v _)

theorem linkedV_step (v : M × Sub) (K K' : M × Sub) (hK : SameVertex G v K)
    (hs : CornerStep G K K') (x y : StarFlag G v) (hx : (x.1.1, x.1.2.1) = K)
    (hy : (y.1.1, y.1.2.1) = K') : LinkedV v x y := by
  have E := linkedV_equivalence (G := G) v
  obtain ⟨F, hF, hz, rfl⟩ := hs
  obtain ⟨φ, ⟨hφ1, hφ2, hφ3⟩, -⟩ := each_face_crossed_once_at_its_corner K.2 F hF
  have hKφ : (K.1, φ.1) = K := Prod.ext rfl hφ1
  let q : StarFlag G v := ⟨(K.1, φ), hφ2, by show SameVertex G v (K.1, φ.1); rw [hKφ]; exact hK⟩
  have hq : LinkedV v x q :=
    linkedV_within v x q (congrArg Prod.fst hx).symm (hφ1.trans (congrArg Prod.snd hx).symm)
  have hz' : G.glue (q.1.1, flagFace (sEdge q.1.2)) ≠ (q.1.1, flagFace (sEdge q.1.2)) := by
    show G.glue (K.1, flagFace (sEdge φ)) ≠ (K.1, flagFace (sEdge φ))
    rw [hφ3]; exact hz
  have hcorner : ((crossBackV v q).1.1, (crossBackV v q).1.2.1) =
      ((G.glue (K.1, F)).1, RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary.cmap (G.frame (K.1, F)) K.2) := by
    rw [crossBackV_val, crossBackF_of_glued G _ hz']
    have e := glueFlag_of_ne G (K.1, sEdge φ) (by rw [hφ3]; exact hz)
    show ((glueFlag G (K.1, sEdge φ)).1, (glueFlag G (K.1, sEdge φ)).2.1) = _
    rw [e]
    dsimp only
    rw [hφ3, show (sEdge φ).1 = K.2 from hφ1]
  have hsq : LinkedV v q (crossBackV v q) := Relation.EqvGen.rel _ _ (Or.inr rfl)
  have hfin : LinkedV v (crossBackV v q) y :=
    linkedV_within v _ y ((congrArg Prod.fst hy).trans (congrArg Prod.fst hcorner).symm)
      ((congrArg Prod.snd hy).trans (congrArg Prod.snd hcorner).symm)
  exact E.trans hq (E.trans hsq hfin)

/-- **F — AT ANY VERTEX THE TURN BACK AND THE CROSSING BACK CONNECT THE VERTEX'S FLAGS.** -/
theorem vertex_connected (v : M × Sub) (x y : StarFlag G v) :
    Relation.EqvGen (fun u w => w = (rho (G := G) v)⁻¹ u ∨ w = crossBackV v u) x y := by
  have E := linkedV_equivalence (G := G) v
  have claim : ∀ K K', SameVertex G K K' → SameVertex G v K →
      ∀ x y : StarFlag G v, (x.1.1, x.1.2.1) = K → (y.1.1, y.1.2.1) = K' → LinkedV v x y := by
    intro K K' hKK'
    induction hKK' with
    | rel K K' hs => exact fun hK x y hx hy => linkedV_step v K K' hK hs x y hx hy
    | refl K =>
        intro _ x y hx hy
        rw [← hx] at hy
        exact linkedV_within v x y (congrArg (fun p : M × Sub => p.1) hy)
          (congrArg (fun p : M × Sub => p.2) hy)
    | symm K K' h ih =>
        intro hK' x y hx hy
        have hK : SameVertex G v K := Relation.EqvGen.trans _ _ _ hK' (Relation.EqvGen.symm _ _ h)
        exact E.symm (ih hK y x hy hx)
    | trans K K' K'' h1 h2 ih1 ih2 =>
        intro hK x z hx hz
        have hK' : SameVertex G v K' := Relation.EqvGen.trans _ _ _ hK h1
        obtain ⟨y, hy⟩ := flag_at K' hK'
        exact E.trans (ih1 hK x y hx hy) (ih2 hK' y z hy hz)
  exact claim _ _ (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ x.2.2) y.2.2) x.2.2 x y rfl rfl

/-! ## §3 — every vertex counts two -/

/-- **F — IN A BUILT MESH EVERY VERTEX, INTERIOR OR NOT, COUNTS TWO.** With the passage the turn back
after the crossing back, which fixes the flags whose crossed face is not glued:
`2·(passage) + 2·(turn) = 4 + (the vertex's glued flags)`. -/
theorem every_vertex_counts_two (hB : Built G) (v : M × Sub) :
    2 * cyc ((rho (G := G) v)⁻¹ * crossBackV v) + 2 * cyc (rho (G := G) v) =
      4 + letters (fun x : StarFlag G v => lettersOf G x.1) := by
  classical
  obtain ⟨P, L, hg⟩ := hB
  have hσ2 : ∀ x, crossBackPerm G (crossBackPerm G x) = x := crossBackF_involutive G
  have hP := preserves_of_spec (AtVertex (G := G) v) (vertex_kept_by_turn v)
    (vertex_kept_by_crossBack v) (generated_spec hσ2 hg).1
  have hr := generated_restrict (AtVertex (G := G) v) (vertex_kept_by_turn v)
    (vertex_kept_by_crossBack v) hσ2 hg hP
  rw [restrict_turn] at hr
  obtain ⟨x₀, -⟩ := flag_at (G := G) v (Relation.EqvGen.refl v)
  haveI : Nonempty (StarFlag G v) := ⟨x₀⟩
  have hσ2V : ∀ x, crossBackV v (crossBackV v x) = x := fun x =>
    Subtype.ext (crossBackF_involutive G x.1)
  have hlet : ∀ x : StarFlag G v, lettersOf G x.1 = true ↔ crossBackV v x ≠ x := by
    intro x
    rw [crossBack_moves_iff]
    unfold lettersOf
    simp only [decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨x.2.1, h⟩⟩
  have h := count_with_fixed_points (ρ := (rho (G := G) v)⁻¹) (σ := crossBackV v) hσ2V
    (vertex_connected v) (by convert hr) hlet
  rw [cyc_inv'] at h
  exact h.2

/-- **F — THAT IS: CORNERS LESS CROSSING-BACK PAIRS PLUS PASSAGES ARE TWO.** -/
theorem closure_count_two (hB : Built G) (v : M × Sub) :
    (cyc (rho (G := G) v) : ℤ) - (letters (fun x : StarFlag G v => lettersOf G x.1) / 2 : ℕ) +
      cyc ((rho (G := G) v)⁻¹ * crossBackV v) = 2 := by
  have h := every_vertex_counts_two hB v
  omega

/-! ## §4 — what the count leaves open -/

section example2

/-- Two corners: the turn. -/
def ρ₂ : Perm (Fin 6) := ⟨![1, 2, 0, 4, 5, 3], ![2, 0, 1, 5, 3, 4], by decide, by decide⟩

/-- The crossing back: two pairs glued, two flags not. -/
def σ₂ : Perm (Fin 6) := ⟨![3, 4, 2, 0, 1, 5], ![3, 4, 2, 0, 1, 5], by decide, by decide⟩

/-- The letters: the flags the crossing back moves. -/
def act₂ : Fin 6 → Bool := ![true, true, false, true, true, false]

/-- **F — the two pairs are taken: the first forward, the second back.** -/
theorem two_closure_example_generated :
    Generated ρ₂ σ₂ (ρ₂ * swap 0 (σ₂ 0) * swap 1 (σ₂ 1))
      (withPair (withPair (fun _ => false) 0 (σ₂ 0)) 1 (σ₂ 1))
      [(1, σ₂ 1), (0, σ₂ 0)] := by
  refine Generated.back (Generated.forward Generated.start rfl ?_) (by decide) ?_
  · rw [List.nil_append, conn_turnPairs_iff]
    decide
  · decide

theorem act₂_eq : withPair (withPair (fun _ => false) 0 (σ₂ 0)) 1 (σ₂ 1) = act₂ := by
  funext x; revert x; decide

/-- **F — its count is two.** -/
theorem two_closure_example_counts_two :
    2 * cyc (ρ₂ * σ₂) + 2 * cyc ρ₂ = 4 + letters act₂ := by
  have hg := two_closure_example_generated
  rw [act₂_eq] at hg
  have hconn : ∀ x y, Relation.EqvGen (fun u v => v = ρ₂ u ∨ v = σ₂ u) x y := by
    have h0 : ∀ y, Relation.EqvGen (fun u v => v = ρ₂ u ∨ v = σ₂ u) 0 y := by
      have r : ∀ u, Relation.EqvGen (fun u v => v = ρ₂ u ∨ v = σ₂ u) u (ρ₂ u) :=
        fun u => Relation.EqvGen.rel _ _ (Or.inl rfl)
      have s : ∀ u, Relation.EqvGen (fun u v => v = ρ₂ u ∨ v = σ₂ u) u (σ₂ u) :=
        fun u => Relation.EqvGen.rel _ _ (Or.inr rfl)
      have e01 := r 0
      have e12 := r 1
      have e03 := s 0
      have e34 := r 3
      have e45 := r 4
      intro y
      fin_cases y
      · exact Relation.EqvGen.refl _
      · exact e01
      · exact Relation.EqvGen.trans _ _ _ e01 e12
      · exact e03
      · exact Relation.EqvGen.trans _ _ _ e03 e34
      · exact Relation.EqvGen.trans _ _ _ e03 (Relation.EqvGen.trans _ _ _ e34 e45)
    intro x y
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (h0 x)) (h0 y)
  exact (count_with_fixed_points (fun x => by revert x; decide) hconn hg
    (by intro x; revert x; decide)).2

/-- **F — AND ITS TWO UNGLUED FLAGS LIE ON TWO DIFFERENT PASSAGE ORBITS.** -/
theorem two_closure_example_has_two_boundary_closures :
    σ₂ 2 = 2 ∧ σ₂ 5 = 5 ∧ ¬ SameCycle (ρ₂ * σ₂) 2 5 := by
  refine ⟨by decide, by decide, by decide⟩

end example2

/-! ## §5 — capstone -/

/-- **F (capstone) — every vertex of a built mesh counts two.**

(i) A generation keeps its count whenever its letters are moved by the crossing back; with the letters the
points the crossing back moves and the carrier connected, `2·(passage) + 2·(turn) = 4 + letters`.
(ii) At any vertex of a mesh the turn back and the crossing back connect the vertex's flags.
(iii) In a built mesh, at every vertex, interior or not, `C − F + E = 2`.
(iv) There is a generated star counting two whose unglued flags lie on two passage orbits. -/
theorem every_vertex_of_a_built_mesh_counts_two :
    (∀ {N : Type} [Fintype N] [DecidableEq N] (G : MeshGluing N), Built G → ∀ v : N × Sub,
      2 * cyc ((rho (G := G) v)⁻¹ * crossBackV v) + 2 * cyc (rho (G := G) v) =
        4 + letters (fun x : StarFlag G v => lettersOf G x.1)) ∧
    (2 * cyc (ρ₂ * σ₂) + 2 * cyc ρ₂ = 4 + letters act₂) ∧
    (σ₂ 2 = 2 ∧ σ₂ 5 = 5 ∧ ¬ SameCycle (ρ₂ * σ₂) 2 5) :=
  ⟨fun G hB v => every_vertex_counts_two hB v, two_closure_example_counts_two,
   two_closure_example_has_two_boundary_closures⟩

/-! ## Axiom footprint -/

#print axioms generated_inv_of_letters
#print axioms count_with_fixed_points
#print axioms crossBack_moves_iff
#print axioms vertex_connected
#print axioms every_vertex_counts_two
#print axioms closure_count_two
#print axioms two_closure_example_generated
#print axioms two_closure_example_counts_two
#print axioms two_closure_example_has_two_boundary_closures
#print axioms every_vertex_of_a_built_mesh_counts_two

end RET.Convergence.EveryVertexOfABuiltMeshCountsTwo
