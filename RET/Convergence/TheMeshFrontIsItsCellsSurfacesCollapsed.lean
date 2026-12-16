/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheMeshFrontIsItsCellsSurfacesCollapsed — on the native cube's corner flags, the corner turn's inverse
  around the native crossing is a face turn: it keeps every flag's face, has period four, and runs
  through the four flags on that face; the native crossing conjugated by the corner turn is an edge
  crossing: an involution moving every flag to another face; the edge crossing after the face turn is
  the corner turn; and the forced crossing between two faces turns the face turn into
  its inverse. Over the closures of a join state these give one front, the cells' surfaces side by side,
  whose turn has orbits of four, crossing orbits of two, vertex orbits of three, and which counts two per
  closure; the join state's crossing reverses the joined faces, and the face turn after it, on joined
  flags, glues the front: it fixes the unjoined flags, is an involution, moves every joined flag and
  reverses the joined faces. So the front of a joined mesh is its cells' surfaces collapsed by the
  joins: its crossing is an involution moving every flag, its faces have four flags each, and its merged
  rim vertices are their fans' rings sewn

## §1 — the cube's surface

`faceTurn := turn⁻¹ · cross · turn⁻¹`, `edgeCross := turn⁻¹ · cross · turn`; `edgeCross_faceTurn`; `faceTurn_keeps_the_face`,
`faceTurn_four`, `faceTurn_runs_the_face`, `edgeCross_involutive`, `edgeCross_changes_the_face`,
`corner_three`, `the_gluing_reverses_the_face_turn` (from `crossLocal_eq`, `actF_faceTurn`,
`crossF_reverses`).

## §2 — four flags to a face

`part_of_four`.

## §3 — the cells' surfaces as one front

`rhoU`, `sigmaU`, `vertexU` on `MFlag C`; `card_four_rho`, `card_two_sigma`, `card_three_vertex`,
`the_surfaces_count_two_per_closure`.

## §4 — the joins glue it

`unjoined_turn`, `gamma_on_unjoined`, `gamma_moves_joined`, `the_joins_reverse_the_joined_faces`;
the edge-matching gluing `gammaD`: `gammaD_on_unjoined`, `gammaD_involutive`, `gammaD_moves_joined`,
`gammaD_reverses`.

## §5 — the mesh front

`the_mesh_crossing_is_an_involution`, `the_mesh_crossing_moves_every_flag`, `mesh_faces_have_four_flags`,
`the_mesh_front_merges_its_rim_vertices`; capstone `the_mesh_front_is_its_cells_surfaces_collapsed`.

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.AMeshIsItsClosuresJoinedInOneAmbient
import RET.Convergence.AMergedRimVertexIsItsFansRingsSewn
import RET.Convergence.ATwoSidedCollisionCountsItsFolds
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.TheMeshFrontIsItsCellsSurfacesCollapsed

open Equiv Equiv.Perm
open RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange
  (SFlag card_sflag turnF crossF turnF_eq crossF_eq faceGap succ tripleLeg_eq next_eq turn_cube
   the_passage_has_period_four cross_involutive turn_no_fixed_point)
open RET.Convergence.TheTransitionsGenerateTheTwentyFourRotations
  (faceRd crossLocal crossLocal_eq actF actF_turn actF_cross transition_rotation Rotation)
open RET.Convergence.TheAmbientIsForcedByItsEquilibriumAndItsWeld (SignedStep)
open RET.Convergence.AMeshIsItsClosuresJoinedInOneAmbient
  (MFlag Joins faceReading crossF' crossF'_of_joined cross_fixed_iff cross_involutive lift_ne_zero_iff)
open RET.Convergence.TheExchangesThatConnectMustReturn
  (cyc part parts mem_part sameCycle_equivalence sameCycle_of_pow pow_succ_apply)
open RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo
  (card_eq_mul_parts part_of_two part_of_three)
open RET.Convergence.TheCollisionReroutesTheCrossingByFirstReturn
  (crossing' crossing'_involutive face' vertex' ret)

/-- The native corner turn. -/
abbrev nTurn : Perm SFlag := RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange.turn
/-- The native crossing. -/
abbrev nCross : Perm SFlag := RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange.cross

/-! ## §1 — the cube's surface -/

/-- **The face turn**: the corner turn's inverse around the native crossing. -/
def faceTurn : Perm SFlag := nTurn⁻¹ * nCross * nTurn⁻¹

/-- **The edge crossing**: the native crossing conjugated by the corner turn. -/
def edgeCross : Perm SFlag := nTurn⁻¹ * nCross * nTurn

theorem turn_inv_apply (y : SFlag) : nTurn⁻¹ y = turnF (turnF y) := by
  rw [Perm.inv_eq_iff_eq]; exact (turn_cube y).symm

theorem faceTurn_apply (x : SFlag) : faceTurn x = turnF (turnF (crossF (turnF (turnF x)))) := by
  show nTurn⁻¹ (nCross (nTurn⁻¹ x)) = _
  rw [turn_inv_apply, turn_inv_apply]; rfl

theorem edgeCross_apply (x : SFlag) : edgeCross x = turnF (turnF (crossF (turnF x))) := by
  show nTurn⁻¹ (nCross (nTurn x)) = _
  rw [turn_inv_apply]; rfl

set_option maxRecDepth 100000

/-- **F — THE FACE TURN KEEPS EVERY FLAG'S FACE.** -/
theorem faceTurn_keeps_the_face (x : SFlag) : faceRd (faceTurn x) = faceRd x := by
  simp only [faceTurn_apply, turnF_eq, crossF_eq, faceRd, faceGap, succ, tripleLeg_eq, next_eq]
  revert x; decide

/-- **F — it has period four.** -/
theorem faceTurn_four (x : SFlag) : faceTurn (faceTurn (faceTurn (faceTurn x))) = x := by
  have tc : ∀ z, turnF (turnF (turnF z)) = z := turn_cube
  have p4 : ∀ y, turnF (crossF (turnF (crossF (turnF (crossF (turnF (crossF y))))))) = y :=
    fun y => (the_passage_has_period_four y).1
  simp only [faceTurn_apply, tc]
  rw [p4, tc]

theorem faceTurn_ne (x : SFlag) : faceTurn x ≠ x := by
  simp only [faceTurn_apply, turnF_eq, crossF_eq]; revert x; decide

theorem faceTurn_sq_ne (x : SFlag) : faceTurn (faceTurn x) ≠ x := by
  simp only [faceTurn_apply, turnF_eq, crossF_eq]; revert x; decide

/-- **F — IT RUNS THROUGH THE FOUR FLAGS ON THE FACE.** -/
theorem faceTurn_runs_the_face (x y : SFlag) (h : faceRd y = faceRd x) :
    y = x ∨ y = faceTurn x ∨ y = faceTurn (faceTurn x) ∨ y = faceTurn (faceTurn (faceTurn x)) := by
  revert h
  simp only [faceTurn_apply, turnF_eq, crossF_eq, faceRd, faceGap, succ, tripleLeg_eq, next_eq]
  revert x y; decide

/-- **F — the edge crossing is an involution.** -/
theorem edgeCross_involutive (x : SFlag) : edgeCross (edgeCross x) = x := by
  have tc : ∀ z, turnF (turnF (turnF z)) = z := turn_cube
  have cc : ∀ z, crossF (crossF z) = z := cross_involutive
  simp only [edgeCross_apply, tc, cc]

/-- **F — AND IT MOVES EVERY FLAG TO ANOTHER FACE.** -/
theorem edgeCross_changes_the_face (x : SFlag) : faceRd (edgeCross x) ≠ faceRd x := by
  simp only [edgeCross_apply, turnF_eq, crossF_eq, faceRd, faceGap, succ, tripleLeg_eq, next_eq]
  revert x; decide

theorem edgeCross_ne (x : SFlag) : edgeCross x ≠ x := fun h =>
  edgeCross_changes_the_face x (by rw [h])

/-- **F — THE EDGE CROSSING AFTER THE FACE TURN IS THE CORNER TURN.** -/
theorem edgeCross_faceTurn (x : SFlag) : edgeCross (faceTurn x) = nTurn x := by
  have tc : ∀ z, turnF (turnF (turnF z)) = z := turn_cube
  have cc : ∀ z, crossF (crossF z) = z := cross_involutive
  simp only [faceTurn_apply, edgeCross_apply, tc, cc]
  rfl

/-- **F — so it has period three** and moves every flag. -/
theorem corner_three (x : SFlag) :
    edgeCross (faceTurn (edgeCross (faceTurn (edgeCross (faceTurn x))))) = x := by
  rw [edgeCross_faceTurn, edgeCross_faceTurn, edgeCross_faceTurn]; exact turn_cube x

theorem corner_ne (x : SFlag) : edgeCross (faceTurn x) ≠ x := by
  rw [edgeCross_faceTurn]; exact (turn_no_fixed_point x).1

/-- **F — the native crossing turns the face turn into its inverse.** -/
theorem crossF_reverses (z : SFlag) : faceTurn (crossF (faceTurn z)) = crossF z := by
  simp only [faceTurn_apply, turnF_eq, crossF_eq]; revert z; decide

/-- **F — a rotation commutes with the face turn.** -/
theorem actF_faceTurn {R : SignedStep → SignedStep} (h : Rotation R) (x : SFlag) :
    actF R (faceTurn x) = faceTurn (actF R x) := by
  rw [faceTurn_apply, faceTurn_apply]
  simp only [actF_turn h, actF_cross h]

/-- **F — THE FORCED CROSSING BETWEEN TWO FACES TURNS THE FACE TURN INTO ITS INVERSE.** -/
theorem the_gluing_reverses_the_face_turn (a b : SignedStep) (h : b ≠ a) (x : SFlag)
    (hx : faceRd x = a) : crossLocal a b (faceTurn x) = faceTurn⁻¹ (crossLocal a b x) := by
  have hx' : faceRd (faceTurn x) = a := by rw [faceTurn_keeps_the_face]; exact hx
  rw [crossLocal_eq a b h _ hx', crossLocal_eq a b h _ hx, Perm.eq_inv_iff_eq,
    actF_faceTurn (transition_rotation b a), crossF_reverses]

/-! ## §2 — four flags to a face -/

section four

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **F — a permutation of period four moving every point and its square has orbits of four.** -/
theorem part_of_four (f : Perm Y) (h4 : ∀ x, f (f (f (f x))) = x) (h1 : ∀ x, f x ≠ x)
    (h2 : ∀ x, f (f x) ≠ x) (x : Y) : (part (SameCycle f) x).card = 4 := by
  have hmem : ∀ n : ℕ, (f ^ n) x = x ∨ (f ^ n) x = f x ∨ (f ^ n) x = f (f x) ∨
      (f ^ n) x = f (f (f x)) := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
        rw [pow_succ_apply]
        rcases ih with h | h | h | h <;> rw [h]
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl (h4 x)
  have hpart : part (SameCycle f) x = {x, f x, f (f x), f (f (f x))} := by
    ext y
    rw [mem_part]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
      rcases hmem n with h | h | h | h <;> rw [h] <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact SameCycle.refl _ _
      · exact sameCycle_of_pow 1 (by rw [pow_one])
      · exact sameCycle_of_pow 2 (by rw [pow_succ, pow_one, Perm.mul_apply])
      · exact sameCycle_of_pow 3 (by rw [pow_succ, pow_succ, pow_one, Perm.mul_apply, Perm.mul_apply])
  have a1 : x ≠ f x := fun h => h1 x h.symm
  have a2 : x ≠ f (f x) := fun h => h2 x h.symm
  have a3 : x ≠ f (f (f x)) := fun h => h1 x (by
    have := congrArg f h; rw [h4] at this; exact this)
  have b1 : f x ≠ f (f x) := fun h => a1 (f.injective h)
  have b2 : f x ≠ f (f (f x)) := fun h => a2 (f.injective h)
  have c1 : f (f x) ≠ f (f (f x)) := fun h => b1 (f.injective h)
  rw [hpart]
  exact Finset.card_eq_four.mpr ⟨x, f x, f (f x), f (f (f x)), a1, a2, a3, b1, b2, c1, rfl⟩

end four

/-! ## §3 — the cells' surfaces as one front -/

variable {C : Type} [Fintype C] [DecidableEq C]

/-- A map of corner flags, in every closure. -/
def lift (f : Perm SFlag) : Perm (MFlag C) := Equiv.prodCongrRight (fun _ => f)

theorem lift_apply (f : Perm SFlag) (y : MFlag C) : lift f y = (y.1, f y.2) := rfl

/-- The cells' surfaces' turn. -/
def rhoU : Perm (MFlag C) := lift faceTurn

/-- The cells' surfaces' crossing. -/
def sigmaU : Perm (MFlag C) := lift edgeCross

theorem rhoU_four (y : MFlag C) : rhoU (rhoU (rhoU (rhoU y))) = y :=
  Prod.ext rfl (faceTurn_four y.2)

theorem rhoU_ne (y : MFlag C) : rhoU y ≠ y := fun h => faceTurn_ne y.2 (congrArg Prod.snd h)

theorem rhoU_sq_ne (y : MFlag C) : rhoU (rhoU y) ≠ y := fun h =>
  faceTurn_sq_ne y.2 (congrArg Prod.snd h)

theorem sigmaU_involutive (y : MFlag C) : sigmaU (sigmaU y) = y :=
  Prod.ext rfl (edgeCross_involutive y.2)

theorem sigmaU_ne (y : MFlag C) : sigmaU y ≠ y := fun h => edgeCross_ne y.2 (congrArg Prod.snd h)

/-- The cells' surfaces' vertex rotation. -/
def vertexU : Perm (MFlag C) := sigmaU * rhoU

theorem vertexU_three (y : MFlag C) : vertexU (vertexU (vertexU y)) = y :=
  Prod.ext rfl (corner_three y.2)

theorem vertexU_ne (y : MFlag C) : vertexU y ≠ y := fun h =>
  corner_ne y.2 (congrArg Prod.snd h)

/-- **F — THE SURFACES' FACES HAVE FOUR FLAGS EACH.** -/
theorem card_four_rho : Fintype.card (MFlag C) = 4 * cyc (rhoU (C := C)) :=
  card_eq_mul_parts (sameCycle_equivalence _) 4 (part_of_four _ rhoU_four rhoU_ne rhoU_sq_ne)

/-- **F — their edges two.** -/
theorem card_two_sigma : Fintype.card (MFlag C) = 2 * cyc (sigmaU (C := C)) :=
  card_eq_mul_parts (sameCycle_equivalence _) 2 (part_of_two _ sigmaU_involutive sigmaU_ne)

/-- **F — their vertices three.** -/
theorem card_three_vertex : Fintype.card (MFlag C) = 3 * cyc (vertexU (C := C)) :=
  card_eq_mul_parts (sameCycle_equivalence _) 3 (part_of_three _ vertexU_three vertexU_ne)

/-- **F — THE CELLS' SURFACES COUNT TWO PER CLOSURE.** -/
theorem the_surfaces_count_two_per_closure :
    (cyc (rhoU (C := C)) : ℤ) - cyc (sigmaU (C := C)) + cyc (vertexU (C := C)) =
      2 * Fintype.card C := by
  have h4 := card_four_rho (C := C)
  have h2 := card_two_sigma (C := C)
  have h3 := card_three_vertex (C := C)
  have hc : Fintype.card (MFlag C) = Fintype.card C * 24 := by
    rw [Fintype.card_prod, card_sflag]
  omega

/-! ## §4 — the joins glue it -/

/-- A flag is **unjoined** when its face is not joined. -/
def Unjoined (J : Joins C) (y : MFlag C) : Prop := J.1 (faceReading y) = faceReading y

instance (J : Joins C) : DecidablePred (Unjoined J) :=
  fun y => inferInstanceAs (Decidable (J.1 (faceReading y) = faceReading y))

noncomputable instance (J : Joins C) (g : Perm {y // Unjoined J y}) : DecidableRel g.SameCycle :=
  Equiv.Perm.instDecidableRelSameCycle g

theorem faceReading_rhoU (y : MFlag C) : faceReading (rhoU y) = faceReading y := by
  show (y.1, faceRd (faceTurn y.2)) = (y.1, faceRd y.2)
  rw [faceTurn_keeps_the_face]

/-- The join state's crossing. -/
abbrev gammaJ (J : Joins C) : Perm (MFlag C) := RET.Convergence.AMeshIsItsClosuresJoinedInOneAmbient.cross J

/-- **F — the unjoined flags are a union of faces.** -/
theorem unjoined_turn (J : Joins C) (y : MFlag C) : Unjoined J (rhoU y) ↔ Unjoined J y := by
  unfold Unjoined; rw [faceReading_rhoU]

/-- **F — the joins fix the unjoined flags.** -/
theorem gamma_on_unjoined (J : Joins C) (y : MFlag C) (h : Unjoined J y) : gammaJ J y = y :=
  (cross_fixed_iff J y).mpr h

theorem gamma_involutive (J : Joins C) (y : MFlag C) : gammaJ J (gammaJ J y) = y :=
  cross_involutive J y

/-- **F — and move every joined flag.** -/
theorem gamma_moves_joined (J : Joins C) (y : MFlag C) (h : ¬ Unjoined J y) : gammaJ J y ≠ y :=
  fun e => h ((cross_fixed_iff J y).mp e)

/-- **F — THE JOINS REVERSE THE JOINED FACES.** -/
theorem the_joins_reverse_the_joined_faces (J : Joins C) (y : MFlag C) (h : ¬ Unjoined J y) :
    gammaJ J (rhoU y) = rhoU⁻¹ (gammaJ J y) := by
  have h' : J.1 (faceReading (rhoU y)) ≠ faceReading (rhoU y) := by
    rw [faceReading_rhoU]; exact h
  have hne : (J.1 (faceReading y)).2 ≠ (faceReading y).2 := (lift_ne_zero_iff _ _).mp (J.2.2 _ h)
  rw [Perm.eq_inv_iff_eq]
  show rhoU (crossF' J (rhoU y)) = crossF' J y
  rw [crossF'_of_joined J _ h', crossF'_of_joined J _ h, faceReading_rhoU]
  show ((J.1 (faceReading y)).1,
      faceTurn (crossLocal (faceReading y).2 (J.1 (faceReading y)).2 (faceTurn y.2))) = _
  rw [the_gluing_reverses_the_face_turn _ _ hne y.2 rfl]
  simp

/-- The edge-matching gluing, pointwise: the face turn after the join state's crossing on joined flags. -/
def gammaDF (J : Joins C) (y : MFlag C) : MFlag C := if Unjoined J y then y else rhoU (gammaJ J y)

theorem faceReading_gammaJ (J : Joins C) (y : MFlag C) (h : ¬ Unjoined J y) :
    faceReading (gammaJ J y) = J.1 (faceReading y) :=
  RET.Convergence.AMeshIsItsClosuresJoinedInOneAmbient.faceReading_crossF' J y h

theorem not_unjoined_gammaJ (J : Joins C) (y : MFlag C) (h : ¬ Unjoined J y) :
    ¬ Unjoined J (gammaJ J y) := by
  intro hu
  have := gamma_on_unjoined J _ hu
  rw [gamma_involutive J] at this
  exact gamma_moves_joined J y h this.symm

theorem gammaDF_involutive (J : Joins C) (y : MFlag C) : gammaDF J (gammaDF J y) = y := by
  unfold gammaDF
  by_cases h : Unjoined J y
  · simp [h]
  · have h1 : ¬ Unjoined J (rhoU (gammaJ J y)) := by
      rw [unjoined_turn]; exact not_unjoined_gammaJ J y h
    rw [if_neg h, if_neg h1, the_joins_reverse_the_joined_faces J _ (not_unjoined_gammaJ J y h)]
    simp [gamma_involutive J]

/-- **The edge-matching gluing**: on a joined flag, the face turn after the join state's crossing; an
involution. -/
def gammaD (J : Joins C) : Perm (MFlag C) :=
  ⟨gammaDF J, gammaDF J, gammaDF_involutive J, gammaDF_involutive J⟩

theorem gammaD_apply_joined (J : Joins C) (y : MFlag C) (h : ¬ Unjoined J y) :
    gammaD J y = rhoU (gammaJ J y) := by
  show gammaDF J y = _; unfold gammaDF; rw [if_neg h]

/-- **F — it fixes the unjoined flags.** -/
theorem gammaD_on_unjoined (J : Joins C) (y : MFlag C) (h : Unjoined J y) : gammaD J y = y := by
  show gammaDF J y = _; unfold gammaDF; rw [if_pos h]

theorem gammaD_involutive (J : Joins C) (y : MFlag C) : gammaD J (gammaD J y) = y :=
  gammaDF_involutive J y

/-- **F — it moves every joined flag**, onto the other face of its join. -/
theorem gammaD_moves_joined (J : Joins C) (y : MFlag C) (h : ¬ Unjoined J y) : gammaD J y ≠ y := by
  intro e
  rw [gammaD_apply_joined J y h] at e
  have := congrArg faceReading e
  rw [faceReading_rhoU, faceReading_gammaJ J y h] at this
  exact h this

/-- **F — AND IT REVERSES THE JOINED FACES.** -/
theorem gammaD_reverses (J : Joins C) (y : MFlag C) (h : ¬ Unjoined J y) :
    gammaD J (rhoU y) = rhoU⁻¹ (gammaD J y) := by
  have h' : ¬ Unjoined J (rhoU y) := by rw [unjoined_turn]; exact h
  rw [gammaD_apply_joined J _ h', gammaD_apply_joined J _ h, the_joins_reverse_the_joined_faces J y h]
  simp

/-! ## §5 — the mesh front -/

/-- **F — THE MESH FRONT'S CROSSING IS AN INVOLUTION.** -/
theorem the_mesh_crossing_is_an_involution (J : Joins C) (y : {y // Unjoined J y}) :
    crossing' sigmaU (gammaD J) (Unjoined J) (crossing' sigmaU (gammaD J) (Unjoined J) y) = y :=
  crossing'_involutive sigmaU (gammaD J) (Unjoined J) (gammaD_on_unjoined J) (gammaD_involutive J)
    sigmaU_involutive y

/-- **F — AND IT MOVES EVERY FLAG.** -/
theorem the_mesh_crossing_moves_every_flag (J : Joins C) (y : {y // Unjoined J y}) :
    crossing' sigmaU (gammaD J) (Unjoined J) y ≠ y :=
  RET.Convergence.ATwoSidedCollisionCountsItsFolds.crossing'_fixes_nothing sigmaU (gammaD J)
    (Unjoined J) (gammaD_on_unjoined J) (gammaD_involutive J) sigmaU_involutive sigmaU_ne
    (gammaD_moves_joined J) y

/-- **F — THE MESH FRONT'S FACES HAVE FOUR FLAGS EACH.** -/
theorem mesh_faces_have_four_flags (J : Joins C) :
    Fintype.card {y // Unjoined J y} = 4 * cyc (face' rhoU (Unjoined J) (unjoined_turn J)) := by
  refine card_eq_mul_parts (sameCycle_equivalence _) 4 (part_of_four _ ?_ ?_ ?_)
  · intro y; exact Subtype.ext (rhoU_four y.1)
  · intro y h; exact rhoU_ne y.1 (congrArg Subtype.val h)
  · intro y h; exact rhoU_sq_ne y.1 (congrArg Subtype.val h)

/-- **F — AND ITS EDGES TWO.** -/
theorem mesh_edges_have_two_flags (J : Joins C) :
    Fintype.card {y // Unjoined J y} = 2 * cyc (crossing' sigmaU (gammaD J) (Unjoined J)) :=
  card_eq_mul_parts (sameCycle_equivalence _) 2
    (part_of_two _ (the_mesh_crossing_is_an_involution J) (the_mesh_crossing_moves_every_flag J))

open RET.Convergence.AMergedRimVertexIsItsFansRingsSewn (crossR propR f ring_beta the_merged_boundary_walk)
open RET.Convergence.TheTurbineIsFinishedBySewingItsOpenFans (Open beta)

/-- **F — THE MESH FRONT MERGES ITS RIM VERTICES BY SEWING THEIR FANS' RINGS**, with every hypothesis
on the gluing discharged by the join state. -/
theorem the_mesh_front_merges_its_rim_vertices (J : Joins C) (d : MFlag C) (hd : Unjoined J d) :
    (ret (RET.Convergence.AMergedRimVertexIsItsFansRingsSewn.S rhoU sigmaU (gammaD J) (Unjoined J)
        (unjoined_turn J) (gammaD_on_unjoined J) (gammaD_involutive J) (gammaD_reverses J))
      (fun p => p.2 = 0 ∧ Unjoined J p.1) ⟨(d, 0), rfl, hd⟩).1 =
      ((vertex' rhoU sigmaU (gammaD J) (Unjoined J) (unjoined_turn J) ⟨d, hd⟩).1, 0) :=
  the_merged_boundary_walk rhoU sigmaU (gammaD J) (Unjoined J) (unjoined_turn J)
    (gammaD_on_unjoined J) (gammaD_involutive J) (gammaD_reverses J) d hd

/-! ## capstone -/

/-- **F (capstone) — THE MESH FRONT IS ITS CELLS' SURFACES COLLAPSED.**

(i) The cells' surfaces form one front: its turn has orbits of four, its crossing is an involution
with orbits of two, its vertex orbits have three flags, and it counts two per closure.
(ii) A join state glues it by the edge-matching gluing, the face turn after the join state's crossing
on joined flags: it fixes the unjoined flags, is an involution, moves every joined flag, and reverses
the joined faces; the unjoined flags are a union of faces.
(iii) The front of the joined mesh, the first return of the surfaces' crossing after the joins to the
unjoined flags, is an involution moving every flag; its faces have four flags and its edges two. -/
theorem the_mesh_front_is_its_cells_surfaces_collapsed (J : Joins C) :
    (Fintype.card (MFlag C) = 4 * cyc (rhoU (C := C)) ∧
      Fintype.card (MFlag C) = 2 * cyc (sigmaU (C := C)) ∧
      Fintype.card (MFlag C) = 3 * cyc (vertexU (C := C)) ∧
      (cyc (rhoU (C := C)) : ℤ) - cyc (sigmaU (C := C)) + cyc (vertexU (C := C)) =
        2 * Fintype.card C) ∧
    ((∀ y, Unjoined J y → gammaD J y = y) ∧ (∀ y, gammaD J (gammaD J y) = y) ∧
      (∀ y, ¬ Unjoined J y → gammaD J y ≠ y) ∧
      (∀ y, ¬ Unjoined J y → gammaD J (rhoU y) = rhoU⁻¹ (gammaD J y)) ∧
      (∀ y, Unjoined J (rhoU y) ↔ Unjoined J y)) ∧
    ((∀ y, crossing' sigmaU (gammaD J) (Unjoined J) (crossing' sigmaU (gammaD J) (Unjoined J) y) = y) ∧
      (∀ y, crossing' sigmaU (gammaD J) (Unjoined J) y ≠ y) ∧
      Fintype.card {y // Unjoined J y} = 4 * cyc (face' rhoU (Unjoined J) (unjoined_turn J)) ∧
      Fintype.card {y // Unjoined J y} = 2 * cyc (crossing' sigmaU (gammaD J) (Unjoined J))) :=
  ⟨⟨card_four_rho, card_two_sigma, card_three_vertex, the_surfaces_count_two_per_closure⟩,
   ⟨gammaD_on_unjoined J, gammaD_involutive J, gammaD_moves_joined J, gammaD_reverses J,
    unjoined_turn J⟩,
   ⟨the_mesh_crossing_is_an_involution J, the_mesh_crossing_moves_every_flag J,
    mesh_faces_have_four_flags J, mesh_edges_have_two_flags J⟩⟩

/-! ## Axiom footprint -/

#print axioms faceTurn_keeps_the_face
#print axioms faceTurn_runs_the_face
#print axioms the_gluing_reverses_the_face_turn
#print axioms part_of_four
#print axioms the_surfaces_count_two_per_closure
#print axioms the_joins_reverse_the_joined_faces
#print axioms the_mesh_crossing_moves_every_flag
#print axioms mesh_faces_have_four_flags
#print axioms the_mesh_front_merges_its_rim_vertices
#print axioms the_mesh_front_is_its_cells_surfaces_collapsed

end RET.Convergence.TheMeshFrontIsItsCellsSurfacesCollapsed
