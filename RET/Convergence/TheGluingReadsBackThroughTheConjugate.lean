/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheGluingReadsBackThroughTheConjugate — a lifted gluing carries each glued face's correspondence as an
  element of the forty-eight and reads the face back through its conjugate; a crossing is lifted by its
  face's own side; crossing a face and crossing straight back compose to the real unit; a flag's
  reading is the composite of its corner's legs in its own order, and the exchanges and the gluing each
  reverse it; at every corner each face is crossed by exactly one flag of positive reading, and across a
  glued face the two crossings are each other's reverse; flipping a glued pair's sign changes a product
  of crossings only by the parity of that pair's occurrences

## §1 — the lifted gluing

A **lifted gluing** (`LiftedGluing`) is a mesh gluing whose glued faces read back through the conjugate:
the frame of the face across is the conjugate of the frame (`reverse`). Reading back through the
conjugate undoes the correspondence (`reading_back_undoes_it`). A crossing is lifted by its face's own
signed axis (`sx`), and a glued face's **crossing value** is its frame after that (`val`). Crossing a face
and crossing straight back compose to the real unit (`backtrack`). The regular block, with each glued
face's frame its own signed axis, is a lifted gluing (`liftedRegular`).

## §2 — the reading of a flag

A flag's **reading** is its corner's three legs composed in the flag's order — leg, face, the third
(`flagSign`). A corner's legs are edges, pairwise orthogonal (`legs_orthogonal`) and of norm four
(`leg_norm`), so any three distinct legs close onto the real unit at `8` or `−8` (`three_legs_close`), and a
flag's reading is real at `±8` (`flagSign_eq`). The **positive** reading is `8` times the real unit
(`refSign`, `Positive`), and every flag reads it or its negative (`flagSign_two_values`). Reversing three
edges' order negates their composite's real part (`reversal_negates`), so exchanging the face or the leg
negates the reading (`sEdge_negates`, `sFace_negates`); a mirrored turn carrying a flag negates it
(`mirrored_turn_negates`), so the gluing negates it at a glued face (`glueFlag_negates`) and the passage
keeps it (`pass_keeps_the_reading`).

## §3 — each face is crossed twice, oppositely

A flag of positive reading crosses the face its exchanged face is (`crossTok`). At every corner each of
its three faces is crossed by exactly one positive flag (`each_face_crossed_once_at_its_corner`): the two
flags crossing it have the other two vertices as leg and face vertex, three exchanges carry one to the
other, so their readings are negatives. Counted, the crossing flag is one (`crossed_once_count`). Across a
glued face, the positive flag crossing it from one side arrives at a positive flag whose companion, the
positive flag crossing back, crosses from the other side (`crossed_from_both_sides`), and the two crossing
values compose to the real unit (`the_two_crossings_cancel`).

## §4 — the gauge

Flipping the sign of glued pairs' frames (`regauge`) keeps a lifted gluing (`regauge` is one) and flips
the crossing values of the flipped pairs (`val_regauge`). A product of crossings changes by the parity of
the flipped occurrences, so a product in which they occur an even number of times is unchanged
(`gauge_independence`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheTransitionsAroundAnEdgeComposeToItsQuarterTurns
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace RET.Convergence.TheGluingReadsBackThroughTheConjugate

open Function
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (HH)
open RET.Convergence.ElementaryOperationsAreTheTrinarySubsets (TrinaryVertex)
open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves (Sub Face onFace parity)
open RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels
  (mk levelElements act sAxis axis vD vS vB mul_mk eq_mk)
open RET.Convergence.TheWholeLevelsDoubleCoverTheTurns (comp comp_closed)
open RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce (inv composite)
open RET.Convergence.TheTurnsAreTheSymmetriesThatKeepTheCornersReading
  (crossing cornerComp orders reverse reading imgLeg imgComp the_mirrored_turns_reverse_it
   the_mirrored_turns_keep_distance KeepsDistance)
open RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary
open RET.Convergence.TheValenceIsThePassagesPeriod (pass)
open RET.Convergence.TheTransitionsAroundAnEdgeComposeToItsQuarterTurns
  (flagMap flagMap_keeps keeps_adjacent keeps_distinct glueFlag_is_flagMap)

/-! ## §1 — the lifted gluing -/

/-- A face's own **signed axis**: its vertex's axis, signed by its side. -/
def sx (F : Face) : HH := sAxis F.1 F.2

theorem sx_mem : ∀ F : Face, sx F ∈ levelElements := by unfold sx; decide

/-- **F — reading back through the conjugate undoes the correspondence.** -/
theorem reading_back_undoes_it : ∀ x ∈ levelElements, ∀ S : Sub, cmap (inv x) (cmap x S) = S := by
  unfold cmap; decide +kernel

/-- A **lifted gluing**: a mesh gluing whose glued faces read back through the conjugate. -/
structure LiftedGluing (M : Type) extends MeshGluing M where
  reverse : ∀ z, glue z ≠ z → frame (glue z) = inv (frame z)

variable {M : Type} [Fintype M] [DecidableEq M]

/-- The **crossing value** of a face: its frame, after the crossing lifted by the face's own side. -/
def val (G : LiftedGluing M) (z : M × Face) : HH := comp (G.frame z) (sx z.2)

theorem val_mem (G : LiftedGluing M) (z : M × Face) : val G z ∈ levelElements :=
  comp_closed _ (G.frame_mem z) _ (sx_mem z.2)

/-- **F — crossing a face and crossing straight back compose to the real unit**, for every frame and
every pair of faces it carries one onto the other. -/
theorem backtrack_cases : ∀ x ∈ levelElements, ∀ F F' : Face,
    (∀ S : Sub, onFace F S = true → onFace F' (cmap x S) = true) →
    comp (comp (inv x) (sx F')) (comp x (sx F)) = mk 1 0 0 0 := by
  unfold cmap sx; decide +kernel

/-- **F — CROSSING AND CROSSING BACK COMPOSE TO THE REAL UNIT.** -/
theorem backtrack (G : LiftedGluing M) (z : M × Face) (hz : G.glue z ≠ z) :
    comp (val G (G.glue z)) (val G z) = mk 1 0 0 0 := by
  unfold val
  rw [G.reverse z hz]
  exact backtrack_cases _ (G.frame_mem z) z.2 (G.glue z).2 (G.carries z hz)

/-- **F — a face's signed axis carries its corners as its crossing does.** -/
theorem cmap_sx : ∀ (F : Face) (S : Sub), cmap (sx F) S = crossing F.1 S := by
  unfold cmap sx crossing; decide +kernel

theorem sx_reverse : ∀ z : Sub × Face, regularGlue z ≠ z → sx (regularGlue z).2 = inv (sx z.2) := by
  unfold regularGlue sx; decide

/-- **The regular block, lifted**: each glued face's frame is its own signed axis. -/
def liftedRegular : LiftedGluing Sub where
  glue := regularGlue
  involutive := regular.involutive
  frame z := sx z.2
  frame_mem z := sx_mem z.2
  carries := by
    intro z hz S hS
    rw [cmap_sx]
    revert z S; unfold regularGlue crossing; decide
  back := by
    intro z hz S hS
    rw [cmap_sx, cmap_sx]
    revert z S; unfold regularGlue crossing; decide
  reverse := sx_reverse

theorem liftedRegularFlag_eq (p : Sub × Flag) :
    glueFlag liftedRegular.toMeshGluing p = regularFlag p := by
  by_cases hz : regularGlue (p.1, flagFace p.2) = (p.1, flagFace p.2)
  · rw [glueFlag_of_fixed _ p hz]
    unfold regularFlag; rw [if_pos hz]
  · rw [glueFlag_of_ne _ p hz]
    unfold regularFlag; rw [if_neg hz]
    have hc := cmap_sx (flagFace p.2)
    refine Prod.ext rfl (Prod.ext ?_ (Subtype.ext (Prod.ext ?_ ?_)))
    · show cmap (sx (flagFace p.2)) p.2.1 = crossing p.2.2.1.2 p.2.1
      rw [hc]; rfl
    · show legImage (sx (flagFace p.2)) p.2.1 p.2.2.1.1 = p.2.2.1.1
      unfold legImage; rw [hc, hc]; exact crossing_keeps_the_leg _ _ _
    · exact regularGlue_vertex p hz

/-! ## §2 — the reading of a flag -/

/-- A flag's **reading**: its corner's legs composed in its order — leg, face, the third. -/
def flagSign (φ : Flag) : HH := cornerComp φ.1 (φ.2.1.1, φ.2.1.2, third φ.2.1.1 φ.2.1.2)

theorem flagSign_mk (T : Sub) (a b : TrinaryVertex) (h : a ≠ b) :
    flagSign (T, ⟨(a, b), h⟩) =
      (RET.Convergence.TheTurnsAreTheSymmetriesThatKeepTheCornersReading.legVec T a *
        RET.Convergence.TheTurnsAreTheSymmetriesThatKeepTheCornersReading.legVec T b) *
      RET.Convergence.TheTurnsAreTheSymmetriesThatKeepTheCornersReading.legVec T (third a b) := rfl

/-! ### a flag's three legs close onto the real unit

A corner's legs are edges — no real part — at twice their axes, pairwise orthogonal and of norm `4`
(`TheTurnsAreTheSymmetriesThatKeepTheCornersReading.legVec_edge`). So a flag's reading closes onto the real
unit (`TheCornerClosesOntoTheRealUnit.closes_iff_pairs_have_no_real_part`), with real part squared
`4 · 4 · 4` (`closure_bound_eq_iff`): it is eight times the real unit, or its negative
(`flagSign_eq`). Exchanging two legs, or reversing their order, negates the real part
(`exchange_reverses`, `reversal_negates`). -/

open RET.Convergence.TheCornerClosesOntoTheRealUnit
  (edge pairRe Closes closes_iff_pairs_have_no_real_part closure_bound_eq_iff exchange_reverses)
open RET.Convergence.TheTurnsAreTheSymmetriesThatKeepTheCornersReading
  (legVec legVec_edge legSign axc axc_orthogonal axc_unit neg_mk)

theorem pairRe_edge (a b c d e f : ℤ) :
    pairRe (edge a b c) (edge d e f) = -(a * d + b * e + c * f) := by
  simp only [edge, pairRe, mul_mk]; simp only [mk]; ring

theorem normOf_edge (a b c : ℤ) :
    RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels.normOf (edge a b c) =
      a ^ 2 + b ^ 2 + c ^ 2 := by
  simp only [edge, RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels.normOf, mk]; ring

/-- **F — reversing the order of three edges negates the real part of their composite.** -/
theorem reversal_negates (a b c d e f g h k : ℤ) :
    ((edge g h k * edge d e f) * edge a b c).re.re = -((edge a b c * edge d e f) * edge g h k).re.re := by
  simp only [edge, mul_mk]; simp only [mk]; ring

/-- **F — distinct legs of a corner are orthogonal.** -/
theorem legs_orthogonal (S : Sub) {e f : TrinaryVertex} (h : e ≠ f) :
    pairRe (legVec S e) (legVec S f) = 0 := by
  rw [legVec_edge, legVec_edge, pairRe_edge]
  linear_combination (-(legSign S e * legSign S f)) * axc_orthogonal h

/-- **F — a leg has norm four: length two.** -/
theorem leg_norm (S : Sub) (v : TrinaryVertex) :
    RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels.normOf (legVec S v) = 4 := by
  have hs : legSign S v ^ 2 = 4 := by unfold legSign; split_ifs <;> norm_num
  rw [legVec_edge, normOf_edge]
  linear_combination legSign S v ^ 2 * axc_unit v + hs

theorem leg_ne_zero (S : Sub) (v : TrinaryVertex) : legVec S v ≠ 0 := by
  intro h
  have h4 := leg_norm S v
  rw [h] at h4
  exact absurd h4 (by decide)

/-- **F — A CORNER'S THREE DISTINCT LEGS CLOSE ONTO THE REAL UNIT, AT EIGHT OR MINUS EIGHT.** -/
theorem three_legs_close (S : Sub) {e f g : TrinaryVertex} (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) :
    (legVec S e * legVec S f) * legVec S g =
      mk ((legVec S e * legVec S f) * legVec S g).re.re 0 0 0 ∧
    (((legVec S e * legVec S f) * legVec S g).re.re = 8 ∨
      ((legVec S e * legVec S f) * legVec S g).re.re = -8) := by
  have hcl : Closes (legVec S e) (legVec S f) (legVec S g) := by
    have o1 := legs_orthogonal S hef
    have o2 := legs_orthogonal S heg
    have o3 := legs_orthogonal S hfg
    have n1 := leg_ne_zero S e
    have n2 := leg_ne_zero S f
    have n3 := leg_ne_zero S g
    simp only [legVec_edge] at o1 o2 o3 n1 n2 n3 ⊢
    exact (closes_iff_pairs_have_no_real_part _ _ _ _ _ _ _ _ _ n1 n2 n3).mpr ⟨o1, o2, o3⟩
  have hsq := (closure_bound_eq_iff _ _ _).mpr hcl
  rw [leg_norm, leg_norm, leg_norm] at hsq
  obtain ⟨c1, c2, c3⟩ := hcl
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [eq_mk ((legVec S e * legVec S f) * legVec S g)]
    rw [c1, c2, c3]
  · have : (((legVec S e * legVec S f) * legVec S g).re.re - 8) *
        (((legVec S e * legVec S f) * legVec S g).re.re + 8) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith

/-- **The positive reading**: eight times the real unit — the cube of a leg's length, two. -/
def refSign : HH := mk 8 0 0 0

/-- A flag of **positive** reading. -/
def Positive (φ : Flag) : Prop := flagSign φ = refSign

instance (φ : Flag) : Decidable (Positive φ) := by unfold Positive; infer_instance

theorem flag_legs_distinct (φ : Flag) :
    φ.2.1.1 ≠ φ.2.1.2 ∧ φ.2.1.1 ≠ third φ.2.1.1 φ.2.1.2 ∧ φ.2.1.2 ≠ third φ.2.1.1 φ.2.1.2 :=
  ⟨φ.2.2, fun h => (third_spec _ _ φ.2.2).1 h.symm, fun h => (third_spec _ _ φ.2.2).2.1 h.symm⟩

/-- **F — a flag's reading is real, at eight or minus eight.** -/
theorem flagSign_eq (φ : Flag) :
    flagSign φ = mk (flagSign φ).re.re 0 0 0 ∧ ((flagSign φ).re.re = 8 ∨ (flagSign φ).re.re = -8) := by
  obtain ⟨h1, h2, h3⟩ := flag_legs_distinct φ
  exact three_legs_close φ.1 h1 h2 h3

/-- **F — a flag's reading is the positive reading or its negative.** -/
theorem flagSign_two_values : ∀ φ : Flag, flagSign φ = refSign ∨ flagSign φ = -refSign := by
  intro φ
  obtain ⟨hf, h | h⟩ := flagSign_eq φ
  · left; rw [hf, h]; rfl
  · right; rw [hf, h]; rfl

theorem refSign_ne_neg : refSign ≠ -refSign := by
  intro h
  have : (8 : ℤ) = -8 := congrArg (fun x : HH => x.re.re) h
  omega

/-- Two flags whose readings' real parts are negatives have negative readings. -/
theorem flagSign_neg_of_re (φ ψ : Flag) (h : (flagSign ψ).re.re = -(flagSign φ).re.re) :
    flagSign ψ = -flagSign φ := by
  rw [(flagSign_eq ψ).1, (flagSign_eq φ).1, neg_mk, h]
  rfl

/-- **F — exchanging the face negates the reading.** -/
theorem sEdge_negates : ∀ φ : Flag, flagSign (sEdge φ) = -flagSign φ := by
  intro φ
  apply flagSign_neg_of_re
  have hf : third φ.2.1.1 (third φ.2.1.1 φ.2.1.2) = φ.2.1.2 := third_third_right φ.2.2
  show ((legVec φ.1 φ.2.1.1 * legVec φ.1 (third φ.2.1.1 φ.2.1.2)) *
      legVec φ.1 (third φ.2.1.1 (third φ.2.1.1 φ.2.1.2))).re.re =
    -((legVec φ.1 φ.2.1.1 * legVec φ.1 φ.2.1.2) * legVec φ.1 (third φ.2.1.1 φ.2.1.2)).re.re
  rw [hf, legVec_edge, legVec_edge, legVec_edge]
  exact (exchange_reverses _ _ _ _ _ _ _ _ _).2

/-- **F — so does exchanging the leg.** -/
theorem sFace_negates : ∀ φ : Flag, flagSign (sFace φ) = -flagSign φ := by
  intro φ
  apply flagSign_neg_of_re
  have he : third (third φ.2.1.1 φ.2.1.2) φ.2.1.2 = φ.2.1.1 := third_third_left φ.2.2
  show ((legVec φ.1 (third φ.2.1.1 φ.2.1.2) * legVec φ.1 φ.2.1.2) *
      legVec φ.1 (third (third φ.2.1.1 φ.2.1.2) φ.2.1.2)).re.re =
    -((legVec φ.1 φ.2.1.1 * legVec φ.1 φ.2.1.2) * legVec φ.1 (third φ.2.1.1 φ.2.1.2)).re.re
  rw [he, legVec_edge, legVec_edge, legVec_edge]
  exact reversal_negates _ _ _ _ _ _ _ _ _

theorem order_facts : ∀ e n : TrinaryVertex, e ≠ n →
    (e, n, third e n) ∈ orders ∧ reverse (e, n, third e n) ∈ orders ∧
    reverse (reverse (e, n, third e n)) = (e, n, third e n) := by decide

theorem imgComp_even (f : Sub → Sub) (S : Sub) (o : RET.Convergence.TheTurnsAreTheSymmetriesThatKeepTheCornersReading.Order)
    (hp : parity S = false) :
    imgComp f S o = (imgLeg f S o.1 * imgLeg f S o.2.1) * imgLeg f S o.2.2 := by
  unfold imgComp; rw [hp]; rfl

theorem imgComp_odd (f : Sub → Sub) (S : Sub) (o : RET.Convergence.TheTurnsAreTheSymmetriesThatKeepTheCornersReading.Order)
    (hp : parity S = true) :
    imgComp f S o = (imgLeg f S (reverse o).1 * imgLeg f S (reverse o).2.1) * imgLeg f S (reverse o).2.2 := by
  unfold imgComp; rw [hp]; rfl

theorem reading_even (S : Sub) (o : RET.Convergence.TheTurnsAreTheSymmetriesThatKeepTheCornersReading.Order)
    (hp : parity S = false) : reading S o = cornerComp S o := by
  unfold reading; rw [hp]; rfl

theorem reading_odd (S : Sub) (o : RET.Convergence.TheTurnsAreTheSymmetriesThatKeepTheCornersReading.Order)
    (hp : parity S = true) : reading S o = cornerComp S (reverse o) := by
  unfold reading; rw [hp]; rfl

set_option maxHeartbeats 4000000 in
/-- **F — a mirrored turn carrying a flag negates its reading.** -/
theorem mirrored_turn_negates (x : HH) (hx : x ∈ levelElements) (φ : Flag) :
    flagSign (flagMap (cmap x) φ) = -flagSign φ := by
  obtain ⟨S, ⟨⟨e, n⟩, hen⟩⟩ := φ
  have hk : KeepsDistance (cmap x) := the_mirrored_turns_keep_distance x hx
  have hne := third_spec e n hen
  have ht : diffAt (cmap x S) (cmap x (symmDiff S {third e n})) =
      third (diffAt (cmap x S) (cmap x (symmDiff S {e}))) (diffAt (cmap x S) (cmap x (symmDiff S {n}))) :=
    (third_spec _ _ (keeps_distinct _ hk _ _ _ hen)).2.2 _
      (keeps_distinct _ hk _ _ _ hne.1) (keeps_distinct _ hk _ _ _ hne.2.1)
  have hleg : ∀ v : TrinaryVertex,
      RET.Convergence.TheTurnsAreTheSymmetriesThatKeepTheCornersReading.legVec (cmap x S)
        (diffAt (cmap x S) (cmap x (symmDiff S {v}))) = imgLeg (cmap x) S v := by
    intro v
    unfold RET.Convergence.TheTurnsAreTheSymmetriesThatKeepTheCornersReading.legVec imgLeg
    rw [← keeps_adjacent _ hk S v]
  have hraw : flagSign (flagMap (cmap x) (S, ⟨(e, n), hen⟩)) =
      (imgLeg (cmap x) S e * imgLeg (cmap x) S n) * imgLeg (cmap x) S (third e n) := by
    rw [flagMap_keeps _ hk, flagSign_mk, ← ht, hleg, hleg, hleg]
  obtain ⟨ho, hro, hrr⟩ := order_facts e n hen
  have hfs : flagSign (S, ⟨(e, n), hen⟩) = cornerComp S (e, n, third e n) := rfl
  rw [hraw, hfs]
  cases hp : parity S
  · have h : imgComp (cmap x) S (e, n, third e n) = -reading S (e, n, third e n) :=
      the_mirrored_turns_reverse_it x hx (e, n, third e n) ho S
    rw [imgComp_even (cmap x) S _ hp, reading_even S _ hp] at h
    exact h
  · have h : imgComp (cmap x) S (reverse (e, n, third e n)) = -reading S (reverse (e, n, third e n)) :=
      the_mirrored_turns_reverse_it x hx _ hro S
    rw [imgComp_odd (cmap x) S _ hp, reading_odd S _ hp, hrr] at h
    exact h

/-- **F — at a glued face the gluing negates the reading.** -/
theorem glueFlag_negates (G : MeshGluing M) (c : M) (φ : Flag)
    (hz : G.glue (c, flagFace φ) ≠ (c, flagFace φ)) :
    flagSign (glueFlag G (c, φ)).2 = -flagSign φ := by
  rw [glueFlag_is_flagMap G c φ hz]
  exact mirrored_turn_negates _ (G.frame_mem _) φ

/-- **F — so the passage keeps the reading**, where the face it crosses is glued. -/
theorem pass_keeps_the_reading (G : MeshGluing M) (p : M × Flag)
    (hz : G.glue (p.1, flagFace (sEdge p.2)) ≠ (p.1, flagFace (sEdge p.2))) :
    flagSign (pass sEdgeM (glueFlag G) p).2 = flagSign p.2 := by
  show flagSign (glueFlag G (p.1, sEdge p.2)).2 = _
  rw [glueFlag_negates G p.1 (sEdge p.2) hz, sEdge_negates, neg_neg]

/-! ## §3 — each face is crossed twice, oppositely -/

/-- The face a flag crosses: the face its exchanged face is, in its cell. -/
def crossTok (p : M × Flag) : M × Face := (p.1, flagFace (sEdge p.2))

/-- **F — AT EVERY CORNER EACH FACE IS CROSSED BY EXACTLY ONE POSITIVE FLAG.** The two flags crossing
it have the other two vertices as leg and face vertex, in either order; three exchanges carry one to the
other, so their readings are negatives and exactly one is positive. -/
theorem each_face_crossed_once_at_its_corner (S : Sub) (F : Face) (h : onFace F S = true) :
    ∃! φ : Flag, φ.1 = S ∧ Positive φ ∧ flagFace (sEdge φ) = F := by
  have hF : F = (F.1, decide (F.1 ∈ S)) := (onFace_iff F S).mp h
  set n := F.1 with hn
  -- the flags at `S` crossing `F` are those whose third is `n`
  have crosses : ∀ φ : Flag, φ.1 = S → (flagFace (sEdge φ) = F ↔ third φ.2.1.1 φ.2.1.2 = n) := by
    intro φ hφ
    constructor
    · intro he; exact (congrArg Prod.fst he).trans hn.symm
    · intro he; rw [hF]; show (third _ _, decide (third _ _ ∈ φ.1)) = _; rw [he, hφ]
  obtain ⟨e, hen⟩ : ∃ e : TrinaryVertex, e ≠ n := by
    by_cases h1 : n = vD
    · exact ⟨vS, by rw [h1]; decide⟩
    · exact ⟨vD, fun h' => h1 h'.symm⟩
  set f := third e n with hfdef
  have hef : e ≠ f := fun h' => (third_spec e n hen).1 h'.symm
  have hthird : third e f = n := third_third_right hen
  let ψ : Flag := (S, ⟨(e, f), hef⟩)
  let ψ' : Flag := sEdge (sFace (sEdge ψ))
  have hψ' : ψ' = (S, ⟨(f, e), fun h' => hef h'.symm⟩) := by
    refine Prod.ext rfl (Subtype.ext (Prod.ext ?_ ?_))
    · show third e (third e f) = f; rw [hthird]
    · show third (third e (third e f)) (third e f) = e
      rw [hthird]
      exact third_third_left hen
  have hsign : flagSign ψ' = -flagSign ψ := by
    show flagSign (sEdge (sFace (sEdge ψ))) = _
    rw [sEdge_negates, sFace_negates, sEdge_negates, neg_neg]
  -- every flag at `S` crossing `F` is `ψ` or `ψ'`
  have only : ∀ φ : Flag, φ.1 = S → flagFace (sEdge φ) = F → φ = ψ ∨ φ = ψ' := by
    intro φ hφ hcr
    have ht := (crosses φ hφ).mp hcr
    have hs := third_spec _ _ φ.2.2
    have ha : φ.2.1.1 ≠ n := fun h' => hs.1 (ht.trans h'.symm)
    have hb : φ.2.1.2 ≠ n := fun h' => hs.2.1 (ht.trans h'.symm)
    have hcases : ∀ w : TrinaryVertex, w ≠ n → w = e ∨ w = f := by
      intro w hw
      by_cases hwe : w = e
      · exact Or.inl hwe
      · exact Or.inr ((third_spec e n hen).2.2 w hwe hw)
    rw [hψ']
    rcases hcases _ ha with h1 | h1 <;> rcases hcases _ hb with h2 | h2
    · exact absurd (h1.trans h2.symm) φ.2.2
    · left; exact Prod.ext hφ (Subtype.ext (Prod.ext h1 h2))
    · right; exact Prod.ext hφ (Subtype.ext (Prod.ext h1 h2))
    · exact absurd (h1.trans h2.symm) φ.2.2
  have hψc : flagFace (sEdge ψ) = F := (crosses ψ rfl).mpr hthird
  have hψ'c : flagFace (sEdge ψ') = F := by
    rw [hψ']; exact (crosses _ rfl).mpr (by show third f e = n; rw [third_comm' hef.symm, hthird])
  rcases flagSign_two_values ψ with hp | hp
  · refine ⟨ψ, ⟨rfl, hp, hψc⟩, ?_⟩
    rintro φ ⟨hφ, hpos, hcr⟩
    rcases only φ hφ hcr with rfl | rfl
    · rfl
    · exfalso; apply refSign_ne_neg
      have : flagSign ψ' = refSign := hpos
      rw [hsign, hp] at this
      exact this.symm
  · refine ⟨ψ', ⟨rfl, (by show flagSign ψ' = refSign; rw [hsign, hp, neg_neg]), hψ'c⟩, ?_⟩
    rintro φ ⟨hφ, hpos, hcr⟩
    rcases only φ hφ hcr with rfl | rfl
    · exfalso; apply refSign_ne_neg
      have : flagSign ψ = refSign := hpos
      rw [hp] at this
      exact this.symm
    · rfl

/-- **F — at every corner each face is crossed by one positive flag, counted.** -/
theorem crossed_once_count (S : Sub) (F : Face) (h : onFace F S = true) :
    (Finset.univ.filter (fun φ : Flag => φ.1 = S ∧ Positive φ ∧ flagFace (sEdge φ) = F)).card = 1 := by
  obtain ⟨φ, hφ, huniq⟩ := each_face_crossed_once_at_its_corner S F h
  rw [Finset.card_eq_one]
  refine ⟨φ, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ⟩,
    fun ψ hψ => huniq ψ (Finset.mem_filter.mp hψ).2⟩⟩

/-- **F — CROSSED FROM BOTH SIDES.** A positive flag crossing a glued face arrives, through the gluing,
at a positive flag on the other side; the positive flag there crossing back is the exchange of faces after
the exchange of legs, and it crosses the face across. -/
theorem crossed_from_both_sides (G : MeshGluing M) (q : M × Flag) (hq : Positive q.2)
    (hz : G.glue (crossTok q) ≠ crossTok q) :
    Positive (glueFlag G (q.1, sEdge q.2)).2 ∧
    Positive (sEdge (sFace (glueFlag G (q.1, sEdge q.2)).2)) ∧
    crossTok ((glueFlag G (q.1, sEdge q.2)).1, sEdge (sFace (glueFlag G (q.1, sEdge q.2)).2)) =
      G.glue (crossTok q) := by
  have hz' : G.glue (q.1, flagFace (sEdge q.2)) ≠ (q.1, flagFace (sEdge q.2)) := hz
  have hpos : flagSign (glueFlag G (q.1, sEdge q.2)).2 = refSign := by
    rw [glueFlag_negates G q.1 (sEdge q.2) hz', sEdge_negates, neg_neg]; exact hq
  refine ⟨hpos, ?_, ?_⟩
  · show flagSign _ = refSign
    rw [sEdge_negates, sFace_negates, neg_neg, hpos]
  · have hface := glueFlag_face G (q.1, sEdge q.2) hz'
    show ((glueFlag G (q.1, sEdge q.2)).1,
      flagFace (sEdge (sEdge (sFace (glueFlag G (q.1, sEdge q.2)).2)))) = _
    rw [sEdge_involutive, (sFace_face _).1]
    exact hface

/-- **F — THE TWO CROSSINGS OF A GLUED FACE CANCEL.** -/
theorem the_two_crossings_cancel (G : LiftedGluing M) (q : M × Flag)
    (hz : G.glue (crossTok q) ≠ crossTok q) :
    comp (val G (G.glue (crossTok q))) (val G (crossTok q)) = mk 1 0 0 0 :=
  backtrack G _ hz

/-! ## §4 — the gauge -/

theorem neg_mem : ∀ x ∈ levelElements, -x ∈ levelElements := by decide

theorem act_neg : ∀ x ∈ levelElements, ∀ S : Sub, act (-x) S = act x S := by decide +kernel

theorem inv_neg : ∀ x ∈ levelElements, inv (-x) = -inv x := by decide

theorem comp_neg_left : ∀ x ∈ levelElements, ∀ y ∈ levelElements, comp (-x) y = -comp x y := by
  decide +kernel

theorem comp_neg_right : ∀ x ∈ levelElements, ∀ y ∈ levelElements, comp x (-y) = -comp x y := by
  decide +kernel

/-- **Regauging**: flipping the sign of the frames of the glued pairs `s` marks. -/
def regauge (G : LiftedGluing M) (s : M × Face → Bool) (hs : ∀ z, s (G.glue z) = s z) :
    LiftedGluing M where
  glue := G.glue
  involutive := G.involutive
  frame z := if s z then -G.frame z else G.frame z
  frame_mem z := by split_ifs; exact neg_mem _ (G.frame_mem z); exact G.frame_mem z
  carries := by
    intro z hz S hS
    have h := G.carries z hz S hS
    split_ifs <;> simp only [cmap, act_neg _ (G.frame_mem z)] at h ⊢ <;> exact h
  back := by
    intro z hz S hS
    have h := G.back z hz S hS
    rw [hs z]
    split_ifs <;> simp only [cmap, act_neg _ (G.frame_mem _)] at h ⊢ <;> exact h
  reverse := by
    intro z hz
    have h := G.reverse z hz
    rw [hs z]
    split_ifs
    · rw [h, inv_neg _ (G.frame_mem z)]
    · exact h

/-- **F — regauging flips exactly the crossing values of the marked pairs.** -/
theorem val_regauge (G : LiftedGluing M) (s : M × Face → Bool) (hs : ∀ z, s (G.glue z) = s z)
    (z : M × Face) : val (regauge G s hs) z = if s z then -val G z else val G z := by
  unfold val regauge
  simp only
  split_ifs
  · exact comp_neg_left _ (G.frame_mem z) _ (sx_mem z.2)
  · rfl

theorem composite_mem (l : List HH) (hl : ∀ x ∈ l, x ∈ levelElements) : composite l ∈ levelElements :=
  RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce.composite_mem l hl

/-- **F — a product of crossings changes by the parity of the flipped occurrences.** -/
theorem composite_regauge (G : LiftedGluing M) (s : M × Face → Bool) (hs : ∀ z, s (G.glue z) = s z)
    (w : List (M × Face)) :
    composite (w.map (val (regauge G s hs))) =
      if Even (w.countP (fun z => s z)) then composite (w.map (val G))
      else -composite (w.map (val G)) := by
  induction w with
  | nil => simp [composite]
  | cons z w ih =>
      have hm : composite (w.map (val G)) ∈ levelElements :=
        composite_mem _ (fun x hx => by
          obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact val_mem G y)
      show comp (val (regauge G s hs) z) (composite (w.map (val (regauge G s hs)))) =
        if Even ((z :: w).countP (fun z => s z)) then comp (val G z) (composite (w.map (val G)))
        else -comp (val G z) (composite (w.map (val G)))
      rw [ih, val_regauge, List.countP_cons]
      have hv := val_mem G z
      cases hsz : s z <;> by_cases he : Even (w.countP (fun z => s z)) <;>
        simp only [he, if_true, if_false, ite_true, ite_false, Bool.false_eq_true, add_zero,
          Nat.even_add_one, not_true, not_false_eq_true, comp_neg_right _ hv _ hm,
          comp_neg_left _ (neg_mem _ hv), comp_neg_left _ hv _ (neg_mem _ hm), neg_neg,
          comp_neg_left _ hv _ hm]

/-- **F — GAUGE INDEPENDENCE.** A product of crossings in which the flipped pairs occur an even number of
times is unchanged by the flip. -/
theorem gauge_independence (G : LiftedGluing M) (s : M × Face → Bool) (hs : ∀ z, s (G.glue z) = s z)
    (w : List (M × Face)) (he : Even (w.countP (fun z => s z))) :
    composite (w.map (val (regauge G s hs))) = composite (w.map (val G)) := by
  rw [composite_regauge, if_pos he]

/-! ## §5 — capstone -/

/-- **F (capstone) — the gluing reads back through the conjugate.**

(i) Reading back through the conjugate undoes a correspondence; with crossings lifted by their faces' own
sides, crossing a glued face and crossing straight back compose to the real unit.
(ii) A flag's reading is the reference's or its negative; the exchanges and the gluing negate it, and the
passage keeps it.
(iii) At every corner each face is crossed by exactly one positive flag; across a glued face the positive
crossing from one side meets the positive crossing back from the other, and their values cancel.
(iv) Flipping glued pairs' signs changes a product of crossings by the parity of the flipped occurrences,
so a product in which they occur an even number of times is unchanged. -/
theorem the_gluing_reads_back_through_the_conjugate :
    (∀ (N : Type) [Fintype N] [DecidableEq N] (G : LiftedGluing N) (z : N × Face), G.glue z ≠ z →
      comp (val G (G.glue z)) (val G z) = mk 1 0 0 0) ∧
    (∀ φ : Flag, flagSign (sEdge φ) = -flagSign φ ∧ flagSign (sFace φ) = -flagSign φ) ∧
    (∀ (N : Type) [Fintype N] [DecidableEq N] (G : MeshGluing N) (c : N) (φ : Flag),
      G.glue (c, flagFace φ) ≠ (c, flagFace φ) → flagSign (glueFlag G (c, φ)).2 = -flagSign φ) ∧
    (∀ (S : Sub) (F : Face), onFace F S = true →
      ∃! φ : Flag, φ.1 = S ∧ Positive φ ∧ flagFace (sEdge φ) = F) ∧
    (∀ (N : Type) [Fintype N] [DecidableEq N] (G : LiftedGluing N) (s : N × Face → Bool)
      (hs : ∀ z, s (G.glue z) = s z) (w : List (N × Face)), Even (w.countP (fun z => s z)) →
      composite (w.map (val (regauge G s hs))) = composite (w.map (val G))) :=
  ⟨fun N _ _ G z hz => backtrack G z hz, fun φ => ⟨sEdge_negates φ, sFace_negates φ⟩,
   fun N _ _ G c φ hz => glueFlag_negates G c φ hz, each_face_crossed_once_at_its_corner,
   fun N _ _ G s hs w he => gauge_independence G s hs w he⟩

/-! ## Axiom footprint -/

#print axioms reading_back_undoes_it
#print axioms backtrack
#print axioms liftedRegularFlag_eq
#print axioms flagSign_two_values
#print axioms sEdge_negates
#print axioms mirrored_turn_negates
#print axioms glueFlag_negates
#print axioms pass_keeps_the_reading
#print axioms each_face_crossed_once_at_its_corner
#print axioms crossed_from_both_sides
#print axioms the_two_crossings_cancel
#print axioms composite_regauge
#print axioms gauge_independence
#print axioms the_gluing_reads_back_through_the_conjugate

end RET.Convergence.TheGluingReadsBackThroughTheConjugate
