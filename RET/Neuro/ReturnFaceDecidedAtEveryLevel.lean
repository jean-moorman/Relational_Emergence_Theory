/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.ReturnFaceDecidedAtEveryLevel — the one question run at every exchange the tree
  carries: three answers, and the answer is fixed by whether the weld is empty, a singleton, or
  larger

`ReturnFaceIsTheSymmetrization` proves that an involution admits a return face exactly when its weld
is inhabited, and settles two instances oppositely. Every exchange in this tree can be put to the
same question, and each one answers. The answers are not uniform, and the pattern is the point.

**One lemma does all the uniqueness.** A return face lands in its own weld
(`returnFace_maps_into_weld`), so if the weld has exactly one element every return face is the
constant map onto it (`singleton_weld_forces_uniqueness`). `ReturnFaceIsTheSymmetrization` declines
to claim uniqueness in general — the retraction direction is free — and this says precisely when it
is not free: when there is nowhere else to retract to.

**The level exchange.** `WeldSetIsTheFixedLocus.radialSwap D = base − D` has a single fixed point on
the open axis (`open_axis_sees_only_one`), so it has a return face and that face is unique. And it is
the symmetrization, which that module computes to be **constant**
(`symmetrisation_is_constant`). That module reads the constancy negatively — *"the collapse alone is
constant, hence locates nothing"* — and both readings hold: a retraction onto a one-point weld has
nothing to distinguish, and that is exactly what makes it the return face rather than a defect of it
(`the_level_return_face_is_the_symmetrization`).

**The presentation exchange has none.** `PerspectiveGroupIsKlein.halfTurn D = D + base/2` fixes
nothing at all, so it admits no return face (`the_presentation_exchange_has_no_return_face`) — the
same negative answer the closure cycle gives, on a different object.

**Which discriminates the two Klein groups.** The closure cycle's three half-turns are *all*
fixed-point-free, so none of them has a return face. Of the perspective group's three, one is
fixed-point-free and two have unique return faces
(`the_two_klein_groups_have_different_return_structure`). Two group actions with the same abstract
group and different fixed-point structure are not the same action.

**And the mirror answers differently at different resolutions.** `q ↦ −q` fixes no unit
(`the_mirror_fixes_no_unit`), so no unit-valued return face exists for it
(`no_unit_valued_return_face_for_the_mirror`); while at the resolution of classes it fixes one
(`the_mirror_fixes_a_class`, from `MirrorClassInvolution.mirror_fixes_iff_re_zero`). **Whether the
return exists is not a property of the exchange alone — it is a property of the exchange together
with the resolution it is read at.**

**Two more exchanges have inhabited welds that are not singletons**, so they have return faces and
the uniqueness lemma does not apply: the inverse on the repertoire, whose weld is the two central
units (`the_inverse_weld_is_not_a_singleton`), and the endpoint exchange on a pair, whose weld is the
whole diagonal and for which a return face is exhibited (`midPair_is_a_return_face`,
`the_pair_weld_is_not_a_singleton`).

## The three answers

| exchange | weld | return face |
| --- | --- | --- |
| `halfTurn`, and the closure cycle's three | empty | **none, provably** |
| `radialSwap`, `diagonal` | a singleton | **exists and is unique** |
| the inverse on the repertoire; the endpoint exchange | larger | **exists; uniqueness not forced** |

## What is proved (0-sorry, no `native_decide`)

The uniqueness lemma; the level exchange's singleton weld, its unique return face and that face
being the symmetrization; the presentation exchange's emptiness and absence of a return face; the
diagonal's singleton weld and unique face; the two Klein groups' different return structure; the
mirror's resolution-dependence; the inverse's two-element weld; the endpoint exchange's return face
and non-singleton weld. Six variants are refuted in §8.

No domain term occurs in any statement.
-/

import RET.Neuro.EmissionDualAndTheReturnFace
import RET.Neuro.PerspectiveGroupIsKlein
import RET.Neuro.MirrorClassInvolution
import RET.Neuro.ConnectionIsAPair
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.ReturnFaceDecidedAtEveryLevel

open RET.Convergence.ReturnFaceIsTheSymmetrization
  (IsReturnFace Weld mem_weld_iff returnFace_maps_into_weld no_returnFace_of_fixedPointFree
   weld_nonempty_of_returnFace)
open RET.Neuro.WeldIsCarryNotErasure (base base_eq_three)
open RET.Neuro.WeldSetIsTheFixedLocus
  (radialSwap radialSwap_involutive open_axis_sees_only_one symmetrisation_is_constant
   base_real base_real_pos)
open RET.Neuro.PerspectiveGroupIsKlein
  (halfTurn diagonal diagonal_eq diagonal_involutive diagonal_fixed_is_the_quarter)
open RET.Neuro.BinaryTetrahedralUnits (HQ units one negOne mul conj)
open RET.Neuro.MirrorClassInvolution (classOf mirror_fixes_iff_re_zero fixed_class_size)
open RET.Neuro.PairedSpiralTension (Pair)

/-! ## §1 — the lemma that does all the uniqueness -/

/-- **F — a singleton weld forces the return face.** A return face lands in its own weld; if the
weld has exactly one element there is nowhere else for it to land, so every return face is the
constant map onto that element. This is precisely when the retraction direction —
free in general — is not free. -/
theorem singleton_weld_forces_uniqueness {X : Type*} {σ : X → X} (w : X)
    (hw : ∀ x : X, x ∈ Weld σ ↔ x = w) {C : X → X} (h : IsReturnFace σ C) :
    ∀ x : X, C x = w :=
  fun x => (hw (C x)).mp (returnFace_maps_into_weld h x)

/-- **F — and a constant map onto a singleton weld IS a return face.** The converse direction, so
the singleton case is settled in both directions rather than only bounded. -/
theorem constant_onto_singleton_weld_is_a_return_face {X : Type*} {σ : X → X} (w : X)
    (hw : ∀ x : X, σ x = x ↔ x = w) :
    IsReturnFace σ (fun _ => w) where
  invariant := fun _ => rfl
  idempotent := fun _ => rfl
  weld := fun x => by
    constructor
    · intro h; exact (hw x).mpr h.symm
    · intro h; exact ((hw x).mp h).symm

/-! ## §2 — the level exchange: a singleton weld, and the face is the symmetrization -/

/-- The symmetrization of a real involution. -/
noncomputable def symR (σ : ℝ → ℝ) (x : ℝ) : ℝ := (x + σ x) / 2

/-- **F — the level exchange's weld is exactly one point.** -/
theorem the_level_weld_is_a_singleton :
    ∀ D : ℝ, D ∈ Weld radialSwap ↔ D = ((base : ℕ) : ℝ) / 2 := by
  intro D
  rw [mem_weld_iff]
  exact open_axis_sees_only_one D

/-- **F — so it has a return face**, the constant map onto that point. -/
theorem the_level_return_face :
    IsReturnFace radialSwap (fun _ => ((base : ℕ) : ℝ) / 2) :=
  constant_onto_singleton_weld_is_a_return_face _ open_axis_sees_only_one

/-- **F — and it is UNIQUE.** -/
theorem the_level_return_face_is_unique {C : ℝ → ℝ} (h : IsReturnFace radialSwap C) :
    ∀ D : ℝ, C D = ((base : ℕ) : ℝ) / 2 :=
  singleton_weld_forces_uniqueness _ the_level_weld_is_a_singleton h

/-- **F — and that face IS the symmetrization.** `WeldSetIsTheFixedLocus.symmetrisation_is_constant`
computes `½(D + radialSwap D) = base/2` for every `D`, and that module reads the constancy as the
collapse locating nothing. Both readings hold: a retraction onto a one-point weld has nothing to
distinguish, and having nothing to distinguish is what a retraction onto a one-point weld *is*. -/
theorem the_level_return_face_is_the_symmetrization :
    (∀ D : ℝ, symR radialSwap D = ((base : ℕ) : ℝ) / 2) ∧
    IsReturnFace radialSwap (symR radialSwap) := by
  have hc : ∀ D : ℝ, symR radialSwap D = ((base : ℕ) : ℝ) / 2 := by
    intro D; unfold symR; exact symmetrisation_is_constant D
  refine ⟨hc, ?_⟩
  have : symR radialSwap = fun _ => ((base : ℕ) : ℝ) / 2 := funext hc
  rw [this]
  exact the_level_return_face

/-! ## §3 — the presentation exchange: an empty weld, and no return face -/

/-- **F — the presentation exchange fixes nothing on the axis.** A fixed point would need the
half-period to vanish, and the modulus is positive. -/
theorem the_presentation_exchange_is_fixedPointFree : ∀ D : ℝ, halfTurn D ≠ D := by
  intro D h
  unfold halfTurn at h
  have := base_real_pos
  linarith

/-- **F — so its weld is empty.** -/
theorem the_presentation_weld_is_empty : Weld halfTurn = (∅ : Set ℝ) := by
  ext D
  simp only [Weld, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  exact the_presentation_exchange_is_fixedPointFree D

/-- **F — and it admits NO return face.** The same negative answer the closure cycle gives, on a
different object and for the same reason. -/
theorem the_presentation_exchange_has_no_return_face (C : ℝ → ℝ) :
    ¬ IsReturnFace halfTurn C :=
  no_returnFace_of_fixedPointFree the_presentation_exchange_is_fixedPointFree C

/-! ## §4 — the diagonal: a singleton weld again -/

/-- **F — the diagonal's weld is one point, the quarter.** -/
theorem the_diagonal_weld_is_a_singleton :
    ∀ D : ℝ, D ∈ Weld diagonal ↔ D = 3 * ((base : ℕ) : ℝ) / 4 := by
  intro D
  rw [mem_weld_iff]
  exact diagonal_fixed_is_the_quarter D

/-- **F — so it has a unique return face too.** -/
theorem the_diagonal_return_face :
    IsReturnFace diagonal (fun _ => 3 * ((base : ℕ) : ℝ) / 4) :=
  constant_onto_singleton_weld_is_a_return_face _ diagonal_fixed_is_the_quarter

theorem the_diagonal_return_face_is_unique {C : ℝ → ℝ} (h : IsReturnFace diagonal C) :
    ∀ D : ℝ, C D = 3 * ((base : ℕ) : ℝ) / 4 :=
  singleton_weld_forces_uniqueness _ the_diagonal_weld_is_a_singleton h

/-! ## §5 — the two Klein groups have different return structure -/

open RET.Convergence.JitterbugHalfSystolePassage (Corner flexOp dualOp twistOp)

/-- **F — THE DISCRIMINATOR.** The closure cycle's three half-turns are all fixed-point-free, so
none of them admits a return face. Of the perspective group's three exchanges, one is
fixed-point-free and two have return faces. Two actions of the same abstract group with different
fixed-point structure are not the same action — which is a second discriminator, independent of
which register each half-turn moves. -/
theorem the_two_klein_groups_have_different_return_structure :
    ((∀ C : Corner → Corner, ¬ IsReturnFace flexOp C) ∧
     (∀ C : Corner → Corner, ¬ IsReturnFace dualOp C) ∧
     (∀ C : Corner → Corner, ¬ IsReturnFace twistOp C)) ∧
    ((∀ C : ℝ → ℝ, ¬ IsReturnFace halfTurn C) ∧
     IsReturnFace radialSwap (fun _ => ((base : ℕ) : ℝ) / 2) ∧
     IsReturnFace diagonal (fun _ => 3 * ((base : ℕ) : ℝ) / 4)) :=
  ⟨⟨fun C => (RET.Convergence.ReturnFaceIsTheSymmetrization.no_half_turn_of_the_cycle_has_a_returnFace C).1,
    fun C => (RET.Convergence.ReturnFaceIsTheSymmetrization.no_half_turn_of_the_cycle_has_a_returnFace C).2.1,
    fun C => (RET.Convergence.ReturnFaceIsTheSymmetrization.no_half_turn_of_the_cycle_has_a_returnFace C).2.2⟩,
   ⟨the_presentation_exchange_has_no_return_face, the_level_return_face, the_diagonal_return_face⟩⟩

/-! ## §6 — the mirror: the answer depends on the RESOLUTION -/

/-- **F — the mirror fixes no unit of the repertoire.** `−q = q` has no solution among the
twenty-four. -/
theorem the_mirror_fixes_no_unit : ∀ x ∈ units, mul negOne x ≠ x := by decide

/-- **F — so no return face of the mirror takes values in the repertoire.** A return face lands in
its own weld, and the weld meets the repertoire nowhere. Since the repertoire is what a modulation
ranges over, this is the relevant statement: **the mirror cannot weld at element resolution.** -/
theorem no_unit_valued_return_face_for_the_mirror (C : HQ → HQ)
    (hC : ∀ x : HQ, C x ∈ units) (h : IsReturnFace (mul negOne) C) : False := by
  have hw : C one ∈ Weld (mul negOne) := returnFace_maps_into_weld h one
  rw [mem_weld_iff] at hw
  exact the_mirror_fixes_no_unit (C one) (hC one) hw

/-- **F — but at the resolution of classes the mirror DOES fix one.** Every vanishing-real-part unit
has `classOf (−q) = classOf q`, and there are six such units. So the same involution has an empty
weld at element resolution and an inhabited one at class resolution. -/
theorem the_mirror_fixes_a_class : ∃ x ∈ units, classOf (mul negOne x) = classOf x := by
  refine ⟨⟨0, 2, 0, 0⟩, by decide, ?_⟩
  exact (mirror_fixes_iff_re_zero ⟨0, 2, 0, 0⟩ (by decide)).mpr rfl

/-- **F (assembled) — THE RESOLUTION-DEPENDENCE.** Whether an exchange admits a return face is not
a property of the exchange alone: it is a property of the exchange together with the resolution at
which it is read. The mirror answers no at elements and yes at classes. -/
theorem the_return_depends_on_the_resolution :
    (∀ x ∈ units, mul negOne x ≠ x) ∧
    (∃ x ∈ units, classOf (mul negOne x) = classOf x) ∧
    (units.filter (fun x => decide (x.a = 0))).length = 6 :=
  ⟨the_mirror_fixes_no_unit, the_mirror_fixes_a_class, fixed_class_size⟩

/-! ## §7 — two exchanges whose welds are inhabited but not singletons -/

/-- **F — the inverse fixes exactly the two central units.** -/
theorem the_inverse_fixes_exactly_the_centre :
    ∀ x ∈ units, (conj x = x ↔ (x = one ∨ x = negOne)) := by decide

/-- **F — so its weld is inhabited and is NOT a singleton**, and the uniqueness lemma's hypothesis
fails: there are two places a return face could land. -/
theorem the_inverse_weld_is_not_a_singleton :
    conj one = one ∧ conj negOne = negOne ∧ one ≠ negOne := by
  refine ⟨by decide, by decide, by decide⟩

/-- The endpoint exchange of a pair. -/
def swapEnds (P : Pair) : Pair := ⟨P.lo, P.hi⟩

theorem swapEnds_involutive (P : Pair) : swapEnds (swapEnds P) = P := rfl

/-- **F — its weld is exactly the diagonal.** -/
theorem the_pair_weld_is_the_diagonal (P : Pair) : P ∈ Weld swapEnds ↔ P.hi = P.lo := by
  rw [mem_weld_iff]
  cases P with
  | mk hi lo =>
    unfold swapEnds
    simp only [Pair.mk.injEq]
    exact ⟨fun h => h.2, fun h => ⟨h.symm, h⟩⟩

/-- The midpoint retraction of a pair. -/
noncomputable def midPair (P : Pair) : Pair :=
  ⟨(P.hi + P.lo) / 2, (P.hi + P.lo) / 2⟩

/-- **F — it is a return face of the endpoint exchange.** All three clauses, and none of them needs
the weld to be small. -/
theorem midPair_is_a_return_face : IsReturnFace swapEnds midPair where
  invariant := fun P => by
    cases P with
    | mk hi lo =>
      unfold midPair swapEnds
      simp only [Pair.mk.injEq]
      constructor <;> ring
  idempotent := fun P => by
    cases P with
    | mk hi lo =>
      unfold midPair
      simp only [Pair.mk.injEq]
      constructor <;> ring
  weld := fun P => by
    cases P with
    | mk hi lo =>
      unfold midPair swapEnds
      simp only [Pair.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        have hd : hi = lo := by linear_combination h2 - h1
        exact ⟨hd.symm, hd⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by linear_combination -h2 / 2, by linear_combination h2 / 2⟩

/-- **F — and its weld is inhabited and not a singleton**, so uniqueness is not forced here. -/
theorem the_pair_weld_is_not_a_singleton :
    (⟨0, 0⟩ : Pair) ∈ Weld swapEnds ∧ (⟨1, 1⟩ : Pair) ∈ Weld swapEnds ∧
    (⟨0, 0⟩ : Pair) ≠ (⟨1, 1⟩ : Pair) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [the_pair_weld_is_the_diagonal]
  · rw [the_pair_weld_is_the_diagonal]
  · intro h
    have h0 : (0 : ℂ) = 1 := congrArg Pair.hi h
    exact absurd h0 (by norm_num)

/-! ## §8 — the false variants, REFUTED -/

/-- **F — the level exchange's weld is not empty**, so its positive answer is not the cycle's. -/
theorem refutes_empty_level_weld : ¬ (Weld radialSwap = (∅ : Set ℝ)) := by
  intro h
  have hm : ((base : ℕ) : ℝ) / 2 ∈ Weld radialSwap :=
    (the_level_weld_is_a_singleton _).mpr rfl
  rw [h] at hm
  exact hm

/-- **F — the presentation exchange's weld is not inhabited**, so its negative answer is not the
level exchange's. The two sit on opposite sides of the one question. -/
theorem refutes_inhabited_presentation_weld : ¬ (∃ D : ℝ, D ∈ Weld halfTurn) := by
  rintro ⟨D, hD⟩
  rw [the_presentation_weld_is_empty] at hD
  exact hD

/-- **F — the level exchange's return face is not the identity.** An identity fixes everything and
the weld is one point, so the retraction genuinely identifies. -/
theorem refutes_level_return_face_is_the_identity :
    ¬ IsReturnFace radialSwap (id : ℝ → ℝ) := by
  intro h
  have := (h.weld 0).mp rfl
  rw [open_axis_sees_only_one] at this
  have hb := base_real
  rw [hb] at this
  norm_num at this

/-- **F — a constant retraction onto a point OFF the weld is not a return face.** So the image is
forced by the weld and is not a free choice. -/
theorem refutes_retraction_off_the_weld :
    ¬ IsReturnFace radialSwap (fun _ => (0 : ℝ)) := by
  intro h
  have := (h.weld 0).mp rfl
  rw [open_axis_sees_only_one] at this
  have hb := base_real
  rw [hb] at this
  norm_num at this

/-- **F — the mirror does fix something at class resolution**, so the element-level negative is a
statement about the resolution and not about the exchange being trivial. -/
theorem refutes_mirror_fixes_nothing_at_any_resolution :
    ¬ (∀ x ∈ units, classOf (mul negOne x) ≠ classOf x) := by
  intro h
  obtain ⟨x, hx, hfix⟩ := the_mirror_fixes_a_class
  exact h x hx hfix

/-- **F — the endpoint exchange's weld is not a singleton**, so the uniqueness lemma genuinely does
not apply there and the three-way split is real. -/
theorem refutes_pair_weld_is_a_singleton :
    ¬ (∃ w : Pair, ∀ P : Pair, P ∈ Weld swapEnds ↔ P = w) := by
  rintro ⟨w, hw⟩
  obtain ⟨h0, h1, hne⟩ := the_pair_weld_is_not_a_singleton
  exact hne (((hw _).mp h0).trans ((hw _).mp h1).symm)

/-! ## §9 — capstone -/

/-- **F (capstone) — the return face, decided at every exchange the tree carries.**

(i) A return face lands in its own weld, so a singleton weld forces it to be the constant map onto
that point — which is exactly when the retraction direction, free in general, is not free; and the
constant map onto a singleton weld is a return face, so that case is settled both ways.
(ii) The level exchange has a one-point weld: a unique return face, and it is the symmetrization,
whose constancy the source module reads as locating nothing. Both readings hold.
(iii) The presentation exchange fixes nothing and admits no return face — the closure cycle's answer
on a different object.
(iv) So the two Klein groups differ in return structure: three of three empty against one of three.
Same abstract group, different action.
(v) The mirror has an empty weld at element resolution and an inhabited one at class resolution, so
the answer belongs to the exchange *together with* its resolution.
(vi) Two further exchanges have inhabited welds that are not singletons — the inverse, fixed exactly
on the centre, and the endpoint exchange, whose weld is the diagonal and for which a return face is
exhibited. There uniqueness is not forced, and the three-way split empty / singleton / larger is
exhibited in all three cells. -/
theorem return_face_decided_at_every_level :
    (∀ {X : Type} {σ : X → X} (w : X), (∀ x : X, x ∈ Weld σ ↔ x = w) →
      ∀ {C : X → X}, IsReturnFace σ C → ∀ x : X, C x = w) ∧
    (∀ D : ℝ, D ∈ Weld radialSwap ↔ D = ((base : ℕ) : ℝ) / 2) ∧
    IsReturnFace radialSwap (symR radialSwap) ∧
    (∀ D : ℝ, symR radialSwap D = ((base : ℕ) : ℝ) / 2) ∧
    (Weld halfTurn = (∅ : Set ℝ)) ∧
    (∀ C : ℝ → ℝ, ¬ IsReturnFace halfTurn C) ∧
    (∀ D : ℝ, D ∈ Weld diagonal ↔ D = 3 * ((base : ℕ) : ℝ) / 4) ∧
    (∀ x ∈ units, mul negOne x ≠ x) ∧
    (∃ x ∈ units, classOf (mul negOne x) = classOf x) ∧
    (∀ x ∈ units, (conj x = x ↔ (x = one ∨ x = negOne))) ∧
    IsReturnFace swapEnds midPair ∧
    ((⟨0, 0⟩ : Pair) ∈ Weld swapEnds ∧ (⟨1, 1⟩ : Pair) ∈ Weld swapEnds) :=
  ⟨fun {X} {σ} w hw {C} h x => singleton_weld_forces_uniqueness w hw h x,
   the_level_weld_is_a_singleton,
   the_level_return_face_is_the_symmetrization.2,
   the_level_return_face_is_the_symmetrization.1,
   the_presentation_weld_is_empty,
   the_presentation_exchange_has_no_return_face,
   the_diagonal_weld_is_a_singleton,
   the_mirror_fixes_no_unit,
   the_mirror_fixes_a_class,
   the_inverse_fixes_exactly_the_centre,
   midPair_is_a_return_face,
   ⟨the_pair_weld_is_not_a_singleton.1, the_pair_weld_is_not_a_singleton.2.1⟩⟩

/-! ## Axiom footprint -/

#print axioms singleton_weld_forces_uniqueness
#print axioms constant_onto_singleton_weld_is_a_return_face
#print axioms the_level_weld_is_a_singleton
#print axioms the_level_return_face
#print axioms the_level_return_face_is_unique
#print axioms the_level_return_face_is_the_symmetrization
#print axioms the_presentation_exchange_is_fixedPointFree
#print axioms the_presentation_weld_is_empty
#print axioms the_presentation_exchange_has_no_return_face
#print axioms the_diagonal_weld_is_a_singleton
#print axioms the_diagonal_return_face
#print axioms the_diagonal_return_face_is_unique
#print axioms the_two_klein_groups_have_different_return_structure
#print axioms the_mirror_fixes_no_unit
#print axioms no_unit_valued_return_face_for_the_mirror
#print axioms the_mirror_fixes_a_class
#print axioms the_return_depends_on_the_resolution
#print axioms the_inverse_fixes_exactly_the_centre
#print axioms the_inverse_weld_is_not_a_singleton
#print axioms swapEnds_involutive
#print axioms the_pair_weld_is_the_diagonal
#print axioms midPair_is_a_return_face
#print axioms the_pair_weld_is_not_a_singleton
#print axioms refutes_empty_level_weld
#print axioms refutes_inhabited_presentation_weld
#print axioms refutes_level_return_face_is_the_identity
#print axioms refutes_retraction_off_the_weld
#print axioms refutes_mirror_fixes_nothing_at_any_resolution
#print axioms refutes_pair_weld_is_a_singleton
#print axioms return_face_decided_at_every_level

end RET.Neuro.ReturnFaceDecidedAtEveryLevel
