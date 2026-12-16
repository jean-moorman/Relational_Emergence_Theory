/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo — at an interior vertex, the positive
  flags carry three closures: the turn at a corner, the crossing back across a glued face, and the
  passage; the crossing back is the turn after the passage; the turn's orbits have three flags, the
  crossing back's two; together the turn and the crossing back connect the vertex's flags; so the
  turn's orbits less the crossing back's, plus the passage's, are at most two

## §1 — counting by orbit size

Two relations relating the same pairs have the same number of parts (`parts_congr`), so a permutation
and its inverse have the same number of orbits (`cyc_inv`). If every part of an equivalence has `k`
points, the carrier has `k` times as many points as parts (`card_eq_mul_parts`). A permutation whose
cube is the identity and which moves every point has orbits of three (`part_of_three`); one whose
square is the identity and which moves every point, orbits of two (`part_of_two`).

## §2 — the vertex and its flags

A corner of a cell steps across each of its glued faces to the corresponding corner of the cell across
(`CornerStep`); the corners reached this way from a corner are one **vertex** (`SameVertex`). A vertex is
**interior** when every face of each of its corners is glued (`Interior`). Its **flags** are the flags of
positive reading at its corners (`StarFlag`).

## §3 — the three closures

* **The turn at a corner** (`rho`): exchange the leg within the face, then the face about the leg. It keeps
  the corner (`rhoF_corner`) and the reading (`rhoF_positive`), and carries leg and face vertex `(e, f)` to
  `(third e f, e)` (`rhoF_pair`). So its cube is the identity, the three vertices rotating through leg and
  face vertex (`rhoF_cube`), and it moves every flag (`rhoF_ne`). Every corner has a positive flag
  (`positive_at`), and the positive flags at one corner are one orbit of the turn
  (`the_positive_flags_at_a_corner`): by the third's laws the six flags at a corner are its six (leg, face
  vertex) pairs; three are the turn's orbit and the other three are one exchange of the face, one of the leg,
  or three exchanges away, so they read negatively.
* **The passage** (`passS`): exchange the face, then cross it through the gluing. At an interior vertex it
  keeps the reading and the vertex.
* **The crossing back** (`sigma`): the turn after the passage. It is the flag of positive reading that
  crosses the same glued face from the other side (`crossed_from_both_sides`); its square is the identity
  (`sigma_sigma`) and it moves every flag (`sigma_ne`).

The turn and the crossing back connect the vertex's flags (`connected`): within a corner by the turn, and
across each glued face by the crossing back.

## §4 — the count

With `N` the vertex's flags, `C` the turn's orbits, `F` the crossing back's and `E` the passage's:
`N = 3C`, `N = 2F`, and `C − F + E ≤ 2` (`the_star_count`), from
`TheExchangesThatConnectMustReturn.three_closures_bound` applied to the inverse turn and the crossing
back, whose composite is the passage.

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheGluingReadsBackThroughTheConjugate
import RET.Convergence.TheExchangesThatConnectMustReturn
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo

open Equiv Equiv.Perm
open RET.Convergence.ElementaryOperationsAreTheTrinarySubsets (TrinaryVertex)
open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves (Sub Face onFace)
open RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels (vD)
open RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary
  (Flag sEdge sFace sEdgeM flagFace cmap MeshGluing glueFlag glueFlag_of_ne glueFlag_involutive
   glueFlag_sFace the_leg_lies_in_its_face sEdge_involutive sFace_involutive third third_spec
   third_third_left third_third_right third_comm')
open RET.Convergence.TheGluingReadsBackThroughTheConjugate
  (Positive flagSign refSign sEdge_negates sFace_negates glueFlag_negates pass_keeps_the_reading
   crossTok crossed_from_both_sides each_face_crossed_once_at_its_corner flagSign_two_values
   refSign_ne_neg)
open RET.Convergence.TheExchangesThatConnectMustReturn
  (part parts cyc mem_part part_eq_iff sameCycle_equivalence sameCycle_of_pow pow_succ_apply
   three_closures_bound)

/-! ## §1 — counting by orbit size -/

section counting

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **F — relations relating the same pairs have the same number of parts.** -/
theorem parts_congr {r r' : X → X → Prop} {i : DecidableRel r} {i' : DecidableRel r'}
    (h : ∀ x y, r x y ↔ r' x y) : @parts X _ _ r i = @parts X _ _ r' i' := by
  unfold parts
  have : part r = part r' := by
    funext x; ext y; rw [mem_part, mem_part, h]
  rw [this]

/-- **F — a permutation and its inverse have the same number of orbits.** -/
theorem cyc_inv (f : Perm X) : cyc f⁻¹ = cyc f := by
  unfold cyc; exact parts_congr (fun x y => sameCycle_inv)

/-- **F — if every part has `k` points, the carrier has `k` times as many points as parts.** -/
theorem card_eq_mul_parts {r : X → X → Prop} [DecidableRel r] (hr : Equivalence r) (k : ℕ)
    (hk : ∀ x, (part r x).card = k) : Fintype.card X = k * parts r := by
  have hU : (Finset.univ.image (part r)).biUnion id = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    rw [Finset.mem_biUnion]
    exact ⟨part r x, Finset.mem_image_of_mem _ (Finset.mem_univ x), mem_part.mpr (hr.refl x)⟩
  have hd : ((Finset.univ.image (part r) : Finset (Finset X)) : Set (Finset X)).PairwiseDisjoint id := by
    intro P hP Q hQ hPQ
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hQ
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro w hw hw'
    exact hPQ ((part_eq_iff hr y z).mpr (hr.trans (mem_part.mp hw) (hr.symm (mem_part.mp hw'))))
  rw [← Finset.card_univ, ← hU, Finset.card_biUnion hd, parts,
    Finset.sum_congr rfl (g := fun _ => k) (fun P hP => show (id P).card = k from by
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hP; exact hk y),
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- **F — a permutation whose cube is the identity and which moves every point has orbits of three.** -/
theorem part_of_three (f : Perm X) (h3 : ∀ x, f (f (f x)) = x) (h1 : ∀ x, f x ≠ x) (x : X) :
    (part (SameCycle f) x).card = 3 := by
  have hmem : ∀ n : ℕ, (f ^ n) x = x ∨ (f ^ n) x = f x ∨ (f ^ n) x = f (f x) := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
        rw [pow_succ_apply]
        rcases ih with h | h | h <;> rw [h]
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl (h3 x)
  have hpart : part (SameCycle f) x = {x, f x, f (f x)} := by
    ext y
    rw [mem_part]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
      rcases hmem n with h | h | h <;> rw [h] <;> simp
    · rintro (rfl | rfl | rfl)
      · exact SameCycle.refl _ _
      · exact sameCycle_of_pow 1 (by rw [pow_one])
      · exact sameCycle_of_pow 2 (by rw [pow_two, Perm.mul_apply])
  have a1 : x ≠ f x := fun h => h1 x h.symm
  have a2 : x ≠ f (f x) := fun h => h1 x (by
    have := congrArg f h
    rw [h3] at this
    exact this)
  have a3 : f x ≠ f (f x) := fun h => a1 (f.injective h)
  rw [hpart]
  exact Finset.card_eq_three.mpr ⟨x, f x, f (f x), a1, a2, a3, rfl⟩

/-- **F — a permutation whose square is the identity and which moves every point has orbits of two.** -/
theorem part_of_two (f : Perm X) (h2 : ∀ x, f (f x) = x) (h1 : ∀ x, f x ≠ x) (x : X) :
    (part (SameCycle f) x).card = 2 := by
  have hmem : ∀ n : ℕ, (f ^ n) x = x ∨ (f ^ n) x = f x := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
        rw [pow_succ_apply]
        rcases ih with h | h <;> rw [h]
        · exact Or.inr rfl
        · exact Or.inl (h2 x)
  have hpart : part (SameCycle f) x = {x, f x} := by
    ext y
    rw [mem_part]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
      rcases hmem n with h | h <;> rw [h] <;> simp
    · rintro (rfl | rfl)
      · exact SameCycle.refl _ _
      · exact sameCycle_of_pow 1 (by rw [pow_one])
  rw [hpart]
  exact Finset.card_eq_two.mpr ⟨x, f x, fun h => h1 x h.symm, rfl⟩

end counting

/-! ## §2 — the vertex and its flags -/

variable {M : Type} [Fintype M] [DecidableEq M] (G : MeshGluing M)

/-- A corner **steps** across one of its glued faces to the corresponding corner of the cell across. -/
def CornerStep (K K' : M × Sub) : Prop :=
  ∃ F : Face, onFace F K.2 = true ∧ G.glue (K.1, F) ≠ (K.1, F) ∧
    K' = ((G.glue (K.1, F)).1, cmap (G.frame (K.1, F)) K.2)

/-- Two corners are at the **same vertex** when steps across glued faces reach one from the other. -/
def SameVertex : M × Sub → M × Sub → Prop := Relation.EqvGen (CornerStep G)

/-- A vertex is **interior** when every face of each of its corners is glued. -/
def Interior (v : M × Sub) : Prop :=
  ∀ K, SameVertex G v K → ∀ F : Face, onFace F K.2 = true → G.glue (K.1, F) ≠ (K.1, F)

/-- The vertex's **flags**: the flags of positive reading at its corners. -/
def StarFlag (v : M × Sub) : Type := {p : M × Flag // Positive p.2 ∧ SameVertex G v (p.1, p.2.1)}

noncomputable instance (v : M × Sub) : Fintype (StarFlag G v) := by
  classical
  unfold StarFlag
  exact Subtype.fintype _

noncomputable instance (v : M × Sub) : DecidableEq (StarFlag G v) := Classical.decEq _

/-! ## §3 — the three closures -/

/-! ### the turn at a corner, on flags -/

/-- The **turn** at a corner: exchange the leg within the face, then the face about the leg. -/
def rhoF (φ : Flag) : Flag := sEdge (sFace φ)

/-- Its reverse. -/
def rhoInvF (φ : Flag) : Flag := sFace (sEdge φ)

theorem rhoF_rhoInvF (φ : Flag) : rhoF (rhoInvF φ) = φ := by
  unfold rhoF rhoInvF; rw [sFace_involutive, sEdge_involutive]

theorem rhoInvF_rhoF (φ : Flag) : rhoInvF (rhoF φ) = φ := by
  unfold rhoF rhoInvF; rw [sEdge_involutive, sFace_involutive]

/-- **F — the turn keeps the reading.** -/
theorem rhoF_positive (φ : Flag) (h : Positive φ) : Positive (rhoF φ) := by
  unfold Positive at *; rw [rhoF, sEdge_negates, sFace_negates, neg_neg]; exact h

theorem rhoInvF_positive (φ : Flag) (h : Positive φ) : Positive (rhoInvF φ) := by
  unfold Positive at *; rw [rhoInvF, sFace_negates, sEdge_negates, neg_neg]; exact h

/-- **F — THE TURN CARRIES LEG AND FACE VERTEX `(e, f)` TO `(third e f, e)`**, at the same corner. -/
theorem rhoF_corner (φ : Flag) : (rhoF φ).1 = φ.1 := rfl

theorem rhoF_pair (φ : Flag) : (rhoF φ).2.1 = (third φ.2.1.1 φ.2.1.2, φ.2.1.1) :=
  Prod.ext rfl (third_third_left φ.2.2)

/-- **F — its cube is the identity**: the three vertices rotate through leg and face vertex. -/
theorem rhoF_cube : ∀ φ : Flag, rhoF (rhoF (rhoF φ)) = φ := by
  intro φ
  have h1 := rhoF_pair φ
  have h2 := rhoF_pair (rhoF φ)
  have h3 := rhoF_pair (rhoF (rhoF φ))
  have hm : third φ.2.1.1 φ.2.1.2 ≠ φ.2.1.1 := (third_spec _ _ φ.2.2).1
  -- the second turn's pair is `(f, g)`
  have e2 : (rhoF (rhoF φ)).2.1 = (φ.2.1.2, third φ.2.1.1 φ.2.1.2) := by
    rw [h2, h1]
    exact Prod.ext (by show third (third φ.2.1.1 φ.2.1.2) φ.2.1.1 = φ.2.1.2
                       rw [third_comm' hm]; exact third_third_right φ.2.2) rfl
  refine Prod.ext rfl (Subtype.ext ?_)
  rw [h3, e2]
  refine Prod.ext ?_ rfl
  show third φ.2.1.2 (third φ.2.1.1 φ.2.1.2) = φ.2.1.1
  have hf : φ.2.1.2 ≠ third φ.2.1.1 φ.2.1.2 := fun h => (third_spec _ _ φ.2.2).2.1 h.symm
  rw [third_comm' hf]; exact third_third_left φ.2.2

/-- **F — it moves every flag.** -/
theorem rhoF_ne : ∀ φ : Flag, rhoF φ ≠ φ := fun φ h => by
  have h1 : (rhoF φ).2.1.1 = φ.2.1.1 := by rw [h]
  rw [rhoF_pair] at h1
  exact (third_spec _ _ φ.2.2).1 h1

/-- **F — THE POSITIVE FLAGS AT A CORNER ARE ONE ORBIT OF THE TURN.** The six flags at a corner are the
six arrangements of the trinary as leg and face vertex. The turn's three are the rotations of one; the
other three are reached by one exchange of the face, one of the leg, and three exchanges, so their
readings are the negative. -/
theorem the_positive_flags_at_a_corner : ∀ φ ψ : Flag, ψ.1 = φ.1 → Positive φ → Positive ψ →
    ψ = φ ∨ ψ = rhoF φ ∨ ψ = rhoF (rhoF φ) := by
  intro φ ψ hc hφ hψ
  set e := φ.2.1.1 with he
  set f := φ.2.1.2 with hf
  have hef : e ≠ f := φ.2.2
  set g := third e f with hg
  have hge : g ≠ e := (third_spec e f hef).1
  have hgf : g ≠ f := (third_spec e f hef).2.1
  have three : ∀ w : TrinaryVertex, w = e ∨ w = f ∨ w = g := by
    intro w
    by_cases h1 : w = e
    · exact Or.inl h1
    · by_cases h2 : w = f
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ((third_spec e f hef).2.2 w h1 h2))
  -- the readings of the three flags outside the orbit are negative
  have neg : flagSign ψ = -flagSign φ → False := by
    intro h
    apply refSign_ne_neg
    have : flagSign ψ = refSign := hψ
    rw [h, show flagSign φ = refSign from hφ] at this
    exact this.symm
  have hρ2 : (rhoF (rhoF φ)).2.1 = (f, g) := by
    rw [rhoF_pair, rhoF_pair]
    exact Prod.ext (by show third g e = f; rw [third_comm' hge]; exact third_third_right hef) rfl
  have pairEq : ∀ χ : Flag, χ.1 = φ.1 → χ.2.1 = ψ.2.1 → ψ = χ := fun χ h1 h2 =>
    Prod.ext (hc.trans h1.symm) (Subtype.ext h2.symm)
  rcases three ψ.2.1.1 with ha | ha | ha <;> rcases three ψ.2.1.2 with hb | hb | hb
  · exact absurd (ha.trans hb.symm) ψ.2.2
  · left; exact pairEq φ rfl (Prod.ext ha.symm hb.symm)
  · exfalso; apply neg
    have hψ' : ψ = sEdge φ := pairEq _ rfl (Prod.ext ha.symm hb.symm)
    rw [hψ', sEdge_negates]
  · exfalso; apply neg
    have hfg : f ≠ g := fun h => hgf h.symm
    have hψ' : ψ = sEdge (sFace (sEdge φ)) := pairEq _ rfl (Prod.ext
      (by show third e (third e f) = ψ.2.1.1; rw [third_third_right hef]; exact ha.symm)
      (by show third (third e (third e f)) (third e f) = ψ.2.1.2
          rw [third_third_right hef, third_comm' hfg]
          exact (third_third_left hef).trans hb.symm))
    rw [hψ', sEdge_negates, sFace_negates, sEdge_negates, neg_neg]
  · exact absurd (ha.trans hb.symm) ψ.2.2
  · right; right; exact pairEq _ rfl (by rw [hρ2]; exact Prod.ext ha.symm hb.symm)
  · right; left; exact pairEq _ rfl (by rw [rhoF_pair]; exact Prod.ext ha.symm hb.symm)
  · exfalso; apply neg
    have hψ' : ψ = sFace φ := pairEq _ rfl (Prod.ext ha.symm hb.symm)
    rw [hψ', sFace_negates]
  · exact absurd (ha.trans hb.symm) ψ.2.2

/-- **F — every corner has a flag of positive reading**: of a flag and its face exchange, one reads
positively. -/
theorem positive_at : ∀ S : Sub, ∃ φ : Flag, φ.1 = S ∧ Positive φ := by
  intro S
  let ψ : Flag := (S, ⟨(vD, RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels.vS),
    by decide⟩)
  rcases flagSign_two_values ψ with h | h
  · exact ⟨ψ, rfl, h⟩
  · refine ⟨sEdge ψ, rfl, ?_⟩
    show flagSign (sEdge ψ) = refSign
    rw [sEdge_negates, h, neg_neg]

/-! ### the three closures on the vertex's flags -/

variable {G} {v : M × Sub}

/-- **The turn**, on the vertex's flags. -/
def rho (v : M × Sub) : Perm (StarFlag G v) where
  toFun x := ⟨(x.1.1, rhoF x.1.2), rhoF_positive _ x.2.1, x.2.2⟩
  invFun x := ⟨(x.1.1, rhoInvF x.1.2), rhoInvF_positive _ x.2.1, x.2.2⟩
  left_inv x := Subtype.ext (Prod.ext rfl (rhoInvF_rhoF _))
  right_inv x := Subtype.ext (Prod.ext rfl (rhoF_rhoInvF _))

theorem rho_val (x : StarFlag G v) : (rho (G := G) v x).1 = (x.1.1, rhoF x.1.2) := rfl

/-- At an interior vertex every face of a flag's corner is glued. -/
theorem glued_at (hI : Interior G v) (x : StarFlag G v) (φ : Flag) (hφ : φ.1 = x.1.2.1) :
    G.glue (x.1.1, flagFace φ) ≠ (x.1.1, flagFace φ) :=
  hI _ x.2.2 _ (hφ ▸ (the_leg_lies_in_its_face φ).1)

/-- **F — gluing a flag across its face steps its corner.** -/
theorem corner_steps (p : M × Flag) (hz : G.glue (p.1, flagFace p.2) ≠ (p.1, flagFace p.2)) :
    CornerStep G (p.1, p.2.1) ((glueFlag G p).1, (glueFlag G p).2.1) := by
  refine ⟨flagFace p.2, (the_leg_lies_in_its_face p.2).1, hz, ?_⟩
  rw [glueFlag_of_ne G p hz]

/-- **The passage**, on the flags of an interior vertex. -/
noncomputable def passS (hI : Interior G v) : Perm (StarFlag G v) where
  toFun x := ⟨glueFlag G (x.1.1, sEdge x.1.2), by
    have hz := glued_at hI x (sEdge x.1.2) rfl
    refine ⟨?_, ?_⟩
    · exact (pass_keeps_the_reading G x.1 hz).trans x.2.1
    · exact Relation.EqvGen.trans _ _ _ x.2.2
        (Relation.EqvGen.rel _ _ (corner_steps (x.1.1, sEdge x.1.2) hz))⟩
  invFun y := ⟨sEdgeM (glueFlag G y.1), by
    have hz := glued_at hI y y.1.2 rfl
    refine ⟨?_, ?_⟩
    · show flagSign (sEdge (glueFlag G (y.1.1, y.1.2)).2) = refSign
      rw [sEdge_negates, glueFlag_negates G y.1.1 y.1.2 hz, neg_neg]
      exact y.2.1
    · exact Relation.EqvGen.trans _ _ _ y.2.2 (Relation.EqvGen.rel _ _ (corner_steps y.1 hz))⟩
  left_inv x := by
    apply Subtype.ext
    show sEdgeM (glueFlag G (glueFlag G (x.1.1, sEdge x.1.2))) = x.1
    rw [glueFlag_involutive G]
    exact Prod.ext rfl (sEdge_involutive _)
  right_inv y := by
    apply Subtype.ext
    show glueFlag G ((glueFlag G y.1).1, sEdge (sEdge (glueFlag G y.1).2)) = y.1
    rw [sEdge_involutive, Prod.mk.eta, glueFlag_involutive G]

/-- **The crossing back**: the turn after the passage. -/
noncomputable def sigma (hI : Interior G v) : Perm (StarFlag G v) := rho (G := G) v * passS hI

theorem sigma_val (hI : Interior G v) (x : StarFlag G v) :
    (sigma hI x).1 = ((glueFlag G (x.1.1, sEdge x.1.2)).1,
      rhoF (glueFlag G (x.1.1, sEdge x.1.2)).2) := rfl

/-- **F — the crossing back, twice, is the identity.** -/
theorem sigma_sigma (hI : Interior G v) (x : StarFlag G v) : sigma hI (sigma hI x) = x := by
  apply Subtype.ext
  have key : ∀ (c : M) (φ : Flag),
      ((glueFlag G ((glueFlag G (c, sEdge φ)).1, sEdge (rhoF (glueFlag G (c, sEdge φ)).2))).1,
        rhoF (glueFlag G ((glueFlag G (c, sEdge φ)).1,
          sEdge (rhoF (glueFlag G (c, sEdge φ)).2))).2) = (c, φ) := by
    intro c φ
    have h1 : sEdge (rhoF (glueFlag G (c, sEdge φ)).2) = sFace (glueFlag G (c, sEdge φ)).2 := by
      unfold rhoF; rw [sEdge_involutive]
    rw [h1, glueFlag_sFace, Prod.mk.eta, glueFlag_involutive G]
    show (c, rhoF (sFace (sEdge φ))) = (c, φ)
    unfold rhoF
    rw [sFace_involutive, sEdge_involutive]
  exact key x.1.1 x.1.2

/-- **F — the crossing back moves every flag**: it crosses the face across. -/
theorem sigma_ne (hI : Interior G v) (x : StarFlag G v) : sigma hI x ≠ x := by
  intro h
  have hz := glued_at hI x (sEdge x.1.2) rfl
  obtain ⟨-, -, hc⟩ := crossed_from_both_sides G x.1 x.2.1 hz
  have h1 : ((glueFlag G (x.1.1, sEdge x.1.2)).1,
      sEdge (sFace (glueFlag G (x.1.1, sEdge x.1.2)).2)) = x.1 := congrArg Subtype.val h
  rw [h1] at hc
  exact hz hc.symm

/-- **F — the turn's cube is the identity on the vertex's flags.** -/
theorem rho_cube (x : StarFlag G v) : rho (G := G) v (rho (G := G) v (rho (G := G) v x)) = x :=
  Subtype.ext (Prod.ext rfl (rhoF_cube _))

/-- **F — and the turn moves every flag.** -/
theorem rho_ne (x : StarFlag G v) : rho (G := G) v x ≠ x := fun h =>
  rhoF_ne _ (congrArg (fun y : StarFlag G v => y.1.2) h)

/-- **F — the inverse turn after the crossing back is the passage.** -/
theorem inv_rho_sigma (hI : Interior G v) : (rho (G := G) v)⁻¹ * sigma hI = passS hI :=
  inv_mul_cancel_left _ _

/-! ### the turn and the crossing back connect the vertex's flags -/

/-- What the inverse turn and the crossing back connect. -/
def Linked (hI : Interior G v) : StarFlag G v → StarFlag G v → Prop :=
  Relation.EqvGen (fun u w => w = (rho (G := G) v)⁻¹ u ∨ w = sigma hI u)

theorem linked_equivalence (hI : Interior G v) : Equivalence (Linked hI) :=
  Relation.EqvGen.is_equivalence _

theorem linked_rho (hI : Interior G v) (x : StarFlag G v) : Linked hI x (rho (G := G) v x) :=
  Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (by simp)))

/-- **F — two flags at one corner are connected by the turn.** -/
theorem linked_within (hI : Interior G v) (x y : StarFlag G v) (hc : y.1.1 = x.1.1)
    (hs : y.1.2.1 = x.1.2.1) : Linked hI x y := by
  have E := linked_equivalence hI
  rcases the_positive_flags_at_a_corner x.1.2 y.1.2 hs x.2.1 y.2.1 with h | h | h
  · have : y = x := Subtype.ext (Prod.ext hc h)
    rw [this]; exact E.refl x
  · have : y = rho (G := G) v x := Subtype.ext (Prod.ext hc h)
    rw [this]; exact linked_rho hI x
  · have : y = rho (G := G) v (rho (G := G) v x) := Subtype.ext (Prod.ext hc h)
    rw [this]; exact E.trans (linked_rho hI x) (linked_rho hI _)

/-- A flag of the vertex at a corner of it. -/
theorem flag_at (K : M × Sub) (hK : SameVertex G v K) : ∃ x : StarFlag G v, (x.1.1, x.1.2.1) = K := by
  obtain ⟨φ, hφ, hp⟩ := positive_at K.2
  have hKφ : (K.1, φ.1) = K := Prod.ext rfl hφ
  exact ⟨⟨(K.1, φ), hp, by show SameVertex G v (K.1, φ.1); rw [hKφ]; exact hK⟩, hKφ⟩

/-- **F — the crossing back carries a flag across a glued face of its corner to the corner across.** -/
theorem linked_step (hI : Interior G v) (K K' : M × Sub) (hK : SameVertex G v K)
    (hs : CornerStep G K K') (x y : StarFlag G v) (hx : (x.1.1, x.1.2.1) = K)
    (hy : (y.1.1, y.1.2.1) = K') : Linked hI x y := by
  have E := linked_equivalence hI
  obtain ⟨F, hF, hz, rfl⟩ := hs
  obtain ⟨φ, ⟨hφ1, hφ2, hφ3⟩, -⟩ := each_face_crossed_once_at_its_corner K.2 F hF
  have hKφ : (K.1, φ.1) = K := Prod.ext rfl hφ1
  let q : StarFlag G v := ⟨(K.1, φ), hφ2, by show SameVertex G v (K.1, φ.1); rw [hKφ]; exact hK⟩
  have hq : Linked hI x q :=
    linked_within hI x q (congrArg Prod.fst hx).symm (hφ1.trans (congrArg Prod.snd hx).symm)
  have hz' : G.glue (q.1.1, flagFace (sEdge q.1.2)) ≠ (q.1.1, flagFace (sEdge q.1.2)) := by
    show G.glue (K.1, flagFace (sEdge φ)) ≠ (K.1, flagFace (sEdge φ))
    rw [hφ3]; exact hz
  have hcorner : ((sigma hI q).1.1, (sigma hI q).1.2.1) =
      ((G.glue (K.1, F)).1, cmap (G.frame (K.1, F)) K.2) := by
    have e := glueFlag_of_ne G (K.1, sEdge φ) hz'
    show ((glueFlag G (K.1, sEdge φ)).1, (glueFlag G (K.1, sEdge φ)).2.1) = _
    rw [e]
    dsimp only
    rw [hφ3, show (sEdge φ).1 = K.2 from hφ1]
  have hsq : Linked hI q (sigma hI q) := Relation.EqvGen.rel _ _ (Or.inr rfl)
  have hfin : Linked hI (sigma hI q) y :=
    linked_within hI _ y ((congrArg Prod.fst hy).trans (congrArg Prod.fst hcorner).symm)
      ((congrArg Prod.snd hy).trans (congrArg Prod.snd hcorner).symm)
  exact E.trans hq (E.trans hsq hfin)

/-- **F — THE TURN AND THE CROSSING BACK CONNECT THE VERTEX'S FLAGS.** -/
theorem connected (hI : Interior G v) (x y : StarFlag G v) :
    Relation.EqvGen (fun u w => w = (rho (G := G) v)⁻¹ u ∨ w = sigma hI u) x y := by
  have E := linked_equivalence hI
  have claim : ∀ K K', SameVertex G K K' → SameVertex G v K →
      ∀ x y : StarFlag G v, (x.1.1, x.1.2.1) = K → (y.1.1, y.1.2.1) = K' → Linked hI x y := by
    intro K K' hKK'
    induction hKK' with
    | rel K K' hs => exact fun hK x y hx hy => linked_step hI K K' hK hs x y hx hy
    | refl K =>
        intro _ x y hx hy
        rw [← hx] at hy
        exact linked_within hI x y (congrArg (fun p : M × Sub => p.1) hy)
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

/-- **F — the vertex has a flag.** -/
theorem star_nonempty : Nonempty (StarFlag G v) := by
  obtain ⟨x, -⟩ := flag_at (G := G) v (Relation.EqvGen.refl v)
  exact ⟨x⟩

/-! ## §4 — the count -/

/-- **F — THE STAR'S COUNT.** At an interior vertex, with `N` its flags, `C` the turn's orbits, `F` the
crossing back's and `E` the passage's: `N = 3C`, `N = 2F`, and `C − F + E ≤ 2`. -/
theorem the_star_count (hI : Interior G v) :
    Fintype.card (StarFlag G v) = 3 * cyc (rho (G := G) v) ∧
    Fintype.card (StarFlag G v) = 2 * cyc (sigma hI) ∧
    (cyc (rho (G := G) v) : ℤ) - cyc (sigma hI) + cyc (passS hI) ≤ 2 := by
  have h3 : Fintype.card (StarFlag G v) = 3 * cyc (rho (G := G) v) :=
    card_eq_mul_parts (sameCycle_equivalence _) 3 (part_of_three (rho (G := G) v) rho_cube rho_ne)
  have h2 : Fintype.card (StarFlag G v) = 2 * cyc (sigma hI) :=
    card_eq_mul_parts (sameCycle_equivalence _) 2 (part_of_two (sigma hI) (sigma_sigma hI) (sigma_ne hI))
  haveI := star_nonempty (G := G) (v := v)
  have hb := three_closures_bound (rho (G := G) v)⁻¹ (sigma hI) (connected hI)
  rw [cyc_inv, inv_rho_sigma] at hb
  refine ⟨h3, h2, ?_⟩
  omega

/-! ## §5 — capstone -/

/-- **F (capstone) — the star's corners less its crossings plus its passages is at most two.**

(i) The turn at a corner keeps the reading, has cube the identity and moves every flag; the positive flags
at one corner are one of its orbits.
(ii) At an interior vertex the crossing back is the turn after the passage; its square is the identity and
it moves every flag.
(iii) The turn and the crossing back connect the vertex's flags.
(iv) With `N` the flags, `C`, `F`, `E` the orbits of the turn, the crossing back and the passage:
`N = 3C`, `N = 2F`, and `C − F + E ≤ 2`. -/
theorem the_stars_corners_less_its_crossings_plus_its_passages_is_at_most_two :
    (∀ φ : Flag, Positive φ → Positive (rhoF φ)) ∧
    (∀ φ : Flag, rhoF (rhoF (rhoF φ)) = φ ∧ rhoF φ ≠ φ) ∧
    (∀ φ ψ : Flag, ψ.1 = φ.1 → Positive φ → Positive ψ →
      ψ = φ ∨ ψ = rhoF φ ∨ ψ = rhoF (rhoF φ)) ∧
    (∀ (N : Type) [Fintype N] [DecidableEq N] (G : MeshGluing N) (w : N × Sub)
      (hI : Interior G w),
      (rho (G := G) w)⁻¹ * sigma hI = passS hI ∧
      (∀ x, sigma hI (sigma hI x) = x ∧ sigma hI x ≠ x) ∧
      (∀ x y, Relation.EqvGen (fun u t => t = (rho (G := G) w)⁻¹ u ∨ t = sigma hI u) x y) ∧
      Fintype.card (StarFlag G w) = 3 * cyc (rho (G := G) w) ∧
      Fintype.card (StarFlag G w) = 2 * cyc (sigma hI) ∧
      (cyc (rho (G := G) w) : ℤ) - cyc (sigma hI) + cyc (passS hI) ≤ 2) :=
  ⟨rhoF_positive, fun φ => ⟨rhoF_cube φ, rhoF_ne φ⟩, the_positive_flags_at_a_corner,
   fun N _ _ G w hI => ⟨inv_rho_sigma hI, fun x => ⟨sigma_sigma hI x, sigma_ne hI x⟩,
     connected hI, (the_star_count hI).1, (the_star_count hI).2.1, (the_star_count hI).2.2⟩⟩

/-! ## Axiom footprint -/

#print axioms card_eq_mul_parts
#print axioms part_of_three
#print axioms part_of_two
#print axioms the_positive_flags_at_a_corner
#print axioms sigma_sigma
#print axioms sigma_ne
#print axioms connected
#print axioms the_star_count
#print axioms the_stars_corners_less_its_crossings_plus_its_passages_is_at_most_two

end RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo
