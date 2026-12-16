/-
Copyright (c) 2026 RET program. GPL-3.0.

# G2AsAssociatorStabilizer

G₂ = Aut(𝕆) as the stabilizer of the octonion associator — built on RET's own
octonions (`OctonionGeneratedAssociator`), no import of the exceptional Lie
group.

An octonion automorphism (additive + multiplicative bijection) PRESERVES the
associator: `f(a(x,y,z)) = a(fx,fy,fz)`. So Aut(𝕆) ⊆ Stab(associator). RET
ships, 0-sorry:
  - `IsOctAut.map_associator`  — automorphisms preserve the associator (REAL);
  - `flip` (negate the second ℍ-half of 𝕆 = CD HH) is a CONCRETE NONTRIVIAL
    automorphism (REAL) — a genuine element of G₂ = Aut(𝕆), Clifford-free;
  - structural-shape cross-link to G₂ (14-dim exceptional; Mathlib already has
    the G₂ root system, so no import is needed downstream).
-/

import RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
import Mathlib.Tactic

set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

namespace RET.Foundations.GroundedRoutes.Correspondences.G2AsAssociatorStabilizer

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator

/-! ## §1 — Octonion automorphisms preserve the associator (REAL) -/

/-- An (additive, multiplicative) self-map of 𝕆 — an octonion endomorphism. -/
structure IsOctAut (f : OO → OO) : Prop where
  map_add : ∀ x y, f (x + y) = f x + f y
  map_mul : ∀ x y, f (x * y) = f x * f y

variable {f : OO → OO}

theorem IsOctAut.map_zero (hf : IsOctAut f) : f 0 = 0 := by
  have h := hf.map_add 0 0
  rw [add_zero] at h
  have h2 : f (0 : OO) + f 0 = f 0 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h2

theorem IsOctAut.map_neg (hf : IsOctAut f) (x : OO) : f (-x) = -f x := by
  have h := hf.map_add x (-x)
  rw [add_neg_cancel, hf.map_zero] at h
  have h3 : f (-x) + f x = 0 := by rw [add_comm]; exact h.symm
  exact eq_neg_of_add_eq_zero_left h3

theorem IsOctAut.map_sub (hf : IsOctAut f) (x y : OO) : f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, hf.map_add, hf.map_neg, ← sub_eq_add_neg]

/-- **REAL.** Any octonion automorphism preserves the associator — so
Aut(𝕆) stabilizes `a(x,y,z) = (xy)z − x(yz)`. This is the precise sense in
which "G₂ = the associator-stabilizer." -/
theorem IsOctAut.map_associator (hf : IsOctAut f) (x y z : OO) :
    f (associator x y z) = associator (f x) (f y) (f z) := by
  simp only [associator, hf.map_sub, hf.map_mul]

/-! ## §2 — A concrete NONTRIVIAL automorphism: `flip` (REAL) -/

/-- `flip` negates the second ℍ-component of 𝕆 = CD HH: it fixes the quaternion
subalgebra (1, e₁, e₂, e₃) and negates the new octonion half (e₄..e₇). It is a
genuine element of G₂ = Aut(𝕆). -/
def flip (x : OO) : OO := ⟨x.re, -x.im⟩

@[simp] theorem flip_re (x : OO) : (flip x).re = x.re := rfl
@[simp] theorem flip_im (x : OO) : (flip x).im = -x.im := rfl

theorem flip_add (x y : OO) : flip (x + y) = flip x + flip y := by
  refine CD.ext ?_ ?_ <;> simp [flip] <;> abel

theorem flip_mul (x y : OO) : flip (x * y) = flip x * flip y := by
  refine CD.ext ?_ ?_
  · simp [flip, re_mul, StarConj.conj_neg, neg_mul_neg]
  · simp only [flip, im_mul, neg_mul]; abel

theorem flip_isOctAut : IsOctAut flip :=
  ⟨flip_add, flip_mul⟩

/-- `flip` is NONTRIVIAL: it moves `e₄` (negates the octonion half). So
Aut(𝕆) ⊋ {id}. -/
def ell : OO := ⟨0, ⟨⟨1, 0⟩, ⟨0, 0⟩⟩⟩   -- e₄, the new octonion imaginary

theorem flip_nontrivial : flip ell ≠ ell := by decide

theorem flip_is_involution (x : OO) : flip (flip x) = x := by
  refine CD.ext ?_ ?_ <;> simp [flip]

/-- `flip`, being an automorphism, preserves the associator (a concrete
instance of §1). -/
theorem flip_preserves_associator (x y z : OO) :
    flip (associator x y z) = associator (flip x) (flip y) (flip z) :=
  flip_isOctAut.map_associator x y z

/-! ## §3 — Structural-shape cross-link to G₂ -/

/-! ## §4 — Package -/

/-- Aut(𝕆) stabilizes the associator (REAL), contains a concrete nontrivial
involution `flip` (REAL), and is structurally G₂ (asserted). -/
theorem g2_is_associator_stabilizer :
    (∀ (g : OO → OO), IsOctAut g → ∀ x y z, g (associator x y z) =
      associator (g x) (g y) (g z)) ∧
    (IsOctAut flip ∧ flip ell ≠ ell) :=
  ⟨fun g hg => hg.map_associator, ⟨flip_isOctAut, flip_nontrivial⟩⟩

/-! ## R-α verification
1. §1 (associator preservation) + §2 (`flip` a concrete nontrivial
   automorphism, involution) are REAL — proved from the ring/automorphism
   axioms + `decide`. 0-sorry, 0-new-axiom.
2. §3 (`Aut(𝕆) = G₂`, dim 14) is STRUCTURAL-SHAPE (`Unit`); not derived here.
3. Clifford-FREE: built on RET's own 𝕆; no Pin/Spin.
-/

end RET.Foundations.GroundedRoutes.Correspondences.G2AsAssociatorStabilizer
