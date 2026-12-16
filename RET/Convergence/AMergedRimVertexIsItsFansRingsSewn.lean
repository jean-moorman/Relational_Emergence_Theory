/-
Copyright (c) 2026 RET program. GPL-3.0.

# AMergedRimVertexIsItsFansRingsSewn — on a front whose gluing reverses the collided faces, the gluing
  read at the vertex (the inverse turn after the gluing, on collided darts) is an involution, and the
  collapse's vertex walk is the front's vertex rotation after it. Over every fan of the front stands a
  ring of corners; their open flags are the front's darts and their boundary walk is the front's vertex
  rotation. Sewing the rings' open flags by the gluing read at the vertex, the sewn propellers' first
  return to the kept flags is the new front's vertex rotation. So when the collided darts are one face
  read from both sides, every merged rim vertex is its fans' rings sewn by the gluing, with the new
  front's vertex rotation as its boundary walk

## §1 — the gluing read at the vertex

`g`: the inverse turn after the gluing on collided darts, the identity on kept ones; an involution
when the gluing reverses the collided faces (`g_involutive`); and the collapse's vertex walk is
`σρ g` (`theta_eq`).

## §2 — the rings over the fans

On `X × Fin 3`: the turn, and the crossing with face `0` open and faces `1`, `2` glued to the
neighbouring corners around the vertex (`crossR`); the open flags are the faces `0` (`openR_iff`); the
boundary walk sends `(d, 0)` to `(σρ d, 0)` (`ring_beta`).

## §3 — sewn by the gluing

`ι`: `(d, 0) ↦ (g d, 0)`. The sewn propellers step `(d, 0)` to `(g d, 2)` to `(σρ g d, 0)`
(`sewn_two_steps`); their first return to the kept flags is the new front's vertex rotation
(`the_merged_boundary_walk`).

## §4 — capstone

`a_merged_rim_vertex_is_its_fans_rings_sewn`.

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheOtherSideReadsTheFaceBackwards
import RET.Convergence.TheRimCarriesTheCollisionsCount
import RET.Convergence.SuccessiveCollisionsAreOneCollapse
import RET.Convergence.TheTurbineIsFinishedBySewingItsOpenFans
import RET.Convergence.ALineOfAnyValencePassesThroughAFaithfulLayer
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.AMergedRimVertexIsItsFansRingsSewn

open Equiv Equiv.Perm
open RET.Convergence.TheCollisionReroutesTheCrossingByFirstReturn
  (ret ret_val time time_pos time_spec not_before theta theta_on theta_off psi vertex' gamma_keeps)
open RET.Convergence.SuccessiveCollisionsAreOneCollapse (ret_eq_of_between)
open RET.Convergence.TheTurbineIsFinishedBySewingItsOpenFans
  (Open beta sewnPropellers iotaHat iotaHat_on iotaHat_off)
open RET.Convergence.ALineOfAnyValencePassesThroughAFaithfulLayer
  (f3_neg_one f3_zero_sub_one f3_one_sub_one f3_two_sub_one f3_zero_add_one f3_one_add_one
   f3_two_add_one)
open RET.Convergence.TheOtherSideReadsTheFaceBackwards (readTurn sideSwap reversal_on_a_front)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)

variable {X : Type*} [Fintype X] [DecidableEq X]
variable (ρ σ γ : Perm X) (K : X → Prop) [DecidablePred K]

/-! ## §1 — the gluing read at the vertex -/

/-- The gluing read at the vertex, pointwise. -/
def gF (x : X) : X := if K x then x else ρ⁻¹ (γ x)

theorem rho_inv_keeps (hρK : ∀ x, K (ρ x) ↔ K x) (x : X) : K (ρ⁻¹ x) ↔ K x := by
  rw [← hρK (ρ⁻¹ x)]; simp

theorem gF_involutive (hρK : ∀ x, K (ρ x) ↔ K x) (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hrev : ∀ x, ¬ K x → γ (ρ x) = ρ⁻¹ (γ x)) (x : X) : gF ρ γ K (gF ρ γ K x) = x := by
  have hγk := gamma_keeps γ K hγK hγ2
  unfold gF
  by_cases hx : K x
  · simp [hx]
  · have hy : ¬ K (ρ⁻¹ (γ x)) := by rw [rho_inv_keeps ρ K hρK, hγk]; exact hx
    simp only [hx, hy, if_false]
    have hw : ¬ K (ρ⁻¹ (γ x)) := hy
    have h := hrev (ρ⁻¹ (γ x)) hw
    rw [show ρ (ρ⁻¹ (γ x)) = γ x by simp] at h
    -- `γ (γ x) = ρ⁻¹ (γ (ρ⁻¹ (γ x)))`
    rw [hγ2] at h
    rw [← h]

/-- **The gluing read at the vertex**, an involution. -/
def g (hρK : ∀ x, K (ρ x) ↔ K x) (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hrev : ∀ x, ¬ K x → γ (ρ x) = ρ⁻¹ (γ x)) : Perm X where
  toFun := gF ρ γ K
  invFun := gF ρ γ K
  left_inv := gF_involutive ρ γ K hρK hγK hγ2 hrev
  right_inv := gF_involutive ρ γ K hρK hγK hγ2 hrev

/-- **F — THE COLLAPSE'S VERTEX WALK IS THE FRONT'S VERTEX ROTATION AFTER THE GLUING READ AT THE
VERTEX.** -/
theorem theta_eq (hρK : ∀ x, K (ρ x) ↔ K x) (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hrev : ∀ x, ¬ K x → γ (ρ x) = ρ⁻¹ (γ x)) :
    theta ρ σ γ K hρK = σ * ρ * g ρ γ K hρK hγK hγ2 hrev := by
  refine Equiv.ext fun x => ?_
  by_cases hx : K x
  · rw [theta_on ρ γ K hρK hγK σ x hx]
    show (σ * ρ) x = σ (ρ (gF ρ γ K x))
    simp [gF, hx]
  · rw [theta_off ρ γ K hρK σ x hx]
    show σ (γ x) = σ (ρ (gF ρ γ K x))
    simp [gF, hx]

/-! ## §2 — the rings over the fans -/

/-- The front's vertex rotation. -/
def f : Perm X := σ * ρ

def turnF : X × Fin 3 → X × Fin 3 | (d, j) => (d, j + 1)
def turnInvF : X × Fin 3 → X × Fin 3 | (d, j) => (d, j - 1)

/-- The rings' turn. -/
def turnR : Perm (X × Fin 3) where
  toFun := turnF
  invFun := turnInvF
  left_inv := by rintro ⟨d, j⟩; simp [turnF, turnInvF]
  right_inv := by rintro ⟨d, j⟩; simp [turnF, turnInvF]

def crossRF : X × Fin 3 → X × Fin 3
  | (d, j) => if j = 0 then (d, 0) else if j = 1 then ((f ρ σ)⁻¹ d, 2) else (f ρ σ d, 1)

theorem crossRF_involutive (x : X × Fin 3) : crossRF ρ σ (crossRF ρ σ x) = x := by
  obtain ⟨d, j⟩ := x
  fin_cases j <;> simp [crossRF]

/-- **The rings' crossing**: face `0` open, faces `1` and `2` glued to the neighbouring corners around
the vertex. -/
def crossR : Perm (X × Fin 3) where
  toFun := crossRF ρ σ
  invFun := crossRF ρ σ
  left_inv := crossRF_involutive ρ σ
  right_inv := crossRF_involutive ρ σ

/-- **The rings' propellers.** -/
def propR : Perm (X × Fin 3) := turnR⁻¹ * crossR ρ σ

theorem propR_apply (d : X) (j : Fin 3) :
    propR ρ σ (d, j) = if j = 0 then (d, 2) else if j = 1 then ((f ρ σ)⁻¹ d, 1) else (f ρ σ d, 0) := by
  show turnInvF (crossRF ρ σ (d, j)) = _
  fin_cases j <;> simp [crossRF, turnInvF]

/-- **F — THE RINGS' OPEN FLAGS ARE THE FACES `0`.** -/
theorem openR_iff (p : X × Fin 3) : Open (crossR ρ σ) p ↔ p.2 = 0 := by
  obtain ⟨d, j⟩ := p
  show crossRF ρ σ (d, j) = (d, j) ↔ j = 0
  fin_cases j <;> simp [crossRF]

/-- **F — THE RINGS' BOUNDARY WALK IS THE FRONT'S VERTEX ROTATION.** -/
theorem ring_beta (d : X) (h : Open (crossR ρ σ) (d, 0)) :
    (beta (crossR ρ σ) (propR ρ σ) ⟨(d, 0), h⟩).1 = (f ρ σ d, 0) := by
  unfold beta
  refine ret_eq_of_between (propR ρ σ) (Open (crossR ρ σ)) ⟨(d, 0), h⟩ _ 2 (by norm_num) ?_
    ((openR_iff ρ σ _).mpr rfl) ?_
  · rw [pow_succ', Perm.mul_apply, pow_one, propR_apply, propR_apply]; simp
  · intro n hn0 hn2 hO
    have : n = 1 := by omega
    subst this
    rw [pow_one, propR_apply, openR_iff] at hO
    simp at hO

/-! ## §3 — sewn by the gluing -/


/-- The pairing of the rings' open flags by the gluing read at the vertex. -/
def iotaRF (hρK : ∀ x, K (ρ x) ↔ K x) (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hrev : ∀ x, ¬ K x → γ (ρ x) = ρ⁻¹ (γ x)) (p : {p // Open (crossR ρ σ) p}) : {p // Open (crossR ρ σ) p} :=
  ⟨(g ρ γ K hρK hγK hγ2 hrev p.1.1, 0), (openR_iff ρ σ _).mpr rfl⟩

theorem iotaRF_involutive (hρK : ∀ x, K (ρ x) ↔ K x) (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hrev : ∀ x, ¬ K x → γ (ρ x) = ρ⁻¹ (γ x)) (p : {p // Open (crossR ρ σ) p}) :
    iotaRF ρ σ γ K hρK hγK hγ2 hrev (iotaRF ρ σ γ K hρK hγK hγ2 hrev p) = p := by
  apply Subtype.ext
  obtain ⟨⟨d, j⟩, hp⟩ := p
  have hj : j = 0 := (openR_iff ρ σ _).mp hp
  subst hj
  show ((g ρ γ K hρK hγK hγ2 hrev) ((g ρ γ K hρK hγK hγ2 hrev) d), (0 : Fin 3)) = (d, 0)
  rw [show (g ρ γ K hρK hγK hγ2 hrev) ((g ρ γ K hρK hγK hγ2 hrev) d) = d from
    gF_involutive ρ γ K hρK hγK hγ2 hrev d]

/-- **The sewing pairing**: each open flag to the open flag of the dart the gluing reads it onto. -/
def iotaR (hρK : ∀ x, K (ρ x) ↔ K x) (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hrev : ∀ x, ¬ K x → γ (ρ x) = ρ⁻¹ (γ x)) : Perm {p // Open (crossR ρ σ) p} where
  toFun := iotaRF ρ σ γ K hρK hγK hγ2 hrev
  invFun := iotaRF ρ σ γ K hρK hγK hγ2 hrev
  left_inv := iotaRF_involutive ρ σ γ K hρK hγK hγ2 hrev
  right_inv := iotaRF_involutive ρ σ γ K hρK hγK hγ2 hrev

/-- The sewn propellers. -/
def S (hρK : ∀ x, K (ρ x) ↔ K x) (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hrev : ∀ x, ¬ K x → γ (ρ x) = ρ⁻¹ (γ x)) : Perm (X × Fin 3) := sewnPropellers (crossR ρ σ) (propR ρ σ) (iotaR ρ σ γ K hρK hγK hγ2 hrev)

theorem S_zero (hρK : ∀ x, K (ρ x) ↔ K x) (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hrev : ∀ x, ¬ K x → γ (ρ x) = ρ⁻¹ (γ x)) (d : X) : S ρ σ γ K hρK hγK hγ2 hrev (d, 0) = (g ρ γ K hρK hγK hγ2 hrev d, 2) := by
  show propR ρ σ (iotaHat (crossR ρ σ) (iotaR ρ σ γ K hρK hγK hγ2 hrev) (d, 0)) = _
  rw [iotaHat_on _ _ _ ((openR_iff ρ σ _).mpr rfl), propR_apply]
  rfl

theorem S_two (hρK : ∀ x, K (ρ x) ↔ K x) (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hrev : ∀ x, ¬ K x → γ (ρ x) = ρ⁻¹ (γ x)) (d : X) : S ρ σ γ K hρK hγK hγ2 hrev (d, 2) = (f ρ σ d, 0) := by
  show propR ρ σ (iotaHat (crossR ρ σ) (iotaR ρ σ γ K hρK hγK hγ2 hrev) (d, 2)) = _
  rw [iotaHat_off _ _ _ (fun h => by rw [openR_iff] at h; simp at h), propR_apply]
  simp

/-- **F — THE SEWN PROPELLERS TAKE TWO STEPS FOR EACH STEP OF THE COLLAPSE'S VERTEX WALK.** -/
theorem sewn_two_steps (hρK : ∀ x, K (ρ x) ↔ K x) (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hrev : ∀ x, ¬ K x → γ (ρ x) = ρ⁻¹ (γ x)) (n : ℕ) (d : X) :
    (S ρ σ γ K hρK hγK hγ2 hrev ^ (2 * n)) (d, 0) =
      (((f ρ σ * g ρ γ K hρK hγK hγ2 hrev) ^ n) d, 0) ∧
    (S ρ σ γ K hρK hγK hγ2 hrev ^ (2 * n + 1)) (d, 0) =
      (g ρ γ K hρK hγK hγ2 hrev (((f ρ σ * g ρ γ K hρK hγK hγ2 hrev) ^ n) d), 2) := by
  induction n with
  | zero => exact ⟨rfl, by rw [pow_one, S_zero]; rfl⟩
  | succ n ih =>
      have e0 : (S ρ σ γ K hρK hγK hγ2 hrev ^ (2 * (n + 1))) (d, 0) =
          (((f ρ σ * g ρ γ K hρK hγK hγ2 hrev) ^ (n + 1)) d, 0) := by
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, pow_succ', Perm.mul_apply, ih.2, S_two,
          pow_succ' (f ρ σ * g ρ γ K hρK hγK hγ2 hrev), Perm.mul_apply, Perm.mul_apply]
      refine ⟨e0, ?_⟩
      rw [pow_succ', Perm.mul_apply, e0, S_zero]

/-- **F — THE SEWN RINGS' FIRST RETURN TO THE KEPT FLAGS IS THE NEW FRONT'S VERTEX ROTATION.** -/
theorem the_merged_boundary_walk (hρK : ∀ x, K (ρ x) ↔ K x) (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hrev : ∀ x, ¬ K x → γ (ρ x) = ρ⁻¹ (γ x)) (d : X) (hd : K d) :
    (ret (S ρ σ γ K hρK hγK hγ2 hrev) (fun p => p.2 = 0 ∧ K p.1) ⟨(d, 0), rfl, hd⟩).1 =
      ((vertex' ρ σ γ K hρK ⟨d, hd⟩).1, 0) := by
  have hv : vertex' ρ σ γ K hρK = ret (f ρ σ * g ρ γ K hρK hγK hγ2 hrev) K := by
    unfold vertex'; rw [theta_eq ρ σ γ K hρK hγK hγ2 hrev]; rfl
  rw [hv]
  set t := time (f ρ σ * g ρ γ K hρK hγK hγ2 hrev) K ⟨d, hd⟩
  have ht := time_pos (f ρ σ * g ρ γ K hρK hγK hγ2 hrev) K ⟨d, hd⟩
  refine ret_eq_of_between _ _ ⟨(d, 0), rfl, hd⟩ _ (2 * t) (by omega) ?_ ?_ ?_
  · rw [(sewn_two_steps ρ σ γ K hρK hγK hγ2 hrev t d).1, ret_val]
  · exact ⟨rfl, time_spec (f ρ σ * g ρ γ K hρK hγK hγ2 hrev) K ⟨d, hd⟩⟩
  · intro i hi0 hi hQ
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' i
    · rw [(sewn_two_steps ρ σ γ K hρK hγK hγ2 hrev m d).1] at hQ
      exact not_before (f ρ σ * g ρ γ K hρK hγK hγ2 hrev) K ⟨d, hd⟩ (by omega) (by omega) hQ.2
    · rw [(sewn_two_steps ρ σ γ K hρK hγK hγ2 hrev m d).2] at hQ
      simp at hQ

/-! ## §4 — capstone -/

/-- **F (capstone) — A MERGED RIM VERTEX IS ITS FANS' RINGS SEWN.** When the collided darts of a
front are one face read from both sides (an equivalence with `Leg × D` carrying the turn to the
reading turn and the gluing to the exchange of sides, under a separating leg character): the rings over
the front's fans have the front's darts as open flags and its vertex rotation as boundary walk; sewn by
the gluing read at the vertex, their first return to the kept flags is the new front's vertex rotation,
at every kept dart. -/
theorem a_merged_rim_vertex_is_its_fans_rings_sewn {D : Type*} (hρK : ∀ x, K (ρ x) ↔ K x)
    (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (c : Perm D) (χ : Leg → ℤˣ) (hχ : χ Leg.forward ≠ χ Leg.back)
    (e : {x // ¬ K x} ≃ Leg × D)
    (hρe : ∀ y : {x // ¬ K x},
      e ⟨ρ y.1, fun h => y.2 ((hρK y.1).mp h)⟩ = readTurn c χ (e y))
    (hγe : ∀ y : {x // ¬ K x},
      e ⟨γ y.1, fun h => y.2 ((gamma_keeps γ K hγK hγ2 y.1).mp h)⟩ = sideSwap (e y)) :
    ∃ hrev : ∀ x, ¬ K x → γ (ρ x) = ρ⁻¹ (γ x),
      (∀ (d : X) (h : Open (crossR ρ σ) (d, 0)),
        (beta (crossR ρ σ) (propR ρ σ) ⟨(d, 0), h⟩).1 = (f ρ σ d, 0)) ∧
      (∀ (d : X) (hd : K d),
        (ret (S ρ σ γ K hρK hγK hγ2 hrev) (fun p => p.2 = 0 ∧ K p.1) ⟨(d, 0), rfl, hd⟩).1 =
          ((vertex' ρ σ γ K hρK ⟨d, hd⟩).1, 0)) := by
  have hrev : ∀ x, ¬ K x → γ (ρ x) = ρ⁻¹ (γ x) :=
    reversal_on_a_front ρ γ K (fun x => not_congr (hρK x))
      (fun x => not_congr (gamma_keeps γ K hγK hγ2 x)) c χ hχ e hρe hγe
  exact ⟨hrev, ring_beta ρ σ, the_merged_boundary_walk ρ σ γ K hρK hγK hγ2 hrev⟩

/-! ## Axiom footprint -/

#print axioms theta_eq
#print axioms ring_beta
#print axioms sewn_two_steps
#print axioms the_merged_boundary_walk
#print axioms a_merged_rim_vertex_is_its_fans_rings_sewn

end RET.Convergence.AMergedRimVertexIsItsFansRingsSewn
