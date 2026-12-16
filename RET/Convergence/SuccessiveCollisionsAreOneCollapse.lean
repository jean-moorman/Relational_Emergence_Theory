/-
Copyright (c) 2026 RET program. GPL-3.0.

# SuccessiveCollisionsAreOneCollapse — the first return to a smaller part of the first return to a
  larger part is the first return to the smaller part; so a collision rerouted again by a second
  collision inside what the first kept is the single collision by both gluings at once; and two
  collisions on disjoint parts, taken in either order, reroute the crossing alike

## §1 — the first return, characterized

The first return sends `x` to `y` whenever `y` is reached at a positive time, lies in the part, and
nothing of the part lies strictly between (`ret_eq_of_between`). The iterates of the first return are
the original walk at increasing times, and every point of the part the walk meets on the way is an
earlier iterate (`pow_ret`).

## §2 — first return to a first return

`ret_ret`: with `K₂ ⊆ K₁`, the first return to `K₂` of the first return to `K₁` is the first return to
`K₂`.

## §3 — successive collisions

`successive_collisions_are_one`; `collisions_commute`.

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheCollisionReroutesTheCrossingByFirstReturn
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.SuccessiveCollisionsAreOneCollapse

open Equiv Equiv.Perm
open RET.Convergence.TheCollisionReroutesTheCrossingByFirstReturn
  (ret ret_val time time_pos time_spec not_before ret_mul_local)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ## §1 — the first return, characterized -/

/-- **F — THE FIRST RETURN IS THE FIRST POINT OF THE PART ALONG THE WALK.** -/
theorem ret_eq_of_between (Φ : Perm X) (K : X → Prop) [DecidablePred K] (x : {x // K x}) (y : X)
    (n : ℕ) (hn : 0 < n) (hy : (Φ ^ n) x.1 = y) (hK : K y)
    (hb : ∀ i, 0 < i → i < n → ¬ K ((Φ ^ i) x.1)) : (ret Φ K x).1 = y := by
  have ht : time Φ K x = n := by
    unfold time
    rw [Nat.find_eq_iff]
    refine ⟨⟨hn, by rw [hy]; exact hK⟩, ?_⟩
    rintro i hi ⟨hi0, hKi⟩
    exact hb i hi0 hi hKi
  rw [ret_val, ht, hy]

/-- **F — the iterates of the first return walk the original orbit, meeting the part only at earlier
iterates.** -/
theorem pow_ret (Φ : Perm X) (K : X → Prop) [DecidablePred K] (z : {x // K x}) (m : ℕ) :
    ∃ N, ((ret Φ K ^ m) z).1 = (Φ ^ N) z.1 ∧ (m = 0 → N = 0) ∧ (0 < m → 0 < N) ∧
      ∀ i, 0 < i → i < N → K ((Φ ^ i) z.1) →
        ∃ m', 0 < m' ∧ m' < m ∧ ((ret Φ K ^ m') z).1 = (Φ ^ i) z.1 := by
  induction m with
  | zero =>
      exact ⟨0, rfl, fun _ => rfl, fun h => absurd h (lt_irrefl 0),
        fun i hi hN => absurd hN (by omega)⟩
  | succ m ih =>
      obtain ⟨N, hN, h0, hpos, hb⟩ := ih
      refine ⟨N + time Φ K ((ret Φ K ^ m) z), ?_, fun h => absurd h (by omega),
        fun _ => by have := time_pos Φ K ((ret Φ K ^ m) z); omega, ?_⟩
      · rw [pow_succ', Perm.mul_apply, ret_val, hN, ← Perm.mul_apply, ← pow_add, add_comm]
      · intro i hi hiN hK
        rcases lt_trichotomy i N with h | h | h
        · obtain ⟨m', h1, h2, h3⟩ := hb i hi h hK
          exact ⟨m', h1, by omega, h3⟩
        · rcases Nat.eq_zero_or_pos m with hm | hm
          · exact absurd (h0 hm) (by omega)
          · exact ⟨m, hm, by omega, by rw [h]; exact hN⟩
        · exfalso
          have hlt : i - N < time Φ K ((ret Φ K ^ m) z) := by omega
          apply not_before Φ K ((ret Φ K ^ m) z) (by omega : 0 < i - N) hlt
          rw [hN, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel h.le]
          exact hK

/-! ## §2 — first return to a first return -/

/-- **F — THE FIRST RETURN TO A SMALLER PART OF THE FIRST RETURN TO A LARGER PART IS THE FIRST RETURN
TO THE SMALLER PART.** -/
theorem ret_ret (Φ : Perm X) (K₁ K₂ : X → Prop) [DecidablePred K₁] [DecidablePred K₂]
    (h21 : ∀ x, K₂ x → K₁ x) (y : {z : {x // K₁ x} // K₂ z.1}) :
    ((ret (ret Φ K₁) (fun z => K₂ z.1) y).1).1 = (ret Φ K₂ ⟨y.1.1, y.2⟩).1 := by
  symm
  obtain ⟨N, hN, -, hpos, hb⟩ :=
    pow_ret Φ K₁ y.1 (time (ret Φ K₁) (fun z => K₂ z.1) y)
  refine ret_eq_of_between Φ K₂ ⟨y.1.1, y.2⟩ _ N (hpos (time_pos _ _ y)) ?_ ?_ ?_
  · show (Φ ^ N) y.1.1 = ((ret Φ K₁ ^ time (ret Φ K₁) (fun z => K₂ z.1) y) y.1).1
    exact hN.symm
  · show K₂ ((ret Φ K₁ ^ time (ret Φ K₁) (fun z => K₂ z.1) y) y.1).1
    exact time_spec (ret Φ K₁) (fun z => K₂ z.1) y
  · intro i hi hiN hK2
    obtain ⟨m', h1, h2, h3⟩ := hb i hi hiN (h21 _ hK2)
    exact not_before (ret Φ K₁) (fun z => K₂ z.1) y h1 h2 (by show K₂ _; rw [h3]; exact hK2)

/-! ## §3 — successive collisions -/

/-- **F (capstone) — SUCCESSIVE COLLISIONS ARE ONE COLLAPSE.** A first collision by `γ₁` keeping `K₁`,
then a second by `γ₂` (moving nothing outside `K₁`) keeping `K₂ ⊆ K₁`, reroutes the crossing exactly as
the single collision by `γ₁ γ₂` keeping `K₂`. -/
theorem successive_collisions_are_one (σ γ₁ γ₂ : Perm X) (K₁ K₂ : X → Prop) [DecidablePred K₁]
    [DecidablePred K₂] (h21 : ∀ x, K₂ x → K₁ x) (hkeep : ∀ x, K₁ (γ₂ x) ↔ K₁ x)
    (hout : ∀ x, ¬ K₁ x → γ₂ x = x) (y : {z : {x // K₁ x} // K₂ z.1}) :
    ((ret (ret (σ * γ₁) K₁ * γ₂.subtypePerm hkeep) (fun z => K₂ z.1) y).1).1 =
      (ret (σ * (γ₁ * γ₂)) K₂ ⟨y.1.1, y.2⟩).1 := by
  have h : ret (σ * (γ₁ * γ₂)) K₁ = ret (σ * γ₁) K₁ * γ₂.subtypePerm hkeep := by
    refine Equiv.ext fun z => ?_
    rw [← mul_assoc, ret_mul_local K₁ (σ * γ₁) γ₂ hkeep hout z, Perm.mul_apply]
  rw [← h]
  exact ret_ret (σ * (γ₁ * γ₂)) K₁ K₂ h21 y

/-- **F (capstone) — COLLISIONS ON DISJOINT PARTS COMMUTE.** With `γ₁` moving only `C₁` and `γ₂` only
`C₂`, disjoint, both involutions: colliding `C₁` then `C₂`, or `C₂` then `C₁`, reroutes the crossing on
what both keep alike — each is the single collision by both gluings at once. -/
theorem collisions_commute (σ γ₁ γ₂ : Perm X) (C₁ C₂ : X → Prop) [DecidablePred C₁]
    [DecidablePred C₂] (hdisj : ∀ x, ¬ (C₁ x ∧ C₂ x))
    (h₁out : ∀ x, ¬ C₁ x → γ₁ x = x) (h₂out : ∀ x, ¬ C₂ x → γ₂ x = x)
    (h₁2 : ∀ x, γ₁ (γ₁ x) = x) (h₂2 : ∀ x, γ₂ (γ₂ x) = x)
    (hk₂ : ∀ x, ¬ C₁ (γ₂ x) ↔ ¬ C₁ x) (hk₁ : ∀ x, ¬ C₂ (γ₁ x) ↔ ¬ C₂ x)
    (x : X) (hx : ¬ C₁ x ∧ ¬ C₂ x) :
    ((ret (ret (σ * γ₁) (fun x => ¬ C₁ x) * γ₂.subtypePerm hk₂) (fun z => ¬ C₁ z.1 ∧ ¬ C₂ z.1)
        ⟨⟨x, hx.1⟩, hx⟩).1).1 =
      ((ret (ret (σ * γ₂) (fun x => ¬ C₂ x) * γ₁.subtypePerm hk₁) (fun z => ¬ C₁ z.1 ∧ ¬ C₂ z.1)
        ⟨⟨x, hx.2⟩, hx⟩).1).1 := by
  have hγ₁C : ∀ y, C₁ y → C₁ (γ₁ y) := fun y hy => by
    by_contra h; have := h₁out _ h; rw [h₁2] at this; rw [← this] at h; exact h hy
  have hγ₂C : ∀ y, C₂ y → C₂ (γ₂ y) := fun y hy => by
    by_contra h; have := h₂out _ h; rw [h₂2] at this; rw [← this] at h; exact h hy
  have hcomm : γ₁ * γ₂ = γ₂ * γ₁ := by
    refine Equiv.ext fun y => ?_
    simp only [Perm.mul_apply]
    by_cases h1 : C₁ y
    · have h2 : ¬ C₂ y := fun h => hdisj y ⟨h1, h⟩
      have h2' : ¬ C₂ (γ₁ y) := fun h => hdisj _ ⟨hγ₁C y h1, h⟩
      rw [h₂out y h2, h₂out _ h2']
    · by_cases h2 : C₂ y
      · have h1' : ¬ C₁ (γ₂ y) := fun h => hdisj _ ⟨h, hγ₂C y h2⟩
        rw [h₁out y h1, h₁out _ h1']
      · rw [h₂out y h2, h₁out y h1, h₂out y h2]
  rw [successive_collisions_are_one σ γ₁ γ₂ (fun x => ¬ C₁ x) (fun x => ¬ C₁ x ∧ ¬ C₂ x)
      (fun _ h => h.1) hk₂ (fun y hy => h₂out y (fun h => hdisj y ⟨not_not.mp hy, h⟩)),
    successive_collisions_are_one σ γ₂ γ₁ (fun x => ¬ C₂ x) (fun x => ¬ C₁ x ∧ ¬ C₂ x)
      (fun _ h => h.2) hk₁ (fun y hy => h₁out y (fun h => hdisj y ⟨h, not_not.mp hy⟩)),
    hcomm]

/-! ## Axiom footprint -/

#print axioms ret_eq_of_between
#print axioms pow_ret
#print axioms ret_ret
#print axioms successive_collisions_are_one
#print axioms collisions_commute

end RET.Convergence.SuccessiveCollisionsAreOneCollapse
