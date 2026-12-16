/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheCollisionReroutesTheCrossingByFirstReturn — for any closure `Φ` and any part `K` of a finite
  carrier, the first return of `Φ` to `K` is a closure of `K` whose orbits are exactly `Φ`'s orbits that
  reach `K`; the first return of the inverse is the inverse of the first return; a relabelling fixing
  `K` pointwise does not change it; and composing with a closure that moves only `K` composes the first
  return with it. Applied to a front `(ρ, σ)` whose faces outside `K` are glued in pairs by an
  involution `γ` fixing `K`: the rerouted crossing is the first return of `σγ` to `K` and is an
  involution, the rerouted vertex rotation is the first return of `σγρ̂` to `K` and is the rerouted
  crossing after the kept turn, and the count changes by the straddling vertices less the straddling
  edges, less the collided part's own count

## §1 — the first return

For `x ∈ K` the first-return time is the least positive `n` with `Φⁿ x ∈ K` (`time`), and the first
return sends `x` there (`retF`). It is injective (`retF_injective`), hence a closure of `K` (`ret`).
Two points of `K` lie on one orbit of the first return exactly when they lie on one orbit of `Φ`
(`sameCycle_ret_iff`); so the first return's orbits are `Φ`'s orbits that meet `K` (`cyc_ret`), and
together with the orbits that avoid `K` they are all of `Φ`'s (`cyc_ret_add_avoid`).

## §2 — three laws of the first return

`ret Φ⁻¹ = (ret Φ)⁻¹` (`ret_inv`); `ret (γΦγ⁻¹) = ret Φ` when `γ` fixes `K` pointwise and keeps it
(`ret_conj`); `ret (Φ * g) = ret Φ * g|K` when `g` keeps `K` and fixes every point outside it
(`ret_mul_local`).

## §3 — the collision

A front `(ρ, σ)`; `K` a union of faces (`ρ` keeps it); `γ` an involution fixing `K` pointwise; `σ` an
involution. The rerouted crossing is `ret (σγ)` (`crossing'`) and it is an involution
(`crossing'_involutive`); the kept turn is `ρ` on `K` (`face'`), which is `ret ρ` (`ret_rho`); the
rerouted vertex rotation `ret (σγρ̂)` is the rerouted crossing after the kept turn (`vertex'_eq`).

## §4 — the count

The orbits of `σγ` and of `σγρ̂` avoiding `K` are the same (`avoid_psi_eq_avoid_theta`); the orbits of
`σγρ̂` inside `K` are those of `σρ` inside `K` (`inside_theta_eq_inside_sigmaRho`), and those of `σγ`
inside `K` are those of `σ` inside `K` (`inside_psi_eq_inside_sigma`). With the collided part's faces,
edges and vertices the orbits of `ρ`, `σ`, `σρ` that meet the complement of `K`, and the straddling
vertices and edges the orbits of `σγρ̂` and of `σγ` meeting both `K` and its complement:

  > `count' − count = (straddling vertices − straddling edges) − (collided part's count)`
  > (`the_collision_count`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.ALineOfAnyValencePassesThroughAFaithfulLayer
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.TheCollisionReroutesTheCrossingByFirstReturn

open Equiv Equiv.Perm
open RET.Convergence.TheExchangesThatConnectMustReturn
  (cyc part parts mem_part part_eq_iff sameCycle_equivalence sameCycle_of_pow)
open RET.Convergence.ALineOfAnyValencePassesThroughAFaithfulLayer (parts_eq_card_image)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ## §1 — the first return -/

section firstReturn

variable (Φ : Perm X) (K : X → Prop) [DecidablePred K]

theorem reaches (x : X) (hx : K x) : ∃ n, 0 < n ∧ K ((Φ ^ n) x) :=
  ⟨orderOf Φ, orderOf_pos Φ, by rw [pow_orderOf_eq_one]; exact hx⟩

/-- The **first-return time**. -/
noncomputable def time (x : {x // K x}) : ℕ := Nat.find (reaches Φ K x.1 x.2)

theorem time_pos (x : {x // K x}) : 0 < time Φ K x := (Nat.find_spec (reaches Φ K x.1 x.2)).1

theorem time_spec (x : {x // K x}) : K ((Φ ^ time Φ K x) x.1) :=
  (Nat.find_spec (reaches Φ K x.1 x.2)).2

theorem time_min (x : {x // K x}) {m : ℕ} (hm : 0 < m) (hK : K ((Φ ^ m) x.1)) : time Φ K x ≤ m :=
  Nat.find_min' _ ⟨hm, hK⟩

theorem not_before (x : {x // K x}) {m : ℕ} (hm : 0 < m) (hlt : m < time Φ K x) :
    ¬ K ((Φ ^ m) x.1) :=
  fun h => absurd (time_min Φ K x hm h) (not_le.mpr hlt)

/-- **The first return**, pointwise. -/
noncomputable def retF (x : {x // K x}) : {x // K x} := ⟨(Φ ^ time Φ K x) x.1, time_spec Φ K x⟩

theorem retF_inj_aux (x y : {x // K x}) (h : retF Φ K x = retF Φ K y)
    (hle : time Φ K x ≤ time Φ K y) : x = y := by
  have hv : (Φ ^ time Φ K x) x.1 = (Φ ^ time Φ K y) y.1 := congrArg Subtype.val h
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd, pow_add, Perm.mul_apply] at hv
  have hx : x.1 = (Φ ^ d) y.1 := (Φ ^ time Φ K x).injective hv
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · subst hd0; exact Subtype.ext (by simpa using hx)
  · exfalso
    have hlt : d < time Φ K y := by have := time_pos Φ K x; omega
    exact not_before Φ K y hdpos hlt (by rw [← hx]; exact x.2)

/-- **F — the first return is injective.** -/
theorem retF_injective : Function.Injective (retF Φ K) := by
  intro x y h
  rcases le_total (time Φ K x) (time Φ K y) with hle | hle
  · exact retF_inj_aux Φ K x y h hle
  · exact (retF_inj_aux Φ K y x h.symm hle).symm

/-- **The first return**, a closure of `K`. -/
noncomputable def ret : Perm {x // K x} :=
  Equiv.ofBijective (retF Φ K) (Finite.injective_iff_bijective.mp (retF_injective Φ K))

theorem ret_apply (x : {x // K x}) : ret Φ K x = retF Φ K x := rfl

theorem ret_val (x : {x // K x}) : (ret Φ K x).1 = (Φ ^ time Φ K x) x.1 := rfl

/-- **F — a point and its first return lie on one orbit of `Φ`.** -/
theorem sameCycle_ret (x : {x // K x}) : SameCycle Φ x.1 (ret Φ K x).1 :=
  sameCycle_of_pow _ rfl

theorem sameCycle_ret_pow (x : {x // K x}) (n : ℕ) : SameCycle Φ x.1 ((ret Φ K ^ n) x).1 := by
  induction n with
  | zero => exact SameCycle.refl _ _
  | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (sameCycle_ret Φ K _)

/-- **F — TWO POINTS OF `K` SHARE AN ORBIT OF THE FIRST RETURN EXACTLY WHEN THEY SHARE ONE OF `Φ`.** -/
theorem sameCycle_ret_iff (x y : {x // K x}) :
    SameCycle (ret Φ K) x y ↔ SameCycle Φ x.1 y.1 := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    exact sameCycle_ret_pow Φ K x n
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    induction n using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        have : x = y := Subtype.ext (by simpa using hn)
        rw [this]
      · have hle : time Φ K x ≤ n := time_min Φ K x hpos (by rw [hn]; exact y.2)
        have hdec : (Φ ^ n) x.1 = (Φ ^ (n - time Φ K x)) (ret Φ K x).1 := by
          rw [ret_val, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle]
        have hlt : n - time Φ K x < n := by have := time_pos Φ K x; omega
        have hrest := ih _ hlt (ret Φ K x) ((sameCycle_ret Φ K x).symm.trans h)
          (by rw [← hdec]; exact hn)
        exact (sameCycle_of_pow (f := ret Φ K) (x := x) (y := ret Φ K x) 1 (by rw [pow_one])).trans
          hrest

/-- **F — THE FIRST RETURN'S ORBITS ARE `Φ`'S ORBITS THAT MEET `K`.** -/
theorem cyc_ret : cyc (ret Φ K) =
    ((Finset.univ.image (part (SameCycle Φ))).filter (fun P => ∃ z ∈ P, K z)).card := by
  unfold cyc
  rw [parts_eq_card_image (fun x : {x // K x} => part (SameCycle Φ) x.1)
    (fun x y => by rw [sameCycle_ret_iff, part_eq_iff (sameCycle_equivalence Φ)])]
  congr 1
  ext P
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Subtype.exists]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, x, mem_part.mpr (SameCycle.refl _ _), hx⟩
  · rintro ⟨⟨z, rfl⟩, w, hw, hK⟩
    exact ⟨w, hK, (part_eq_iff (sameCycle_equivalence Φ) w z).mpr (mem_part.mp hw).symm⟩

/-- The orbits of `Φ` that avoid `K`. -/
def avoid : ℕ :=
  ((Finset.univ.image (part (SameCycle Φ))).filter (fun P => ¬ ∃ z ∈ P, K z)).card

/-- **F — the first return's orbits and the orbits avoiding `K` are all of `Φ`'s.** -/
theorem cyc_ret_add_avoid : cyc (ret Φ K) + avoid Φ K = cyc Φ := by
  rw [cyc_ret]
  unfold avoid cyc parts
  exact Finset.card_filter_add_card_filter_not _

end firstReturn

/-! ## §2 — three laws of the first return -/

section laws

variable (K : X → Prop) [DecidablePred K]

/-- **F — THE FIRST RETURN OF THE INVERSE IS THE INVERSE OF THE FIRST RETURN.** -/
theorem ret_inv_ret (Φ : Perm X) (x : {x // K x}) : ret Φ⁻¹ K (ret Φ K x) = x := by
  have ha := time_pos Φ K x
  have hpow : ∀ n, n ≤ time Φ K x →
      (Φ⁻¹ ^ n) (ret Φ K x).1 = (Φ ^ (time Φ K x - n)) x.1 := by
    intro n hn
    rw [ret_val, inv_pow, show Φ ^ time Φ K x = Φ ^ n * Φ ^ (time Φ K x - n) by
      rw [← pow_add, Nat.add_sub_of_le hn], Perm.mul_apply]
    simp
  have ht : time Φ⁻¹ K (ret Φ K x) = time Φ K x := by
    apply le_antisymm
    · apply time_min Φ⁻¹ K (ret Φ K x) ha
      rw [hpow _ le_rfl, Nat.sub_self, pow_zero]; exact x.2
    · by_contra hlt
      have hlt' := not_le.mp hlt
      have h1 := time_spec Φ⁻¹ K (ret Φ K x)
      have h0 := time_pos Φ⁻¹ K (ret Φ K x)
      rw [hpow _ hlt'.le] at h1
      exact not_before Φ K x (by omega) (by omega) h1
  apply Subtype.ext
  rw [ret_val, ht, hpow _ le_rfl, Nat.sub_self, pow_zero, Perm.one_apply]

theorem ret_inv (Φ : Perm X) : ret Φ⁻¹ K = (ret Φ K)⁻¹ :=
  eq_inv_of_mul_eq_one_left (Equiv.ext fun x => by
    rw [Perm.mul_apply, ret_inv_ret, Perm.one_apply])

/-- **F — A RELABELLING FIXING `K` POINTWISE DOES NOT CHANGE THE FIRST RETURN.** -/
theorem ret_conj (Φ γ : Perm X) (hfix : ∀ x, K x → γ x = x) (hkeep : ∀ x, K (γ x) ↔ K x) :
    ret (γ * Φ * γ⁻¹) K = ret Φ K := by
  have hinv : ∀ x, K x → γ⁻¹ x = x := fun x hx => by
    rw [Perm.inv_eq_iff_eq]; exact (hfix x hx).symm
  have hpow : ∀ (x : {x // K x}) n, ((γ * Φ * γ⁻¹) ^ n) x.1 = γ ((Φ ^ n) x.1) := by
    intro x n
    rw [conj_pow, Perm.mul_apply, Perm.mul_apply, hinv x.1 x.2]
  ext x
  have ht : time (γ * Φ * γ⁻¹) K x = time Φ K x := by
    unfold time
    congr 1
    funext n
    rw [hpow, hkeep]
  rw [ret_val, ret_val, ht, hpow, hfix _ (time_spec Φ K x)]

/-- **F — COMPOSING WITH A CLOSURE THAT MOVES ONLY `K` COMPOSES THE FIRST RETURN WITH IT.** -/
theorem ret_mul_local (Φ g : Perm X) (hg : ∀ x, K (g x) ↔ K x) (hout : ∀ x, ¬ K x → g x = x)
    (x : {x // K x}) : ret (Φ * g) K x = ret Φ K (g.subtypePerm hg x) := by
  set y : {x // K x} := g.subtypePerm hg x
  have hy : y.1 = g x.1 := rfl
  set a := time Φ K y
  have hagree : ∀ i, 1 ≤ i → i ≤ a → ((Φ * g) ^ i) x.1 = (Φ ^ i) y.1 := by
    intro i h1 hi
    induction i with
    | zero => omega
    | succ i ih =>
        rcases Nat.eq_zero_or_pos i with h0 | hpos
        · subst h0; simp [hy]
        · rw [pow_succ', Perm.mul_apply, ih hpos (by omega), Perm.mul_apply,
            hout _ (not_before Φ K y hpos (by omega)), ← Perm.mul_apply, ← pow_succ']
  have ht : time (Φ * g) K x = a := by
    unfold time
    rw [Nat.find_eq_iff]
    refine ⟨⟨time_pos Φ K y, by rw [hagree a (time_pos Φ K y) le_rfl]; exact time_spec Φ K y⟩, ?_⟩
    rintro n hn ⟨hn0, hK⟩
    rw [hagree n hn0 hn.le] at hK
    exact not_before Φ K y hn0 hn hK
  apply Subtype.ext
  rw [ret_val, ret_val, ht, hagree a (time_pos Φ K y) le_rfl]

end laws

/-! ## §3 — the collision -/

section collision

variable (ρ σ γ : Perm X) (K : X → Prop) [DecidablePred K] (hρK : ∀ x, K (ρ x) ↔ K x)

/-- `γ` keeps `K`. -/
theorem gamma_keeps (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x) (x : X) :
    K (γ x) ↔ K x := by
  constructor
  · intro h
    have : γ (γ x) = γ x := hγK _ h
    rw [hγ2] at this
    rw [this]; exact h
  · intro h; rw [hγK x h]; exact h

/-- The crossing composed with the gluing. -/
def psi : Perm X := σ * γ

/-- The kept turn, extended by the identity outside `K`. -/
def rhoHat : Perm X := ofSubtype (ρ.subtypePerm hρK)

theorem rhoHat_of_mem (x : X) (hx : K x) : rhoHat ρ K hρK x = ρ x := by
  unfold rhoHat; rw [ofSubtype_apply_of_mem _ hx]; rfl

theorem rhoHat_of_not_mem (x : X) (hx : ¬ K x) : rhoHat ρ K hρK x = x := by
  unfold rhoHat; rw [ofSubtype_apply_of_not_mem _ hx]

theorem rhoHat_keeps (x : X) : K (rhoHat ρ K hρK x) ↔ K x := by
  by_cases hx : K x
  · rw [rhoHat_of_mem ρ K hρK x hx, hρK]
  · rw [rhoHat_of_not_mem ρ K hρK x hx]

/-- The vertex rotation's carrier: the crossing, the gluing and the kept turn. -/
def theta : Perm X := psi σ γ * rhoHat ρ K hρK

/-- **The kept turn.** -/
def face' : Perm {x // K x} := ρ.subtypePerm hρK

/-- **The rerouted crossing**: the first return of the crossing composed with the gluing. -/
noncomputable def crossing' : Perm {x // K x} := ret (psi σ γ) K

/-- **The rerouted vertex rotation.** -/
noncomputable def vertex' : Perm {x // K x} := ret (theta ρ σ γ K hρK) K

/-- **F — THE KEPT TURN IS THE FIRST RETURN OF THE TURN.** -/
theorem ret_rho : ret ρ K = face' ρ K hρK := by
  ext x
  have ht : time ρ K x = 1 := by
    unfold time
    rw [Nat.find_eq_iff]
    refine ⟨⟨one_pos, by rw [pow_one, hρK]; exact x.2⟩, ?_⟩
    intro n hn ⟨hn0, _⟩; omega
  rw [ret_val, ht, pow_one]; rfl

/-- **F — THE REROUTED CROSSING IS AN INVOLUTION.** -/
theorem crossing'_involutive (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hσ2 : ∀ x, σ (σ x) = x) (x : {x // K x}) :
    crossing' σ γ K (crossing' σ γ K x) = x := by
  have hγinv : γ⁻¹ = γ := inv_eq_of_mul_eq_one_right (Equiv.ext fun x => by simp [hγ2])
  have hσinv : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right (Equiv.ext fun x => by simp [hσ2])
  have hpsi : (psi σ γ)⁻¹ = γ * psi σ γ * γ⁻¹ := by
    unfold psi
    rw [mul_inv_rev, hγinv, hσinv, mul_assoc, mul_assoc,
      show γ * γ = 1 from Equiv.ext fun x => by simp [hγ2], mul_one]
  have h := ret_inv K (psi σ γ)
  rw [hpsi, ret_conj K (psi σ γ) γ hγK (gamma_keeps γ K hγK hγ2)] at h
  have : (crossing' σ γ K)⁻¹ = crossing' σ γ K := h.symm
  calc crossing' σ γ K (crossing' σ γ K x)
      = crossing' σ γ K ((crossing' σ γ K)⁻¹ x) := by rw [this]
    _ = x := by simp

/-- **F — THE REROUTED VERTEX ROTATION IS THE REROUTED CROSSING AFTER THE KEPT TURN.** -/
theorem vertex'_eq : vertex' ρ σ γ K hρK = crossing' σ γ K * face' ρ K hρK := by
  ext x
  unfold vertex' theta
  rw [ret_mul_local K (psi σ γ) (rhoHat ρ K hρK) (rhoHat_keeps ρ K hρK)
    (fun y hy => rhoHat_of_not_mem ρ K hρK y hy) x]
  rw [Perm.mul_apply]
  congr 2
  apply Subtype.ext
  show rhoHat ρ K hρK x.1 = ρ x.1
  exact rhoHat_of_mem ρ K hρK x.1 x.2

end collision

/-! ## §4 — the count -/

section count

variable (ρ γ : Perm X) (K : X → Prop) [DecidablePred K] (hρK : ∀ x, K (ρ x) ↔ K x)

/-- Two closures agreeing along an orbit have that orbit as a common part. -/
theorem part_eq_of_pow_eq (f g : Perm X) (y : X) (h : ∀ n : ℕ, (f ^ n) y = (g ^ n) y) :
    part (SameCycle f) y = part (SameCycle g) y := by
  ext z
  rw [mem_part, mem_part]
  constructor
  · intro hz; obtain ⟨n, rfl⟩ := hz.exists_nat_pow_eq; exact sameCycle_of_pow n (h n).symm
  · intro hz; obtain ⟨n, rfl⟩ := hz.exists_nat_pow_eq; exact sameCycle_of_pow n (h n)

/-- If two closures agree on a set `S` and one of them keeps an orbit inside `S`, the two agree
along it. -/
theorem pow_agree_inside (f g : Perm X) (S : X → Prop) (hfg : ∀ x, S x → f x = g x) (y : X)
    (hin : ∀ n : ℕ, S ((f ^ n) y)) : ∀ n : ℕ, (f ^ n) y = (g ^ n) y := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Perm.mul_apply, hfg _ (hin n), ih, ← Perm.mul_apply, ← pow_succ']

/-- If two closures agree on a set `S`, their orbits lying inside `S` are the same parts. -/
theorem inside_parts_eq (f g : Perm X) (S : X → Prop) [DecidablePred S]
    (hfg : ∀ x, S x → f x = g x) :
    (Finset.univ.image (part (SameCycle f))).filter (fun P => ∀ z ∈ P, S z) =
    (Finset.univ.image (part (SameCycle g))).filter (fun P => ∀ z ∈ P, S z) := by
  have key : ∀ (f g : Perm X), (∀ x, S x → f x = g x) → ∀ y,
      (∀ z ∈ part (SameCycle f) y, S z) → part (SameCycle f) y = part (SameCycle g) y := by
    intro f g hfg y hP
    apply part_eq_of_pow_eq
    exact pow_agree_inside f g S hfg y (fun n => hP _ (mem_part.mpr (sameCycle_of_pow n rfl)))
  ext P
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨y, rfl⟩, hP⟩
    exact ⟨⟨y, (key f g hfg y hP).symm⟩, hP⟩
  · rintro ⟨⟨y, rfl⟩, hP⟩
    have hgf : ∀ x, S x → g x = f x := fun x hx => (hfg x hx).symm
    exact ⟨⟨y, (key g f hgf y hP).symm⟩, hP⟩

theorem theta_off (σ : Perm X) (x : X) (hx : ¬ K x) : theta ρ σ γ K hρK x = psi σ γ x := by
  unfold theta; rw [Perm.mul_apply, rhoHat_of_not_mem ρ K hρK x hx]

theorem theta_on (hγK : ∀ x, K x → γ x = x) (σ : Perm X) (x : X) (hx : K x) : theta ρ σ γ K hρK x = (σ * ρ) x := by
  unfold theta psi
  simp only [Perm.mul_apply, rhoHat_of_mem ρ K hρK x hx, hγK (ρ x) ((hρK x).mpr hx)]

theorem psi_on (hγK : ∀ x, K x → γ x = x) (σ : Perm X) (x : X) (hx : K x) : psi σ γ x = σ x := by
  unfold psi; rw [Perm.mul_apply, hγK x hx]

/-- The orbits of a closure lying inside a set. -/
def inside (f : Perm X) (S : X → Prop) [DecidablePred S] : ℕ :=
  ((Finset.univ.image (part (SameCycle f))).filter (fun P => ∀ z ∈ P, S z)).card

/-- The orbits of a closure meeting both `K` and its complement. -/
def straddle (f : Perm X) : ℕ :=
  ((Finset.univ.image (part (SameCycle f))).filter
    (fun P => (∃ z ∈ P, K z) ∧ ∃ z ∈ P, ¬ K z)).card

theorem avoid_eq_inside (f : Perm X) : avoid f K = inside f (fun x => ¬ K x) := by
  unfold avoid inside
  congr 1
  apply Finset.filter_congr
  intro P _
  simp

/-- **F — the orbits of `σγ` and of `σγρ̂` avoiding `K` are the same.** -/
theorem avoid_psi_eq_avoid_theta (σ : Perm X) :
    avoid (psi σ γ) K = avoid (theta ρ σ γ K hρK) K := by
  rw [avoid_eq_inside, avoid_eq_inside]
  unfold inside
  rw [inside_parts_eq (theta ρ σ γ K hρK) (psi σ γ) (fun x => ¬ K x)
    (fun x hx => theta_off ρ γ K hρK σ x hx)]

/-- **F — the orbits of `σγρ̂` inside `K` are those of `σρ` inside `K`.** -/
theorem inside_theta_eq_inside_sigmaRho (hγK : ∀ x, K x → γ x = x) (σ : Perm X) :
    inside (theta ρ σ γ K hρK) K = inside (σ * ρ) K := by
  unfold inside
  rw [inside_parts_eq (theta ρ σ γ K hρK) (σ * ρ) K (fun x hx => theta_on ρ γ K hρK hγK σ x hx)]

/-- **F — the orbits of `σγ` inside `K` are those of `σ` inside `K`.** -/
theorem inside_psi_eq_inside_sigma (hγK : ∀ x, K x → γ x = x) (σ : Perm X) : inside (psi σ γ) K = inside σ K := by
  unfold inside
  rw [inside_parts_eq (psi σ γ) σ K (fun x hx => psi_on γ K hγK σ x hx)]

/-- The orbits meeting `K` split into those inside `K` and those straddling. -/
theorem meets_split (f : Perm X) :
    ((Finset.univ.image (part (SameCycle f))).filter (fun P => ∃ z ∈ P, K z)).card =
      inside f K + straddle K f := by
  unfold inside straddle
  rw [← Finset.card_filter_add_card_filter_not
    (s := (Finset.univ.image (part (SameCycle f))).filter (fun P => ∃ z ∈ P, K z))
    (fun P => ∀ z ∈ P, K z), Finset.filter_filter, Finset.filter_filter]
  congr 1
  · congr 1
    apply Finset.filter_congr
    intro P hP
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hP
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨⟨y, mem_part.mpr (SameCycle.refl _ _), h y (mem_part.mpr (SameCycle.refl _ _))⟩, h⟩
  · congr 1
    apply Finset.filter_congr
    intro P _
    push Not
    rfl

/-- The orbits of a closure meeting the complement of `K`. -/
def meetsC (f : Perm X) : ℕ :=
  ((Finset.univ.image (part (SameCycle f))).filter (fun P => ∃ z ∈ P, ¬ K z)).card

theorem meetsC_add_inside (f : Perm X) : meetsC K f + inside f K = cyc f := by
  unfold meetsC inside cyc parts
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.image (part (SameCycle f)))
    (fun P => ∃ z ∈ P, ¬ K z)]
  congr 1
  congr 1
  apply Finset.filter_congr
  intro P _
  push Not
  rfl

/-- The count of a front: turns less crossings plus vertex rotations. -/
def count {Y : Type*} [Fintype Y] [DecidableEq Y] (f e v : Perm Y) : ℤ :=
  (cyc f : ℤ) - cyc e + cyc v

/-- **F (capstone) — THE COLLISION COUNT.** With the collided part's faces, edges and vertices the
orbits of `ρ`, `σ` and `σρ` meeting the complement of `K`, and the straddling vertices and edges the
orbits of `σγρ̂` and of `σγ` meeting both `K` and its complement:

  `count' − count = (straddling vertices − straddling edges) − (faces − edges + vertices of the
  collided part)`,

where `count` is the front's and `count'` the rerouted front's, whose crossing is an involution and
whose vertex rotation is the rerouted crossing after the kept turn. -/
theorem the_collision_count (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (σ : Perm X) (hσ2 : ∀ x, σ (σ x) = x) :
    (∀ x, crossing' σ γ K (crossing' σ γ K x) = x) ∧
    vertex' ρ σ γ K hρK = crossing' σ γ K * face' ρ K hρK ∧
    count (face' ρ K hρK) (crossing' σ γ K) (vertex' ρ σ γ K hρK) - count ρ σ (σ * ρ) =
      ((straddle K (theta ρ σ γ K hρK) : ℤ) - straddle K (psi σ γ)) -
        ((meetsC K ρ : ℤ) - meetsC K σ + meetsC K (σ * ρ)) := by
  refine ⟨crossing'_involutive σ γ K hγK hγ2 hσ2, vertex'_eq ρ σ γ K hρK, ?_⟩
  have h1 := cyc_ret_add_avoid ρ K
  rw [ret_rho ρ K hρK] at h1
  have h2 := cyc_ret_add_avoid (psi σ γ) K
  have h3 := cyc_ret_add_avoid (theta ρ σ γ K hρK) K
  have hav := avoid_psi_eq_avoid_theta ρ γ K hρK σ
  have hρC : avoid ρ K = meetsC K ρ := by
    have := meetsC_add_inside K ρ
    have h1' := meets_split K ρ
    rw [← cyc_ret ρ K, ret_rho ρ K hρK] at h1'
    -- the turn keeps `K`, so its orbits never straddle
    have hst : straddle K ρ = 0 := by
      unfold straddle
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro P hP ⟨⟨a, ha, hKa⟩, ⟨b, hb, hKb⟩⟩
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hP
      have hab : SameCycle ρ a b := (mem_part.mp ha).symm.trans (mem_part.mp hb)
      obtain ⟨n, hn⟩ := hab.exists_nat_pow_eq
      have hall : ∀ m : ℕ, K ((ρ ^ m) a) := by
        intro m
        induction m with
        | zero => exact hKa
        | succ m ih => rw [pow_succ', Perm.mul_apply, hρK]; exact ih
      exact hKb (hn ▸ hall n)
    omega
  have hsθ := meets_split K (theta ρ σ γ K hρK)
  have hsψ := meets_split K (psi σ γ)
  rw [← cyc_ret (theta ρ σ γ K hρK) K] at hsθ
  rw [← cyc_ret (psi σ γ) K] at hsψ
  have hiθ := inside_theta_eq_inside_sigmaRho ρ γ K hρK hγK σ
  have hiψ := inside_psi_eq_inside_sigma γ K hγK σ
  have hcσ := meetsC_add_inside K σ
  have hcv := meetsC_add_inside K (σ * ρ)
  unfold count crossing' vertex'
  omega

end count

/-! ## Axiom footprint -/

#print axioms retF_injective
#print axioms sameCycle_ret_iff
#print axioms cyc_ret
#print axioms cyc_ret_add_avoid
#print axioms ret_inv
#print axioms ret_conj
#print axioms ret_mul_local
#print axioms ret_rho
#print axioms crossing'_involutive
#print axioms vertex'_eq
#print axioms avoid_psi_eq_avoid_theta
#print axioms inside_theta_eq_inside_sigmaRho
#print axioms inside_psi_eq_inside_sigma
#print axioms the_collision_count

end RET.Convergence.TheCollisionReroutesTheCrossingByFirstReturn
