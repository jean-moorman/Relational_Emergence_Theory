/-
Copyright (c) 2026 RET program. GPL-3.0.

# ATwoSidedCollisionCountsItsFolds — for an involution, the carrier and the fixed points together are
  twice the orbits; for a walk `β` and a fixed-point-free involution `ι` with `β ι` an involution, every
  orbit of `β` that `ι` keeps holds exactly two fixed points of `β ι` and every other none, so the orbits
  of `β ι` exceed those of `ι` by exactly the number of orbits of `β` that `ι` keeps

## §1 — involutions

`card + fixed = 2 · orbits` for every involution (`involution_count`).

## §2 — one kept orbit

On an orbit `O` of `β` that `ι` keeps, `β`, `ι` and `j = β ι` restrict (`restrict`). `β` is one orbit
there, `ι` fixes nothing, and `β = j ι`; the three-closures bound caps the fixed points of `j` at two and
the parity of a composite excludes none, so `j` fixes exactly two points of `O`
(`two_fixed_on_a_kept_orbit`).

## §3 — the count

A fixed point of `j` lies in an orbit of `β` that `ι` keeps (`fixed_in_kept`); so the fixed points of `j`
are twice the kept orbits (`fixed_eq_two_kept`), and `cyc j − cyc ι` is the number of kept orbits
(`a_two_sided_collision_counts_its_folds`).

## §4 — the collision

The rerouted crossing fixes nothing when the crossing fixes nothing and the gluing fixes nothing
outside the kept part (`crossing'_fixes_nothing`). So when `j` is an involution the count changes by the
rim circles the edge pairing keeps, less the collided part's count (`delta_chi_two_sided`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheCollisionReroutesTheCrossingByFirstReturn
import RET.Convergence.EachExchangeMovesTheClosuresByOne
import RET.Convergence.TheRimCarriesTheCollisionsCount
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.ATwoSidedCollisionCountsItsFolds

open Equiv Equiv.Perm
open RET.Convergence.TheExchangesThatConnectMustReturn
  (cyc part parts mem_part part_eq_iff sameCycle_equivalence sameCycle_of_pow three_closures_bound
   parts_of_total)
open RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo
  (card_eq_mul_parts part_of_two)
open RET.Convergence.TheCollisionReroutesTheCrossingByFirstReturn
  (ret ret_val time avoid cyc_ret_add_avoid)
open RET.Convergence.EachExchangeMovesTheClosuresByOne (cyc_mul_parity)

/-! ## §1 — involutions -/

section involutions

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- The fixed points of a closure. -/
def fixCount (f : Perm Z) : ℕ := (Finset.univ.filter (fun x => f x = x)).card

theorem pow_fixed (f : Perm Z) (y : Z) (hy : f y = y) (n : ℕ) : (f ^ n) y = y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Perm.mul_apply, ih, hy]

/-- **F — FOR AN INVOLUTION, THE CARRIER AND THE FIXED POINTS ARE TWICE THE ORBITS.** -/
theorem involution_count (f : Perm Z) (hf : ∀ x, f (f x) = x) :
    Fintype.card Z + fixCount f = 2 * cyc f := by
  set M : Z → Prop := fun x => f x ≠ x
  have hkeep : ∀ x : {x // M x}, M (f x.1) := fun x h => x.2 (by rw [hf] at h; exact h.symm)
  have ht : ∀ x : {x // M x}, time f M x = 1 := by
    intro x
    unfold time
    rw [Nat.find_eq_iff]
    refine ⟨⟨one_pos, by rw [pow_one]; exact hkeep x⟩, ?_⟩
    intro n hn ⟨hn0, _⟩; omega
  have hret : ∀ x : {x // M x}, (ret f M x).1 = f x.1 := fun x => by rw [ret_val, ht, pow_one]
  have h2 : ∀ x, ret f M (ret f M x) = x := fun x => Subtype.ext (by rw [hret, hret, hf])
  have h1 : ∀ x, ret f M x ≠ x := fun x h => x.2 (by rw [← hret, h])
  have hcardM := card_eq_mul_parts (sameCycle_equivalence (ret f M)) 2 (part_of_two _ h2 h1)
  have hsplit := cyc_ret_add_avoid f M
  have havoid : avoid f M = fixCount f := by
    unfold avoid fixCount
    have : (Finset.univ.image (part (SameCycle f))).filter (fun P => ¬ ∃ z ∈ P, M z) =
        (Finset.univ.filter (fun x => f x = x)).image (part (SameCycle f)) := by
      ext P
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨y, rfl⟩, hP⟩
        refine ⟨y, ?_, rfl⟩
        by_contra hy
        exact hP ⟨y, mem_part.mpr (SameCycle.refl _ _), hy⟩
      · rintro ⟨y, hy, rfl⟩
        refine ⟨⟨y, rfl⟩, ?_⟩
        rintro ⟨z, hz, hMz⟩
        obtain ⟨n, rfl⟩ := (mem_part.mp hz).exists_nat_pow_eq
        apply hMz
        rw [pow_fixed f y hy n, hy]
    rw [this, Finset.card_image_of_injOn]
    intro a ha b hb hab
    have hb' : b ∈ part (SameCycle f) a := by rw [hab]; exact mem_part.mpr (SameCycle.refl _ _)
    obtain ⟨n, hn⟩ := (mem_part.mp hb').exists_nat_pow_eq
    have hfa : f a = a := (Finset.mem_filter.mp ha).2
    rw [← hn, pow_fixed f a hfa n]
  have e := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Z))
    (fun x => f x = x)
  rw [Finset.card_univ] at e
  have e2 : Fintype.card {x // M x} = (Finset.univ.filter (fun x => ¬ f x = x)).card := by
    rw [Fintype.card_subtype]
  have hc : cyc (ret f M) = parts (SameCycle (ret f M)) := rfl
  have hfix : fixCount f = (Finset.univ.filter (fun x => f x = x)).card := rfl
  omega

theorem fpf_involution_count (f : Perm Z) (hf : ∀ x, f (f x) = x) (h1 : ∀ x, f x ≠ x) :
    Fintype.card Z = 2 * cyc f := by
  have := involution_count f hf
  have h0 : fixCount f = 0 := by
    unfold fixCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ h; exact h1 x h
  omega

end involutions

/-! ## §2 — one kept orbit -/

section kept

variable {Z : Type*} [Fintype Z] [DecidableEq Z] (β ι : Perm Z)
  (hι2 : ∀ x, ι (ι x) = x) (hι1 : ∀ x, ι x ≠ x) (hj2 : ∀ x, β (ι (β (ι x))) = x)

/-- `ι` turns a step of `β` into a step back. -/
theorem iota_beta (hι2 : ∀ x, ι (ι x) = x) (hj2 : ∀ x, β (ι (β (ι x))) = x) (x : Z) :
    ι (β x) = β⁻¹ (ι x) := by
  rw [Perm.eq_inv_iff_eq]
  have := hj2 (ι x)
  rw [hι2] at this
  exact this

theorem iota_beta_pow (hι2 : ∀ x, ι (ι x) = x) (hj2 : ∀ x, β (ι (β (ι x))) = x) (n : ℕ) (x : Z) :
    SameCycle β (ι x) (ι ((β ^ n) x)) := by
  induction n with
  | zero => exact SameCycle.refl _ _
  | succ n ih =>
      rw [pow_succ', Perm.mul_apply, iota_beta β ι hι2 hj2]
      exact Perm.sameCycle_symm_apply_right.mpr ih

/-- **F — `ι` carries an orbit of `β` onto an orbit of `β`.** -/
theorem iota_sameCycle (hι2 : ∀ x, ι (ι x) = x) (hj2 : ∀ x, β (ι (β (ι x))) = x) {x y : Z}
    (h : SameCycle β x y) : SameCycle β (ι x) (ι y) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  exact iota_beta_pow β ι hι2 hj2 n x

variable (x₀ : Z) (hkept : SameCycle β x₀ (ι x₀))

/-- The orbit of `x₀`. -/
abbrev O := {y // SameCycle β x₀ y}

theorem beta_keeps (y : Z) : SameCycle β x₀ (β y) ↔ SameCycle β x₀ y :=
  ⟨fun h => h.trans (sameCycle_of_pow 1 (by simp) : SameCycle β y (β y)).symm,
   fun h => h.trans (sameCycle_of_pow 1 (by simp))⟩

theorem iota_keeps (hι2 : ∀ x, ι (ι x) = x) (hj2 : ∀ x, β (ι (β (ι x))) = x)
    (hkept : SameCycle β x₀ (ι x₀)) (y : Z) : SameCycle β x₀ (ι y) ↔ SameCycle β x₀ y := by
  constructor
  · intro h
    have := iota_sameCycle β ι hι2 hj2 h
    rw [hι2] at this
    exact hkept.trans this
  · intro h
    exact hkept.trans (iota_sameCycle β ι hι2 hj2 h)

/-- The restrictions to the orbit. -/
noncomputable def βO : Perm (O β x₀) := β.subtypePerm (beta_keeps β x₀)

noncomputable def ιO (hι2 : ∀ x, ι (ι x) = x) (hj2 : ∀ x, β (ι (β (ι x))) = x)
    (hkept : SameCycle β x₀ (ι x₀)) : Perm (O β x₀) :=
  ι.subtypePerm (iota_keeps β ι x₀ hι2 hj2 hkept)

/-- **F — ON A KEPT ORBIT `β ι` FIXES EXACTLY TWO POINTS.** -/
theorem two_fixed_on_a_kept_orbit (hι2 : ∀ x, ι (ι x) = x) (hι1 : ∀ x, ι x ≠ x)
    (hj2 : ∀ x, β (ι (β (ι x))) = x) (hkept : SameCycle β x₀ (ι x₀)) :
    fixCount (βO β x₀ * ιO β ι x₀ hι2 hj2 hkept) = 2 := by
  set b := βO β x₀
  set i := ιO β ι x₀ hι2 hj2 hkept
  set j := b * i
  haveI : Nonempty (O β x₀) := ⟨⟨x₀, SameCycle.refl _ _⟩⟩
  have hi2 : ∀ y, i (i y) = y := fun y => Subtype.ext (hι2 y.1)
  have hi1 : ∀ y, i y ≠ y := fun y h => hι1 y.1 (congrArg Subtype.val h)
  have hjj : ∀ y, j (j y) = y := fun y => Subtype.ext (hj2 y.1)
  have hji : j * i = b := by
    refine Equiv.ext fun y => ?_
    simp [j, Perm.mul_apply, hi2]
  have hpow : ∀ (n : ℕ) (y : O β x₀), ((b ^ n) y).1 = (β ^ n) y.1 := by
    intro n y
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ← ih]; rfl
  have hbz : ∀ y z : O β x₀, SameCycle b y z := by
    intro y z
    obtain ⟨n, hn⟩ := (y.2.symm.trans z.2).exists_nat_pow_eq
    exact sameCycle_of_pow n (Subtype.ext (by rw [hpow, hn]))
  have hb1 : cyc b = 1 := parts_of_total hbz
  have hconn : ∀ y z, Relation.EqvGen (fun u v => v = j u ∨ v = i u) y z := by
    intro y z
    obtain ⟨n, rfl⟩ := (hbz y z).exists_nat_pow_eq
    induction n with
    | zero => exact Relation.EqvGen.refl _
    | succ n ih =>
        have hstep : b ((b ^ n) y) = j (i ((b ^ n) y)) := by rw [← hji]; rfl
        rw [pow_succ', Perm.mul_apply, hstep]
        exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.rel _ _ (Or.inr rfl)) (Relation.EqvGen.rel _ _ (Or.inl rfl)))
  have hbound := three_closures_bound j i hconn
  rw [hji, hb1] at hbound
  have hpar := cyc_mul_parity j i
  rw [hji, hb1] at hpar
  have hcj := involution_count j hjj
  have hci := fpf_involution_count i hi2 hi1
  omega

end kept

/-! ## §3 — the count -/

section count

variable {Z : Type*} [Fintype Z] [DecidableEq Z] (β ι : Perm Z)

/-- The orbits of `β` that `ι` keeps. -/
def keptOrbits : ℕ :=
  ((Finset.univ.image (part (SameCycle β))).filter (fun P => ∃ x ∈ P, ι x ∈ P)).card

/-- **F — a fixed point of `β ι` lies in an orbit of `β` that `ι` keeps.** -/
theorem fixed_in_kept (x : Z) (h : β (ι x) = x) : SameCycle β x (ι x) := by
  have : ι x = β⁻¹ x := by rw [Perm.eq_inv_iff_eq]; exact h
  rw [this]
  exact Perm.sameCycle_symm_apply_right.mpr (SameCycle.refl _ _)

/-- **F — on the orbit of a kept point, the fixed points of `β ι` are those of its restriction.** -/
theorem fiber_card (hι2 : ∀ x, ι (ι x) = x) (hι1 : ∀ x, ι x ≠ x)
    (hj2 : ∀ x, β (ι (β (ι x))) = x) (z : Z) (hkept : SameCycle β z (ι z)) :
    ((Finset.univ.filter (fun x => β (ι x) = x)).filter
      (fun x => part (SameCycle β) x = part (SameCycle β) z)).card = 2 := by
  have h2 := two_fixed_on_a_kept_orbit β ι z hι2 hι1 hj2 hkept
  unfold fixCount at h2
  rw [← h2, Finset.filter_filter]
  symm
  refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    refine ⟨congrArg Subtype.val hy, ?_⟩
    rw [part_eq_iff (sameCycle_equivalence β)]
    exact y.2.symm
  · intro a _ b _ h; exact Subtype.ext h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨⟨x, ((part_eq_iff (sameCycle_equivalence β) x z).mp hx.2).symm⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Subtype.ext hx.1

/-- **F — THE FIXED POINTS OF `β ι` ARE TWICE THE KEPT ORBITS.** -/
theorem fixed_eq_two_kept (hι2 : ∀ x, ι (ι x) = x) (hι1 : ∀ x, ι x ≠ x)
    (hj2 : ∀ x, β (ι (β (ι x))) = x) :
    fixCount (β * ι) = 2 * keptOrbits β ι := by
  unfold fixCount keptOrbits
  set S := Finset.univ.filter (fun x => (β * ι) x = x)
  rw [Finset.card_eq_sum_card_image (part (SameCycle β)) S]
  have himg : S.image (part (SameCycle β)) =
      (Finset.univ.image (part (SameCycle β))).filter (fun P => ∃ x ∈ P, ι x ∈ P) := by
    ext P
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, rfl⟩, x, mem_part.mpr (SameCycle.refl _ _),
        mem_part.mpr (fixed_in_kept β ι x hx)⟩
    · rintro ⟨⟨y, rfl⟩, z, hz, hiz⟩
      have hk : SameCycle β z (ι z) := (mem_part.mp hz).symm.trans (mem_part.mp hiz)
      have hc := fiber_card β ι hι2 hι1 hj2 z hk
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hc]; norm_num)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨x, hx.1, ?_⟩
      rw [hx.2]
      exact (part_eq_iff (sameCycle_equivalence β) z y).mpr (mem_part.mp hz).symm
  rw [himg, Finset.sum_congr rfl (g := fun _ => 2), Finset.sum_const, smul_eq_mul, mul_comm]
  intro P hP
  obtain ⟨⟨y, -, rfl⟩, z, hz, hiz⟩ := (Finset.mem_filter.mp hP).imp_left Finset.mem_image.mp
  have hk : SameCycle β z (ι z) := (mem_part.mp hz).symm.trans (mem_part.mp hiz)
  have hzy : part (SameCycle β) z = part (SameCycle β) y :=
    (part_eq_iff (sameCycle_equivalence β) z y).mpr (mem_part.mp hz).symm
  have := fiber_card β ι hι2 hι1 hj2 z hk
  rw [hzy] at this
  simpa [S] using this

/-- **F (capstone, abstract) — A TWO-SIDED COLLISION COUNTS ITS FOLDS.** For a walk `β` and a
fixed-point-free involution `ι` with `β ι` an involution, the orbits of `β ι` exceed those of `ι` by
exactly the orbits of `β` that `ι` keeps. -/
theorem a_two_sided_collision_counts_its_folds (hι2 : ∀ x, ι (ι x) = x) (hι1 : ∀ x, ι x ≠ x)
    (hj2 : ∀ x, β (ι (β (ι x))) = x) :
    (cyc (β * ι) : ℤ) - cyc ι = keptOrbits β ι := by
  have hj := involution_count (β * ι) (fun x => hj2 x)
  have hi := fpf_involution_count ι hι2 hι1
  have hf := fixed_eq_two_kept β ι hι2 hι1 hj2
  omega

end count

/-! ## §4 — the collision -/

section collision

open RET.Convergence.TheRimCarriesTheCollisionsCount
open RET.Convergence.TheCollisionReroutesTheCrossingByFirstReturn
  (crossing' face' vertex' count meetsC crossing'_involutive psi sameCycle_ret_iff)

variable {X : Type*} [Fintype X] [DecidableEq X]
variable (ρ σ γ : Perm X) (K : X → Prop) [DecidablePred K] (hρK : ∀ x, K (ρ x) ↔ K x)

/-- **F (capstone) — Δχ = f − χ(R) FOR A TWO-SIDED COLLISION.** When the edge pairing on the rim fixes
nothing and the first return `j` of the new vertex walk to the rim is an involution, the count changes
by the number of rim circles the edge pairing keeps, less the collided part's count. -/
theorem delta_chi_is_folds_less_the_collided_part (hγK : ∀ x, K x → γ x = x)
    (hγ2 : ∀ x, γ (γ x) = x) (hσ2 : ∀ x, σ (σ x) = x)
    (hι1 : ∀ x, iota σ γ K hγK hγ2 hσ2 x ≠ x)
    (hj2 : ∀ x, jmap ρ σ γ K hρK hγK hγ2 hσ2 (jmap ρ σ γ K hρK hγK hγ2 hσ2 x) = x) :
    count (face' ρ K hρK) (crossing' σ γ K) (vertex' ρ σ γ K hρK) - count ρ σ (σ * ρ) =
      (keptOrbits (beta ρ σ γ K hρK hγK hγ2 hσ2) (iota σ γ K hγK hγ2 hσ2) : ℤ) -
        ((meetsC K ρ : ℤ) - meetsC K σ + meetsC K (σ * ρ)) := by
  have hι2 : ∀ x, iota σ γ K hγK hγ2 hσ2 (iota σ γ K hγK hγ2 hσ2 x) = x := fun x =>
    Subtype.ext (crossing'_involutive σ γ K hγK hγ2 hσ2 x.1)
  have hj := j_eq ρ σ γ K hρK hγK hγ2 hσ2
  have hj2' : ∀ x, beta ρ σ γ K hρK hγK hγ2 hσ2 (iota σ γ K hγK hγ2 hσ2
      (beta ρ σ γ K hρK hγK hγ2 hσ2 (iota σ γ K hγK hγ2 hσ2 x))) = x := by
    intro x; have := hj2 x; rw [hj] at this; exact this
  rw [(the_rim_carries_the_collisions_count ρ σ γ K hρK hγK hγ2 hσ2).2.2, hj,
    a_two_sided_collision_counts_its_folds _ _ hι2 hι1 hj2']

/-- **F — THE REROUTED CROSSING FIXES NOTHING** when the crossing fixes nothing and the gluing fixes
nothing outside the kept part: a fixed point would lie on an orbit of `σγ` that `σ` pairs without
remainder, so even, and on which `γ` fixes exactly that point, so odd. -/
theorem crossing'_fixes_nothing (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hσ2 : ∀ x, σ (σ x) = x) (hσ1 : ∀ x, σ x ≠ x) (hγ1 : ∀ x, ¬ K x → γ x ≠ x)
    (x : {x // K x}) : crossing' σ γ K x ≠ x := by
  intro hx
  set ψ := psi σ γ with hψ
  have hγψ : ∀ y, γ (ψ y) = ψ⁻¹ (γ y) := by
    intro y; rw [Perm.eq_inv_iff_eq, hψ]; unfold psi; simp [Perm.mul_apply, hγ2, hσ2]
  have hσψ : ∀ y, σ y = ψ (γ y) := by intro y; rw [hψ]; unfold psi; simp [Perm.mul_apply, hγ2]
  have hγx : γ x.1 = x.1 := hγK x.1 x.2
  have hγpow : ∀ n : ℕ, SameCycle ψ x.1 (γ ((ψ ^ n) x.1)) := by
    intro n
    induction n with
    | zero => rw [pow_zero, Perm.one_apply, hγx]
    | succ n ih =>
        rw [pow_succ', Perm.mul_apply, hγψ]
        exact Perm.sameCycle_symm_apply_right.mpr ih
  have hγO : ∀ y, SameCycle ψ x.1 y → SameCycle ψ x.1 (γ y) := by
    intro y hy; obtain ⟨n, rfl⟩ := hy.exists_nat_pow_eq; exact hγpow n
  have hσO : ∀ y, SameCycle ψ x.1 y → SameCycle ψ x.1 (σ y) := by
    intro y hy
    rw [hσψ]
    exact (hγO y hy).trans (sameCycle_of_pow 1 (by simp))
  have hγk : ∀ y, SameCycle ψ x.1 (γ y) ↔ SameCycle ψ x.1 y :=
    fun y => ⟨fun h => by have := hγO _ h; rwa [hγ2] at this, hγO y⟩
  have hσk : ∀ y, SameCycle ψ x.1 (σ y) ↔ SameCycle ψ x.1 y :=
    fun y => ⟨fun h => by have := hσO _ h; rwa [hσ2] at this, hσO y⟩
  let σO : Perm {y // SameCycle ψ x.1 y} := σ.subtypePerm hσk
  let γO : Perm {y // SameCycle ψ x.1 y} := γ.subtypePerm hγk
  have heven := fpf_involution_count σO (fun y => Subtype.ext (hσ2 y.1))
    (fun y h => hσ1 y.1 (congrArg Subtype.val h))
  have hodd := involution_count γO (fun y => Subtype.ext (hγ2 y.1))
  have hfix : fixCount γO = 1 := by
    unfold fixCount
    rw [Finset.card_eq_one]
    refine ⟨⟨x.1, SameCycle.refl _ _⟩, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hy
      have hKy : K y.1 := by
        by_contra hK; exact hγ1 y.1 hK (congrArg Subtype.val hy)
      have hsc : SameCycle (crossing' σ γ K) x ⟨y.1, hKy⟩ :=
        (sameCycle_ret_iff (psi σ γ) K x ⟨y.1, hKy⟩).mpr y.2
      obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
      rw [pow_fixed _ x hx n] at hn
      exact Subtype.ext (congrArg Subtype.val hn).symm
    · intro hy; rw [hy]; exact Subtype.ext hγx
  omega

/-- **F (capstone) — Δχ = f − χ(R) FOR A TWO-SIDED COLLISION, from the inputs alone.** With the
crossing fixing nothing and the gluing fixing nothing outside the kept part, when the first return `j`
of the new vertex walk to the rim is an involution, the count changes by the number of rim circles the
edge pairing keeps, less the collided part's count. -/
theorem delta_chi_two_sided (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hσ2 : ∀ x, σ (σ x) = x) (hσ1 : ∀ x, σ x ≠ x) (hγ1 : ∀ x, ¬ K x → γ x ≠ x)
    (hj2 : ∀ x, jmap ρ σ γ K hρK hγK hγ2 hσ2 (jmap ρ σ γ K hρK hγK hγ2 hσ2 x) = x) :
    count (face' ρ K hρK) (crossing' σ γ K) (vertex' ρ σ γ K hρK) - count ρ σ (σ * ρ) =
      (keptOrbits (beta ρ σ γ K hρK hγK hγ2 hσ2) (iota σ γ K hγK hγ2 hσ2) : ℤ) -
        ((meetsC K ρ : ℤ) - meetsC K σ + meetsC K (σ * ρ)) :=
  delta_chi_is_folds_less_the_collided_part ρ σ γ K hρK hγK hγ2 hσ2
    (fun y h => crossing'_fixes_nothing σ γ K hγK hγ2 hσ2 hσ1 hγ1 y.1 (congrArg Subtype.val h))
    hj2

end collision

/-! ## Axiom footprint -/

#print axioms involution_count
#print axioms two_fixed_on_a_kept_orbit
#print axioms fixed_eq_two_kept
#print axioms a_two_sided_collision_counts_its_folds
#print axioms delta_chi_is_folds_less_the_collided_part
#print axioms crossing'_fixes_nothing
#print axioms delta_chi_two_sided

end RET.Convergence.ATwoSidedCollisionCountsItsFolds
