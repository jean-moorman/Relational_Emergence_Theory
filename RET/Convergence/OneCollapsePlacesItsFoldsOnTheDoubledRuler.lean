/-
Copyright (c) 2026 RET program. GPL-3.0.

# OneCollapsePlacesItsFoldsOnTheDoubledRuler — in the collapse, the rerouted crossing read forward (the
  crossing after the gluing) and read back (the gluing after the crossing) are one map on the kept
  flags, because the gluing fixes every kept flag; it fixes only rim flags, and fixes exactly the rim
  flags the edge pairing fixes. For a walk `β` and an involution `ι` with `β ι` an involution, on every
  orbit of `β` that `ι` keeps, `β ι` and `ι` together fix exactly two points, and on every other orbit
  none; so with each fixed rim flag counted once more, the change of count is the kept rim circles less
  the collided part's count, and for every collision twice the change is the sum over the merged rim
  vertices of two less their size, plus the fixed rim flags, less twice the collided part's count

## §1 — the two readings are one

`ret (σγ) K = ret (γσ) K` (`the_two_readings_are_one`), and it is an involution.

## §2 — what the rerouted crossing fixes

Only rim flags (`fixed_is_rim`); its fixed count is the edge pairing's (`fix_crossing'_eq_fix_iota`).

## §3 — a kept orbit has two fixed points in all

`β ι` and `ι` together fix exactly two points of a kept orbit (`two_fixed_in_all_on_a_kept_orbit`),
none of any other (`fixed_points_lie_in_kept_orbits`), so twice the kept orbits in all
(`fixed_in_all_eq_two_kept`), and `cyc (β ι) − cyc ι + fix ι = kept` (`folds_count`).

## §4 — the collapse

`the_collapse_counts_its_folds` (two-sided); `the_collapse_counts_its_junctions` (every collision).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.ATwoSidedCollisionCountsItsFolds
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.OneCollapsePlacesItsFoldsOnTheDoubledRuler

open Equiv Equiv.Perm
open RET.Convergence.TheExchangesThatConnectMustReturn
  (cyc part parts mem_part part_eq_iff sameCycle_equivalence sameCycle_of_pow three_closures_bound
   parts_of_total)
open RET.Convergence.TheCollisionReroutesTheCrossingByFirstReturn
  (ret ret_conj psi crossing' face' vertex' count meetsC crossing'_involutive vertex'_eq
   sameCycle_ret_iff)
open RET.Convergence.TheRimCarriesTheCollisionsCount
  (Rim iota jmap beta crossing'_off_rim crossing'_keeps_rim j_eq the_rim_carries_the_collisions_count)
open RET.Convergence.ATwoSidedCollisionCountsItsFolds
  (fixCount involution_count keptOrbits fixed_in_kept βO ιO iota_keeps)
open RET.Convergence.EachExchangeMovesTheClosuresByOne (cyc_mul_parity)
open RET.Convergence.TheStarsCountingIdentity (sum_card_parts)

/-! ## §1 — the two readings are one -/

section readings

variable {X : Type*} [Fintype X] [DecidableEq X] (σ γ : Perm X) (K : X → Prop) [DecidablePred K]

/-- **F — THE TWO READINGS ARE ONE.** The first return to the kept flags of the crossing after the
gluing and of the gluing after the crossing are the same map, and it is an involution: the gluing fixes
every kept flag. -/
theorem the_two_readings_are_one (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hσ2 : ∀ x, σ (σ x) = x) :
    ret (σ * γ) K = ret (γ * σ) K ∧ ∀ x, crossing' σ γ K (crossing' σ γ K x) = x := by
  have hγinv : γ⁻¹ = γ := inv_eq_of_mul_eq_one_right (Equiv.ext fun x => by simp [hγ2])
  have hkeep : ∀ x, K (γ x) ↔ K x :=
    RET.Convergence.TheCollisionReroutesTheCrossingByFirstReturn.gamma_keeps γ K hγK hγ2
  have hc : γ * σ = γ * (σ * γ) * γ⁻¹ := by
    rw [hγinv, mul_assoc, mul_assoc, show γ * γ = 1 from Equiv.ext fun x => by simp [hγ2], mul_one]
  refine ⟨?_, crossing'_involutive σ γ K hγK hγ2 hσ2⟩
  rw [hc, ret_conj K (σ * γ) γ hγK hkeep]

end readings

/-! ## §2 — what the rerouted crossing fixes -/

section fixes

variable {X : Type*} [Fintype X] [DecidableEq X] (σ γ : Perm X) (K : X → Prop) [DecidablePred K]

/-- **F — THE REROUTED CROSSING FIXES ONLY RIM FLAGS.** -/
theorem fixed_is_rim (hγK : ∀ x, K x → γ x = x) (hσ1 : ∀ x, σ x ≠ x) (x : {x // K x})
    (h : crossing' σ γ K x = x) : Rim σ K x := by
  by_contra hx
  have := crossing'_off_rim σ γ K hγK x hx
  rw [h] at this
  exact hσ1 x.1 this.symm

/-- **F — ITS FIXED FLAGS ARE THE EDGE PAIRING'S.** -/
theorem fix_crossing'_eq_fix_iota (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hσ2 : ∀ x, σ (σ x) = x) (hσ1 : ∀ x, σ x ≠ x) :
    fixCount (crossing' σ γ K) = fixCount (iota σ γ K hγK hγ2 hσ2) := by
  unfold fixCount
  symm
  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact congrArg Subtype.val hx
  · intro a _ b _ h; exact Subtype.ext h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨⟨y, fixed_is_rim σ γ K hγK hσ1 y hy⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Subtype.ext hy

end fixes

/-! ## §3 — a kept orbit has two fixed points in all -/

section kept

variable {Z : Type*} [Fintype Z] [DecidableEq Z] (β ι : Perm Z)

/-- **F — ON A KEPT ORBIT, `β ι` AND `ι` TOGETHER FIX EXACTLY TWO POINTS.** -/
theorem two_fixed_in_all_on_a_kept_orbit (hι2 : ∀ x, ι (ι x) = x)
    (hj2 : ∀ x, β (ι (β (ι x))) = x) (x₀ : Z) (hkept : SameCycle β x₀ (ι x₀)) :
    fixCount (βO β x₀ * ιO β ι x₀ hι2 hj2 hkept) + fixCount (ιO β ι x₀ hι2 hj2 hkept) = 2 := by
  set b := βO β x₀
  set i := ιO β ι x₀ hι2 hj2 hkept
  set j := b * i
  haveI : Nonempty {y // SameCycle β x₀ y} := ⟨⟨x₀, SameCycle.refl _ _⟩⟩
  have hi2 : ∀ y, i (i y) = y := fun y => Subtype.ext (hι2 y.1)
  have hjj : ∀ y, j (j y) = y := fun y => Subtype.ext (hj2 y.1)
  have hji : j * i = b := by
    refine Equiv.ext fun y => ?_
    simp [j, Perm.mul_apply, hi2]
  have hpow : ∀ (n : ℕ) (y : {y // SameCycle β x₀ y}), ((b ^ n) y).1 = (β ^ n) y.1 := by
    intro n y
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ← ih]; rfl
  have hbz : ∀ y z : {y // SameCycle β x₀ y}, SameCycle b y z := by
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
  have hci := involution_count i hi2
  omega

/-- **F — a fixed point of `ι` lies in an orbit of `β` that `ι` keeps.** -/
theorem iota_fixed_in_kept (x : Z) (h : ι x = x) : SameCycle β x (ι x) := by
  rw [h]

/-- The fibre over a kept orbit of the fixed points of a map, read on the orbit. -/
theorem fiber_eq (hι2 : ∀ x, ι (ι x) = x) (hj2 : ∀ x, β (ι (β (ι x))) = x) (z : Z)
    (hk : SameCycle β z (ι z)) (f : Perm Z) (fO : Perm {y // SameCycle β z y})
    (hf : ∀ y, (fO y).1 = f y.1) :
    ((Finset.univ.filter (fun x => f x = x)).filter
      (fun x => part (SameCycle β) x = part (SameCycle β) z)).card = fixCount fO := by
  unfold fixCount
  rw [Finset.filter_filter]
  symm
  refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    refine ⟨by rw [← hf, hy], ?_⟩
    rw [part_eq_iff (sameCycle_equivalence β)]
    exact y.2.symm
  · intro a _ b _ h; exact Subtype.ext h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨⟨x, ((part_eq_iff (sameCycle_equivalence β) x z).mp hx.2).symm⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Subtype.ext (by rw [hf]; exact hx.1)

/-- **F — `β ι` AND `ι` TOGETHER FIX TWICE THE KEPT ORBITS.** -/
theorem fixed_in_all_eq_two_kept (hι2 : ∀ x, ι (ι x) = x) (hj2 : ∀ x, β (ι (β (ι x))) = x) :
    fixCount (β * ι) + fixCount ι = 2 * keptOrbits β ι := by
  unfold fixCount keptOrbits
  set Kset := (Finset.univ.image (part (SameCycle β))).filter (fun P => ∃ x ∈ P, ι x ∈ P)
  have hinS : ∀ x ∈ Finset.univ.filter (fun x => (β * ι) x = x), part (SameCycle β) x ∈ Kset := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Kset, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨x, rfl⟩, x, mem_part.mpr (SameCycle.refl _ _),
      mem_part.mpr (fixed_in_kept β ι x hx)⟩
  have hinT : ∀ x ∈ Finset.univ.filter (fun x => ι x = x), part (SameCycle β) x ∈ Kset := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Kset, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨x, rfl⟩, x, mem_part.mpr (SameCycle.refl _ _),
      mem_part.mpr (iota_fixed_in_kept β ι x hx)⟩
  rw [Finset.card_eq_sum_card_fiberwise hinS, Finset.card_eq_sum_card_fiberwise hinT,
    ← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => 2), Finset.sum_const,
    smul_eq_mul, mul_comm]
  intro P hP
  simp only [Kset, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hP
  obtain ⟨⟨y, rfl⟩, z, hz, hiz⟩ := hP
  have hk : SameCycle β z (ι z) := (mem_part.mp hz).symm.trans (mem_part.mp hiz)
  have hzy : part (SameCycle β) z = part (SameCycle β) y :=
    (part_eq_iff (sameCycle_equivalence β) z y).mpr (mem_part.mp hz).symm
  rw [← hzy, fiber_eq β ι hι2 hj2 z hk (β * ι) (βO β z * ιO β ι z hι2 hj2 hk) (fun _ => rfl),
    fiber_eq β ι hι2 hj2 z hk ι (ιO β ι z hι2 hj2 hk) (fun _ => rfl)]
  exact two_fixed_in_all_on_a_kept_orbit β ι hι2 hj2 z hk

/-- **F — WITH EACH FIXED POINT OF `ι` COUNTED ONCE MORE, THE ORBITS OF `β ι` EXCEED THOSE OF `ι` BY THE
KEPT ORBITS.** -/
theorem folds_count (hι2 : ∀ x, ι (ι x) = x) (hj2 : ∀ x, β (ι (β (ι x))) = x) :
    (cyc (β * ι) : ℤ) - cyc ι + fixCount ι = keptOrbits β ι := by
  have hj := involution_count (β * ι) (fun x => hj2 x)
  have hi := involution_count ι hι2
  have hf := fixed_in_all_eq_two_kept β ι hι2 hj2
  omega

/-- **F — TWICE THE ORBITS OF `j` LESS THOSE OF AN INVOLUTION `ι`, WITH `ι`'S FIXED POINTS COUNTED
TWICE MORE, IS THE SUM OVER `j`'S ORBITS OF TWO LESS THEIR SIZE PLUS `ι`'S FIXED POINTS.** -/
theorem junction_sum_with_folds (ι j : Perm Z) (hι2 : ∀ x, ι (ι x) = x) :
    2 * ((cyc j : ℤ) - cyc ι + fixCount ι) =
      (∑ P ∈ Finset.univ.image (part (SameCycle j)), (2 - (P.card : ℤ))) + fixCount ι := by
  have hι := involution_count ι hι2
  have hsum := sum_card_parts (sameCycle_equivalence j)
  have hcast : (∑ P ∈ Finset.univ.image (part (SameCycle j)), (P.card : ℤ)) =
      (Fintype.card Z : ℤ) := by exact_mod_cast hsum
  have hE : (Finset.univ.image (part (SameCycle j))).card = cyc j := rfl
  rw [Finset.sum_sub_distrib, Finset.sum_const, hE, nsmul_eq_mul, hcast]
  omega

end kept

/-! ## §4 — the collapse -/

section collapse

variable {X : Type*} [Fintype X] [DecidableEq X]
variable (ρ σ γ : Perm X) (K : X → Prop) [DecidablePred K] (hρK : ∀ x, K (ρ x) ↔ K x)

/-- **F (capstone) — THE COLLAPSE COUNTS ITS FOLDS.** One surgery, with no condition on where the
gluing fixes collided flags: when the first return `j` is an involution, the count — with each flag the
rerouted crossing fixes counted once more — changes by the kept rim circles less the collided part's
count. -/
theorem the_collapse_counts_its_folds (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hσ2 : ∀ x, σ (σ x) = x) (hσ1 : ∀ x, σ x ≠ x)
    (hj2 : ∀ x, jmap ρ σ γ K hρK hγK hγ2 hσ2 (jmap ρ σ γ K hρK hγK hγ2 hσ2 x) = x) :
    count (face' ρ K hρK) (crossing' σ γ K) (vertex' ρ σ γ K hρK) +
        fixCount (crossing' σ γ K) - count ρ σ (σ * ρ) =
      (keptOrbits (beta ρ σ γ K hρK hγK hγ2 hσ2) (iota σ γ K hγK hγ2 hσ2) : ℤ) -
        ((meetsC K ρ : ℤ) - meetsC K σ + meetsC K (σ * ρ)) := by
  have hd := (the_rim_carries_the_collisions_count ρ σ γ K hρK hγK hγ2 hσ2).2.2
  have hj := j_eq ρ σ γ K hρK hγK hγ2 hσ2
  have hfix := fix_crossing'_eq_fix_iota σ γ K hγK hγ2 hσ2 hσ1
  have hι2 : ∀ x, iota σ γ K hγK hγ2 hσ2 (iota σ γ K hγK hγ2 hσ2 x) = x := fun x =>
    Subtype.ext (crossing'_involutive σ γ K hγK hγ2 hσ2 x.1)
  have hj2' : ∀ x, beta ρ σ γ K hρK hγK hγ2 hσ2 (iota σ γ K hγK hγ2 hσ2
      (beta ρ σ γ K hρK hγK hγ2 hσ2 (iota σ γ K hγK hγ2 hσ2 x))) = x := by
    intro x; have := hj2 x; rw [hj] at this; exact this
  have hf := folds_count _ _ hι2 hj2'
  rw [hj] at hd
  rw [hfix]
  linarith

/-- **F (capstone) — THE COLLAPSE COUNTS ITS JUNCTIONS.** For every collision: twice the change of
count, with each fixed flag counted once more, is the sum over the merged rim vertices of two less the
rim flags each holds, plus the rim flags the edge pairing fixes, less twice the collided part's
count. -/
theorem the_collapse_counts_its_junctions (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hσ2 : ∀ x, σ (σ x) = x) (hσ1 : ∀ x, σ x ≠ x) :
    2 * (count (face' ρ K hρK) (crossing' σ γ K) (vertex' ρ σ γ K hρK) +
        fixCount (crossing' σ γ K) - count ρ σ (σ * ρ)) =
      (∑ P ∈ Finset.univ.image (part (SameCycle (jmap ρ σ γ K hρK hγK hγ2 hσ2))),
        (2 - (P.card : ℤ))) + fixCount (iota σ γ K hγK hγ2 hσ2) -
        2 * ((meetsC K ρ : ℤ) - meetsC K σ + meetsC K (σ * ρ)) := by
  have hd := (the_rim_carries_the_collisions_count ρ σ γ K hρK hγK hγ2 hσ2).2.2
  have hfix := fix_crossing'_eq_fix_iota σ γ K hγK hγ2 hσ2 hσ1
  have hs := junction_sum_with_folds (iota σ γ K hγK hγ2 hσ2) (jmap ρ σ γ K hρK hγK hγ2 hσ2)
    (fun x => Subtype.ext (crossing'_involutive σ γ K hγK hγ2 hσ2 x.1))
  rw [hfix]
  linarith

end collapse

/-! ## Axiom footprint -/

#print axioms the_two_readings_are_one
#print axioms fixed_is_rim
#print axioms fix_crossing'_eq_fix_iota
#print axioms two_fixed_in_all_on_a_kept_orbit
#print axioms fixed_in_all_eq_two_kept
#print axioms folds_count
#print axioms junction_sum_with_folds
#print axioms the_collapse_counts_its_folds
#print axioms the_collapse_counts_its_junctions

end RET.Convergence.OneCollapsePlacesItsFoldsOnTheDoubledRuler
