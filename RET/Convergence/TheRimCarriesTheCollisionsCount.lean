/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheRimCarriesTheCollisionsCount — after a collision, the kept flags whose crossing leaves the kept
  part (the rim) are kept by the rerouted crossing, which pairs them (`ι`); the first return of the
  kept turn after the rerouted crossing to the rim (`j`) is the boundary walk `β` after `ι`, where
  `β` is the first return to the rim of the kept turn after the crossing that fixes the rim; the
  straddling edges are exactly the orbits of `ι` and the straddling vertices exactly the orbits of
  `j`; so the count changes by the orbits of `j` less those of `ι`, less the collided part's count

## §1 — orbit counts

Orbits meeting a set are counted by the image of the part map on that set (`orbits_meeting_eq_image`);
conjugating a closure moves the set (`orbits_meeting_conj`); the first return's orbits meeting a set
are the original orbits meeting it (`ret_orbits_meeting`); an orbit meeting `K` and its complement has
a point of `K` sent out of `K` (`exists_exit`).

## §2 — the rim

`Rim x` — the crossing of a kept flag leaves the kept part. Off the rim the rerouted crossing is the
crossing (`crossing'_off_rim`), and it keeps the rim (`crossing'_keeps_rim`); its restriction is `ι`.

## §3 — the walk

`τ` is the rerouted crossing with the rim fixed (`tau`); the rerouted crossing is `τ` after `ι` (on the
rim) (`crossing'_eq`); `β` is the first return of the kept turn after `τ` to the rim; and the first
return `j` of the kept turn after the rerouted crossing is `β` after `ι` (`j_eq`).

## §4 — the count

The straddling edges are the orbits of `ι` (`straddle_psi_eq`), the straddling vertices those of `j`
(`straddle_theta_eq`), and

  > `count' − count = (cyc j − cyc ι) − (faces − edges + vertices of the collided part)`
  > (`the_rim_carries_the_collisions_count`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheCollisionReroutesTheCrossingByFirstReturn
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.TheRimCarriesTheCollisionsCount

open Equiv Equiv.Perm
open RET.Convergence.TheExchangesThatConnectMustReturn
  (cyc part parts mem_part part_eq_iff sameCycle_equivalence sameCycle_of_pow)
open RET.Convergence.TheCollisionReroutesTheCrossingByFirstReturn

/-! ## §1 — orbit counts -/

section counts

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The orbits of `f` meeting `Q`. -/
def orbitsMeeting (f : Perm Y) (Q : Y → Prop) [DecidablePred Q] : ℕ :=
  ((Finset.univ.image (part (SameCycle f))).filter (fun P => ∃ z ∈ P, Q z)).card

/-- **F — two maps with the same kernel on a finset have images of one size.** -/
theorem card_image_congr {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (s : Finset α)
    (f : α → β) (g : α → γ) (h : ∀ a ∈ s, ∀ b ∈ s, f a = f b ↔ g a = g b) :
    (s.image f).card = (s.image g).card := by
  classical
  refine Finset.card_bij (fun b hb => g (Classical.choose (Finset.mem_image.mp hb))) ?_ ?_ ?_
  · intro b hb
    exact Finset.mem_image_of_mem g (Classical.choose_spec (Finset.mem_image.mp hb)).1
  · intro b₁ hb₁ b₂ hb₂ he
    have s1 := Classical.choose_spec (Finset.mem_image.mp hb₁)
    have s2 := Classical.choose_spec (Finset.mem_image.mp hb₂)
    rw [← s1.2, ← s2.2]
    exact (h _ s1.1 _ s2.1).mpr he
  · intro c hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
    refine ⟨f a, Finset.mem_image_of_mem f ha, ?_⟩
    have s := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem f ha))
    exact (h _ s.1 _ ha).mp s.2

/-- **F — the orbits meeting `Q` are the image of the part map on `Q`.** -/
theorem orbits_meeting_eq_image (f : Perm Y) (Q : Y → Prop) [DecidablePred Q] :
    orbitsMeeting f Q = (Finset.univ.image (fun y : {y // Q y} => part (SameCycle f) y.1)).card := by
  unfold orbitsMeeting
  congr 1
  ext P
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
  constructor
  · rintro ⟨⟨y, rfl⟩, z, hz, hQ⟩
    exact ⟨z, hQ, (part_eq_iff (sameCycle_equivalence f) z y).mpr (mem_part.mp hz).symm⟩
  · rintro ⟨z, hQ, rfl⟩
    exact ⟨⟨z, rfl⟩, z, mem_part.mpr (SameCycle.refl _ _), hQ⟩

/-- **F — conjugating a closure moves the set it is counted against.** -/
theorem orbits_meeting_conj (f g : Perm Y) (Q : Y → Prop) [DecidablePred Q] :
    orbitsMeeting (g * f * g⁻¹) Q = orbitsMeeting f (fun y => Q (g y)) := by
  rw [orbits_meeting_eq_image, orbits_meeting_eq_image]
  have himg : (Finset.univ.image (fun y : {y // Q y} => part (SameCycle (g * f * g⁻¹)) y.1)) =
      (Finset.univ.image (fun y : {y // Q (g y)} => part (SameCycle (g * f * g⁻¹)) (g y.1))) := by
    ext P
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨⟨g⁻¹ y.1, by simpa using y.2⟩, by simp⟩
    · rintro ⟨y, rfl⟩; exact ⟨⟨g y.1, y.2⟩, rfl⟩
  rw [himg]
  apply card_image_congr
  intro a _ b _
  rw [part_eq_iff (sameCycle_equivalence _), part_eq_iff (sameCycle_equivalence _),
    Equiv.Perm.sameCycle_conj]
  simp

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **F — THE FIRST RETURN'S ORBITS MEETING A SET ARE THE ORIGINAL ORBITS MEETING IT.** -/
theorem ret_orbits_meeting (Φ : Perm X) (K : X → Prop) [DecidablePred K]
    (Q : {x // K x} → Prop) [DecidablePred Q] :
    orbitsMeeting (ret Φ K) Q =
      ((Finset.univ.image (part (SameCycle Φ))).filter
        (fun P => ∃ x : {x // K x}, x.1 ∈ P ∧ Q x)).card := by
  rw [orbits_meeting_eq_image]
  rw [card_image_congr _ _ (fun y : {y // Q y} => part (SameCycle Φ) y.1.1) (fun a _ b _ => by
    rw [part_eq_iff (sameCycle_equivalence _), part_eq_iff (sameCycle_equivalence _),
      sameCycle_ret_iff])]
  congr 1
  ext P
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
  constructor
  · rintro ⟨x, hK, hQ, rfl⟩
    exact ⟨⟨x, rfl⟩, x, hK, mem_part.mpr (SameCycle.refl _ _), hQ⟩
  · rintro ⟨⟨y, rfl⟩, x, hK, hx, hQ⟩
    exact ⟨x, hK, hQ, (part_eq_iff (sameCycle_equivalence Φ) x y).mpr (mem_part.mp hx).symm⟩

/-- **F — AN ORBIT MEETING `K` AND ITS COMPLEMENT HAS A POINT OF `K` SENT OUT OF `K`.** -/
theorem exists_exit (Φ : Perm X) (K : X → Prop) [DecidablePred K] (y z : X) (hy : K y)
    (hz : ¬ K z) (h : SameCycle Φ y z) : ∃ x, K x ∧ ¬ K (Φ x) ∧ SameCycle Φ y x := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  have hex : ∃ m, ¬ K ((Φ ^ m) y) := ⟨n, by rw [hn]; exact hz⟩
  set m := Nat.find hex with hm
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exfalso; have := Nat.find_spec hex; rw [← hm, h0, pow_zero] at this; exact this hy
    · exact h0
  have hprev : K ((Φ ^ (m - 1)) y) := by
    by_contra hc; exact absurd (Nat.find_min' hex hc) (by omega)
  refine ⟨(Φ ^ (m - 1)) y, hprev, ?_, sameCycle_of_pow _ rfl⟩
  have := Nat.find_spec hex
  rw [← hm] at this
  rwa [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hmpos]

end counts

/-! ## §2 — the rim -/

section rim

variable {X : Type*} [Fintype X] [DecidableEq X]
variable (ρ σ γ : Perm X) (K : X → Prop) [DecidablePred K] (hρK : ∀ x, K (ρ x) ↔ K x)

/-- A kept flag is on the **rim** when its crossing leaves the kept part. -/
def Rim (x : {x // K x}) : Prop := ¬ K (σ x.1)

instance : DecidablePred (Rim σ K) := fun x => by unfold Rim; infer_instance

theorem psi_apply_kept (hγK : ∀ x, K x → γ x = x) (x : X) (hx : K x) : psi σ γ x = σ x := by
  unfold psi; rw [Perm.mul_apply, hγK x hx]

/-- **F — off the rim the rerouted crossing is the crossing.** -/
theorem crossing'_off_rim (hγK : ∀ x, K x → γ x = x) (x : {x // K x}) (hx : ¬ Rim σ K x) :
    (crossing' σ γ K x).1 = σ x.1 := by
  have hK : K (σ x.1) := not_not.mp hx
  have ht : time (psi σ γ) K x = 1 := by
    unfold time
    rw [Nat.find_eq_iff]
    refine ⟨⟨one_pos, by rw [pow_one, psi_apply_kept σ γ K hγK x.1 x.2]; exact hK⟩, ?_⟩
    intro n hn ⟨hn0, _⟩; omega
  show (ret (psi σ γ) K x).1 = σ x.1
  rw [ret_val, ht, pow_one, psi_apply_kept σ γ K hγK x.1 x.2]

/-- **F — THE REROUTED CROSSING KEEPS THE RIM.** -/
theorem crossing'_keeps_rim (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hσ2 : ∀ x, σ (σ x) = x) (x : {x // K x}) :
    Rim σ K (crossing' σ γ K x) ↔ Rim σ K x := by
  have hinv := crossing'_involutive σ γ K hγK hγ2 hσ2
  constructor
  · intro h
    by_contra hx
    apply h
    rw [crossing'_off_rim σ γ K hγK x hx, hσ2]
    exact x.2
  · intro h
    by_contra hy
    apply h
    have := crossing'_off_rim σ γ K hγK (crossing' σ γ K x) hy
    rw [hinv] at this
    rw [this, hσ2]
    exact (crossing' σ γ K x).2

/-- **The edge pairing on the rim**: the rerouted crossing, restricted. -/
noncomputable def iota (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hσ2 : ∀ x, σ (σ x) = x) : Perm {x : {x // K x} // Rim σ K x} :=
  (crossing' σ γ K).subtypePerm (crossing'_keeps_rim σ γ K hγK hγ2 hσ2)

/-- The edge pairing, extended by the identity off the rim. -/
noncomputable def iotaHat (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hσ2 : ∀ x, σ (σ x) = x) : Perm {x // K x} :=
  ofSubtype (iota σ γ K hγK hγ2 hσ2)

/-! ## §3 — the walk -/

/-- **`τ`**: the rerouted crossing with the rim fixed. -/
noncomputable def tau (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hσ2 : ∀ x, σ (σ x) = x) : Perm {x // K x} :=
  crossing' σ γ K * iotaHat σ γ K hγK hγ2 hσ2

theorem iotaHat_on (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hσ2 : ∀ x, σ (σ x) = x) (x : {x // K x}) (hx : Rim σ K x) :
    iotaHat σ γ K hγK hγ2 hσ2 x = crossing' σ γ K x := by
  unfold iotaHat; rw [ofSubtype_apply_of_mem _ hx]; rfl

theorem iotaHat_off (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hσ2 : ∀ x, σ (σ x) = x) (x : {x // K x}) (hx : ¬ Rim σ K x) :
    iotaHat σ γ K hγK hγ2 hσ2 x = x := by
  unfold iotaHat; rw [ofSubtype_apply_of_not_mem _ hx]

/-- **F — `τ` fixes the rim and is the crossing off it.** -/
theorem tau_on_rim (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hσ2 : ∀ x, σ (σ x) = x) (x : {x // K x}) (hx : Rim σ K x) :
    tau σ γ K hγK hγ2 hσ2 x = x := by
  unfold tau
  rw [Perm.mul_apply, iotaHat_on σ γ K hγK hγ2 hσ2 x hx, crossing'_involutive σ γ K hγK hγ2 hσ2]

theorem tau_off_rim (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hσ2 : ∀ x, σ (σ x) = x) (x : {x // K x}) (hx : ¬ Rim σ K x) :
    (tau σ γ K hγK hγ2 hσ2 x).1 = σ x.1 := by
  unfold tau
  rw [Perm.mul_apply, iotaHat_off σ γ K hγK hγ2 hσ2 x hx, crossing'_off_rim σ γ K hγK x hx]

/-- **F — the rerouted crossing is `τ` after the edge pairing.** -/
theorem crossing'_eq (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hσ2 : ∀ x, σ (σ x) = x) :
    crossing' σ γ K = tau σ γ K hγK hγ2 hσ2 * iotaHat σ γ K hγK hγ2 hσ2 := by
  refine Equiv.ext fun x => ?_
  by_cases hx : Rim σ K x
  · rw [Perm.mul_apply, iotaHat_on σ γ K hγK hγ2 hσ2 x hx,
      tau_on_rim σ γ K hγK hγ2 hσ2 _ ((crossing'_keeps_rim σ γ K hγK hγ2 hσ2 x).mpr hx)]
  · apply Subtype.ext
    rw [Perm.mul_apply, iotaHat_off σ γ K hγK hγ2 hσ2 x hx, tau_off_rim σ γ K hγK hγ2 hσ2 x hx,
      crossing'_off_rim σ γ K hγK x hx]

theorem iotaHat_keeps (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hσ2 : ∀ x, σ (σ x) = x) (x : {x // K x}) :
    Rim σ K (iotaHat σ γ K hγK hγ2 hσ2 x) ↔ Rim σ K x := by
  by_cases hx : Rim σ K x
  · rw [iotaHat_on σ γ K hγK hγ2 hσ2 x hx, crossing'_keeps_rim σ γ K hγK hγ2 hσ2]
  · rw [iotaHat_off σ γ K hγK hγ2 hσ2 x hx]

/-- **`j`**: the first return to the rim of the kept turn after the rerouted crossing. -/
noncomputable def jmap (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hσ2 : ∀ x, σ (σ x) = x) : Perm {x : {x // K x} // Rim σ K x} :=
  ret (face' ρ K hρK * crossing' σ γ K) (Rim σ K)

/-- **`β`, the boundary walk**: the first return to the rim of the kept turn after `τ`. -/
noncomputable def beta (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hσ2 : ∀ x, σ (σ x) = x) : Perm {x : {x // K x} // Rim σ K x} :=
  ret (face' ρ K hρK * tau σ γ K hγK hγ2 hσ2) (Rim σ K)

/-- **F — `j` IS THE BOUNDARY WALK AFTER THE EDGE PAIRING.** -/
theorem j_eq (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hσ2 : ∀ x, σ (σ x) = x) :
    jmap ρ σ γ K hρK hγK hγ2 hσ2 = beta ρ σ γ K hρK hγK hγ2 hσ2 * iota σ γ K hγK hγ2 hσ2 := by
  refine Equiv.ext fun x => ?_
  have hm : face' ρ K hρK * crossing' σ γ K =
      (face' ρ K hρK * tau σ γ K hγK hγ2 hσ2) * iotaHat σ γ K hγK hγ2 hσ2 := by
    rw [crossing'_eq σ γ K hγK hγ2 hσ2, mul_assoc]
  unfold jmap
  rw [hm, ret_mul_local (Rim σ K) _ _ (iotaHat_keeps σ γ K hγK hγ2 hσ2)
    (fun y hy => iotaHat_off σ γ K hγK hγ2 hσ2 y hy) x, Perm.mul_apply]
  unfold beta
  congr 1
  apply Subtype.ext
  show iotaHat σ γ K hγK hγ2 hσ2 x.1 = crossing' σ γ K x.1
  exact iotaHat_on σ γ K hγK hγ2 hσ2 x.1 x.2

/-! ## §4 — the count -/

theorem iota_eq_ret (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hσ2 : ∀ x, σ (σ x) = x) :
    iota σ γ K hγK hγ2 hσ2 = ret (crossing' σ γ K) (Rim σ K) := by
  refine Equiv.ext fun x => ?_
  have ht : time (crossing' σ γ K) (Rim σ K) x = 1 := by
    unfold time
    rw [Nat.find_eq_iff]
    refine ⟨⟨one_pos, by rw [pow_one]; exact (crossing'_keeps_rim σ γ K hγK hγ2 hσ2 x.1).mpr x.2⟩,
      ?_⟩
    intro n hn ⟨hn0, _⟩; omega
  apply Subtype.ext
  rw [ret_val, ht, pow_one]
  rfl

/-- The straddling filter, read through an exit. -/
theorem straddle_filter_eq (Φ : Perm X) (Q : {x // K x} → Prop) [DecidablePred Q]
    (hQ : ∀ x : {x // K x}, Q x ↔ ¬ K (Φ x.1)) :
    (Finset.univ.image (part (SameCycle Φ))).filter (fun P => ∃ x : {x // K x}, x.1 ∈ P ∧ Q x) =
    (Finset.univ.image (part (SameCycle Φ))).filter
      (fun P => (∃ z ∈ P, K z) ∧ ∃ z ∈ P, ¬ K z) := by
  apply Finset.filter_congr
  intro P hP
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hP
  constructor
  · rintro ⟨x, hx, hq⟩
    refine ⟨⟨x.1, hx, x.2⟩, Φ x.1, ?_, (hQ x).mp hq⟩
    exact mem_part.mpr ((mem_part.mp hx).trans (sameCycle_of_pow 1 (by simp)))
  · rintro ⟨⟨a, ha, hKa⟩, b, hb, hKb⟩
    obtain ⟨x, hKx, hout, hax⟩ := exists_exit Φ K a b hKa hKb
      ((mem_part.mp ha).symm.trans (mem_part.mp hb))
    exact ⟨⟨x, hKx⟩, mem_part.mpr ((mem_part.mp ha).trans hax), (hQ ⟨x, hKx⟩).mpr hout⟩

/-- **F — THE STRADDLING EDGES ARE THE ORBITS OF THE EDGE PAIRING.** -/
theorem straddle_psi_eq (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hσ2 : ∀ x, σ (σ x) = x) :
    straddle K (psi σ γ) = cyc (iota σ γ K hγK hγ2 hσ2) := by
  rw [iota_eq_ret σ γ K hγK hγ2 hσ2, cyc_ret]
  have h := ret_orbits_meeting (psi σ γ) K (Rim σ K)
  unfold orbitsMeeting at h
  unfold crossing'
  rw [h, straddle_filter_eq K (psi σ γ) (Rim σ K)
    (fun x => by unfold Rim; rw [psi_apply_kept σ γ K hγK x.1 x.2])]
  rfl

/-- **F — THE STRADDLING VERTICES ARE THE ORBITS OF `j`.** -/
theorem straddle_theta_eq (hγK : ∀ x, K x → γ x = x) (hγ2 : ∀ x, γ (γ x) = x)
    (hσ2 : ∀ x, σ (σ x) = x) :
    straddle K (theta ρ σ γ K hρK) = cyc (jmap ρ σ γ K hρK hγK hγ2 hσ2) := by
  unfold jmap
  rw [cyc_ret]
  have hc : face' ρ K hρK * crossing' σ γ K =
      face' ρ K hρK * vertex' ρ σ γ K hρK * (face' ρ K hρK)⁻¹ := by
    rw [vertex'_eq, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
  have h1 : orbitsMeeting (face' ρ K hρK * crossing' σ γ K) (Rim σ K) =
      orbitsMeeting (vertex' ρ σ γ K hρK) (fun y => Rim σ K (face' ρ K hρK y)) := by
    rw [hc, orbits_meeting_conj]
  unfold orbitsMeeting at h1
  rw [h1]
  have h2 := ret_orbits_meeting (theta ρ σ γ K hρK) K (fun y => Rim σ K (face' ρ K hρK y))
  unfold orbitsMeeting at h2
  unfold vertex'
  rw [h2, straddle_filter_eq K (theta ρ σ γ K hρK) _ (fun x => by
    unfold Rim
    rw [theta_on ρ γ K hρK hγK σ x.1 x.2, Perm.mul_apply]
    rfl)]
  rfl

/-- **F (capstone) — THE RIM CARRIES THE COLLISION'S COUNT.** The rerouted crossing keeps the rim and
pairs it (`ι`); `j`, the first return of the kept turn after the rerouted crossing to the rim, is the
boundary walk `β` after `ι`; and

  `count' − count = (cyc j − cyc ι) − (faces − edges + vertices of the collided part)`. -/
theorem the_rim_carries_the_collisions_count (hγK : ∀ x, K x → γ x = x)
    (hγ2 : ∀ x, γ (γ x) = x) (hσ2 : ∀ x, σ (σ x) = x) :
    (∀ x, Rim σ K (crossing' σ γ K x) ↔ Rim σ K x) ∧
    jmap ρ σ γ K hρK hγK hγ2 hσ2 = beta ρ σ γ K hρK hγK hγ2 hσ2 * iota σ γ K hγK hγ2 hσ2 ∧
    count (face' ρ K hρK) (crossing' σ γ K) (vertex' ρ σ γ K hρK) - count ρ σ (σ * ρ) =
      ((cyc (jmap ρ σ γ K hρK hγK hγ2 hσ2) : ℤ) - cyc (iota σ γ K hγK hγ2 hσ2)) -
        ((meetsC K ρ : ℤ) - meetsC K σ + meetsC K (σ * ρ)) := by
  refine ⟨crossing'_keeps_rim σ γ K hγK hγ2 hσ2, j_eq ρ σ γ K hρK hγK hγ2 hσ2, ?_⟩
  rw [(the_collision_count ρ γ K hρK hγK hγ2 σ hσ2).2.2,
    straddle_theta_eq ρ σ γ K hρK hγK hγ2 hσ2, straddle_psi_eq σ γ K hγK hγ2 hσ2]

end rim

/-! ## Axiom footprint -/

#print axioms exists_exit
#print axioms ret_orbits_meeting
#print axioms orbits_meeting_conj
#print axioms crossing'_keeps_rim
#print axioms crossing'_eq
#print axioms j_eq
#print axioms straddle_psi_eq
#print axioms straddle_theta_eq
#print axioms the_rim_carries_the_collisions_count

end RET.Convergence.TheRimCarriesTheCollisionsCount
