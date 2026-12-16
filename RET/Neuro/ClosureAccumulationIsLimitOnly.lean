/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.ClosureAccumulationIsLimitOnly — the accumulation of closures is exact at no finite rung
  and exact in the whole tower, its residual is the ancestor rung's own reading and is unbounded, and
  every finite truncation of the tower is the non-injective return

`TowerLimitOnlyScope` states the limit-only scope on the tower in general: no rung determines the
content, the whole family of rungs does, and what is limit-only is exactly what no finite accumulation
reaches. This module runs that scope on the thing this domain actually accumulates — closures — and
draws the three consequences the general statement leaves open: what a held tower reads, what it
discards, and what follows for a tower held to a finite depth.

**The accumulated content is a closure count.** `PlasticRegisterIsTheTernaryReturn.step_is_one_closure`
puts the closure increment at exactly `step = 1` on the radial coordinate, so what accumulates is a
count and not a quantity with a rate (`one_closure_is_one_unit`). **The modulus is `base = 3`**, off
the constructed modulation group by three convergent routes (`WeldIsCarryNotErasure`). Nothing else
enters.

**A tower held to `D` rungs reads `heldTo D`, and what lies above it is `above D`.** These are not new
objects: `above D` is `SubUnitLevels.parentAt D`, the shipped ancestor `D` levels up
(`above_is_the_ancestor`), and `heldTo 1` is `GranularLevels.digitAt 0`, the unit's own reading
(`heldTo_one_is_the_unit_digit`). The split conserves exactly (`held_add_above`).

**Exact at no finite rung.** For every `D` there is an accumulation the rung-`D` reading does not
return (`no_rung_is_exact`), and the reading is non-injective at every `D`
(`every_finite_truncation_is_non_injective`). So finite-exactness fails at every depth, and it fails
by the same shape at each — not for a reason that a deeper `D` repairs.

**Exact in the whole tower.** Two accumulations agreeing at every rung are equal
(`all_rungs_determine`). So the value is carried by the family and by no member of it: that is the
limit-only scope, on the object the tower actually accumulates rather than on a chosen series.

**The residual is not a remainder to be dropped.** It advances by exactly one per `base ^ D` closures
(`above_advances`), it is zero exactly below the modulus and positive at or above it
(`above_eq_zero_iff`), and what a finite truncation discards **exceeds every bound**
(`discarded_content_is_unbounded`). So the rung above is inert precisely while the accumulation has
not reached it, and driven thereafter, at `1 / base ^ D` of the rung-`D` rate.

**And every finite truncation is the return the substrate bars.** `WeldIsCarryNotErasure` separates
the two candidate returns by injectivity: the carry is injective and needs no sink, the erasure is not
and does. `heldTo D` is non-injective for every `D`, while the pair `(heldTo D, above D)` is injective
for every `D` (`the_pair_determines`). So no choice of truncation depth escapes the barred operation,
and keeping the residual escapes it at every depth. The depth is not a quantity to be set; the
residual is a register to be kept.

## What is proved

The re-exported closure increment and the two shipped identifications of `heldTo`/`above` with the
digit and the ancestor; the conservation of the split and the bounds on each part; the failure of
exactness at every rung and the non-injectivity there; the determination by the whole tower; the
residual's advance, its vanishing threshold, and the unboundedness of what a truncation discards; the
injectivity of the pair. No domain term occurs in any statement.
-/

import RET.Neuro.SubUnitLevels
import RET.Neuro.PlasticRegisterIsTheTernaryReturn
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.ClosureAccumulationIsLimitOnly

open RET.Neuro.GranularLevels (b b_eq b_pos one_lt_b b_pow_pos b_pow_ne digitAt digitAt_zero)
open RET.Neuro.WeldIsCarryNotErasure (base base_eq_three erase erase_not_injective)
open RET.Neuro.SubUnitLevels (parentAt parentAt_advance)

/-! ## §1 — what accumulates is a count of closures -/

/-- **F (re-exported) — one closure advances the radial coordinate by exactly one.** The accumulated
content is therefore a count: there is no rate on this path, and the object the rest of the module
splits is that count. -/
theorem one_closure_is_one_unit (z : ℂ) :
    (RET.Neuro.WaveCycleClosure.advance z).re
      = z.re + ((RET.Neuro.PlasticRegisterIsTheTernaryReturn.step : ℤ) : ℝ) :=
  RET.Neuro.PlasticRegisterIsTheTernaryReturn.step_is_one_closure z

/-! ## §2 — a tower held to `D` rungs, and what lies above it -/

/-- What a tower **held to `D` rungs** reads of an accumulation: the low `D` digits. -/
def heldTo (D : ℕ) (x : ℤ) : ℤ := x % b ^ D

/-- What lies **above rung `D`**: the content the held tower does not carry. -/
def above (D : ℕ) (x : ℤ) : ℤ := x / b ^ D

/-- **F — the residual is the shipped ancestor.** `above D` is `parentAt D`, the unit `D` levels up,
so what a truncation discards is not a remainder introduced here — it is the rung above, already
constructed. -/
theorem above_is_the_ancestor (D : ℕ) (x : ℤ) : above D x = parentAt D x := rfl

/-- **F — and the first held rung is the unit's own digit.** `heldTo 1` is `digitAt 0`, so the
construction agrees with the shipped level reading at the bottom rung. -/
theorem heldTo_one_is_the_unit_digit (x : ℤ) : heldTo 1 x = digitAt 0 x := by
  rw [digitAt_zero]
  unfold heldTo
  rw [pow_one]

/-- **F — the split conserves the accumulation exactly.** Nothing is discarded by splitting; what a
truncation discards is discarded by dropping the second component, not by the split. -/
theorem held_add_above (D : ℕ) (x : ℤ) : heldTo D x + b ^ D * above D x = x :=
  Int.emod_add_mul_ediv x (b ^ D)

/-- **F — the held part is below the modulus of its rung.** -/
theorem heldTo_lt (D : ℕ) (x : ℤ) : heldTo D x < b ^ D :=
  Int.emod_lt_of_pos x (b_pow_pos D)

/-- **F — and non-negative.** -/
theorem heldTo_nonneg (D : ℕ) (x : ℤ) : 0 ≤ heldTo D x :=
  Int.emod_nonneg x (b_pow_ne D)

/-! ## §3 — exact at no finite rung -/

/-- **F — no finite rung returns the accumulation.** At every depth `D` there is an accumulation the
held tower does not read back: the witness is the modulus of that very rung, which reads as zero.
This is the failure of finite-exactness, at every depth and by the same shape at each. -/
theorem no_rung_is_exact (D : ℕ) : ∃ x : ℤ, heldTo D x ≠ x := by
  refine ⟨b ^ D, ?_⟩
  have h : heldTo D (b ^ D) = 0 := Int.emod_self
  rw [h]
  exact ne_of_lt (b_pow_pos D)

/-- **F — the held reading is non-injective at every depth.** Two accumulations differing by exactly
one rung-`D` modulus are one reading downstairs. So a tower held to `D` rungs performs a
non-injective return — the operation `WeldIsCarryNotErasure.erase_not_injective` separates from the
carry — and this holds for **every** `D`, so no choice of depth avoids it. -/
theorem every_finite_truncation_is_non_injective (D : ℕ) :
    ¬ Function.Injective (heldTo D) := by
  intro hinj
  have hread : heldTo D 0 = heldTo D (b ^ D) := by
    unfold heldTo
    rw [Int.zero_emod, Int.emod_self]
  exact (ne_of_lt (b_pow_pos D)) (hinj hread)

/-- **F (re-exported) — and that is the return the substrate bars.** The erasure is barred by being
non-injective; the previous theorem puts every finite truncation in the same class. -/
theorem the_barred_return_is_non_injective : ¬ Function.Injective erase :=
  erase_not_injective

/-! ## §4 — exact in the whole tower -/

/-- **F — a helper, elementary: `n` is below `3 ^ n` for every `n`.** -/
theorem nat_lt_three_pow (n : ℕ) : n < 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h1 : 0 < 3 ^ k := pow_pos (by norm_num) k
    have h2 : (3 : ℕ) ^ (k + 1) = 3 ^ k * 3 := pow_succ 3 k
    omega

/-- **F — the whole tower determines the accumulation.** Two accumulations that agree at every rung
are equal. Together with `no_rung_is_exact` this is the limit-only scope: the value is carried by the
family of readings and by no member of it, on the object the tower accumulates rather than on a
chosen series. -/
theorem all_rungs_determine (x y : ℤ) (h : ∀ D : ℕ, heldTo D x = heldTo D y) : x = y := by
  by_contra hne
  have hsub : y - x ≠ 0 := sub_ne_zero_of_ne (Ne.symm hne)
  have hnpos : 0 < (y - x).natAbs := Int.natAbs_pos.mpr hsub
  have hm : x % b ^ (y - x).natAbs = y % b ^ (y - x).natAbs := h (y - x).natAbs
  have hdvd : b ^ (y - x).natAbs ∣ (y - x) := Int.ModEq.dvd hm
  have habs : (b ^ (y - x).natAbs).natAbs = 3 ^ (y - x).natAbs := by
    rw [b_eq]
    simp [Int.natAbs_pow]
  have hnat : (3 : ℕ) ^ (y - x).natAbs ∣ (y - x).natAbs := by
    have hd := Int.natAbs_dvd_natAbs.mpr hdvd
    rwa [habs] at hd
  have hle : (3 : ℕ) ^ (y - x).natAbs ≤ (y - x).natAbs := Nat.le_of_dvd hnpos hnat
  have hlt := nat_lt_three_pow (y - x).natAbs
  omega

/-! ## §5 — the residual is a register, not a remainder -/

/-- **F — the residual advances by exactly one per `base ^ D` closures.** This is the shipped
`parentAt_advance` on the same object: the rung above ticks once per rung-`D` modulus, so it is
driven at exactly `1 / base ^ D` of the held rung's rate. -/
theorem above_advances (D : ℕ) (x : ℤ) : above D (x + b ^ D) = above D x + 1 :=
  parentAt_advance D x

/-- **F — the rung immediately above ticks once per `base` closures.** -/
theorem rung_above_advances (x : ℤ) : above 1 (x + b) = above 1 x + 1 := by
  have h := above_advances 1 x
  rwa [pow_one] at h

/-- **F — the residual vanishes exactly below the modulus.** So the rung above is inert precisely
while the accumulation has not reached it, and carries content thereafter. Inertness is a statement
about the accumulation, never about the rung. -/
theorem above_eq_zero_iff (D : ℕ) (x : ℤ) (h0 : 0 ≤ x) : above D x = 0 ↔ x < b ^ D := by
  constructor
  · intro h
    have hc := held_add_above D x
    rw [h, mul_zero, add_zero] at hc
    have hlt := heldTo_lt D x
    omega
  · intro h
    exact Int.ediv_eq_zero_of_lt h0 h

/-- **F — what a finite truncation discards exceeds every bound.** For any depth `D` and any bound
`M` there is an accumulation whose residual passes `M`. So the discarded content is not small, not
bounded, and not made small by a deeper truncation: the deficit of a held tower is unbounded at every
depth. -/
theorem discarded_content_is_unbounded (D : ℕ) (M : ℤ) : ∃ x : ℤ, M < above D x := by
  refine ⟨b ^ D * (M + 1), ?_⟩
  unfold above
  rw [Int.mul_ediv_cancel_left _ (b_pow_ne D)]
  omega

/-! ## §6 — keeping the residual is the injective return, at every depth -/

/-- **F — the pair is injective at every depth.** The accumulation is recoverable from the held
reading together with the residual, so keeping the residual is the return that needs no sink — at
every `D`, and by the same argument at each. The remedy for `every_finite_truncation_is_non_injective`
is therefore the residual and not a larger `D`. -/
theorem the_pair_determines (D : ℕ) :
    Function.Injective (fun x : ℤ => (heldTo D x, above D x)) := by
  intro p q hpq
  have h1 : heldTo D p = heldTo D q := congrArg Prod.fst hpq
  have h2 : above D p = above D q := congrArg Prod.snd hpq
  have hp := held_add_above D p
  have hq := held_add_above D q
  rw [h1, h2] at hp
  exact hp.symm.trans hq

/-! ## §7 — capstone -/

/-- **F (capstone) — the closure accumulation is limit-only, its residual is a driven register, and
every finite truncation is the non-injective return.**

(i) What accumulates is a closure count — one closure is one unit on the radial coordinate — split at
rung `D` into a held reading and a residual which is the shipped ancestor, conserving exactly.
(ii) Exactness fails at every finite rung, and the held reading is non-injective at every rung, which
is the class the barred return belongs to.
(iii) The whole tower determines the accumulation: the value is carried by the family of readings and
by no member of it.
(iv) The residual advances once per rung modulus, vanishes exactly below it, and what a truncation
discards exceeds every bound at every depth.
(v) The pair of held reading and residual is injective at every depth, so the return that needs no
sink is available everywhere and the depth is not the quantity that decides it. -/
theorem closure_accumulation_is_limit_only :
    (∀ D : ℕ, ∀ x : ℤ, heldTo D x + b ^ D * above D x = x) ∧
    (∀ D : ℕ, ∀ x : ℤ, above D x = parentAt D x) ∧
    (∀ D : ℕ, ∃ x : ℤ, heldTo D x ≠ x) ∧
    (∀ D : ℕ, ¬ Function.Injective (heldTo D)) ∧
    (∀ x y : ℤ, (∀ D : ℕ, heldTo D x = heldTo D y) → x = y) ∧
    (∀ D : ℕ, ∀ x : ℤ, above D (x + b ^ D) = above D x + 1) ∧
    (∀ D : ℕ, ∀ M : ℤ, ∃ x : ℤ, M < above D x) ∧
    (∀ D : ℕ, Function.Injective (fun x : ℤ => (heldTo D x, above D x))) :=
  ⟨held_add_above, above_is_the_ancestor, no_rung_is_exact,
   every_finite_truncation_is_non_injective, all_rungs_determine, above_advances,
   discarded_content_is_unbounded, the_pair_determines⟩

/-! ## Axiom footprint -/

#print axioms one_closure_is_one_unit
#print axioms above_is_the_ancestor
#print axioms heldTo_one_is_the_unit_digit
#print axioms held_add_above
#print axioms heldTo_lt
#print axioms no_rung_is_exact
#print axioms every_finite_truncation_is_non_injective
#print axioms nat_lt_three_pow
#print axioms all_rungs_determine
#print axioms above_advances
#print axioms rung_above_advances
#print axioms above_eq_zero_iff
#print axioms discarded_content_is_unbounded
#print axioms the_pair_determines
#print axioms closure_accumulation_is_limit_only

end RET.Neuro.ClosureAccumulationIsLimitOnly
