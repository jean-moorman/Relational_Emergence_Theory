/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.ThreeModuliOneLattice — the closure lattice and its two coprime refinements

Three moduli appear on the scale axis, and they are one lattice with two refinements rather than
three competing conventions.

* **Modulus 1** is the **closure lattice**: `GCCLoopGeneration.loopWeld : ℝ → ℝ/ℤ` welds prior to
  posterior (`loopWeld 1 = loopWeld 0`), so displacement by one full return is invisible.
* **Modulus 2** is that lattice refined by the **orientation character**. `orient k = (−1)^k` and
  `reinforcing_iff_even`, so the orientation returns exactly on the even integers
  (`orientation_closed_iff_reinforcing`). The `2` is derived rather than adopted: the systole is
  doubled because the orientation character has order 2, and the quotient `ℤ / 2ℤ` is Move 5's
  minimal binary.
* **Modulus 3** is that same lattice refined by **which aspect content occupies**
  (`WeldIsCarryNotErasure.base`), so the quotient `ℤ / 3ℤ` is Part V's trinary. This is the radial
  component of the level lattice.

The two refinements are **independent and coprime** (`refinements_independent`,
`refinements_generate_closure`): neither contains the other, and together they generate the whole
closure lattice — which is why the closure carries exactly the two pieces of structure the bare
scale does not, orientation and aspect, and no more.

Both have returned only at their least common multiple, `6` (`both_closed_iff_six`) — and `6` is
independently the **maximal element order in the modulation group** (`six_is_max_order`, decided
over the constructed units). Two routes to the same number.
-/

import RET.Neuro.LevelLatticeIsBothRegisters
import RET.Convergence.OrientationBinaryAndSystoleDoubling
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.ThreeModuliOneLattice

open RET.Neuro.WeldIsCarryNotErasure
  (base residue base_eq_three Aspect aspect_card)
open RET.Neuro.LevelLatticeIsBothRegisters (residue_eq_zero_iff base_real_ne)
open RET.Convergence.OrientationBinaryAndSystoleDoubling (orient Reinforcing reinforcing_iff_even)
open RET.Neuro.BinaryTetrahedralUnits (units)
open RET.Neuro.TwoTGateWidths (order)

/-! ## §1 — the three lattices -/

/-- **Modulus 1** — one full return closes; the closure lattice. -/
def ClosureClosed (x : ℝ) : Prop := residue 1 x = 0

/-- **Modulus 2** — the orientation character's return. -/
def OrientationClosed (x : ℝ) : Prop := residue 2 x = 0

/-- **Modulus 3** — the aspect register's return; the level lattice's radial component. -/
def AspectClosed (x : ℝ) : Prop := residue (base : ℝ) x = 0

theorem closureClosed_iff (x : ℝ) : ClosureClosed x ↔ ∃ n : ℤ, x = (n : ℝ) := by
  unfold ClosureClosed
  rw [residue_eq_zero_iff (by norm_num)]
  simp

theorem orientationClosed_iff (x : ℝ) : OrientationClosed x ↔ ∃ n : ℤ, x = (n : ℝ) * 2 := by
  unfold OrientationClosed
  exact residue_eq_zero_iff (by norm_num) x

theorem aspectClosed_iff (x : ℝ) : AspectClosed x ↔ ∃ n : ℤ, x = (n : ℝ) * 3 := by
  unfold AspectClosed
  rw [residue_eq_zero_iff base_real_ne, base_eq_three]
  simp

/-! ## §2 — both are refinements of the closure lattice -/

/-- **The orientation lattice refines the closure lattice.** -/
theorem orientation_refines_closure {x : ℝ} (h : OrientationClosed x) : ClosureClosed x := by
  obtain ⟨n, rfl⟩ := (orientationClosed_iff x).mp h
  exact (closureClosed_iff _).mpr ⟨2 * n, by push_cast; ring⟩

/-- **The aspect lattice refines the closure lattice.** -/
theorem aspect_refines_closure {x : ℝ} (h : AspectClosed x) : ClosureClosed x := by
  obtain ⟨n, rfl⟩ := (aspectClosed_iff x).mp h
  exact (closureClosed_iff _).mpr ⟨3 * n, by push_cast; ring⟩

/-- Both refinements are strict: one full return closes the scale but neither the orientation nor
the aspect register. -/
theorem refinements_strict :
    ClosureClosed 1 ∧ ¬ OrientationClosed 1 ∧ ¬ AspectClosed 1 := by
  refine ⟨(closureClosed_iff 1).mpr ⟨1, by norm_num⟩, ?_, ?_⟩
  · rw [orientationClosed_iff]
    rintro ⟨n, hn⟩
    have : (1 : ℤ) = n * 2 := by exact_mod_cast hn
    omega
  · rw [aspectClosed_iff]
    rintro ⟨n, hn⟩
    have : (1 : ℤ) = n * 3 := by exact_mod_cast hn
    omega

/-! ## §3 — modulus 2 IS the orientation character's return -/

/-- **The modulus-2 lattice is exactly where the orientation character returns.** `orient k = 1`
iff `k` is even iff `k` lies on the modulus-2 lattice. So the `2` is not a convention: it is the order of the orientation character, and `ℤ / 2ℤ` is Move 5's minimal
binary. -/
theorem orientation_closed_iff_reinforcing (k : ℕ) :
    Reinforcing k ↔ OrientationClosed (k : ℝ) := by
  rw [reinforcing_iff_even, orientationClosed_iff]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨(j : ℤ), by rw [hj]; push_cast; ring⟩
  · rintro ⟨n, hn⟩
    have : (k : ℤ) = n * 2 := by exact_mod_cast hn
    exact ⟨(n : ℤ).toNat, by omega⟩

/-- **The modulus-3 lattice's index is the trinary's cardinality.** -/
theorem aspect_index_is_trinary : base = Fintype.card Aspect := aspect_card.symm

/-! ## §4 — the two refinements are independent and coprime -/

/-- **Neither refinement contains the other.** -/
theorem refinements_independent :
    (OrientationClosed 2 ∧ ¬ AspectClosed 2) ∧ (AspectClosed 3 ∧ ¬ OrientationClosed 3) := by
  refine ⟨⟨(orientationClosed_iff 2).mpr ⟨1, by norm_num⟩, ?_⟩,
          ⟨(aspectClosed_iff 3).mpr ⟨1, by norm_num⟩, ?_⟩⟩
  · rw [aspectClosed_iff]; rintro ⟨n, hn⟩
    have : (2 : ℤ) = n * 3 := by exact_mod_cast hn
    omega
  · rw [orientationClosed_iff]; rintro ⟨n, hn⟩
    have : (3 : ℤ) = n * 2 := by exact_mod_cast hn
    omega

/-- **Together the two refinements generate the closure lattice.** Bézout at `2` and `3`: the
orientation and aspect steps compose to one full return, so the closure carries exactly these two
pieces of structure and the bare scale carries neither. -/
theorem refinements_generate_closure : ∃ a b : ℤ, 2 * a + 3 * b = 1 := ⟨-1, 1, by ring⟩

/-- **Both registers have returned exactly at their least common multiple, `6`.** -/
theorem both_closed_iff_six (x : ℝ) :
    (OrientationClosed x ∧ AspectClosed x) ↔ ∃ n : ℤ, x = (n : ℝ) * 6 := by
  rw [orientationClosed_iff, aspectClosed_iff]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have h : (a : ℝ) * 2 = (b : ℝ) * 3 := by rw [← ha, hb]
    have hz : a * 2 = b * 3 := by exact_mod_cast h
    obtain ⟨c, hc⟩ : (3 : ℤ) ∣ a := by omega
    exact ⟨c, by rw [ha, hc]; push_cast; ring⟩
  · rintro ⟨n, rfl⟩
    exact ⟨⟨3 * n, by push_cast; ring⟩, ⟨2 * n, by push_cast; ring⟩⟩

/-! ## §5 — the convergence: 6 is the modulation group's maximal order -/

/-- **`6` is the largest element order in the modulation group**, decided over the constructed
units — and it is independently the least common multiple of the two refinement indices. -/
theorem six_is_max_order :
    (∀ q ∈ units, order q ≤ 6) ∧ (∃ q ∈ units, order q = 6) := by
  constructor
  · decide
  · decide

/-! ## §6 — capstone -/

/-- **One closure lattice, two coprime refinements.**
(i) The orientation lattice (modulus 2) and the aspect lattice (modulus 3) both refine the closure
lattice (modulus 1), strictly.
(ii) The modulus-2 lattice is exactly where the orientation character returns, so the `2` is the order
of that character; the modulus-3 index is the trinary's cardinality.
(iii) The two refinements are independent and coprime, and together generate the closure lattice.
(iv) Both have returned exactly at `6`, which is independently the maximal element order in the
modulation group. -/
theorem three_moduli_one_lattice :
    (∀ x : ℝ, OrientationClosed x → ClosureClosed x) ∧
    (∀ x : ℝ, AspectClosed x → ClosureClosed x) ∧
    (∀ k : ℕ, Reinforcing k ↔ OrientationClosed (k : ℝ)) ∧
    base = Fintype.card Aspect ∧
    (∃ a b : ℤ, 2 * a + 3 * b = 1) ∧
    (∀ x : ℝ, (OrientationClosed x ∧ AspectClosed x) ↔ ∃ n : ℤ, x = (n : ℝ) * 6) ∧
    ((∀ q ∈ units, order q ≤ 6) ∧ (∃ q ∈ units, order q = 6)) :=
  ⟨fun x h => orientation_refines_closure h, fun x h => aspect_refines_closure h,
   orientation_closed_iff_reinforcing, aspect_index_is_trinary,
   refinements_generate_closure, both_closed_iff_six, six_is_max_order⟩

/-! ## Axiom footprint -/

#print axioms orientation_refines_closure
#print axioms aspect_refines_closure
#print axioms orientation_closed_iff_reinforcing
#print axioms refinements_independent
#print axioms refinements_generate_closure
#print axioms both_closed_iff_six
#print axioms six_is_max_order
#print axioms three_moduli_one_lattice

end RET.Neuro.ThreeModuliOneLattice
