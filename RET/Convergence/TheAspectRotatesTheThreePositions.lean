/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheAspectRotatesTheThreePositions — conjugation by a Hurwitz unit moves the three coordinate units
  `i, j, k` by the unit's aspect, up to sign, and fixes them all exactly on the Lipschitz units;
  permuting the three depth-2 positions preserves products exactly for the even permutations and
  reverses them exactly for the odd ones; and every composition-respecting map into a cyclic group of
  order 24 has image of exponent 3

## The positions on the units

`pos : Fin 3 → HQ` lists the three coordinate units `iU, jU, kU` of `BinaryTetrahedralUnits`.
Conjugation (`TheCoverMapIsConjugation.conjAct q x = q·x·q⁻¹`) by any unit `q` carries position `n`
to position `n + aspect q`, up to sign (`conjugation_on_positions_is_rot_aspect`). The aspect
(`ArborCarriesOnlyTheAspect.aspect`) is therefore the index shift of this action; it is a
homomorphism, so shifting by `aspect (q·r)` is shifting by `aspect r` and then by `aspect q`. The
units that fix every position up to sign are exactly the Lipschitz units
(`kernel_of_position_action`), and the aspect takes exactly `base` values on the units
(`aspect_image_card`, with `WeldIsCarryNotErasure.base`).

## The positions at depth 2

On `HH = CD (CD ℤ)` the three positions are the units `iH, jH, kH` of
`ThePositionsAreTheAnticommutingUnits`. `coordH x : Fin 3 → ℤ` reads the three coordinates of `x`
along them, and `permH σ` moves the coordinate at position `n` to position `σ n`, keeping the real
part; it carries each position unit to the position unit at `σ n` (`permH_on_the_positions`). Then
for every `σ : Equiv.Perm (Fin 3)`:

  * `permH σ` preserves every product exactly when `Equiv.Perm.sign σ = 1`;
  * `permH σ` reverses every product exactly when `Equiv.Perm.sign σ = −1`
    (`permuting_positions_preserves_iff_even_and_reverses_iff_odd`).

Each of the six cases is a polynomial identity in the eight integer coordinates of `x` and `y`,
checked by `ring`; the failing directions are witnessed at `x = iH`, `y = jH`. The shipped
`swapJK` is `permH` of the transposition of positions `1` and `2` (`swapJK_is_permH`).

## Cyclic readouts

`every_hom_to_cyclic24_sees_only_its_three_part`: any `φ : HQ → Multiplicative (ZMod 24)` respecting
composition on the units has `(φ x)^3 = 1` for every unit — the specialisation of
`CommutativeReadoutKeepsOnlyTheAspect.readout_cubes_to_one`.

0-sorry, no `native_decide`.
-/

import RET.Convergence.CommutativeReadoutKeepsOnlyTheAspect
import RET.Convergence.ThePositionsAreTheAnticommutingUnits
import RET.Neuro.WeldIsCarryNotErasure
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheAspectRotatesTheThreePositions

open RET.Neuro.BinaryTetrahedralUnits
open RET.Neuro.ArborCarriesOnlyTheAspect (aspect aspect_hom)
open RET.Neuro.TheCoverMapIsConjugation (conjAct)
open RET.Neuro.WeldIsCarryNotErasure (base base_eq_three)
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
  (CD HH iH jH re_mul im_mul re_neg im_neg re_add im_add)
open RET.Convergence.ThePositionsAreTheAnticommutingUnits (kH conj_CD conjZ swapJK)

/-! ## §1 — the positions on the units, moved by the aspect -/

/-- The three coordinate units `i, j, k`. -/
def pos (n : Fin 3) : HQ :=
  match n.val with
  | 0 => iU
  | 1 => jU
  | _ => kU

/-- The aspect, as an element of `Fin 3`. -/
def shift (q : HQ) : Fin 3 := if aspect q = 1 then 1 else if aspect q = 2 then 2 else 0

/-- **F — the positions are units, and distinct.** -/
theorem pos_mem : (∀ n : Fin 3, pos n ∈ units) ∧ (∀ m n : Fin 3, pos m = pos n → m = n) := by
  decide

/-- **F — CONJUGATION MOVES EACH POSITION BY THE ASPECT, UP TO SIGN.** -/
theorem conjugation_on_positions_is_rot_aspect :
    ∀ q ∈ units, ∀ n : Fin 3,
      conjAct q (pos n) = pos (n + shift q) ∨ conjAct q (pos n) = mul negOne (pos (n + shift q)) := by
  decide

/-- **F — the shift is the aspect read in `Fin 3`.** -/
theorem shift_val : ∀ q ∈ units, ((shift q).val : ℤ) = aspect q := by decide

/-- **F — the shift is additive**: conjugating by `q·r` shifts by `shift q + shift r`. -/
theorem shift_mul : ∀ q ∈ units, ∀ r ∈ units, shift (mul q r) = shift q + shift r := by decide

/-- **F — THE UNITS FIXING EVERY POSITION UP TO SIGN ARE EXACTLY THE LIPSCHITZ UNITS.** -/
theorem kernel_of_position_action :
    ∀ q ∈ units,
      (∀ n : Fin 3, conjAct q (pos n) = pos n ∨ conjAct q (pos n) = mul negOne (pos n)) ↔
        q ∈ lipschitz := by decide

/-- **F — every shift is realised.** -/
theorem shift_surjective : ∀ s : Fin 3, ∃ q ∈ units, shift q = s := by decide

/-- **F — the aspect takes exactly `base` values on the units.** -/
theorem aspect_image_card : (units.map aspect).dedup.length = base := by
  rw [base_eq_three]; decide

/-! ## §2 — the positions at depth 2 -/

/-- The three coordinates of a depth-2 element along `iH, jH, kH`. -/
def coordH (x : HH) : Fin 3 → ℤ := ![x.re.im, x.im.re, x.im.im]

/-- Moving the coordinate at position `n` to position `σ n`; the real part is kept. -/
def permH (σ : Equiv.Perm (Fin 3)) (x : HH) : HH :=
  ⟨⟨x.re.re, coordH x (σ.symm 0)⟩, ⟨coordH x (σ.symm 1), coordH x (σ.symm 2)⟩⟩

/-- The three depth-2 positions. -/
def posH (n : Fin 3) : HH :=
  match n.val with
  | 0 => iH
  | 1 => jH
  | _ => kH

/-- **F — `permH σ` carries each position unit to the position unit at `σ n`.** -/
theorem permH_on_the_positions :
    ∀ σ : Equiv.Perm (Fin 3), ∀ n : Fin 3, permH σ (posH n) = posH (σ n) := by decide

/-- **F — the shipped `swapJK` is `permH` of the transposition of positions `1` and `2`.** -/
theorem swapJK_is_permH (x : HH) : swapJK x = permH (Equiv.swap 1 2) x := by
  rfl

theorem permH_explicit (σ : Equiv.Perm (Fin 3)) (i j k : Fin 3)
    (h0 : σ.symm 0 = i) (h1 : σ.symm 1 = j) (h2 : σ.symm 2 = k) (x : HH) :
    permH σ x = ⟨⟨x.re.re, coordH x i⟩, ⟨coordH x j, coordH x k⟩⟩ := by
  simp only [permH, h0, h1, h2]

/-- The cyclic permutation `0 ↦ 1 ↦ 2 ↦ 0`. -/
def cyc : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- **F — `Equiv.Perm (Fin 3)` has exactly these six elements.** -/
theorem perm3_cases :
    ∀ σ : Equiv.Perm (Fin 3), σ = 1 ∨ σ = cyc ∨ σ = cyc * cyc ∨
      σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 1 2 ∨ σ = Equiv.swap 0 2 := by decide

/-- The coordinate identity behind one case: after `permH σ` is written out with its three source
positions `i j k`, both sides are compared coordinate by coordinate. -/
local macro "perm_ring " σ:term:max i:term:max j:term:max k:term:max : tactic =>
  `(tactic| (intro x y
             have hc := permH_explicit $σ $i $j $k (by decide) (by decide) (by decide)
             rw [hc, hc, hc]
             refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
               simp only [coordH, re_mul, im_mul, conj_CD, conjZ, re_neg, im_neg, re_add, im_add,
                 Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
                 Matrix.tail_cons, sub_eq_add_neg] <;> ring))

/-- **F — PERMUTING THE THREE POSITIONS PRESERVES EVERY PRODUCT EXACTLY WHEN THE PERMUTATION IS
EVEN, AND REVERSES EVERY PRODUCT EXACTLY WHEN IT IS ODD.** -/
theorem permuting_positions_preserves_iff_even_and_reverses_iff_odd (σ : Equiv.Perm (Fin 3)) :
    ((∀ x y : HH, permH σ (x * y) = permH σ x * permH σ y) ↔ Equiv.Perm.sign σ = 1) ∧
    ((∀ x y : HH, permH σ (x * y) = permH σ y * permH σ x) ↔ Equiv.Perm.sign σ = -1) := by
  rcases perm3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · have hA : ∀ x y : HH, permH 1 (x * y) = permH 1 x * permH 1 y := by perm_ring 1 0 1 2
    exact ⟨⟨fun _ => by decide, fun _ => hA⟩,
      ⟨fun h => absurd (h iH jH) (by decide), fun h => absurd h (by decide)⟩⟩
  · have hA : ∀ x y : HH, permH cyc (x * y) = permH cyc x * permH cyc y := by perm_ring cyc 2 0 1
    exact ⟨⟨fun _ => by decide, fun _ => hA⟩,
      ⟨fun h => absurd (h iH jH) (by decide), fun h => absurd h (by decide)⟩⟩
  · have hA : ∀ x y : HH, permH (cyc * cyc) (x * y) = permH (cyc * cyc) x * permH (cyc * cyc) y := by
      perm_ring (cyc * cyc) 1 2 0
    exact ⟨⟨fun _ => by decide, fun _ => hA⟩,
      ⟨fun h => absurd (h iH jH) (by decide), fun h => absurd h (by decide)⟩⟩
  · have hB : ∀ x y : HH, permH (Equiv.swap 0 1) (x * y)
        = permH (Equiv.swap 0 1) y * permH (Equiv.swap 0 1) x := by
      perm_ring (Equiv.swap 0 1) 1 0 2
    exact ⟨⟨fun h => absurd (h iH jH) (by decide), fun h => absurd h (by decide)⟩,
      ⟨fun _ => by decide, fun _ => hB⟩⟩
  · have hB : ∀ x y : HH, permH (Equiv.swap 1 2) (x * y)
        = permH (Equiv.swap 1 2) y * permH (Equiv.swap 1 2) x := by
      perm_ring (Equiv.swap 1 2) 0 2 1
    exact ⟨⟨fun h => absurd (h iH jH) (by decide), fun h => absurd h (by decide)⟩,
      ⟨fun _ => by decide, fun _ => hB⟩⟩
  · have hB : ∀ x y : HH, permH (Equiv.swap 0 2) (x * y)
        = permH (Equiv.swap 0 2) y * permH (Equiv.swap 0 2) x := by
      perm_ring (Equiv.swap 0 2) 2 1 0
    exact ⟨⟨fun h => absurd (h iH jH) (by decide), fun h => absurd h (by decide)⟩,
      ⟨fun _ => by decide, fun _ => hB⟩⟩

/-! ## §3 — cyclic readouts -/

/-- **F — EVERY COMPOSITION-RESPECTING MAP INTO A CYCLIC GROUP OF ORDER 24 HAS IMAGE OF EXPONENT
3.** -/
theorem every_hom_to_cyclic24_sees_only_its_three_part (φ : HQ → Multiplicative (ZMod 24))
    (hφ : ∀ x ∈ units, ∀ y ∈ units, φ (mul x y) = φ x * φ y) : ∀ x ∈ units, (φ x) ^ 3 = 1 :=
  RET.Convergence.CommutativeReadoutKeepsOnlyTheAspect.readout_cubes_to_one φ hφ

/-! ## §4 — capstone -/

/-- **F (capstone) — the aspect rotates the three positions.**

(i) Conjugation by a unit moves each coordinate unit to the one `aspect q` places on, up to sign;
the shift is additive; the units fixing all three up to sign are exactly the Lipschitz units; and the
aspect takes `base` values.
(ii) On the depth-2 positions, permuting them preserves every product exactly for the even
permutations and reverses every product exactly for the odd ones; `swapJK` is the transposition of
positions `1` and `2`.
(iii) Every composition-respecting map into `Multiplicative (ZMod 24)` cubes to the unit on the
units. -/
theorem the_aspect_rotates_the_three_positions :
    (∀ q ∈ units, ∀ n : Fin 3,
      conjAct q (pos n) = pos (n + shift q) ∨ conjAct q (pos n) = mul negOne (pos (n + shift q))) ∧
    (∀ q ∈ units, ∀ r ∈ units, shift (mul q r) = shift q + shift r) ∧
    (∀ q ∈ units,
      (∀ n : Fin 3, conjAct q (pos n) = pos n ∨ conjAct q (pos n) = mul negOne (pos n)) ↔
        q ∈ lipschitz) ∧
    ((units.map aspect).dedup.length = base) ∧
    (∀ σ : Equiv.Perm (Fin 3),
      ((∀ x y : HH, permH σ (x * y) = permH σ x * permH σ y) ↔ Equiv.Perm.sign σ = 1) ∧
      ((∀ x y : HH, permH σ (x * y) = permH σ y * permH σ x) ↔ Equiv.Perm.sign σ = -1)) ∧
    (∀ x : HH, swapJK x = permH (Equiv.swap 1 2) x) ∧
    (∀ φ : HQ → Multiplicative (ZMod 24),
      (∀ x ∈ units, ∀ y ∈ units, φ (mul x y) = φ x * φ y) → ∀ x ∈ units, (φ x) ^ 3 = 1) :=
  ⟨conjugation_on_positions_is_rot_aspect, shift_mul, kernel_of_position_action,
   aspect_image_card, permuting_positions_preserves_iff_even_and_reverses_iff_odd,
   swapJK_is_permH, every_hom_to_cyclic24_sees_only_its_three_part⟩

/-! ## Axiom footprint -/

#print axioms pos_mem
#print axioms conjugation_on_positions_is_rot_aspect
#print axioms shift_val
#print axioms shift_mul
#print axioms kernel_of_position_action
#print axioms shift_surjective
#print axioms aspect_image_card
#print axioms permH_on_the_positions
#print axioms swapJK_is_permH
#print axioms permH_explicit
#print axioms perm3_cases
#print axioms permuting_positions_preserves_iff_even_and_reverses_iff_odd
#print axioms every_hom_to_cyclic24_sees_only_its_three_part
#print axioms the_aspect_rotates_the_three_positions

end RET.Convergence.TheAspectRotatesTheThreePositions
