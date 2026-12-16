/-
Copyright (c) 2026 RET program. GPL-3.0.

# StemsAreTheReturnDegree — the return loop's degree spectrum is equivalent to `ℤ` and its parity
  spectrum to `ZMod 2`; the parity of `k` forward steps vanishes exactly when a traversal of `k` legs
  closes, and the parity spectrum has two elements, equivalently is a minimal carrier separating the
  two legs

## The degree spectrum

`GPNStrongIntegerBase.degree` counts `+1` per forward step and `−1` per return on the return cascade,
`0` at `irc`, and is surjective onto `ℤ` (`degree_surjective`). `DegreeSpectrum := Set.range degree`
(over the empty seed), and `degreeSpectrumEquivInt : DegreeSpectrum ≃ ℤ`; it is infinite
(`degreeSpectrum_is_infinite`). Distinct forward depths have distinct degrees
(`forward_depths_are_separated`).

## The parity spectrum

`parity g := (degree g : ZMod 2)` is surjective (`parity_surjective`); a forward step adds `1` and
`irc` has parity `0`. `OrientationSpectrum := Set.range parity`, and
`orientationSpectrumEquivZMod2 : OrientationSpectrum ≃ ZMod 2`.

* The parity of `k` forward steps is `0` exactly when a traversal of `k` legs returns to its start
  (`parity_zero_iff_the_traversal_closes`, from the kernel's
  `TheTwoLegsAreTheMinimalBinary.reverse_traversal_closes_iff_even`).
* The parity spectrum has two elements (`card_orientationSpectrum`), equivalently is a minimal
  carrier separating the two legs (`orientationSpectrum_is_minimal_separating`, by
  `MinimalityIsTheArrowsTwoEnds.minimalSeparating_iff_card_two`).
* It is not equivalent to `ZMod 3` (`orientationSpectrum_is_not_three`).

The degree is not injective on the closed cascade; what is proved is that the degrees realized are
exactly `ℤ`.

0-sorry, no `native_decide`.
-/

import RET.Convergence.GPNStrongIntegerBase
import RET.Philosophy.MinimalityIsTheArrowsTwoEnds
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Set
import Mathlib.Data.Fintype.Card

set_option linter.unusedVariables false

namespace RET.Convergence.StemsAreTheReturnDegree

open RET.Convergence.GPNStrongReturnFlow (GenC)
open RET.Convergence.GPNStrongIntegerBase
  (degree degree_irc degree_fwd degree_ret degree_surjective iterFwd iterRet
   degree_iterFwd degree_iterRet)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg reverse_traversal_closes_iff_even)
open RET.Philosophy.MinimalityIsTheArrowsTwoEnds (MinimalSeparating minimalSeparating_iff_card_two)

/-! ## §1 — the carrier: the return cascade over the empty seed -/

/-- The return cascade with no raw seed. -/
abbrev Cascade : Type := GenC Empty

/-- **F (re-exported) — `irc` has degree `0`.** -/
theorem bedrock_degree : degree (GenC.irc : Cascade) = 0 := degree_irc

/-- **F (re-exported) — a forward step is `+1` and a return step is `−1`.** -/
theorem step_degrees (L : RET.Convergence.SevenCouplingTower.TowerLevel) (x : Cascade) :
    degree (GenC.fwd L x) = degree x + 1 ∧ degree (GenC.ret L x) = degree x - 1 :=
  ⟨degree_fwd L x, degree_ret L x⟩

/-- **F (re-exported) — every integer is a degree** (`n` forward steps from `irc` have degree `n`,
`n` return steps degree `−n`). -/
theorem every_integer_is_a_degree : Function.Surjective (degree (α := Empty)) :=
  degree_surjective

/-! ## §2 — the degree spectrum -/

/-- **The degree spectrum**: the degrees the return loop realizes. -/
def DegreeSpectrum : Type := Set.range (degree (α := Empty))

/-- **F — the spectrum is all of `ℤ`, as a set.** Directly from surjectivity. -/
theorem degreeSpectrum_eq_univ : Set.range (degree (α := Empty)) = Set.univ :=
  Set.range_eq_univ.mpr every_integer_is_a_degree

/-- **F — the degree spectrum is equivalent to `ℤ`**, by surjectivity. -/
noncomputable def degreeSpectrumEquivInt : DegreeSpectrum ≃ ℤ :=
  (Equiv.setCongr degreeSpectrum_eq_univ).trans (Equiv.Set.univ ℤ)

/-- **F — `irc` realizes `0` in the spectrum.** -/
theorem bedrock_is_in_the_spectrum :
    (⟨0, ⟨GenC.irc, bedrock_degree⟩⟩ : DegreeSpectrum).1 = 0 := rfl

/-- **F — distinct forward depths give distinct degrees.** -/
theorem forward_depths_are_separated {m n : ℕ} (h : m ≠ n) :
    degree (iterFwd m : Cascade) ≠ degree (iterFwd n : Cascade) := by
  rw [degree_iterFwd, degree_iterFwd]
  exact_mod_cast h

/-! ## §3 — the parity spectrum: the same degree, read mod 2 -/

/-- **The parity of a cascade term's degree.** -/
def parity (g : Cascade) : ZMod 2 := (degree g : ZMod 2)

/-- **F — `irc` has parity `0`.** -/
theorem bedrock_parity : parity GenC.irc = 0 := by
  unfold parity; rw [bedrock_degree]; rfl

/-- **F — a forward step adds `1` to the parity.** -/
theorem forward_step_flips_parity (L : RET.Convergence.SevenCouplingTower.TowerLevel) (x : Cascade) :
    parity (GenC.fwd L x) = parity x + 1 := by
  unfold parity
  rw [degree_fwd]
  push_cast
  ring

/-- **F — the parity is surjective**: the degree reaches every integer, and every element of `ZMod 2`
is an integer's residue. -/
theorem parity_surjective : Function.Surjective parity := by
  intro z
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective (n := 2) z
  obtain ⟨g, hg⟩ := every_integer_is_a_degree n
  exact ⟨g, by unfold parity; rw [hg, hn]⟩

/-- **The parity spectrum** (`OrientationSpectrum`): the parities the return loop realizes. -/
def OrientationSpectrum : Type := Set.range parity

theorem orientationSpectrum_eq_univ : Set.range parity = Set.univ :=
  Set.range_eq_univ.mpr parity_surjective

/-- **F — the parity spectrum is equivalent to `ZMod 2`**, by surjectivity of the parity. -/
noncomputable def orientationSpectrumEquivZMod2 : OrientationSpectrum ≃ ZMod 2 :=
  (Equiv.setCongr orientationSpectrum_eq_univ).trans (Equiv.Set.univ (ZMod 2))

/-- **F — `irc` has parity `0` and one forward step from it parity `1`.** -/
theorem both_sectors_are_realized :
    parity (GenC.irc : Cascade) = 0 ∧
    parity (GenC.fwd RET.Convergence.SevenCouplingTower.TowerLevel.irc GenC.irc) = 1 := by
  refine ⟨bedrock_parity, ?_⟩
  rw [forward_step_flips_parity, bedrock_parity]
  ring

/-! ## §4 — the parity spectrum's count, and the legs -/

/-- **F — the parity spectrum is not equivalent to `ZMod 3`**, on cardinality. -/
theorem orientationSpectrum_is_not_three : ¬ Nonempty (OrientationSpectrum ≃ ZMod 3) := by
  rintro ⟨e⟩
  have h : Fintype.card (ZMod 2) = Fintype.card (ZMod 3) :=
    Fintype.card_congr (orientationSpectrumEquivZMod2.symm.trans e)
  simp at h

/-- **F — the degree spectrum is infinite.** -/
theorem degreeSpectrum_is_infinite : Infinite DegreeSpectrum :=
  Infinite.of_injective degreeSpectrumEquivInt.symm degreeSpectrumEquivInt.symm.injective

/-- **F — the parity of `k` forward steps is `0` exactly when a traversal of `k` legs returns to its
start.** -/
theorem parity_zero_iff_the_traversal_closes (k : ℕ) (l : Leg) :
    parity (iterFwd k : Cascade) = 0 ↔ Leg.reverse^[k] l = l := by
  rw [reverse_traversal_closes_iff_even]
  unfold parity
  rw [degree_iterFwd]
  push_cast
  exact ZMod.natCast_eq_zero_iff_even

noncomputable instance : Fintype OrientationSpectrum :=
  Fintype.ofEquiv _ orientationSpectrumEquivZMod2.symm

/-- **F — the parity spectrum has two elements.** -/
theorem card_orientationSpectrum : Fintype.card OrientationSpectrum = 2 := by
  rw [Fintype.card_congr orientationSpectrumEquivZMod2]; rfl

/-- **F — equivalently, it is a minimal carrier separating the two legs**
(`minimalSeparating_iff_card_two`). -/
theorem orientationSpectrum_is_minimal_separating : MinimalSeparating OrientationSpectrum :=
  (minimalSeparating_iff_card_two _).mpr card_orientationSpectrum

/-! ## §5 — capstone -/

/-- **F (capstone).**

(i) The cascade's degree is `0` at `irc`, moves `+1` per forward step and `−1` per return, and
realizes every integer; its spectrum is equivalent to `ℤ`.
(ii) Its parity is surjective onto `ZMod 2`; `irc` has parity `0` and one forward step from it `1`.
(iii) The parity of `k` forward steps vanishes exactly when a traversal of `k` legs closes; the parity
spectrum has two elements, so is a minimal carrier separating the legs; it is not `ZMod 3`. -/
theorem stems_are_the_return_degree :
    Function.Surjective (degree (α := Empty)) ∧
    Nonempty (DegreeSpectrum ≃ ℤ) ∧
    Function.Surjective parity ∧
    Nonempty (OrientationSpectrum ≃ ZMod 2) ∧
    (parity (GenC.irc : Cascade) = 0 ∧
      parity (GenC.fwd RET.Convergence.SevenCouplingTower.TowerLevel.irc GenC.irc) = 1) ∧
    (∀ (k : ℕ) (l : Leg), parity (iterFwd k : Cascade) = 0 ↔ Leg.reverse^[k] l = l) ∧
    Fintype.card OrientationSpectrum = 2 ∧
    MinimalSeparating OrientationSpectrum ∧
    (¬ Nonempty (OrientationSpectrum ≃ ZMod 3)) :=
  ⟨every_integer_is_a_degree, ⟨degreeSpectrumEquivInt⟩, parity_surjective,
   ⟨orientationSpectrumEquivZMod2⟩, both_sectors_are_realized,
   parity_zero_iff_the_traversal_closes, card_orientationSpectrum,
   orientationSpectrum_is_minimal_separating, orientationSpectrum_is_not_three⟩

/-! ## Axiom footprint -/

#print axioms every_integer_is_a_degree
#print axioms degreeSpectrum_eq_univ
#print axioms degreeSpectrumEquivInt
#print axioms forward_depths_are_separated
#print axioms bedrock_parity
#print axioms forward_step_flips_parity
#print axioms parity_surjective
#print axioms orientationSpectrumEquivZMod2
#print axioms both_sectors_are_realized
#print axioms orientationSpectrum_is_not_three
#print axioms parity_zero_iff_the_traversal_closes
#print axioms card_orientationSpectrum
#print axioms orientationSpectrum_is_minimal_separating
#print axioms degreeSpectrum_is_infinite
#print axioms stems_are_the_return_degree

end RET.Convergence.StemsAreTheReturnDegree
