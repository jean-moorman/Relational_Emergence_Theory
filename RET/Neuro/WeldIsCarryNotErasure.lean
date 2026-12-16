/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.WeldIsCarryNotErasure — the return carries rather than erases, and `base` is the number of
  non-reinforcing cells of one rung

## ⚠ AUDIT 2026-10-01 — base-3 carry between levels, awaiting re-founding

The native carry has modulus **one rung**: each completed passage carries exactly one rung and
rebases (`TheLegsForceTheDoubling.completion_carries_and_rebases`). Within a rung and across rungs are
that carry's two outputs, and the `3` is the per-rung count of non-reinforcing cells, not a modulus
between rungs (`TheThreeLivesWithinTheRung`). The coupling passage's order is a forcing order, not a
timescale ladder. Declarations here that use `base` (or its powers) as a carry modulus, level ratio,
tick, period, resolution or eligibility modulus between levels are not derived and await re-founding
on the native carry and the within-rung positions; inventory and import order in
`drafts/2026-10-01_base3-carry-audit/INVENTORY.md`.

In this module: `base` is re-founded as the per-rung count (`base_eq_three`). Still open: the three characterisations via the shipped 24-element unit group rest on `BinaryTetrahedralUnits`, whose forcing is not formalized, and `Aspect` is a declared type; `adjacent_ratio` must not be read as a ratio between levels. The generic carry (`residue`, `carried`, `carry_conserves`, `carry_injective`, `erase_not_injective`) is native.

Destroying content requires an external sink, which GPN-strong forbids, so a collapse cannot destroy;
it carries. `PlasticRegisterIsForced` §1 derives the bar: a sink whose carrier carries no distinction
forces the collapse to have been injective (`sink_subsingleton_forces_injective`), and
`erase_sink_carries_a_distinguishing_structure` is the consequence for `erase` below.

**The carry, at any modulus.** A depth splits into a residue bounded by the modulus and a carried
integer (`residue`, `carried`). The pair reconstructs the depth exactly (`carry_conserves`) and is
injective (`carry_injective`), so no sink is needed; the erasure is not injective
(`erase_not_injective`). The residue is bounded by the modulus (`residue_lt`), so from inside one
reading the carry presents as a reset.

**The native carry has modulus one rung.** Each completed passage carries exactly one rung and
rebases (`TheLegsForceTheDoubling.completion_carries_and_rebases`, at `residue 1` / `carried 1`), and
within a rung and across rungs are that carry's two outputs (`TheThreeLivesWithinTheRung`).

**`base` is a count within the rung, not a modulus between rungs.** It is defined as the number of
cells other than the ambient cell — the non-reinforcing cells of one rung
(`TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.positions_card`, `2² − 1`), so `base = 3`
(`base_eq_three`). The same number is the unique odd prime dividing the order of the shipped
24-element unit group (`base_is_unique_odd_prime_divisor`), the unique odd prime element order there
(`base_is_unique_odd_prime_order`), and the cardinality of `Aspect` (`base_eq_card_aspect`).

Nothing here mentions a domain.
-/

import RET.Neuro.TwoTGateWidths
import RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.WeldIsCarryNotErasure

open RET.Neuro.BinaryTetrahedralUnits (units units_card)
open RET.Neuro.TwoTGateWidths (order order_mem)

/-! ## §1 — the modulus, off the constructed modulation group -/

/-- **`base`: the number of non-reinforcing cells of one rung** — the relatings other than the
ambient cell, Nothing's arrow (`TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.positions_card`). -/
def base : ℕ :=
  Fintype.card {c : RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.Cell //
    c ≠ RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.ambientCell}

/-- **F — it is three: `2² − 1`.** -/
theorem base_eq_three : base = 3 := by
  unfold base
  rw [RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.positions_card]
  norm_num

/-- **The modulation group has 24 elements** — decided over the constructed Hurwitz units, not
asserted. -/
theorem modulation_card : units.length = 24 := units_card

theorem modulation_factors : units.length = 2 ^ 3 * base := by
  rw [modulation_card, base_eq_three]; norm_num

/-- **F — `base` is the unique odd prime dividing the order of the shipped unit group.** -/
theorem base_is_unique_odd_prime_divisor (p : ℕ) (hp : p.Prime) (ho : Odd p)
    (hd : p ∣ units.length) : p = base := by
  rw [modulation_card] at hd
  have h1 : p ≤ 24 := Nat.le_of_dvd (by norm_num) hd
  have h2 : 2 ≤ p := hp.two_le
  rw [base_eq_three]
  interval_cases p <;> simp_all [Nat.Prime, Nat.odd_iff]

/-- **F — `base` is the unique odd prime element order in that group.** Decided over the 24 listed
units: the orders realised are `{1,2,3,4,6}`, and the only odd prime among them is `3`. -/
theorem base_is_unique_odd_prime_order :
    ∀ q ∈ units, Nat.Prime (order q) → Odd (order q) → order q = base := by
  rw [base_eq_three]; decide

/-- **F — and that order is attained.** -/
theorem base_order_attained : ∃ q ∈ units, order q = base := by
  rw [base_eq_three]; decide

/-! ## §1b — `Aspect` -/

/-- The three aspects of self-relation (Part V). -/
inductive Aspect
  | discrete
  | bridge
  | spectral
  deriving DecidableEq, Repr

instance : Fintype Aspect :=
  ⟨{Aspect.discrete, Aspect.bridge, Aspect.spectral}, by intro a; cases a <;> decide⟩

/-- **The trinary has exactly three aspects.** -/
theorem aspect_card : Fintype.card Aspect = 3 := by decide

/-- **F — `base` is the cardinality of `Aspect`.** -/
theorem base_eq_card_aspect : base = Fintype.card Aspect := by rw [base_eq_three, aspect_card]

theorem base_pos : 0 < base := by rw [base_eq_three]; norm_num

/-- **F — successive powers of `base` stand in ratio `base`.** -/
theorem adjacent_ratio (k : ℕ) : base ^ (k + 1) = base * base ^ k := by ring

/-- **F — `base² = 9`.** -/
theorem posterior_is_nine : base ^ 2 = 9 := by rw [base_eq_three]; norm_num

/-- **F — `base² ≠ 0`.** -/
theorem posterior_ne_prior : base ^ 2 ≠ 0 := by rw [posterior_is_nine]; norm_num

/-! ## §2 — the two candidate returns -/

variable {m d : ℝ}

/-- The **within-level residue** of a depth against a modulus. -/
noncomputable def residue (m d : ℝ) : ℝ := d - m * (⌊d / m⌋ : ℤ)

/-- The **carried digit**: what ascends to the level above. -/
noncomputable def carried (m d : ℝ) : ℤ := ⌊d / m⌋

/-- The **erasure**: depth to the prior ambient. -/
def erase (d : ℝ) : ℝ := 0

/-! ## §3 — the carry conserves; the erasure does not -/

/-- **The carry reconstructs the depth exactly.** Residue plus modulus times carried digit is the
original depth: nothing is discarded, it is redistributed across two levels. -/
theorem carry_conserves (m d : ℝ) : residue m d + m * (carried m d : ℝ) = d := by
  unfold residue carried; ring

/-- **The carry is injective.** Depth is recoverable from (residue, carried digit), so the return
needs no sink — which is what makes it the available operation. -/
theorem carry_injective (m : ℝ) :
    Function.Injective (fun d : ℝ => (residue m d, carried m d)) := by
  intro a b h
  have ha := carry_conserves m a
  have hb := carry_conserves m b
  have h1 : residue m a = residue m b := congrArg Prod.fst h
  have h2 : carried m a = carried m b := congrArg Prod.snd h
  rw [h1, h2] at ha
  rw [ha] at hb
  exact hb.symm ▸ rfl

/-- **The erasure is not injective.** It maps distinct depths to one, so it loses content — and
destroying content requires an external sink, which GPN-strong forbids. -/
theorem erase_not_injective : ¬ Function.Injective erase := by
  intro h
  have : (0 : ℝ) = 1 := h (by unfold erase; rfl)
  norm_num at this

/-- **The two returns are different operations**, not two descriptions of one: on a depth that has
accumulated past the modulus they disagree. -/
theorem carry_ne_erase (hm : 0 < m) : residue m (m / 2) ≠ erase (m / 2) := by
  have hhalf : m / 2 / m = 1 / 2 := by field_simp
  have h : residue m (m / 2) = m / 2 := by
    unfold residue
    rw [hhalf]
    norm_num
  rw [h]
  unfold erase
  positivity

/-! ## §4 — the residue is what a single level sees -/

theorem residue_eq_fract (hm : m ≠ 0) : residue m d = m * Int.fract (d / m) := by
  unfold residue Int.fract
  field_simp

/-- **The residue is non-negative.** -/
theorem residue_nonneg (hm : 0 < m) : 0 ≤ residue m d := by
  rw [residue_eq_fract hm.ne']
  exact mul_nonneg hm.le (Int.fract_nonneg _)

/-- **The residue is below the modulus.** From inside one level the carry is indistinguishable
from a reset — the level sees its register return — while the content has ascended rather than
vanished. -/
theorem residue_lt (hm : 0 < m) : residue m d < m := by
  rw [residue_eq_fract hm.ne']
  nlinarith [Int.fract_lt_one (d / m), Int.fract_nonneg (d / m)]

/-! ## §5 — capstone -/

/-- **The weld is a carry, and `base` is the per-rung count of non-reinforcing cells.**
(i) `base = 3`; it is also the unique odd prime of the shipped unit group, by order and by element
order, and the cardinality of `Aspect`; `base² = 9`.
(ii) The carry conserves depth exactly and is injective, at any modulus, so it needs no external
sink.
(iii) The erasure is not injective.
(iv) The residue is bounded by the modulus. -/
theorem weld_is_carry_not_erasure :
    base = 3 ∧
    units.length = 2 ^ 3 * base ∧
    (∀ q ∈ units, Nat.Prime (order q) → Odd (order q) → order q = base) ∧
    base = Fintype.card Aspect ∧
    (∀ k : ℕ, base ^ (k + 1) = base * base ^ k) ∧
    base ^ 2 = 9 ∧
    (∀ m d : ℝ, residue m d + m * (carried m d : ℝ) = d) ∧
    (∀ m : ℝ, Function.Injective (fun d : ℝ => (residue m d, carried m d))) ∧
    (¬ Function.Injective erase) ∧
    (∀ m d : ℝ, 0 < m → 0 ≤ residue m d ∧ residue m d < m) :=
  ⟨base_eq_three, modulation_factors, base_is_unique_odd_prime_order, base_eq_card_aspect,
   adjacent_ratio, posterior_is_nine, carry_conserves,
   carry_injective, erase_not_injective,
   fun m d hm => ⟨residue_nonneg hm, residue_lt hm⟩⟩

/-! ## Axiom footprint -/

#print axioms aspect_card
#print axioms modulation_card
#print axioms base_is_unique_odd_prime_divisor
#print axioms base_is_unique_odd_prime_order
#print axioms base_eq_three
#print axioms posterior_is_nine
#print axioms carry_conserves
#print axioms carry_injective
#print axioms erase_not_injective
#print axioms residue_nonneg
#print axioms residue_lt
#print axioms weld_is_carry_not_erasure

end RET.Neuro.WeldIsCarryNotErasure
