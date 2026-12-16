/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.GenerationIsNotACarry — a carry moves what is there; generation puts content where
  it was not, and no number of carries reaches it

`WeldIsCarryNotErasure` proves the carry conserves: `carry_conserves` reconstructs the magnitude
exactly and `carry_injective` makes the split lossless. `GenerationIsNonCollinearity` proves the
associator of a non-collinear triple is supported on a channel **off the triple**
(`fourth_is_new`). The two facts live in separate modules and nothing has joined them, so the
distinction they make together has been available and unstated.

This module states it. The point is not that the carry conserves a *magnitude* — that is already
shipped — but that **the carry has no channel in its type at all**. It is a map on an accumulated
real; the channel rides along untouched, and untouched under any number of iterations
(`iterated_carry_preserves_channel`). Generation is the opposite: its output channel is provably
none of its inputs'. So the capstone is a separation, not a comparison:

  `no_carry_reaches_the_generated_channel` — starting from any contributor of a non-collinear
  triple, no iterate of the carry ever lands on the channel that triple generates.

An operation that can only redistribute a magnitude across digits cannot be the operation that
introduces content; the two are distinguished before any question of rate arises.

## Honest scope

F (0-sorry, this module): the channel-invariance of the carry and of all its iterates; the
re-exported conservation and injectivity; the re-exported `fourth_is_new`; and the separation
capstone.

This module proves the two operations are distinct in the stated sense. It does not claim which
domain event either one is; no domain term occurs in any theorem.
-/

import RET.Neuro.WeldIsCarryNotErasure
import RET.Neuro.GenerationIsNonCollinearity
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.GenerationIsNotACarry

open RET.Neuro.WeldIsCarryNotErasure (residue carried carry_conserves carry_injective)
open RET.Neuro.GenerationIsNonCollinearity (fourth fourth_is_new)
open RET.Neuro.SevenChannelsCarryTheFanoPlane (Collinear)

/-! ## §1 — a state carries a magnitude and a channel -/

/-- A **state**: an accumulated magnitude together with the channel it stands on. The two
coordinates are independent; nothing below couples them. -/
structure St where
  mag  : ℝ
  chan : Fin 7

/-- The **carry**, acting on a state. The magnitude is replaced by its within-level residue — the
level's own view of it, the rest having ascended — and the channel is untouched, **because the
carry has no channel in its type**. -/
noncomputable def carryStep (m : ℝ) (s : St) : St := ⟨residue m s.mag, s.chan⟩

/-! ## §2 — the carry cannot touch the channel, at any number of iterations -/

/-- **F — one carry preserves the channel.** True by the definition, which is the content: there is
no channel argument for it to consume. -/
@[simp] theorem carry_preserves_channel (m : ℝ) (s : St) : (carryStep m s).chan = s.chan := rfl

/-- **F — and so does any number of them.** No sequence of carries, of any length and at any
modulus, moves the channel. -/
theorem iterated_carry_preserves_channel (m : ℝ) :
    ∀ (n : ℕ) (s : St), ((carryStep m)^[n] s).chan = s.chan := by
  intro n
  induction n with
  | zero => intro s; simp
  | succ k ih =>
      intro s
      rw [Function.iterate_succ_apply]
      rw [ih (carryStep m s)]
      exact carry_preserves_channel m s

/-- **F (re-exported) — and the magnitude it does touch is conserved.** Residue plus modulus times
carried digit is what it was: redistributed across two levels, not changed. -/
theorem carry_conserves_magnitude (m : ℝ) (s : St) :
    residue m s.mag + m * (carried m s.mag : ℝ) = s.mag :=
  carry_conserves m s.mag

/-- **F (re-exported) — the split is injective**, so the carry needs no sink and adds nothing. -/
theorem carry_is_injective (m : ℝ) :
    Function.Injective (fun d : ℝ => (residue m d, carried m d)) :=
  carry_injective m

/-! ## §3 — generation does put content on a channel that was not there -/

/-- **F (re-exported) — the generated channel is off the triple.** Decided over all `7³` in
`GenerationIsNonCollinearity`. -/
theorem generation_leaves_its_contributors :
    ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear i j k →
      fourth i j k ≠ i ∧ fourth i j k ≠ j ∧ fourth i j k ≠ k :=
  fourth_is_new

/-! ## §4 — the separation -/

/-- **F (capstone) — no carry reaches the generated channel.**

Start from any state standing on a contributor of a non-collinear triple. Apply the carry any
number of times, at any modulus. The channel is still a contributor, and the generated channel is
provably not one — so the iterate never lands there.

The two operations are therefore distinct **before any question of rate arises**: one redistributes
a magnitude across digits and is channel-blind by type, the other is exactly the operation that puts
content where it was not. -/
theorem no_carry_reaches_the_generated_channel
    (m : ℝ) (n : ℕ) (i j k : Fin 7)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hc : ¬ Collinear i j k)
    (s : St) (hs : s.chan = i ∨ s.chan = j ∨ s.chan = k) :
    ((carryStep m)^[n] s).chan ≠ fourth i j k := by
  rw [iterated_carry_preserves_channel m n s]
  obtain ⟨h1, h2, h3⟩ := fourth_is_new i j k hij hjk hik hc
  rcases hs with h | h | h
  · rw [h]; exact fun e => h1 e.symm
  · rw [h]; exact fun e => h2 e.symm
  · rw [h]; exact fun e => h3 e.symm

/-- **F (capstone, assembled) — the carry conserves and is channel-blind; generation is not.**

(i) The carry preserves the channel, and preserves it under every iterate.
(ii) The magnitude it redistributes is conserved exactly, and the split is injective, so nothing is
added and no sink is needed.
(iii) The generated channel is none of its contributors'.
(iv) Hence no iterate of the carry, from any contributor, ever reaches it. -/
theorem generation_is_not_a_carry :
    (∀ (m : ℝ) (n : ℕ) (s : St), ((carryStep m)^[n] s).chan = s.chan) ∧
    (∀ (m : ℝ) (s : St), residue m s.mag + m * (carried m s.mag : ℝ) = s.mag) ∧
    (∀ m : ℝ, Function.Injective (fun d : ℝ => (residue m d, carried m d))) ∧
    (∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear i j k →
      fourth i j k ≠ i ∧ fourth i j k ≠ j ∧ fourth i j k ≠ k) ∧
    (∀ (m : ℝ) (n : ℕ) (i j k : Fin 7), i ≠ j → j ≠ k → i ≠ k → ¬ Collinear i j k →
      ∀ s : St, (s.chan = i ∨ s.chan = j ∨ s.chan = k) →
        ((carryStep m)^[n] s).chan ≠ fourth i j k) :=
  ⟨fun m n s => iterated_carry_preserves_channel m n s,
   carry_conserves_magnitude, carry_is_injective, generation_leaves_its_contributors,
   fun m n i j k hij hjk hik hc s hs =>
     no_carry_reaches_the_generated_channel m n i j k hij hjk hik hc s hs⟩

/-! ## Axiom footprint -/

#print axioms carry_preserves_channel
#print axioms iterated_carry_preserves_channel
#print axioms carry_conserves_magnitude
#print axioms carry_is_injective
#print axioms generation_leaves_its_contributors
#print axioms no_carry_reaches_the_generated_channel
#print axioms generation_is_not_a_carry

end RET.Neuro.GenerationIsNotACarry
