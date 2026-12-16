/-
Copyright (c) 2026 RET program. GPL-3.0.

# GPNStrongIntegerBase — the return loop's degree: `+1` per forward step, `−1` per return, `0` at the
  term `irc`; invariant under the closure and surjective onto `ℤ`

The **degree of the return loop** is the net count of forward (out) minus return steps, `0` at `irc`,
and invariant under the closure `fwd∘ret = id` (`+1 − 1 = 0`).

## The construction

On the return cascade `GenC` (`GPNStrongReturnFlow`): `degree` counts `+1` per forward (out) step, `−1`
per return step, `0` at `irc` and at the raw seed. So:

  * `degree_fwd` / `degree_ret` — out is `+1`, return is `−1`;
  * `degree_respects` — `degree` is invariant under the return-flow closure (`fwd∘ret = id` ⟹ `+1−1=0`),
    so it descends to the closed cascade (`degreeQ`);
  * `degree_surjective` — every integer is realized (`iterFwd n` ↦ `n`, `iterRet n` ↦ `−n`), over any
    seed type `α`.


0-sorry / 0-new-axiom; no `native_decide`.
-/

import RET.Convergence.GPNStrongReturnFlow
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.GPNStrongIntegerBase

open RET.Convergence.GPNStrongReturnFlow (GenC GenCQ ReturnRel)
open RET.Convergence.SevenCouplingTower (TowerLevel)

universe u

/-! ## §1 — the degree: net forward (out) minus return, from `irc` -/

/-- The **degree** of a return-cascade term: `+1` per forward (out) step, `−1` per return, `0` at the
`irc` and at the raw seed. -/
def degree {α : Type u} : GenC α → ℤ
  | .irc     => 0
  | .raw _   => 0
  | .fwd _ x => degree x + 1
  | .ret _ x => degree x - 1

@[simp] theorem degree_irc {α : Type u} : degree (GenC.irc : GenC α) = 0 := rfl
@[simp] theorem degree_fwd {α : Type u} (L : TowerLevel) (x : GenC α) :
    degree (GenC.fwd L x) = degree x + 1 := rfl
@[simp] theorem degree_ret {α : Type u} (L : TowerLevel) (x : GenC α) :
    degree (GenC.ret L x) = degree x - 1 := rfl

/-- **F — the degree is invariant under the return-flow closure.** `fwd∘ret = id` is `+1 − 1 = 0` at the
degree level, so `degree` respects `ReturnRel` and descends to the closed cascade. -/
theorem degree_respects {α : Type u} {a b : GenC α} (h : ReturnRel a b) : degree a = degree b := by
  induction h with
  | close L x => simp only [degree]; ring
  | fwd_congr h ih => simp only [degree, ih]
  | ret_congr h ih => simp only [degree, ih]

/-- The degree on the **closed** cascade. -/
def degreeQ {α : Type u} : GenCQ α → ℤ := Quot.lift degree (fun a b h => degree_respects h)

@[simp] theorem degreeQ_mk {α : Type u} (g : GenC α) : degreeQ (GenCQ.mk g) = degree g := rfl

/-! ## §2 — every integer is a degree -/

/-- `n` forward (out) steps from `irc`. -/
def iterFwd {α : Type u} : ℕ → GenC α
  | 0     => GenC.irc
  | n + 1 => GenC.fwd TowerLevel.irc (iterFwd n)

/-- `n` return steps from `irc`. -/
def iterRet {α : Type u} : ℕ → GenC α
  | 0     => GenC.irc
  | n + 1 => GenC.ret TowerLevel.irc (iterRet n)

theorem degree_iterFwd {α : Type u} (n : ℕ) : degree (iterFwd n : GenC α) = (n : ℤ) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [iterFwd, degree, ih]; push_cast; ring

theorem degree_iterRet {α : Type u} (n : ℕ) : degree (iterRet n : GenC α) = -(n : ℤ) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [iterRet, degree, ih]; push_cast; ring

/-- **F — the degree is surjective onto `ℤ`**, over any seed type: `n ≥ 0` is the degree of `n`
forward steps from `irc`, and `n < 0` of `|n|` return steps. -/
theorem degree_surjective {α : Type u} : Function.Surjective (degree : GenC α → ℤ) := by
  intro n
  by_cases h : 0 ≤ n
  · exact ⟨iterFwd n.toNat, by rw [degree_iterFwd]; omega⟩
  · push_neg at h
    exact ⟨iterRet (-n).toNat, by rw [degree_iterRet]; omega⟩

#print axioms degree_respects
#print axioms degree_surjective

end RET.Convergence.GPNStrongIntegerBase
