/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.MirrorBlindIdentification — `q ↦ −q` is exactly a half-rung shift

On the deck coordinate, a modulation of real part `r` sits at the width `w` with
`cos (2π w) = r`. Passing to the mirror partner `−q` negates the real part, and negating
`cos (2π w)` is exactly advancing `w` by `½`:

  > **the mirror partner's gate sits exactly half a rung away** (`gate_pair`).

Hence any reading that cannot separate `q` from `−q` cannot separate `w` from `w + ½` —
and `w ∈ ℤ` is closure while `w ∈ ℤ + ½` is the mirror, the two most distinct states a
deck coordinate has. A mirror-blind description does not lose resolution; it loses exactly
the closure/mirror distinction.

## What is proved (0-sorry, no `native_decide`)

  * `cos_shift_half` — `cos (2π(w + ½)) = −cos (2π w)`, for every real `w`;
  * `mirror_negates_re` — `Re(−q) = −Re q` on the units;
  * `gate_pair` — the two combined: the mirror partner realises the half-rung-shifted gate;
  * `mirror_blind_identifies` — a function constant on `{q, −q}` assigns one value to both;
  * `quotient_card` / `pair_split` — the quotient by the centre has 12 elements, and the 24
    split as `12 + 12` into `±` pairs.

## Scope — what is NOT claimed here

The representation-theoretic reading — that the irreducible representations trivial on the
centre are exactly those of the quotient, and that their dimensions square-sum to `|G/Z| = 12`
of the `24`, so half the representation-theoretic capacity is mirror-blind — is a classical
fact about finite groups. It is stated here as motivation and is NOT formalized; what the
file proves is the group-theoretic and trigonometric core it rests on.
-/

import RET.Neuro.TwoTGateWidths
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace RET.Neuro.MirrorBlindIdentification

open RET.Neuro.BinaryTetrahedralUnits RET.Neuro.TwoTGateWidths
open Real

/-! ## §1 — negating the real part IS advancing the width by a half -/

/-- **REAL — `cos (2π(w + ½)) = −cos (2π w)`.** Advancing the deck coordinate by half a rung
negates the real part, for every real `w`. -/
theorem cos_shift_half (w : ℝ) :
    Real.cos (2 * π * (w + 1 / 2)) = - Real.cos (2 * π * w) := by
  have h : 2 * π * (w + 1 / 2) = 2 * π * w + π := by ring
  rw [h, Real.cos_add, Real.cos_pi, Real.sin_pi]
  ring

/-- **REAL — the mirror negates the real part.** -/
theorem mirror_negates_re : ∀ q ∈ units, (mul negOne q).a = - q.a := by decide

theorem mirror_mem : ∀ q ∈ units, mul negOne q ∈ units := by decide

/-- **REAL — the mirror partner realises the half-rung-shifted gate.** If `q` sits at width
`w`, then `−q` sits at width `w + ½`. Closure (`w ∈ ℤ`) and the mirror (`w ∈ ℤ + ½`) are
therefore a `±` pair of modulations, and nothing that identifies `q` with `−q` can tell them
apart. -/
theorem gate_pair (q : HQ) (hq : q ∈ units) (w : ℝ) (hw : Real.cos (2 * π * w) = reR q) :
    Real.cos (2 * π * (w + 1 / 2)) = reR (mul negOne q) := by
  rw [cos_shift_half, hw]
  unfold reR
  rw [mirror_negates_re q hq]
  push_cast
  ring

/-! ## §2 — mirror-blindness identifies the pair -/

/-- **REAL — a reading constant on `{q, −q}` assigns one value to both gates.** Combined
with `gate_pair`: such a reading cannot separate width `w` from width `w + ½`, i.e. cannot
separate closure from the mirror. -/
theorem mirror_blind_identifies {α : Type} (f : HQ → α)
    (hf : ∀ q ∈ units, f (mul negOne q) = f q) :
    ∀ q ∈ units, f q = f (mul negOne q) :=
  fun q hq => (hf q hq).symm

/-! ## §3 — the `12 + 12` split of the 24 -/

/-- A sign convention picking one representative from each `±` pair. -/
def isPosRep (x : HQ) : Bool :=
  (0 < x.a) || ((x.a = 0) &&
    ((0 < x.b) || ((x.b = 0) && ((0 < x.c) || ((x.c = 0) && (0 < x.d))))))

/-- One representative per `±` pair — the quotient by the centre. -/
def quotientReps : List HQ := units.filter isPosRep

/-- **REAL — exactly one of each `±` pair is selected.** -/
theorem pair_split : ∀ q ∈ units, isPosRep q ≠ isPosRep (mul negOne q) := by decide

/-- **REAL — the quotient by the centre has 12 elements, so the 24 split as `12 + 12`.** -/
theorem quotient_card : quotientReps.length = 12 ∧ units.length = 12 + 12 := by decide

/-! ## §4 — capstone -/

/-- **REAL (assembled) — the mirror is a half-rung shift, and it halves the group.**
`cos (2π(w+½)) = −cos (2π w)` and `Re(−q) = −Re q`, so the mirror partner sits exactly half
a rung away; a reading constant on `{q,−q}` identifies the two; and the `±` pairing splits
the 24 units as `12 + 12`. -/
theorem mirror_blind_identification :
    (∀ w : ℝ, Real.cos (2 * π * (w + 1 / 2)) = - Real.cos (2 * π * w)) ∧
    (∀ q ∈ units, (mul negOne q).a = - q.a) ∧
    (∀ q ∈ units, ∀ w : ℝ, Real.cos (2 * π * w) = reR q →
       Real.cos (2 * π * (w + 1 / 2)) = reR (mul negOne q)) ∧
    (quotientReps.length = 12 ∧ units.length = 12 + 12) :=
  ⟨cos_shift_half, mirror_negates_re,
   fun q hq w hw => gate_pair q hq w hw, quotient_card⟩

#print axioms cos_shift_half
#print axioms mirror_negates_re
#print axioms gate_pair
#print axioms quotient_card
#print axioms mirror_blind_identification

end RET.Neuro.MirrorBlindIdentification
