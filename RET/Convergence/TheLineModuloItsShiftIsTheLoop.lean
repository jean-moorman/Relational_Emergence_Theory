/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheLineModuloItsShiftIsTheLoop — two points of the line lie in one orbit of the shift exactly when
  their positions within the rung agree; the shift's powers act freely; the line modulo the shift is the
  closed rung short of its sink end; there the sink end and the bedrock are one point, and every other
  position stays distinct, so the closed rung with its two ends identified is the loop, each of whose
  points carries the shift's whole ℤ of windings

## §1 — the shift's powers

`NF ((shiftEquiv ^ j) x) = ((NF x).1 + j, (NF x).2)` for every integer `j` (`NF_shift_zpow`), from
`NoClosureOfTheTowerIsTheLast.NF_shift`. The powers act freely: `(shiftEquiv ^ j) x = x` only at `j = 0`
(`the_windings_act_freely`).

## §2 — the orbits

Two points lie in one orbit of the shift exactly when their positions within the rung agree
(`orbit_iff`). The orbit relation is an equivalence (`orbitSetoid`), and the quotient `Loop` is equivalent
to the closed rung short of its sink end, `TheClosedTowerIsTheLine.Open` (`loopEquiv`).

## §3 — the ends meet

`loopOf p` is the class of the position `p` placed on rung `0`. The sink end and the bedrock have one
class (`the_ends_meet`); two positions short of the sink end with one class are equal
(`loopOf_injective_on_open`). Every rung's sink end and every rung's bedrock fall to that one class
(`every_closure_is_the_bedrock_on_the_loop`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.NoClosureOfTheTowerIsTheLast

namespace RET.Convergence.TheLineModuloItsShiftIsTheLoop

open RET.Convergence.TheCarryAndTheGluingAreForced
open RET.Convergence.TheCarryClosesTheDoublingTower
open RET.Convergence.TheClosedTowerIsTheLine
open RET.Convergence.NoClosureOfTheTowerIsTheLast

/-! ## §1 — the shift's powers -/

theorem NF_shiftEquiv (x : Line) : NF (shiftEquiv x) = ((NF x).1 + 1, (NF x).2) := NF_shift x

theorem NF_shiftEquiv_symm (x : Line) : NF (shiftEquiv.symm x) = ((NF x).1 - 1, (NF x).2) := by
  show NF (nfEquiv.symm (nfUnshift (NF x))) = _
  rw [NF_symm]
  rfl

/-- **F — the shift's `j`-th power adds `j` rungs and keeps the position.** -/
theorem NF_shift_zpow (j : ℤ) (x : Line) :
    NF ((shiftEquiv ^ j) x) = ((NF x).1 + j, (NF x).2) := by
  induction j using Int.induction_on generalizing x with
  | zero => simp
  | succ i ih =>
      rw [zpow_add_one, Equiv.Perm.mul_apply, ih, NF_shiftEquiv]
      ext <;> simp; ring
  | pred i ih =>
      rw [zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, ih, NF_shiftEquiv_symm]
      ext <;> simp; ring

/-- **F — the windings act freely**: a power of the shift fixes a point only at `j = 0`. -/
theorem the_windings_act_freely (j : ℤ) (x : Line) (h : (shiftEquiv ^ j) x = x) : j = 0 := by
  have := congrArg (fun y => (NF y).1) h
  simp only [NF_shift_zpow] at this
  linarith

/-! ## §2 — the orbits -/

/-- **F — TWO POINTS LIE IN ONE ORBIT OF THE SHIFT EXACTLY WHEN THEIR POSITIONS AGREE.** -/
theorem orbit_iff (x y : Line) :
    (∃ j : ℤ, (shiftEquiv ^ j) x = y) ↔ (NF x).2 = (NF y).2 := by
  constructor
  · rintro ⟨j, rfl⟩
    rw [NF_shift_zpow]
  · intro h
    refine ⟨(NF y).1 - (NF x).1, NF_injective ?_⟩
    rw [NF_shift_zpow]
    exact Prod.ext (by ring) h

/-- The orbit relation of the shift. -/
def orbitSetoid : Setoid Line where
  r x y := ∃ j : ℤ, (shiftEquiv ^ j) x = y
  iseqv := by
    refine ⟨fun x => (orbit_iff x x).mpr rfl, fun h => ?_, fun h1 h2 => ?_⟩
    · exact (orbit_iff _ _).mpr ((orbit_iff _ _).mp h).symm
    · exact (orbit_iff _ _).mpr (((orbit_iff _ _).mp h1).trans ((orbit_iff _ _).mp h2))

/-- The **loop**: the line modulo its shift. -/
def Loop : Type := Quotient orbitSetoid

/-- The class of a point of the line. -/
def toLoop (x : Line) : Loop := Quotient.mk orbitSetoid x

theorem toLoop_eq_iff (x y : Line) : toLoop x = toLoop y ↔ (NF x).2 = (NF y).2 := by
  unfold toLoop
  exact ⟨fun h => (orbit_iff x y).mp (Quotient.exact h),
    fun h => Quotient.sound ((orbit_iff x y).mpr h)⟩

/-- **F — the loop is the closed rung short of its sink end.** -/
noncomputable def loopEquiv : Loop ≃ Open where
  toFun := Quotient.lift (fun x : Line => (NF x).2) (fun x y h => (orbit_iff x y).mp h)
  invFun p := toLoop (nfEquiv.symm (0, p))
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
        show toLoop (nfEquiv.symm (0, (NF x).2)) = toLoop x
        rw [toLoop_eq_iff, NF_symm]
  right_inv := by
    intro p
    show (NF (nfEquiv.symm (0, p))).2 = p
    rw [NF_symm]

/-! ## §3 — the ends meet -/

/-- The class of a position placed on rung `0`. -/
noncomputable def loopOf (p : Point) : Loop := toLoop (nfEquiv.symm (glue (0, p)))

theorem loopOf_eq_iff (p q : Point) :
    loopOf p = loopOf q ↔ (glue (0, p)).2 = (glue (0, q)).2 := by
  unfold loopOf
  rw [toLoop_eq_iff, NF_symm, NF_symm]

/-- **F — THE ENDS MEET**: the sink end and the bedrock have one class. -/
theorem the_ends_meet : loopOf topP = loopOf botP := by
  rw [loopOf_eq_iff, glue_of_top, glue_of_ne bot_ne_top]

/-- **F — and every other position stays distinct.** -/
theorem loopOf_injective_on_open {p q : Point} (hp : p ≠ topP) (hq : q ≠ topP)
    (h : loopOf p = loopOf q) : p = q := by
  rw [loopOf_eq_iff, glue_of_ne hp, glue_of_ne hq] at h
  exact congrArg Subtype.val h

/-- **F — every rung's sink end and every rung's bedrock fall to one class.** -/
theorem every_closure_is_the_bedrock_on_the_loop (m n : ℤ) :
    toLoop (lpt (m, sinkBits)) = toLoop (lpt (n, bedrockBits)) := by
  rw [toLoop_eq_iff, (shift_carries_the_bedrock_to_the_closure m).2, NF_bedrock, NF_bedrock]

/-! ## §4 — capstone -/

/-- **F (capstone) — the line modulo its shift is the loop.**
(i) The shift's powers add rungs and keep the position, and act freely.
(ii) Two points lie in one orbit exactly when their positions agree; the quotient is the closed rung
short of its sink end.
(iii) The sink end and the bedrock have one class, every other position stays distinct, and every
rung's sink end and every rung's bedrock fall to that one class. -/
theorem the_line_modulo_its_shift_is_the_loop :
    (∀ (j : ℤ) (x : Line), NF ((shiftEquiv ^ j) x) = ((NF x).1 + j, (NF x).2)) ∧
    (∀ (j : ℤ) (x : Line), (shiftEquiv ^ j) x = x → j = 0) ∧
    (∀ x y : Line, (∃ j : ℤ, (shiftEquiv ^ j) x = y) ↔ (NF x).2 = (NF y).2) ∧
    Nonempty (Loop ≃ Open) ∧
    loopOf topP = loopOf botP ∧
    (∀ p q : Point, p ≠ topP → q ≠ topP → loopOf p = loopOf q → p = q) ∧
    (∀ m n : ℤ, toLoop (lpt (m, sinkBits)) = toLoop (lpt (n, bedrockBits))) :=
  ⟨NF_shift_zpow, the_windings_act_freely, orbit_iff, ⟨loopEquiv⟩, the_ends_meet,
   fun _ _ hp hq h => loopOf_injective_on_open hp hq h, every_closure_is_the_bedrock_on_the_loop⟩

/-! ## Axiom footprint -/

#print axioms NF_shift_zpow
#print axioms the_windings_act_freely
#print axioms orbit_iff
#print axioms loopEquiv
#print axioms the_ends_meet
#print axioms loopOf_injective_on_open
#print axioms every_closure_is_the_bedrock_on_the_loop
#print axioms the_line_modulo_its_shift_is_the_loop

end RET.Convergence.TheLineModuloItsShiftIsTheLoop
