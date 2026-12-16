/-
Copyright (c) 2026 RET program. GPL-3.0.

# NoClosureOfTheTowerIsTheLast — on the line, the shift by one rung carries each rung's bedrock to its
  sink end, which is the next rung's bedrock; the shift reaches every rung; a predicate on the rungs
  carried by every map commuting with the shift is exactly a constant one; so a halt marking some
  closures and not others is not derived, and an advance whose halting is derived and which passes one
  closure passes every closure

## §1 — the shift

`shift` moves a point of the line one rung up, in normal form (`TheClosedTowerIsTheLine.nfEquiv`):
`NF (shift x) = ((NF x).1 + 1, (NF x).2)` (`NF_shift`). It is a bijection (`shiftEquiv`). It carries the
bedrock of rung `n` to the bedrock of rung `n + 1`, which is the sink end of rung `n`
(`shift_carries_the_bedrock_to_the_closure`, from `the_sink_end_is_the_next_bedrock`).

## §2 — the rungs bear no derived distinction

The rung shift `n ↦ n + 1` reaches every rung from every other (`the_shift_reaches_every_rung`).
`DerivedOnRungs P`: every map of the rungs commuting with the shift carries `P`. A predicate is derived
exactly when it is constant (`derivedOnRungs_iff_constant`), so no distinguishing structure on the rungs
is derived (`no_distinction_on_the_rungs_is_derived`).

## §3 — no closure is the last

If halting at the closures is derived and some closure is passed, every closure is passed
(`no_closure_is_the_last`). An advance whose step on the rungs commutes with the rung shift halts on a
derived marking (`halting_is_derived_of_shift_commuting`); the legs' advance commutes with it, so its
halting is derived, and it halts at no closure (`the_legs_advance_halts_at_no_closure`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheClosedTowerIsTheLine
import RET.Philosophy.Q1ImpossibilityOfAbsenceTyped

namespace RET.Convergence.NoClosureOfTheTowerIsTheLast

open RET.Convergence.TheCarryAndTheGluingAreForced
open RET.Convergence.TheCarryClosesTheDoublingTower
open RET.Convergence.TheClosedTowerIsTheLine

/-! ## §1 — the shift -/

/-- One rung up, on normal forms. -/
def nfShift (z : NormalForm) : NormalForm := (z.1 + 1, z.2)

/-- One rung down, on normal forms. -/
def nfUnshift (z : NormalForm) : NormalForm := (z.1 - 1, z.2)

/-- The **shift** of the line: one rung up. -/
noncomputable def shift (x : Line) : Line := nfEquiv.symm (nfShift (NF x))

/-- **F — in normal form the shift adds one rung and keeps the position.** -/
theorem NF_shift (x : Line) : NF (shift x) = ((NF x).1 + 1, (NF x).2) := by
  unfold shift
  rw [NF_symm]
  rfl

/-- The shift as a bijection of the line. -/
noncomputable def shiftEquiv : Line ≃ Line where
  toFun := shift
  invFun x := nfEquiv.symm (nfUnshift (NF x))
  left_inv x := by
    apply NF_injective
    rw [NF_symm]
    simp [nfUnshift, NF_shift]
  right_inv x := by
    apply NF_injective
    rw [NF_shift, NF_symm]
    simp [nfUnshift]

theorem NF_bedrock (n : ℤ) : NF (lpt (n, bedrockBits)) = (n, ⟨botP, bot_ne_top⟩) := by
  rw [NF_lpt]
  exact glue_of_ne bot_ne_top

/-- **F — THE SHIFT CARRIES EACH RUNG'S BEDROCK TO ITS CLOSURE**, the sink end of rung `n`, which is
the bedrock of rung `n + 1`. -/
theorem shift_carries_the_bedrock_to_the_closure (n : ℤ) :
    shift (lpt (n, bedrockBits)) = lpt (n, sinkBits) ∧
    lpt (n, sinkBits) = lpt (n + 1, bedrockBits) := by
  refine ⟨?_, the_sink_end_is_the_next_bedrock n⟩
  rw [the_sink_end_is_the_next_bedrock n]
  apply NF_injective
  rw [NF_shift, NF_bedrock, NF_bedrock]

/-! ## §2 — the rungs bear no derived distinction -/

/-- **F — the rung shift reaches every rung from every other.** -/
theorem the_shift_reaches_every_rung (m n : ℤ) : ∃ j : ℤ, m + j = n := ⟨n - m, by ring⟩

/-- A predicate on the rungs is **derived from the self-relation**: every map of the rungs commuting
with the shift carries it. -/
def DerivedOnRungs (P : ℤ → Prop) : Prop :=
  ∀ f : ℤ → ℤ, (∀ n, f (n + 1) = f n + 1) → ∀ n, P (f n) ↔ P n

/-- **F — a predicate the rung shift carries is constant.** -/
theorem carried_by_the_shift_is_constant {P : ℤ → Prop} (h : ∀ n, P n ↔ P (n + 1)) (m n : ℤ) :
    P m ↔ P n := by
  have key : ∀ j : ℤ, P m ↔ P (m + j) := by
    intro j
    induction j using Int.induction_on with
    | zero => simp
    | succ i ih => rw [ih, ← add_assoc]; exact h _
    | pred i ih =>
        rw [ih, show m + -(i : ℤ) = m + (-(i : ℤ) - 1) + 1 by ring]
        exact (h _).symm
  obtain ⟨j, rfl⟩ := the_shift_reaches_every_rung m n
  exact key j

/-- **F — THE RUNGS BEAR NO DERIVED DISTINCTION**: a predicate on the rungs is derived exactly when it
is constant. -/
theorem derivedOnRungs_iff_constant (P : ℤ → Prop) :
    DerivedOnRungs P ↔ ∀ m n : ℤ, P m ↔ P n := by
  constructor
  · intro hP
    exact carried_by_the_shift_is_constant fun n => (hP (· + 1) (fun _ => rfl) n).symm
  · intro hc f _ n
    exact hc (f n) n

/-- **F — so no distinguishing structure on the rungs is derived.** -/
theorem no_distinction_on_the_rungs_is_derived
    (D : RET.Philosophy.Q1ImpossibilityOfAbsenceTyped.DistinguishingStructure ℤ) :
    ¬ DerivedOnRungs D.predicate := by
  intro hD
  obtain ⟨x, hx⟩ := D.yes_witness
  obtain ⟨y, hy⟩ := D.no_witness
  exact hy (((derivedOnRungs_iff_constant _).mp hD x y).mp hx)

/-! ## §3 — no closure is the last -/

/-- **F — NO CLOSURE IS THE LAST**: if halting at the closures is derived and some closure is passed,
every closure is passed. -/
theorem no_closure_is_the_last (halts : ℤ → Prop) (hder : DerivedOnRungs halts)
    (hsome : ∃ n, ¬ halts n) : ∀ n, ¬ halts n := by
  obtain ⟨m, hm⟩ := hsome
  intro n hn
  exact hm (((derivedOnRungs_iff_constant _).mp hder m n).mpr hn)

/-- **F — an advance whose step on the rungs commutes with the rung shift halts on a derived marking
of the closures.** -/
theorem halting_is_derived_of_shift_commuting {E : Type}
    (adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E))
    (hcomm : ∀ x : Stage 0, adv 0 (shiftStage x) = (adv 0 x).map (Sum.map shiftStage id)) :
    DerivedOnRungs (fun n => adv 0 (bedrockAt 0 n) = none) := by
  rw [derivedOnRungs_iff_constant]
  apply carried_by_the_shift_is_constant
  intro n
  have hb : bedrockAt 0 (n + 1) = shiftStage (bedrockAt 0 n) := rfl
  simp only [hb, hcomm, Option.map_eq_none_iff]

/-- **F — the legs' advance commutes with the rung shift, so it halts on a derived marking of the
closures, and it halts at none.** -/
theorem the_legs_advance_halts_at_no_closure :
    DerivedOnRungs (fun n => legAdvance 0 (bedrockAt 0 n) = none) ∧
    ∀ n, legAdvance 0 (bedrockAt 0 n) ≠ none :=
  ⟨halting_is_derived_of_shift_commuting legAdvance (fun x => by
      simp only [legAdvance, Option.map_some, Sum.map_inl, legStep_shift]),
   fun n => Option.some_ne_none _⟩

/-! ## §4 — capstone -/

/-- **F (capstone) — no closure of the tower is the last.**
(i) The shift adds one rung in normal form, is a bijection, and carries each rung's bedrock to its
closure, which is the next rung's bedrock.
(ii) The rung shift reaches every rung; a predicate on the rungs is derived exactly when it is
constant, and no distinguishing structure on the rungs is derived.
(iii) Derived halting that passes one closure passes every closure. -/
theorem no_closure_of_the_tower_is_the_last :
    (∀ x : Line, NF (shift x) = ((NF x).1 + 1, (NF x).2)) ∧
    Function.Bijective shift ∧
    (∀ n : ℤ, shift (lpt (n, bedrockBits)) = lpt (n, sinkBits) ∧
      lpt (n, sinkBits) = lpt (n + 1, bedrockBits)) ∧
    (∀ P : ℤ → Prop, DerivedOnRungs P ↔ ∀ m n : ℤ, P m ↔ P n) ∧
    (∀ D : RET.Philosophy.Q1ImpossibilityOfAbsenceTyped.DistinguishingStructure ℤ,
      ¬ DerivedOnRungs D.predicate) ∧
    (∀ halts : ℤ → Prop, DerivedOnRungs halts → (∃ n, ¬ halts n) → ∀ n, ¬ halts n) :=
  ⟨NF_shift, shiftEquiv.bijective, shift_carries_the_bedrock_to_the_closure,
   derivedOnRungs_iff_constant, no_distinction_on_the_rungs_is_derived, no_closure_is_the_last⟩

/-! ## Axiom footprint -/

#print axioms NF_shift
#print axioms shift_carries_the_bedrock_to_the_closure
#print axioms derivedOnRungs_iff_constant
#print axioms no_distinction_on_the_rungs_is_derived
#print axioms no_closure_is_the_last
#print axioms halting_is_derived_of_shift_commuting
#print axioms the_legs_advance_halts_at_no_closure
#print axioms no_closure_of_the_tower_is_the_last

end RET.Convergence.NoClosureOfTheTowerIsTheLast
