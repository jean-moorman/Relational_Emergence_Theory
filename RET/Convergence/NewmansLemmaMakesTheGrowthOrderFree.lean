/-
Copyright (c) 2026 RET program. GPL-3.0.

# NewmansLemmaMakesTheGrowthOrderFree — a terminating relation whose one-step forks join is confluent,
  so every start has at most one end that admits no further step; and a growth that adds one available
  site at a time, on a finite carrier, where adding one available site keeps every other available
  site available, terminates and joins its forks, so every maximal growth from a state ends at the same
  state, whatever the order

## §1 — Newman's lemma

`newman`: termination and local confluence give confluence. `unique_end`: two ends of one start that
admit no further step are equal.

## §2 — the growth

`Grow avail s t` — `t` is `s` with one site added that is available at `s` and not yet in it.
`grow_terminates`; `grow_joins_its_forks` when adding an available site keeps every other available
site available (`Persists`); `every_maximal_growth_ends_alike`.

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.NewmansLemmaMakesTheGrowthOrderFree

open Relation

/-! ## §1 — Newman's lemma -/

section newman

variable {α : Type*} (r : α → α → Prop)

/-- **F — NEWMAN'S LEMMA.** A relation with no infinite chain of steps, whose one-step forks join, has
all its forks joining. -/
theorem newman (hwf : WellFounded (flip r))
    (hlc : ∀ a b c, r a b → r a c → ∃ d, ReflTransGen r b d ∧ ReflTransGen r c d) :
    ∀ a b c, ReflTransGen r a b → ReflTransGen r a c →
      ∃ d, ReflTransGen r b d ∧ ReflTransGen r c d := by
  intro a
  induction a using hwf.induction with
  | _ a ih =>
    intro b c hab hac
    rcases hab.cases_head with rfl | ⟨b1, hab1, hb1b⟩
    · exact ⟨c, hac, ReflTransGen.refl⟩
    rcases hac.cases_head with rfl | ⟨c1, hac1, hc1c⟩
    · exact ⟨b, ReflTransGen.refl, ReflTransGen.head hab1 hb1b⟩
    obtain ⟨d1, hb1d, hc1d⟩ := hlc a b1 c1 hab1 hac1
    obtain ⟨e, hbe, hd1e⟩ := ih b1 hab1 b d1 hb1b hb1d
    obtain ⟨f, hcf, hef⟩ := ih c1 hac1 c e hc1c (hc1d.trans hd1e)
    exact ⟨f, hbe.trans hef, hcf⟩

/-- An **end**: a state admitting no further step. -/
def IsEnd (a : α) : Prop := ∀ b, ¬ r a b

theorem from_end (a b : α) (ha : IsEnd r a) (h : ReflTransGen r a b) : b = a := by
  rcases h.cases_head with rfl | ⟨c, hac, -⟩
  · rfl
  · exact absurd hac (ha c)

/-- **F — A START HAS AT MOST ONE END.** -/
theorem unique_end (hwf : WellFounded (flip r))
    (hlc : ∀ a b c, r a b → r a c → ∃ d, ReflTransGen r b d ∧ ReflTransGen r c d)
    (a n₁ n₂ : α) (h₁ : ReflTransGen r a n₁) (h₂ : ReflTransGen r a n₂)
    (e₁ : IsEnd r n₁) (e₂ : IsEnd r n₂) : n₁ = n₂ := by
  obtain ⟨d, hd₁, hd₂⟩ := newman r hwf hlc a n₁ n₂ h₁ h₂
  rw [← from_end r n₁ d e₁ hd₁, ← from_end r n₂ d e₂ hd₂]

end newman

/-! ## §2 — the growth -/

section growth

variable {S : Type*} [Fintype S] [DecidableEq S] (avail : Finset S → S → Prop)

/-- **One step of growth**: add one site that is available and not yet present. -/
def Grow (s t : Finset S) : Prop := ∃ p, p ∉ s ∧ avail s p ∧ t = insert p s

/-- **F — GROWTH TERMINATES.** -/
theorem grow_terminates : WellFounded (flip (Grow avail)) := by
  refine Subrelation.wf (r := InvImage (· < ·) (fun s : Finset S => Fintype.card S - s.card)) ?_
    (InvImage.wf _ wellFounded_lt)
  intro a b h
  obtain ⟨p, hp, -, rfl⟩ := h
  show Fintype.card S - (insert p b).card < Fintype.card S - b.card
  rw [Finset.card_insert_of_notMem hp]
  have := Finset.card_le_univ (insert p b)
  rw [Finset.card_insert_of_notMem hp] at this
  omega

/-- **Persistence**: adding one available site keeps every other available site available. -/
def Persists : Prop :=
  ∀ s p q, p ≠ q → p ∉ s → q ∉ s → avail s p → avail s q → avail (insert p s) q

/-- **F — WHEN AVAILABILITY PERSISTS, GROWTH JOINS ITS ONE-STEP FORKS** — in one step each, closing a
commuting square. -/
theorem grow_joins_its_forks (hp : Persists avail) (a b c : Finset S)
    (hab : Grow avail a b) (hac : Grow avail a c) :
    ∃ d, ReflTransGen (Grow avail) b d ∧ ReflTransGen (Grow avail) c d := by
  obtain ⟨p, hpa, hpav, rfl⟩ := hab
  obtain ⟨q, hqa, hqav, rfl⟩ := hac
  by_cases hpq : p = q
  · subst hpq; exact ⟨insert p a, ReflTransGen.refl, ReflTransGen.refl⟩
  refine ⟨insert q (insert p a), ReflTransGen.single ⟨q, ?_, hp a p q hpq hpa hqa hpav hqav, rfl⟩,
    ReflTransGen.single ⟨p, ?_, hp a q p (Ne.symm hpq) hqa hpa hqav hpav, Finset.insert_comm _ _ _⟩⟩
  · simp [hqa, Ne.symm hpq]
  · simp [hpa, hpq]

/-- **F (capstone) — EVERY MAXIMAL GROWTH ENDS ALIKE.** When availability persists, any two growths
from one state that can grow no further end at the same state, whatever order the sites were added
in. -/
theorem every_maximal_growth_ends_alike (hp : Persists avail) (s n₁ n₂ : Finset S)
    (h₁ : ReflTransGen (Grow avail) s n₁) (h₂ : ReflTransGen (Grow avail) s n₂)
    (e₁ : IsEnd (Grow avail) n₁) (e₂ : IsEnd (Grow avail) n₂) : n₁ = n₂ :=
  unique_end (Grow avail) (grow_terminates avail)
    (fun a b c hab hac => grow_joins_its_forks avail hp a b c hab hac) s n₁ n₂ h₁ h₂ e₁ e₂

end growth

/-! ## Axiom footprint -/

#print axioms newman
#print axioms unique_end
#print axioms grow_terminates
#print axioms grow_joins_its_forks
#print axioms every_maximal_growth_ends_alike

end RET.Convergence.NewmansLemmaMakesTheGrowthOrderFree
