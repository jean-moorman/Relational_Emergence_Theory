/-
Copyright (c) 2026 RET program. GPL-3.0.

# BridgeDataInterface — the bridge functor's signature and its two assertions, as one structure, and
  a model of it

`BridgeData` bundles what `RET0/BridgeFunctor` once declared as thirteen global axioms: two sorts `𝓟`,
`𝓕`, a map `B : 𝓟 → 𝓕`, objects `D₀` and `𝓢`, five predicates on derivation-equalities, a
universe-polymorphism predicate, and two fields asserting `B D₀ = 𝓢` and that `B` is universe-polymorphic.
A theorem that needs them takes a `BridgeData` and says so in its type.

`trivialModel` is a `BridgeData` on `PUnit` with every predicate `True`; so the structure is inhabited
(`interface_is_consistent`), and anything provable from its fields alone holds of that model.
-/

import Mathlib.Tactic

namespace RET.RET0.BridgeDataInterface

/-- The bridge functor's signature and its two assertions, as one structure. -/
structure BridgeData where
  /-- The sort `𝓟`. -/
  Pscr : Type 1
  /-- The sort `𝓕`. -/
  Fscr : Type 1
  /-- The map `B : 𝓟 → 𝓕`. -/
  B : Pscr → Fscr
  /-- An object `D₀` of `𝓟`. -/
  D0 : Pscr
  /-- An object `𝓢` of `𝓕`. -/
  SscrAsFscrObject : Fscr
  /-- Five predicates on equalities in `𝓟`. -/
  IsTightening : ∀ {D D' : Pscr}, (D = D') → Prop
  IsReformulation : ∀ {D D' : Pscr}, (D = D') → Prop
  IsGeneralizationOrSpecialization : ∀ {D D' : Pscr}, (D = D') → Prop
  IsUnification : ∀ {D D' : Pscr}, (D = D') → Prop
  IsExtension : ∀ {D D' : Pscr}, (D = D') → Prop
  /-- Universe-polymorphism predicate on functors. -/
  IsUniversePolymorphic : (Pscr → Fscr) → Prop
  /-- `B D₀ = 𝓢`. -/
  alpha_anchor : B D0 = SscrAsFscrObject
  /-- `B` is universe-polymorphic. -/
  universe_polymorphic : IsUniversePolymorphic B

/-! ## §1 — a model -/

/-- **A model**: everything on `PUnit`, every predicate `True`. -/
def trivialModel : BridgeData where
  Pscr := PUnit
  Fscr := PUnit
  B := fun _ => PUnit.unit
  D0 := PUnit.unit
  SscrAsFscrObject := PUnit.unit
  IsTightening := fun _ => True
  IsReformulation := fun _ => True
  IsGeneralizationOrSpecialization := fun _ => True
  IsUnification := fun _ => True
  IsExtension := fun _ => True
  IsUniversePolymorphic := fun _ => True
  alpha_anchor := rfl
  universe_polymorphic := trivial

/-- **F — the structure is inhabited.** -/
theorem interface_is_consistent : Nonempty BridgeData := ⟨trivialModel⟩

#print axioms interface_is_consistent

end RET.RET0.BridgeDataInterface
