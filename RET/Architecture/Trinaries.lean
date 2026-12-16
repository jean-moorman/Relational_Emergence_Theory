/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Architecture.Trinaries — the trinary/role ENUMERATIONS and the 3×3 cell matrix

This module holds enumerations and nothing else: the three trinaries, the three roles, the 3×3
role-trinary cell matrix, and the F5 layer index. Every declaration below is a finite inductive or
a `decide`-checked fact about one, and each is consumed downstream (`P4.RoleTrinaryMatrix`,
`Neuro.SharedPositionIsBareAndArticulated`, `F5.StratificationDepth`, `Framework.A042PrimaryMinimal`,
and the Bridge substitutes).

## The trinary structures are NOT here — and the ones that used to be were vacuous

This module previously also carried `DiscreteTrinary`, `BridgeTrinary`, `SpectralTrinary`,
`DiscretePart`/`SpectralPart` and `gelfandDualityCandidate`. Those were attestations, not content:
`SpectralTrinary`'s three fields were `True`, `BridgeTrinary`'s two were `rfl` and `True`, and the
discrete–spectral duality was `DiscretePart := PUnit`, `SpectralPart := PUnit`,
`gelfandDualityCandidate := Equiv.refl _` — a `sorry` replaced by a tautology. They were removed
(2026-08-23); no code anywhere referenced them. **The load-bearing content is:**

| was | is |
|---|---|
| `DiscreteTrinary` | `RET.Foundations.SelfRelation` — `FixedPoint f` as the equalizer of `𝟙 X` and `f`, with its universal property |
| `BridgeTrinary` | `…Correspondences.BridgeCompositionIsProduct.SpiralBridgeTrinary` — identity + composition, coherence DERIVED from them, both register legs; `not_every_reading_is_a_bridge` shows the structure constrains its carrier |
| `SpectralTrinary` | `RET.Convergence.SpectralTrinaryStructure` — coherence a proven involution, self-resonance its fixed locus, the spectrum infinite, non-degeneracy proved |
| `gelfandDualityCandidate` | `RET.Neuro.DualScopeIsTheRegisterExchange` — the discrete↔spectral exchange COMPUTED from the mirror register's arrow reversal (`dualScope_is_induced_by_the_mirror`), swapping the poles, with the bridge its unique fixed point — uniqueness resting on no vertex being isolated |

Read the enumerations here as enumerations. They fix cardinalities and index the matrix; they do not
derive the trinary, and the count `3` is derived elsewhere (`Neuro.ScopeIsIndexedByTheVertex`: two
position bits, one of the four combinations empty).

## References

* `00_RESEARCH_GUIDE.md` Part V — *The Three Trinaries*.
* `WS4_findings.md` Sessions 20–22 — A047, A062 (matrix ratification, three-family parametric F5).
-/

import Mathlib.Data.List.Basic

namespace RET.Architecture.Trinaries

/-! ## The three trinaries (enumerated) -/

/-- The three trinaries: discrete, bridge, spectral. -/
inductive Trinary : Type
  /-- Discrete trinary (object / endomorphism / fixed-point). -/
  | Discrete : Trinary
  /-- Bridge trinary (identity / composition / higher-coherence). -/
  | Bridge : Trinary
  /-- Spectral trinary (self-resonance / coherence / global-resonance). -/
  | Spectral : Trinary
deriving DecidableEq, Repr

/-- Canonical enumeration of all three trinaries. -/
def Trinary.all : List Trinary :=
  [.Discrete, .Bridge, .Spectral]

theorem Trinary.all_count : Trinary.all.length = 3 := by decide

theorem Trinary.all_nodup : Trinary.all.Nodup := by decide

/-! ## The three roles (object / endomorphism / fixed-point) -/

/-- The three roles instantiated in each trinary. -/
inductive Role : Type
  /-- Object-role. -/
  | Object : Role
  /-- Endomorphism-role. -/
  | Endomorphism : Role
  /-- Fixed-point-role. -/
  | FixedPoint : Role
deriving DecidableEq, Repr

def Role.all : List Role := [.Object, .Endomorphism, .FixedPoint]

theorem Role.all_count : Role.all.length = 3 := by decide

/-! ## The 3 × 3 role-trinary correspondence matrix

Rows = roles (object / endomorphism / fixed-point);
Columns = trinaries (discrete / bridge / spectral).

WS4 Session 22 ratifies the matrix at A062 with three-family
parametric F5 reading. -/

/-- Placeholder type tag for matrix cells: a *role-content tag* for
each cell. The substantive cell content (the actual element of `C`
witnessing the role under the chosen trinary at the chosen F5 layer)
lives in WS4 / WS12 anchors. -/
inductive CellTag : Type
  -- (Object × Discrete) → object X
  | obj_disc_X
  -- (Object × Bridge) → identity id_X (the unit of End(X))
  | obj_bridge_id
  -- (Object × Spectral) → global resonance (full spectrum)
  | obj_spec_globalResonance
  -- (Endomorphism × Discrete) → f : X → X
  | endo_disc_f
  -- (Endomorphism × Bridge) → composition ∘ on End(X)
  | endo_bridge_compose
  -- (Endomorphism × Spectral) → coherence (spectral multiplication)
  | endo_spec_coherence
  -- (FixedPoint × Discrete) → Fix(f) (pointed)
  | fix_disc_FixF
  -- (FixedPoint × Bridge) → higher coherence
  | fix_bridge_higherCoherence
  -- (FixedPoint × Spectral) → self-resonance (eigencomponent λ = 1)
  | fix_spec_selfResonance
deriving DecidableEq, Repr

/-- The 3 × 3 role-trinary correspondence matrix (as a total function
on `Role × Trinary`). -/
def cell : Role → Trinary → CellTag
  | .Object, .Discrete => .obj_disc_X
  | .Object, .Bridge => .obj_bridge_id
  | .Object, .Spectral => .obj_spec_globalResonance
  | .Endomorphism, .Discrete => .endo_disc_f
  | .Endomorphism, .Bridge => .endo_bridge_compose
  | .Endomorphism, .Spectral => .endo_spec_coherence
  | .FixedPoint, .Discrete => .fix_disc_FixF
  | .FixedPoint, .Bridge => .fix_bridge_higherCoherence
  | .FixedPoint, .Spectral => .fix_spec_selfResonance

/-- The matrix has exactly 9 distinct cells. -/
theorem cell_image_count :
    ((Role.all.flatMap (fun r => Trinary.all.map (cell r))).Nodup) := by
  decide

/-- The matrix is *injective* on `Role × Trinary` (no two cells
coincide). -/
theorem cell_injective :
    ∀ r r' : Role, ∀ t t' : Trinary,
      cell r t = cell r' t' → r = r' ∧ t = t' := by
  intro r r' t t' h
  cases r <;> cases r' <;> cases t <;> cases t' <;>
    first | (refine ⟨rfl, rfl⟩) | cases h

/-! ## F5 three-family parametric reading (A047, WS4 Session 20 GG2) -/

/-- The three F5 canonical-instance layers (A047). -/
inductive F5Layer : Type
  /-- F5-a: RET-0 baseline `(X, f) = (∗, id_∗)`. -/
  | F5a : F5Layer
  /-- F5-b: minimal non-trivial Z/2, `(X, f) = (∗ ⊔ ∗, swap)`. -/
  | F5b : F5Layer
  /-- F5-c: stable, `(X, f) = (𝕊, id_𝕊)`. -/
  | F5c : F5Layer
deriving DecidableEq, Repr

def F5Layer.all : List F5Layer := [.F5a, .F5b, .F5c]

theorem F5Layer.all_count : F5Layer.all.length = 3 := by decide

end RET.Architecture.Trinaries
