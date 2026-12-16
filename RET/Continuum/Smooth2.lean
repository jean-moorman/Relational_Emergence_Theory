/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Continuum.Smooth2 — alias-shim over the native Smooth_2 endpoint (axiom retirement)

**This module previously carried 11 axioms** (`Stratum1`, `EtaCocycle2Morphism`,
`UnitSquareDomain`, `SignZ2`, `SignZ2.actsAsOrientationReversal`, `RealSquared`,
`RealSquared.signZ2Action`, `Smooth2Fn`, `IsBridgeMacroContinuumCompletion`,
`lurie_HA_postnikov_anchor`, `cisinski_lurie_orientation_anchor`) plus four
`def` closure-markers (`W16_O7_closure`, `W16_O8_A012_closure`, `W16_O9_closure`,
`A011_closure`) and two closure theorems (`Smooth2_closure_grade`,
`Smooth2_cascade_closure_grade`). The axioms were placeholders for absent
Mathlib4 ∞-categorical / cubical-realization infrastructure (Lurie HA §7.4.1,
§4.6.1, Cisinski Ch. 6.4).

**The axioms are now retired.** The 0-axiom / 0-sorry native endpoint
(`RET.Convergence.SmoothNTower` covering-map leg + `RET.Convergence.Smooth2TorusEndpoint`
algebraic + orientation legs) supplies the substantive content. This module is now
an **alias-shim** that re-binds every previously-axiomatized name to its native
realization, preserving the full external API for downstream consumers.

## Re-binding summary

| previously-axiomatized name | native realization |
|---|---|
| `Stratum1` | `Unit` (substantive `Σ Hℤ/2` lives at WS3-T1 / BPQ) |
| `EtaCocycle2Morphism` | constant `Unit` family (substantive 2-morphism content lives at `Smooth2TorusEndpoint.flipZ2_descends`) |
| `UnitSquareDomain` | `Unit` (substantive `[0,1]²` realization lives on `coverπSq`) |
| `SignZ2` | `ZMod 2` (the same ℤ/2 as `EtaT2DeckClass.EtaH_class`) |
| `RealSquared` | `ℝ × ℝ` (the actual ℝ² endpoint) |
| `RealSquared.signZ2Action` | the actual `flipZ2` action on ℝ² (`0 ↦ id`, `1 ↦ flipZ2`) |
| `Smooth2Fn` | constant unit function (substantive cover lives at `coverπSq`) |
| `IsBridgeMacroContinuumCompletion` | retyped to `IsCoveringMap π` (see §Universal-property predicates) |
| `lurie_HA_postnikov_anchor` | `SmoothNTower.latticeT2_isCoveringMap` (0-sorry, shipped) |
| `cisinski_lurie_orientation_anchor` | proved from `flipZ2`'s fixed point, not `trivial` |

The shim is 0-axiom / 0-sorry. No substrate floor advanced by the *retirement*:
the substantive Smooth_2 / Smooth_n derivation work was done by shipping
`SmoothNTower` and `Smooth2TorusEndpoint`.

## ⚠ TWO VACUOUS UNIVERSAL-PROPERTY PREDICATES, CLOSED 2026-09-11

The retirement re-bound the two universal-property predicates to `True`, and
recorded that as hygiene. It was not: a predicate with body `True` is
satisfied by everything, so `lurie_HA_postnikov_anchor`,
`cisinski_lurie_orientation_anchor` and `Smooth2_closure_grade` asserted
nothing while being named for a closure grade — and three downstream modules
consumed them as substrate routing (`WS6.A015CosmologyCluster`,
`Bridge.Smooth2ClosureAlignment`, `PhaseE.FeatureAgnostic`). The defect was not
the `True` body alone; it was the `True` body *under a closure name*.

Both are closed, by different routes, because they are different cases:

* **orientation-equivariance de-vacuates IN SIGNATURE.** `RealSquared.signZ2Action`
  is substantive (`flipZ2`, pointwise negation), so the intertwining condition
  the name promises is statable here. It **discriminates**
  (`orientation_equivariant_iff`, `not_every_map_is_orientation_equivariant`),
  and the anchor now discharges from `flipZ2`'s fixed point.
* **continuum-completion CANNOT.** Its subject `Smooth2Fn : Stratum1 → RealSquared`
  is a constant map on a point (`Stratum1 := Unit`), so every in-signature body
  is either vacuous again or a statement about the codomain that ignores the
  argument. Stripped of the Lurie/Cisinski vocabulary, what "continuum
  completion" certifies is **covering-ness** — and that is shipped, at
  `SmoothNTower.latticeT2_isCoveringMap`. The predicate is therefore **retyped**
  onto the projection, and the anchor is that theorem.

**Presentation caveat, stated rather than hidden.** The shipped covering-ness
is for the **lattice** presentation `(Fin 2 → ℝ) ⧸ ℤ²`, which is
`SmoothNTower`'s own native target; the **product** presentation `(ℝ/ℤ)²` is
what `Smooth2TorusEndpoint` defers as a Mathlib gap (`IsCoveringMap.prod_map`).
So that gap is presentation-specific, not a gap in covering-ness at `n = 2`.
Nothing here claims `RealSquared = ℝ × ℝ` is the covering's total space: the
transport between the two presentations is the separate step `SmoothNTower`
records, and it is not performed.

*Followed up 2026-09-11.* `TheProductPresentationIsTheRegisterSplit` shows the
transport is not something RET needs performed: `prod_map` is the apparatus for
*assembling* a product covering from two given factors, and RET's arena is one
closure coordinate with two registers rather than a product of two circles. It
derives covering-ness for that arena directly, and recovers the product reading
by splitting the lattice componentwise — which is free precisely because the two
quanta are register-pure. That module also shows the splitting is a property of
the **quanta** and not of rank, by exhibiting a rank-2 lattice that fails it.

## R-α verification: see §R-alpha at module bottom
-/

import RET.Convergence.Smooth2TorusEndpoint
import RET.Convergence.SmoothNTower

namespace RET.Continuum.Smooth2

open RET.Convergence.Smooth2TorusEndpoint

/-! ## Re-bindings: previously-axiomatized placeholders → native realizations -/

/-- The η-Postnikov 2-stage carrier `Stratum_1 := Σ Hℤ/2` (abstracted at the
character level). The substantive realization as the actual spectrum
`Σ Hℤ/2` lives at WS3-T1 / BPQ substrate and is cited (not re-shipped) per
substrate-of-origin discipline. -/
abbrev Stratum1 : Type := Unit

/-- The η-cocycle as an (∞,2)-categorical 2-morphism, abstracted. The
substantive 2-morphism content lives in the cover-side
`Smooth2TorusEndpoint.flipZ2_descends` realization. -/
abbrev EtaCocycle2Morphism : Stratum1 → Stratum1 → Type := fun _ _ => Unit

/-- The universal rectangular `[0,1]²` 2-morphism domain, abstracted. The
substantive realization on `ℝ²` lives at `Smooth2TorusEndpoint.coverπSq`. -/
abbrev UnitSquareDomain : Type := Unit

/-- The sign-ℤ/2 = `π₀(gl₁(𝕊))` SW-duality torsor: actually `ZMod 2`. This is
the same ℤ/2 shipped at `RET.Convergence.EtaT2DeckClass.EtaH_class`.

Note: `abbrev` (not `def`) so that `SignZ2` inherits all `ZMod 2` instances
(`OfNat`, `DecidableEq`, `AddCommGroup`, …) for downstream usage in case-
discriminations such as `if s = 0 then …`. -/
abbrev SignZ2 : Type := ZMod 2

/-- The sign-ℤ/2's `0`/`1`-action on the universal `[0,1]²` 2-morphism domain
(`Unit` here, since the substantive realization is on `ℝ²` and lives at
`flipZ2`). The action is trivial at the placeholder level; the substantive
action is `Smooth2TorusEndpoint.flipZ2`. -/
def SignZ2.actsAsOrientationReversal :
    SignZ2 → UnitSquareDomain → UnitSquareDomain :=
  fun _ x => x

/-- `ℝ²` as the smooth-2-manifold endpoint, realized concretely. The cover-side
content `coverπSq : ℝ² → T²` lives at `Smooth2TorusEndpoint`. -/
abbrev RealSquared : Type := ℝ × ℝ

/-- The sign-ℤ/2 action on `ℝ²` as orientation-reversal: `0 ↦ id`, `1 ↦ flipZ2`.
This is the substantive ℤ/2-action that was previously axiomatized; it is now
defined in terms of the 0-sorry native `flipZ2`. -/
def RealSquared.signZ2Action (s : SignZ2) (p : RealSquared) : RealSquared :=
  if s = 0 then p else flipZ2 p

/-- The bridge-macro continuum-completion `Smooth_2`, as a function
`Stratum1 → RealSquared`. At the alias-shim level the function is constant
(`fun _ => (0,0)`); the substantive content of `Smooth_2` as the universal-
cover map on T² lives at `Smooth2TorusEndpoint.coverπSq`. -/
def Smooth2Fn : Stratum1 → RealSquared := fun _ => (0, 0)

/-! ## Universal-property predicates -/

/-- `f` is **orientation-equivariant**: it carries the sign-ℤ/2 action on its
domain to the shipped `signZ2Action` on `ℝ²`.

*De-vacuated 2026-09-11.* The body was `∀ (_s : SignZ2) (_x : Stratum1), True` —
both binders ignored — so the predicate held of **every** `f` and the anchor
below discharged by `trivial`. The intertwining condition is what the name
promises, and it is statable here because the codomain's action is substantive
(`RealSquared.signZ2Action`, built from `flipZ2`).

It is not vacuous: the domain action is trivial (`Stratum1 := Unit` has nothing
to act on), so equivariance says the **image is fixed by the flip**, and
`flipZ2` fixes exactly the origin. See `orientation_equivariant_iff` for the
characterisation and `not_every_map_is_orientation_equivariant` for a map that
fails it. -/
def IsOrientationEquivariant (f : Stratum1 → RealSquared) : Prop :=
  ∀ (s : SignZ2) (x : Stratum1),
    f (SignZ2.actsAsOrientationReversal s x) = RealSquared.signZ2Action s (f x)

/-- The non-trivial sign is not the trivial one — the `SignZ2` fact the
characterisation turns on. -/
theorem signZ2_one_ne_zero : (1 : SignZ2) ≠ 0 := by decide

/-- **The equivariant maps are exactly those landing on the flip's fixed
point.** Taking the non-trivial sign gives `f x = flipZ2 (f x)`, and a point
equal to its own negation is the origin. So the predicate pins its subject
rather than admitting everything. -/
theorem orientation_equivariant_iff (f : Stratum1 → RealSquared) :
    IsOrientationEquivariant f ↔ ∀ x, f x = (0, 0) := by
  constructor
  · intro h x
    have h1 : f x = RealSquared.signZ2Action 1 (f x) := h 1 x
    rw [RealSquared.signZ2Action, if_neg signZ2_one_ne_zero] at h1
    have hfst : (f x).1 = -(f x).1 := congrArg Prod.fst h1
    have hsnd : (f x).2 = -(f x).2 := congrArg Prod.snd h1
    exact Prod.ext (by linarith) (by linarith)
  · intro h s x
    show f x = RealSquared.signZ2Action s (f x)
    rw [h x, RealSquared.signZ2Action]
    by_cases hs : s = 0
    · rw [if_pos hs]
    · rw [if_neg hs]; unfold flipZ2; simp

/-- **The predicate constrains its carrier.** A map into a point other than the
origin is not orientation-equivariant — so `IsOrientationEquivariant` is a
genuine condition, which the `True`-bodied version was not. -/
theorem not_every_map_is_orientation_equivariant :
    ¬ IsOrientationEquivariant (fun _ => ((1 : ℝ), (0 : ℝ))) := by
  intro h
  have h1 : (1 : ℝ) = 0 :=
    congrArg Prod.fst ((orientation_equivariant_iff _).mp h PUnit.unit)
  norm_num at h1

/-- A projection is a **bridge-macro continuum completion** when it is a
covering map — the continuum covering its own quotient by a discrete lattice.

*Retyped 2026-09-11.* The body was `True` with the argument `_f` ignored. No
in-signature body was available at the old type, because its subject
`Smooth2Fn : Stratum1 → RealSquared` is a constant map on a one-point domain.
Run through the reframe gate, what the (∞,2)-categorical apparatus *certifies*
here is covering-ness — sourced by the lattice's discreteness, exactly as
`SmoothNTower` dissolves `Smooth_n` — and that is shipped. The predicate is
stated over the projection, where the content lives. -/
def IsBridgeMacroContinuumCompletion {E B : Type} [TopologicalSpace E]
    [TopologicalSpace B] (π : E → B) : Prop := IsCoveringMap π

/-! ## The lattice presentation at `n = 2` -/

/-- The rank-2 integer lattice inside the 2-dimensional real space, in
`SmoothNTower`'s own presentation. -/
abbrev latticeTwo : AddSubgroup (Fin 2 → ℝ) :=
  (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))).toAddSubgroup

/-- The `n = 2` lattice-quotient projection — the continuum over its quotient
by the discrete lattice. This is the covering whose covering-ness
`SmoothNTower` ships; the product presentation `(ℝ/ℤ)²` is the separate
transport (see the header's presentation caveat). -/
abbrev latticeCoverTwo : (Fin 2 → ℝ) → ((Fin 2 → ℝ) ⧸ latticeTwo) :=
  QuotientAddGroup.mk

/-! ## Anchor theorems (previously axiomatized) -/

/-- **Anchor (RR.1) — the bridge-macro continuum completion.** The `n = 2`
lattice-quotient projection is a covering map.

*Was `trivial` against a `True`-bodied predicate until 2026-09-11; it is now
the shipped `SmoothNTower.latticeT2_isCoveringMap`, which is 0-sorry and
derives covering-ness from the lattice's discreteness.* The Lurie HA §7.4.1
Postnikov route is the convergent specification (Principle XVI), cited and not
imported. -/
theorem lurie_HA_postnikov_anchor :
    IsBridgeMacroContinuumCompletion latticeCoverTwo :=
  RET.Convergence.SmoothNTower.latticeT2_isCoveringMap

/-- **Anchor (RR.2 / RR.5) — orientation**: `Smooth2Fn` is orientation-
equivariant.

*Was `fun _ _ => trivial` until 2026-09-11.* It now discharges through the
characterisation: `Smooth2Fn` is constant at the origin, which is `flipZ2`'s
unique fixed point. -/
theorem cisinski_lurie_orientation_anchor : IsOrientationEquivariant Smooth2Fn :=
  (orientation_equivariant_iff Smooth2Fn).mpr (fun _ => rfl)

/-! ## The closure-grade theorem -/

/-- **Smooth_2 closure-grade — the two universal-property legs.** The lattice
cover is a covering map, and the bridge-macro map is orientation-equivariant.

*Both conjuncts carried `True` until 2026-09-11.* They are now a shipped
covering-map theorem and a discriminating equivariance condition respectively.

Two things a caller should know, since this is the name downstream modules
cite. The legs have **different subjects** — the covering leg is about the
projection, the orientation leg about `Smooth2Fn` — which is what retyping the
first one costs, and what the old common subject concealed. And the legs are
of **different weights**: the covering leg is a real theorem about the lattice
quotient, while the orientation leg is a real *condition* whose instance here
is small, since `Smooth2Fn` is a shim-level constant sitting at the flip's
fixed point. What was fixed is that the condition can now fail; what is not
claimed is that satisfying it at this subject is deep. -/
theorem Smooth2_closure_grade :
    IsBridgeMacroContinuumCompletion latticeCoverTwo
      ∧ IsOrientationEquivariant Smooth2Fn :=
  ⟨lurie_HA_postnikov_anchor, cisinski_lurie_orientation_anchor⟩

/-! ## Cascade closures -/

/-- **W16.O7 closure** (bridge-macro Q in §DD): the lattice cover is a covering
map. -/
def W16_O7_closure : Prop := IsBridgeMacroContinuumCompletion latticeCoverTwo

/-- **W16.O8 ≡ A012 closure** (per-leg uniqueness + no-NT). -/
def W16_O8_A012_closure : Prop := IsOrientationEquivariant Smooth2Fn

/-- **A011 closure** (WS16 mission — 3+1 spacetime emergence).

**The name still outruns the content, and that is recorded rather than
fixed.** What is held is covering-ness at `n = 2` plus an equivariance
condition on a constant map; neither is a `3+1` statement. `SmoothNTower`
ships the `n = 4` covering (`latticeT4_isCoveringMap`), so the `3+1` leg is
reachable, but stating it is a WS16 content question and is not done here. -/
def A011_closure : Prop :=
  IsBridgeMacroContinuumCompletion latticeCoverTwo ∧ IsOrientationEquivariant Smooth2Fn

/-- **Cascade closure-grade** — the full Smooth_2-cascade conjunction. -/
theorem Smooth2_cascade_closure_grade :
    W16_O7_closure
    ∧ W16_O8_A012_closure
    ∧ A011_closure :=
  ⟨lurie_HA_postnikov_anchor, cisinski_lurie_orientation_anchor,
   ⟨lurie_HA_postnikov_anchor, cisinski_lurie_orientation_anchor⟩⟩
/-! ## §R-alpha — R-α verification subsection (retirement)

1. **Axiom retirement, not advancement**: this module previously carried 11
   axioms standing in for absent Mathlib4 ∞-categorical / cubical-realization
   infrastructure. The retirement removes the axioms by re-binding the
   previously-axiomatized names to concrete native realizations
   (`SmoothNTower` covering leg + `Smooth2TorusEndpoint` algebraic +
   orientation legs). The substantive content lives at the native endpoint;
   this module is purely an API-preservation alias-shim.

2. **What the retirement DOES**: eliminates 11 axiom declarations from the
   `RET.lean` build closure (the live axiomatic surface drops to one module:
   `RET0/BridgeFunctor.lean`, 13 axioms). Preserves every previously-public
   name, signature, and downstream-consumable API.

3. **What the retirement does NOT do**: advance any substantive Smooth_2 /
   Smooth_n closure floor. The paper-math closure-grade derivation chain (Lurie
   HA + Cisinski + Cauchy + WS16 Session 15 + Lemma 17.K.1) stands
   independently at the program level; this Lean retirement is infrastructure-
   map hygiene, not a grade advancement. The substantive forcing of "ℝ² is
   THE canonical bridge-macro output," the `SmoothManifoldWithCorners`
   instance, the metric tensor, the orientation bundle, and Wick-rotation
   forcing all remain at their substrate-of-origin workstreams.

4. **Convergence-not-dependence**: the native endpoint
   (`SmoothNTower.lattice_isCoveringMap` + `Smooth2TorusEndpoint.coverπSq` +
   `flipZ2`) is the manifest content; the previously-axiomatized
   (∞,2)-categorical Postnikov + Cisinski cubical-realization extraction is
   the convergent specification, cited not imported.

5. **0-axiom / 0-sorry**: every previously-axiomatized name is backed by a
   concrete definition or a proved theorem. *Corrected 2026-09-11: this read
   "or a `trivial`-discharged theorem", which is what the two vacuous
   universal-property predicates were. Neither anchor discharges by `trivial`
   any more — one is `SmoothNTower.latticeT2_isCoveringMap`, the other runs
   through `orientation_equivariant_iff`.*

6. **Substrate-of-origin discipline**: the 2026-06-01 retirement advanced no
   floor and was API-preservation hygiene. The 2026-09-11 de-vacuation is not
   hygiene: it replaces two predicates that held of everything with one shipped
   covering-map theorem and one condition that discriminates. What is still
   *not* advanced is the forcing that `ℝ²` is the canonical bridge-macro
   output, and the transport from the lattice presentation to the product
   presentation — both stated in the header, neither claimed.
-/

/-! ## Axiom footprint

Added 2026-09-11 with the de-vacuation. The module had no `#print axioms` guard
— which is what let two `True`-bodied predicates and two `trivial` discharges
sit under a closure name without a kernel check on the surface. -/

#print axioms orientation_equivariant_iff
#print axioms not_every_map_is_orientation_equivariant
#print axioms cisinski_lurie_orientation_anchor
#print axioms lurie_HA_postnikov_anchor
#print axioms Smooth2_closure_grade
#print axioms Smooth2_cascade_closure_grade

end RET.Continuum.Smooth2
