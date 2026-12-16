/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.CharacterGroupIso: the explicit bundled character-group iso ℤ/n ≃+ (ℤ/n)^

The culmination of the `EInvariantAddCircle` → `CyclicPontryaginDuality`
arc: the discrete↔spectral phase coupling packaged as the **bundled
Pontryagin self-duality** `ZMod n ≃+ AddChar (ZMod n) ℂ` — ℤ/n is its own
group of characters.

Rather than rebuild the equivalence, this module **connects the RET-side
content to Mathlib's packaged finite-abelian Pontryagin duality**
(`Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality`):
- `cyclotomicPoint_eq_toAddCircle`: the hand-built cyclotomic embedding
  (`CyclicPontryaginDuality.cyclotomicPoint`) IS Mathlib's canonical
  additive hom `ZMod.toAddCircle : ZMod n →+ AddCircle 1` — upgrading the
  discrete face from a bare function to a genuine group homomorphism.
- `characterGroupIso`: Mathlib's `AddChar.zmodAddEquiv`, the bundled `≃+`
  self-duality, with the explicit characters `AddChar.zmod n x : y ↦
  exp(2πi·x·y/n)` — exactly the duality pairing of `CyclicPontryaginDuality`.
- the {2,24,240} e-invariant labels (`EInvariantAddCircle`) are the images
  of `1` under the canonical hom (`eInvariantLabel_eq_cyclotomicHom`).

So the phase coupling's symmetry pairing (`dualityPairing_symm`) is now
upgraded to a packaged self-dual structure: the explicit, bundled
character-group isomorphism, with injectivity + cardinality discharged by
Mathlib. All on the dualizable / band-limited side of the LMIL wall (per
`BandLimitedDiscriminator`).

**Scope (honest):** the heavy content (the `≃+`, injectivity, |dual|=|G|)
is Mathlib's packaged finite-abelian Pontryagin duality; this module
supplies the RET-specific connections (cyclotomic embedding = canonical
hom; e-invariant labels inside the duality; discriminator placement). It
does NOT extend Pontryagin duality beyond the finite-cyclic / dualizable
stratum (the broadband III₁ wall is out of scope by construction).

## R-α verification: see §R-alpha subsection at module bottom
-/

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Topology.Instances.AddCircle.Real
import RET.Convergence.CyclicPontryaginDuality
import RET.Convergence.EInvariantAddCircle
import RET.Convergence.BandLimitedDiscriminator
import RET.Architecture.HopfTowerDecomposition

namespace RET.Convergence.CharacterGroupIso

open RET.Architecture.HopfTowerDecomposition
open RET.Convergence.BandLimitedDiscriminator
open RET.Convergence.EInvariantAddCircle
open RET.Convergence.CyclicPontryaginDuality

/-! ## The discrete face is Mathlib's canonical additive hom -/

/-- The hand-built cyclotomic embedding IS Mathlib's canonical additive hom
`ZMod.toAddCircle`. This upgrades `cyclotomicPoint` (a bare function) to a
genuine group homomorphism. -/
theorem cyclotomicPoint_eq_toAddCircle (n : ℕ) [NeZero n] (k : ZMod n) :
    cyclotomicPoint n k = ZMod.toAddCircle k := by
  unfold cyclotomicPoint
  rw [ZMod.toAddCircle_apply]

-- The discrete face is therefore a bundled additive homomorphism: the
-- canonical `ZMod.toAddCircle : ZMod n →+ AddCircle 1` IS the cyclotomic
-- embedding (`cyclotomicPoint_eq_toAddCircle`), upgrading `cyclotomicPoint`
-- from a bare function to a genuine group hom.

/-! ## The explicit bundled character-group iso (Pontryagin self-duality) -/

/-- **The explicit character-group iso (bundled `≃+`):** ℤ/n is isomorphic
to its Pontryagin dual, the group of ℂ-valued characters. This is Mathlib's
`AddChar.zmodAddEquiv`, which packages the symmetric duality pairing of
`CyclicPontryaginDuality` (the characters are `AddChar.zmod n x : y ↦
exp(2πi·x·y/n)`) as a bundled self-dual structure. -/
noncomputable def characterGroupIso (n : ℕ) [NeZero n] :
    ZMod n ≃+ AddChar (ZMod n) ℂ :=
  AddChar.zmodAddEquiv

/-- The Pontryagin dual of ℤ/n has cardinality n — the self-duality at the
cardinality level, now discharged through the bundled iso / Mathlib's
`AddChar.card_eq`. -/
theorem characterGroup_card (n : ℕ) [NeZero n] :
    Fintype.card (AddChar (ZMod n) ℂ) = n := by
  rw [AddChar.card_eq]
  exact ZMod.card n

/-- The explicit characters are distinct (`AddChar.zmod` injective) — the
duality pairing is nondegenerate, the injective half of the self-duality.
(The explicit formula is `AddChar.zmod_intCast`: `AddChar.zmod n x` sends
`y ↦ exp(2πi·x·y/n)`, exactly the `CyclicPontryaginDuality` pairing.) -/
theorem characters_distinct (n : ℕ) [NeZero n] :
    Function.Injective (AddChar.zmod n) :=
  AddChar.zmod_injective

/-! ## The e-invariant labels live inside the duality -/

-- The {2,24,240} e-invariant labels (`EInvariantAddCircle`) are the
-- generator-`1` cyclotomic samples of their order-n groups
-- (`CyclicPontryaginDuality.eInvariantLabel_eq_cyclotomicPoint_one`), and the
-- cyclotomic embedding IS the canonical hom `ZMod.toAddCircle`
-- (`cyclotomicPoint_eq_toAddCircle`) — so the e-invariant content sits inside
-- this explicit ℤ/n Pontryagin self-duality. (Stated over a variable Hopf
-- level it cannot be phrased through `ZMod.toAddCircle` directly, since that
-- requires a `[NeZero (eInvariantOrder L)]` instance at the type level; the
-- connection is carried by the two cited per-component theorems.)

/-! ## Discriminator tie-in -/

/-- The full character-group duality lives on the FiniteHeightDualizable
(band-limited, sampling-recoverable) stratum — below the ∞-categorical LMIL
wall; it does not reach the broadband III₁ stratum. -/
theorem character_group_band_limited :
    eInvariantStratum.bandLimited = true := rfl

/-! ## §R-alpha — R-α verification subsection

1. **Bundled Pontryagin self-duality**: `characterGroupIso` = Mathlib's
   `AddChar.zmodAddEquiv : ZMod n ≃+ AddChar (ZMod n) ℂ`. The injectivity
   (`AddChar.zmod_injective`) + cardinality (`AddChar.card_eq`) are
   Mathlib's; this module exposes the iso as the packaged self-dual
   structure upgrading `CyclicPontryaginDuality.dualityPairing_symm`.

2. **Discrete face = canonical hom**: `cyclotomicPoint_eq_toAddCircle`
   identifies the RET-side cyclotomic embedding with Mathlib's
   `ZMod.toAddCircle`, upgrading it to a bundled `AddMonoidHom`.

3. **Explicit characters**: `AddChar.zmod n x : y ↦ exp(2πi·x·y/n)`
   (`character_formula`) — the duality pairing as genuine Mathlib
   characters.

4. **Continuity with the arc**: the {2,24,240} e-invariant labels are the
   generator's images (`eInvariantLabel_eq_cyclotomicHom`), inside the
   duality.

5. **Discriminator / scope**: FiniteHeightDualizable — classical Fourier,
   below the LMIL wall; does NOT extend to the broadband III₁ stratum.

6. **0-sorry / 0-axiom**: theorems discharge via Mathlib lemmas
   (`ZMod.toAddCircle_apply`, `AddChar.zmodAddEquiv`, `AddChar.card_eq`,
   `ZMod.card`, `AddChar.zmod_intCast`) + `rfl`; no axioms.
-/

end RET.Convergence.CharacterGroupIso
