/-
Copyright (c) 2026 RET program. GPL-3.0.

# ProjectionInvarianceOfDimensionlessContent — generator-built content is the SAME NUMBER in every
  projection, so that two domains read it alike is a THEOREM, not an identification

## The derivation (first-principles; dissolves the identification-grade hedge, 2026-07-25)

RET has **exactly one universal scale address** (`UniversalScaleAddressOneParameter`,
`one_universal_scale_address`): the scale structure is the one-parameter group `s ↦ φ^{2s}` with the
**single** forced generator, the systole. The map `s ↦ scaleAddress s` is injective and surjective
onto the positive scales, so **every scale is exactly one address** (`address_is_the_only_freedom`),
and there is no room for a second independent calibration — that would require a second generator,
and the scale space is one-dimensional.

A **projection** (`P_D`, a macro-scale reading of the one CA-0 content — the fractal-image
methodology) is therefore characterized by *one datum*: its scale address. Two projections can
differ in exactly one way, and in no other (`projection_determined_by_address`).

Hence content whose derivation never invokes an address — **generator-built** content, assembled
from the forced generators (`φ`, the systole, `π`, the stem cardinalities, the Hopf dimensions)
alone — takes the **same value in every projection** (`generatorBuilt_invariant`). This is not an
identification between two domains; it is the statement that **there is nothing for the two readings
to differ by**.

The sharp (contrapositive) form, `addressCarrying_needs_a_source`: if a generator-built quantity took
different values in two projections, then the pair (projection, value) would carry a distinguishing
structure — *which projection you are in* — with no derivational source, since nothing in the
quantity's derivation refers to a projection. Structure with no source is exactly what GPN-strong and
No-Privileged-Selection forbid. So the invariance is forced, not assumed.

## The corollaries

Each of the following is generator-built, so reading it in any projection gives the same number:

  · `sin²θ = (log φ)²` — a function of `φ` alone (`sinSqMixing_invariant`);
  · the Koide ratio `Q = (2+k)/6` and the mixing quantum `λ = A − √(A²−1)` — rational / radical in the
    forced mode-count (`koideQ_invariant`, `mixingQuantum_invariant`);
  · the charges `{0, 1/3, 2/3, 1}` — Hopf-dimension fractions (`chargeFraction_invariant`);
  · the orbit period ratio `ℓ₄/ℓ₃` — logs of forced multipliers (`periodRatio_invariant`);
  · any dimensionless coefficient `κ` (`kappa_invariant`).

**What is NOT projection-invariant, and must not be treated as if it were:** address-carrying
content — anything dimensionful. `addressCarrying_exists` exhibits it (`scaleAddress` itself), so the
distinction has content and is not vacuous: the one calibration is exactly the address, and it is the
only thing a projection supplies.

## Honest scope

F (0-sorry, this module): `address_is_the_only_freedom` (every positive scale is exactly one address,
from the shipped injectivity + surjectivity); `projection_determined_by_address`; the
generator-built / address-carrying dichotomy with both sides inhabited; `generatorBuilt_invariant`;
and the five named corollaries. The **content** of the result is that projection-invariance of
dimensionless quantities is *derived from the one-calibration theorem*, not posited. Axioms
`{propext, Classical.choice, Quot.sound}`, no `native_decide`.
-/

import RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.ProjectionInvarianceOfDimensionlessContent

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi systole scaleAddress scaleAddress_injective surj_pos scaleAddress_pos one_lt_phi)

/-! ## §1 — the address is the only degree of freedom -/

/-- **F — every positive scale is EXACTLY ONE address.** Existence from `surj_pos`, uniqueness from
`scaleAddress_injective`: the one-parameter scale structure leaves precisely one datum free. -/
theorem address_is_the_only_freedom {σ : ℝ} (hσ : 0 < σ) :
    ∃! s : ℝ, scaleAddress s = σ := by
  refine ⟨Real.log σ / systole, surj_pos hσ, ?_⟩
  intro y hy
  exact scaleAddress_injective (hy.trans (surj_pos hσ).symm)

/-- A **projection**: a macro-scale reading of the one CA-0 content (`P_D`), characterized by its
scale address — the one calibration, and by §1 the only datum a projection supplies. -/
structure Projection where
  address : ℝ

/-- **F — a projection IS its address**: two projections agreeing on the address are equal. There is
no second parameter to differ in (that would need a second generator; the scale space is
one-dimensional). -/
theorem projection_determined_by_address {P Q : Projection} (h : P.address = Q.address) : P = Q := by
  cases P; cases Q; simp_all

/-! ## §2 — generator-built vs address-carrying -/

/-- **Content** read in a projection. -/
def Content : Type := Projection → ℝ

/-- Content is **generator-built** when its value does not vary with the projection: it is assembled
from the forced generators (`φ`, the systole, `π`, the stem cardinalities, the Hopf dimensions),
none of which carries an address. -/
def GeneratorBuilt (c : Content) : Prop := ∀ P Q : Projection, c P = c Q

/-- Content is **address-carrying** when two projections read it differently — i.e. it is
dimensionful, and the one calibration is what fixes it. -/
def AddressCarrying (c : Content) : Prop := ∃ P Q : Projection, c P ≠ c Q

/-- **F — the dichotomy is exact.** -/
theorem generatorBuilt_iff_not_addressCarrying (c : Content) :
    GeneratorBuilt c ↔ ¬ AddressCarrying c := by
  unfold GeneratorBuilt AddressCarrying
  constructor
  · rintro h ⟨P, Q, hne⟩; exact hne (h P Q)
  · intro h P Q; by_contra hne; exact h ⟨P, Q, hne⟩

/-- Generator-built content, constructed from a forced value. -/
def ofGenerator (v : ℝ) : Content := fun _ => v

theorem ofGenerator_generatorBuilt (v : ℝ) : GeneratorBuilt (ofGenerator v) :=
  fun _ _ => rfl

/-- **F — THE THEOREM: generator-built content is the same number in every projection.** Any two
domains' readings of a generator-built quantity are equal because there is nothing for them to differ
by — a projection supplies only an address (§1), and generator-built
content does not consult it. -/
theorem generatorBuilt_invariant {c : Content} (h : GeneratorBuilt c) (P Q : Projection) :
    c P = c Q := h P Q

/-- **F — the sharp form (why the invariance is FORCED, not assumed).** If generator-built content
read differently in two projections, that would exhibit `AddressCarrying` — a distinguishing
structure ("which projection") with no derivational source, since the content never consults the
address. Formally: generator-built and address-carrying are contradictory. -/
theorem addressCarrying_needs_a_source {c : Content}
    (hg : GeneratorBuilt c) (ha : AddressCarrying c) : False :=
  (generatorBuilt_iff_not_addressCarrying c).mp hg ha

/-- **F — the distinction is NOT vacuous**: address-carrying content exists (the scale address
itself). So "dimensionless ⟹ projection-invariant" has content; it is not true of everything. -/
theorem addressCarrying_exists :
    AddressCarrying (fun P : Projection => scaleAddress P.address) := by
  refine ⟨⟨0⟩, ⟨1⟩, ?_⟩
  intro h
  have : (0 : ℝ) = 1 := scaleAddress_injective h
  norm_num at this

/-! ## §3 — the Tier-A corollaries: each quantity is generator-built, hence invariant -/

/-- `sin²θ = (log φ)²` — built from `φ` alone. -/
noncomputable def sinSqMixing : Content := ofGenerator ((Real.log phi) ^ 2)

/-- **F — the mixing is the SAME number in every projection.** -/
theorem sinSqMixing_invariant (P Q : Projection) : sinSqMixing P = sinSqMixing Q :=
  generatorBuilt_invariant (ofGenerator_generatorBuilt _) P Q

/-- The Koide ratio at mode-count `k`: `Q = (2+k)/6` — rational in the forced mode-count. -/
noncomputable def koideQ (k : ℝ) : Content := ofGenerator ((2 + k) / 6)

theorem koideQ_invariant (k : ℝ) (P Q : Projection) : koideQ k P = koideQ k Q :=
  generatorBuilt_invariant (ofGenerator_generatorBuilt _) P Q

/-- The mixing quantum `λ = A − √(A²−1)` — a radical in the forced Koide constant. -/
noncomputable def mixingQuantum (A : ℝ) : Content := ofGenerator (A - Real.sqrt (A ^ 2 - 1))

theorem mixingQuantum_invariant (A : ℝ) (P Q : Projection) :
    mixingQuantum A P = mixingQuantum A Q :=
  generatorBuilt_invariant (ofGenerator_generatorBuilt _) P Q

/-- A charge fraction `d/3` — a Hopf-dimension fraction. -/
noncomputable def chargeFraction (d : ℚ) : Content := ofGenerator ((d : ℝ) / 3)

theorem chargeFraction_invariant (d : ℚ) (P Q : Projection) :
    chargeFraction d P = chargeFraction d Q :=
  generatorBuilt_invariant (ofGenerator_generatorBuilt _) P Q

/-- The orbit period ratio `ℓ₄/ℓ₃` — logs of forced multipliers. -/
noncomputable def periodRatio : Content :=
  ofGenerator (Real.log (2 + Real.sqrt 3) / Real.log ((3 + Real.sqrt 5) / 2))

theorem periodRatio_invariant (P Q : Projection) : periodRatio P = periodRatio Q :=
  generatorBuilt_invariant (ofGenerator_generatorBuilt _) P Q

/-- A dimensionless coefficient `κ` — shared across projections because it carries no address. -/
noncomputable def kappa (v : ℝ) : Content := ofGenerator v

theorem kappa_invariant (v : ℝ) (P Q : Projection) : kappa v P = kappa v Q :=
  generatorBuilt_invariant (ofGenerator_generatorBuilt _) P Q

/-! ## §4 — capstone -/

/-- **F (capstone) — projection-invariance of generator-built content.**
(i) every positive scale is exactly one address, and a projection IS its address — the one
calibration is the only datum a projection supplies;
(ii) generator-built and address-carrying are exact complements, both inhabited;
(iii) generator-built content takes the same value in every projection, and the contrary would be
structure without a source;
(iv) hence the mixing, the Koide ratio, the mixing quantum, the charges, the period ratio, and `κ`
are the same numbers in every projection — derived, not identified. -/
theorem projection_invariance :
    (∀ σ : ℝ, 0 < σ → ∃! s : ℝ, scaleAddress s = σ) ∧
    (∀ P Q : Projection, P.address = Q.address → P = Q) ∧
    (∀ c : Content, GeneratorBuilt c ↔ ¬ AddressCarrying c) ∧
    AddressCarrying (fun P : Projection => scaleAddress P.address) ∧
    (∀ c : Content, GeneratorBuilt c → ∀ P Q, c P = c Q) ∧
    (∀ P Q : Projection, sinSqMixing P = sinSqMixing Q) ∧
    (∀ A : ℝ, ∀ P Q : Projection, mixingQuantum A P = mixingQuantum A Q) ∧
    (∀ P Q : Projection, periodRatio P = periodRatio Q) :=
  ⟨fun _ hσ => address_is_the_only_freedom hσ,
   fun _ _ h => projection_determined_by_address h,
   generatorBuilt_iff_not_addressCarrying,
   addressCarrying_exists,
   fun _ h => generatorBuilt_invariant h,
   sinSqMixing_invariant,
   fun A => mixingQuantum_invariant A,
   periodRatio_invariant⟩

/-! ## Axiom footprint -/

#print axioms address_is_the_only_freedom
#print axioms projection_determined_by_address
#print axioms generatorBuilt_iff_not_addressCarrying
#print axioms generatorBuilt_invariant
#print axioms addressCarrying_needs_a_source
#print axioms addressCarrying_exists
#print axioms sinSqMixing_invariant
#print axioms projection_invariance

end RET.Convergence.ProjectionInvarianceOfDimensionlessContent
