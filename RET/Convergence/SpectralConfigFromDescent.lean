/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.SpectralConfigFromDescent — the generator / generated split of a configuration,
  defined from associativity on the doubling, with its extent, its boundary at the cap, and the
  spectral type as a separate coordinate

## The split

A configuration is a `(depth, kind)` pair, and its kind is `generator` or `generated`
(`ContentKind`). The spectral predicate is the kind: `Config.IsSpectral c ↔ c.kind = generated`
(`isSpectral_iff_generated`, by definition). The two kinds are anchored to the doubling:

  · **generator = gluable.** For every pair of octonions the associator vanishes on every triple
    drawn from the pair (`real_content_is_gluable`, from `TheGluingFloorHoldsForEveryPair`).

  · **generated = the break.** The associator of `e₁, e₂, eL` is nonzero
    (`spectral_content_is_generated`).

## Extent

`Config.stratum` sends `generator` to the band-limited, dualizable stratum and `generated` to the
non-band-limited, non-dualizable one (`real_is_band_limited`, `spectral_is_broadband`), and the two
strata are distinct (`split_is_the_wall`, from `BandLimitedDiscriminator.wall_is_real`).

## Type

`SpectralClass` carries the kind together with a spectral type, discrete or continuous, as a second
coordinate. The extent is a function of the kind alone (`SpectralClass.extentBandLimited`), and both
types occur with kind `generated` (`type_independent_of_kind`), so the kind does not fix the type.

## The boundary is the cap

The cap is depth 3 (`cap_is_octonion_cliff`): the enumeration stops at the octonions, and the depth-3
break is what the next doubling loses — sedenion left alternativity would make every octonion
associator vanish, so the sedenions are not left alternative, and they have a zero divisor
(`CayleyDicksonZeroDivisorCap.cascade_caps_at_octonion`). With generator content available at
depths `1 … 3` and generated content from depth 3 on, the two overlap exactly at the cap
(`boundary_is_cap`), only generated content is available above it (`only_spectral_above_cap`), and
generated content is available at arbitrarily large depth (`spectral_content_unbounded`).

The spectral predicate is a function of the kind alone and makes no reference to the weld
(`spectral_characterized_without_sigma`).
-/

import RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
import RET.Foundations.GroundedRoutes.Correspondences.CayleyDicksonCascadeCap
import RET.Convergence.CayleyDicksonZeroDivisorCap
import RET.Convergence.BandLimitedDiscriminator

namespace RET.Convergence.SpectralConfigFromDescent

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
open RET.Foundations.GroundedRoutes.Correspondences.CayleyDicksonCascadeCap
open RET.Convergence.BandLimitedDiscriminator

/-! ## §1 — The descent: depth + content kind -/

/-- The cap depth: within ONE tower the division-algebra generators stop at depth 3 (octonions).
This is the real/imaginary boundary depth. -/
def cap : ℕ := 3

/-- **The cap is the octonion depth, and the break is why the cascade stops there.** The enumeration
stops at the octonions; the next doubling is not left alternative, because sedenion left
alternativity would make every octonion associator vanish and the depth-3 associator is nonzero; and
it has a zero divisor. -/
theorem cap_is_octonion_cliff :
    NormedDivisionAlgebra.octonions.cayleyDouble = none ∧ cap = 3 ∧
    (¬ ∀ x y : RET.Convergence.CayleyDicksonZeroDivisorCap.SS, (x * x) * y = x * (x * y)) ∧
    (∃ x y : RET.Convergence.CayleyDicksonZeroDivisorCap.SS, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0) :=
  ⟨cascade_caps_at_octonions, rfl,
   RET.Convergence.CayleyDicksonZeroDivisorCap.sedenions_lose_the_floor.2,
   RET.Convergence.CayleyDicksonZeroDivisorCap.sedenion_not_division_algebra⟩

/-- A configuration's content kind: `generator` (gluable, band-limited stratum) or `generated`
(the break, non-band-limited stratum). -/
inductive ContentKind where
  | generator
  | generated
  deriving DecidableEq, Repr

/-- A configuration: a depth together with a content kind. -/
structure Config where
  depth : ℕ
  kind  : ContentKind
  deriving DecidableEq, Repr

/-! ## §2 — The spectral predicate is the kind -/

/-- A configuration is **spectral** when its content kind is `generated`. -/
def Config.IsSpectral (c : Config) : Prop := c.kind = ContentKind.generated

/-- A configuration is **real** when its content kind is `generator`. -/
def Config.IsReal (c : Config) : Prop := c.kind = ContentKind.generator

instance (c : Config) : Decidable c.IsSpectral := by
  unfold Config.IsSpectral; infer_instance

instance (c : Config) : Decidable c.IsReal := by
  unfold Config.IsReal; infer_instance

/-- **F — real and spectral are exclusive and exhaustive.** -/
theorem real_xor_spectral (c : Config) : c.IsReal ↔ ¬ c.IsSpectral := by
  unfold Config.IsReal Config.IsSpectral
  cases c.kind <;> simp

/-- **F — the spectral predicate is the content kind**, by definition. -/
theorem isSpectral_iff_generated (c : Config) :
    c.IsSpectral ↔ c.kind = ContentKind.generated := Iff.rfl

/-! ## §3 — The kinds, on the doubling: the floor and the break -/

/-- **F (re-exported) — the floor, for every pair.** For all octonions `x, y`, the associator
vanishes on every triple drawn from `{x, y}`. -/
theorem real_content_is_gluable :
    ∀ x y : OO, ∀ a ∈ ({x, y} : Set OO), ∀ b ∈ ({x, y} : Set OO), ∀ c ∈ ({x, y} : Set OO),
      associator a b c = 0 :=
  RET.Convergence.TheGluingFloorHoldsForEveryPair.associator_vanishes_on_any_two

/-- **F (re-exported) — the break**: the associator of `e₁, e₂, eL` is nonzero. -/
theorem spectral_content_is_generated : associator e1 e2 eL ≠ 0 :=
  associator_e1_e2_eL_ne_zero

/-! ## §4 — Mapping to the band-limited / broadband stratum -/

/-- The **extent** stratum of a configuration: `generator` to the band-limited, dualizable stratum;
`generated` to the non-band-limited, non-dualizable one. The spectral type is a separate coordinate
(§4.5). -/
def Config.stratum (c : Config) : SpectralStratum :=
  match c.kind with
  | ContentKind.generator => SpectralStratum.FiniteHeightDualizable
  | ContentKind.generated => SpectralStratum.InfiniteHeightNonDualizable

/-- **F — a real configuration is band-limited.** -/
theorem real_is_band_limited (c : Config) (h : c.IsReal) :
    c.stratum.bandLimited = true := by
  unfold Config.IsReal at h
  unfold Config.stratum
  rw [h]; rfl

/-- **F — a spectral configuration is not band-limited.** -/
theorem spectral_is_broadband (c : Config) (h : c.IsSpectral) :
    c.stratum.bandLimited = false := by
  unfold Config.IsSpectral at h
  unfold Config.stratum
  rw [h]; exact modularIII1_not_bandLimited

/-- **F — the split is the band-limited wall.** Real configurations are band-limited, spectral ones
are not, and their strata are distinct. -/
theorem split_is_the_wall (c d : Config) (hc : c.IsReal) (hd : d.IsSpectral) :
    c.stratum.bandLimited = true ∧ d.stratum.bandLimited = false ∧
      c.stratum ≠ d.stratum := by
  refine ⟨real_is_band_limited c hc, spectral_is_broadband d hd, ?_⟩
  unfold Config.IsReal at hc
  unfold Config.IsSpectral at hd
  unfold Config.stratum
  rw [hc, hd]
  exact wall_is_real

/-! ## §4.5 — The spectral type is a separate coordinate

The extent is a function of the content kind; the spectral type, discrete or continuous, is a
second coordinate of `SpectralClass`, and both of its values occur with kind `generated`. -/

/-- The **spectral type**: discrete or continuous. -/
inductive SpectralType where
  | discrete
  | continuous
  deriving DecidableEq, Repr

/-- A **spectral class**: a content kind together with a spectral type. -/
structure SpectralClass where
  kind : ContentKind
  type : SpectralType
  deriving DecidableEq, Repr

/-- The **extent** of a spectral class, a function of its kind alone: `generator` is band-limited,
`generated` is not. -/
def SpectralClass.extentBandLimited (s : SpectralClass) : Bool :=
  match s.kind with
  | ContentKind.generator => true
  | ContentKind.generated => false

/-- The generated, discrete spectral class. -/
def generatedDiscreteClass : SpectralClass := ⟨ContentKind.generated, SpectralType.discrete⟩

/-- The generated, continuous spectral class. -/
def generatedContinuousClass : SpectralClass := ⟨ContentKind.generated, SpectralType.continuous⟩

/-- **F — the spectral type is not fixed by the kind.** The two generated classes share their kind
and differ in type. This holds because the type is a separate coordinate of `SpectralClass`. -/
theorem type_independent_of_kind :
    generatedDiscreteClass.kind = generatedContinuousClass.kind ∧
    generatedDiscreteClass.type ≠ generatedContinuousClass.type := by
  refine ⟨rfl, ?_⟩
  decide

/-- **F — the generated discrete class is not band-limited**: its extent is its kind's. -/
theorem generated_discrete_is_not_band_limited :
    generatedDiscreteClass.kind = ContentKind.generated ∧
    generatedDiscreteClass.type = SpectralType.discrete ∧
    generatedDiscreteClass.extentBandLimited = false :=
  ⟨rfl, rfl, rfl⟩

/-- **F — a generated spectral class can be discrete.** -/
theorem generated_does_not_imply_continuous :
    ∃ s : SpectralClass, s.kind = ContentKind.generated ∧ s.type = SpectralType.discrete :=
  ⟨generatedDiscreteClass, rfl, rfl⟩

/-! ## §5 — Availability by depth -/

/-- Generator content is available at depths `1 ≤ d ≤ cap`. -/
def generatorAvailable (d : ℕ) : Prop := 1 ≤ d ∧ d ≤ cap

/-- Generated content is available from the cap depth on: `cap ≤ d`. -/
def generatedAvailable (d : ℕ) : Prop := cap ≤ d

instance (d : ℕ) : Decidable (generatorAvailable d) := by
  unfold generatorAvailable; infer_instance

instance (d : ℕ) : Decidable (generatedAvailable d) := by
  unfold generatedAvailable; infer_instance

/-- **F — generator content is capped**: every depth where it is available is at most `3`. -/
theorem real_content_capped {d : ℕ} (h : generatorAvailable d) : d ≤ 3 :=
  h.2

/-- **F — generated content is available at arbitrarily large depth.** -/
theorem spectral_content_unbounded (N : ℕ) :
    ∃ d, N ≤ d ∧ generatedAvailable d := by
  refine ⟨max N cap, le_max_left _ _, ?_⟩
  unfold generatedAvailable
  exact le_max_right _ _

/-- **F — above the cap only generated content is available.** -/
theorem only_spectral_above_cap {d : ℕ} (h : cap < d) :
    ¬ generatorAvailable d ∧ generatedAvailable d := by
  constructor
  · intro hg
    exact absurd hg.2 (not_le.mpr h)
  · unfold generatedAvailable
    exact le_of_lt h

/-- **F — the two availabilities overlap exactly at the cap.** -/
theorem boundary_is_cap (d : ℕ) :
    (generatorAvailable d ∧ generatedAvailable d) ↔ d = cap := by
  unfold generatorAvailable generatedAvailable
  constructor
  · rintro ⟨⟨_, hle⟩, hge⟩
    exact le_antisymm hle hge
  · rintro rfl
    exact ⟨⟨by norm_num [cap], le_refl _⟩, le_refl _⟩

/-! ## §6 — the cap, and the two availabilities -/

/-- **F (assembled).** (a) The enumeration stops at the octonions, and the next doubling is not left
alternative because the depth-3 associator is nonzero; generator content is capped at depth 3.
(b) Generated content is available at arbitrarily large depth. -/
theorem the_cap_predicts_finite_real_infinite_imaginary :
    -- (a) the cap is the octonion cliff, and the break is why
    (NormedDivisionAlgebra.octonions.cayleyDouble = none) ∧
    (¬ ∀ x y : RET.Convergence.CayleyDicksonZeroDivisorCap.SS, (x * x) * y = x * (x * y)) ∧
    -- (a') real content is capped (finite)
    (∀ d, generatorAvailable d → d ≤ 3) ∧
    -- (b) generated content is unbounded (infinite)
    (∀ N, ∃ d, N ≤ d ∧ generatedAvailable d) :=
  ⟨cascade_caps_at_octonions, RET.Convergence.CayleyDicksonZeroDivisorCap.sedenions_lose_the_floor.2,
    fun _ h => real_content_capped h, spectral_content_unbounded⟩

/-! ## §7 — the spectral predicate, from the kind and the stratum -/

/-- **F — a configuration is spectral exactly when its kind is `generated`, and then it is not
band-limited.** The statement mentions only the kind and the stratum. -/
theorem spectral_characterized_without_sigma (c : Config) :
    c.IsSpectral ↔
      (c.kind = ContentKind.generated ∧
       c.stratum.bandLimited = false) := by
  constructor
  · intro h
    exact ⟨h, spectral_is_broadband c h⟩
  · intro ⟨h, _⟩
    exact h

#print axioms spectral_characterized_without_sigma

#print axioms cap_is_octonion_cliff

#print axioms real_content_is_gluable

#print axioms the_cap_predicts_finite_real_infinite_imaginary

#print axioms type_independent_of_kind

#print axioms generated_discrete_is_not_band_limited

#print axioms generated_does_not_imply_continuous

end RET.Convergence.SpectralConfigFromDescent
