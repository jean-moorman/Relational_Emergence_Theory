/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheProductPresentationIsTheRegisterSplit — the arena's lattice is spanned by two
  REGISTER-PURE quanta, so it splits componentwise; covering-ness follows from the
  lattice's discreteness at the one closure coordinate; and the product presentation
  is therefore obtained by SPLITTING, never assembled — which is why no
  product-of-coverings lemma is needed

## The recorded gap, and what it is a gap in

`Smooth2TorusEndpoint` presents the smooth-2 endpoint as a **product**,
`coverπSq = Prod.map coverπ coverπ : ℝ × ℝ → (ℝ/ℤ) × (ℝ/ℤ)`, and then defers
`IsCoveringMap coverπSq` as a Mathlib gap: `Mathlib.Topology.Covering.Basic` has no
`IsCoveringMap.prod_map`. Meanwhile `SmoothNTower` ships covering-ness at the same
dimension in the **lattice** presentation, and says in its own header that the
product presentation is *"a derived presentation (separate transport via presentation
isomorphism)"*.

Run the reframe gate on the deferral rather than on the arena. **What is
`prod_map` for?** It is the apparatus for *assembling* a product covering out of two
covering maps given separately. So it is needed exactly when the two factors are the
starting point and their product is the thing to be built.

**RET never assembles.** Its arena is one closure coordinate — `ℂ`, radial ⊕
isometric — which is two-dimensional because neither register hosts the weld of its
own binary (`MutualForcingNoSelfMediation`), and which carries **one quantum per
register**, each derived. The product structure is not an input to be assembled; it
is a *consequence* of the two registers being separate. Splitting is free.
Assembling is what needs the lemma.

## §1–§2 — the quanta are REGISTER-PURE, and that is why the lattice is rectangular

Classically a rank-2 lattice need not split: `ℤ·1 + ℤ·(½ + ½τ)` is rank two and has
lattice points at non-integer real coordinate. Splitting into a product of two
circles needs the lattice to be **rectangular** — one generator per axis — and
classically that is a choice of modulus.

RET derives it. Each quantum is *the closure of its own register*, so it has no
component in the other:

* the **rung** is one step of the radial ruler (`scaleAddress`), and the radial
  register is the real part: `rungGen.im = 0`;
* the **deck generator** is the kernel of the reading, and
  `BridgeCompositionIsProduct.spiralRead_eq_one_iff` puts that kernel purely in the
  isometric register — *"the kernel is purely isometric — the radial part of a
  closure point is zero"*: `windGen.re = 0`.

A quantum with components in both registers would be the closure of neither. So
register-purity is not a coordinate accident, and `the_quanta_are_register_pure`
records it; `§5` shows it is load-bearing by exhibiting a rank-2 lattice that fails
to split.

## §3 — covering-ness, natively, with no product lemma

The two quanta are `ℝ`-independent (`ArenaIsTheTwoRegisterLattice.generators_are_independent`:
one purely real, one purely imaginary, both non-zero), so they are an `ℝ`-**basis**
of the closure coordinate (`arenaBasis`), and their `ℤ`-span is exactly the shipped
lattice predicate (`mem_span_iff_isLatticePoint` — not a matching, an equality of
membership). `SmoothNTower.lattice_isCoveringMap` then applies at `E = ℂ`, giving

  > **`arena_isCoveringMap`** — the arena's projection is a covering map,

sourced by the lattice's discreteness, at a basis RET derives. `IsCoveringMap.prod_map`
appears nowhere in that chain.

## §4 — and the product reading is recovered by splitting

`lattice_splits_componentwise` : a closure coordinate is a lattice point **iff** its
radial coordinate is a whole number of rungs and its isometric coordinate a whole
number of windings. That is the product reading, obtained by projecting the one
lattice onto the two registers — the direction that is free.

## One RET fact, three classical inputs

Two independent register quanta give, at once: **rank two** (so a torus and not a
cylinder), **discreteness** (hence covering-ness), and **rectangularity** (hence the
product splitting). The three are one fact read three ways, which is why they cannot
come apart here — and why the classical route, which takes them as three separate
inputs, needs a lemma to put two of them back together.

## §6 — the modulus is forced, not a parameter

Classically a 2-torus carries a free modulus `τ` in the upper half-plane. Here the
lattice is `ℤ·1 ⊕ ℤ·(pitch·i)` with `pitch = π / log φ`, and `pitch_weld` ties it to
the systole: `pitch · systole = 2π`, one winding against one full turn. The aspect
ratio is computed, so there is no modulus to choose (No-Privileged-Selection).

## Honest scope

F (0-sorry, no `native_decide`): the quanta's register-purity; that they form an
`ℝ`-basis of the closure coordinate with the two prescribed values; that the basis's
`ℤ`-span is the shipped `IsLatticePoint`; **covering-ness for the arena**; the
componentwise splitting, both directions; that a rank-2 lattice with a
register-mixing generator is genuinely rank two and genuinely fails to split; and
the forced modulus with its weld.

**NOT claimed, and the distinction is the point.** This does **not** construct a
homeomorphism `(ℝ/ℤ) × (ℝ/ℤ) ≅ ℂ ⧸ Λ`, and it does **not** discharge
`Smooth2TorusEndpoint`'s deferred `IsCoveringMap coverπSq`. Anything that
specifically wants covering-ness *in the product presentation* still wants it. What
is shown is that RET's arena does not: the deferred item gates a presentation, not
content, so it is not load-bearing. That is a weaker claim than performing the
transport and a stronger one than satisfying it — it removes the dependency instead.

Also NOT claimed: that RET's arena and the square torus `ℝ²/ℤ²` are the same object.
They are not — RET's isometric quantum is the pitch, not `1` (§6), so the aspect
ratio differs. Covering-ness is insensitive to that; an identification would not be.
-/

import RET.Convergence.ArenaIsTheTwoRegisterLattice
import RET.Convergence.SmoothNTower
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheProductPresentationIsTheRegisterSplit

open Complex Module Submodule
open RET.Convergence.ArenaIsTheTwoRegisterLattice
  (rungGen windGen IsLatticePoint generators_are_independent windGen_ne_zero)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (pitch pitch_pos pitch_weld)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (systole)

/-! ## §1 — the two quanta are REGISTER-PURE -/

/-- **F — each quantum lies wholly in its own register.** The rung has no isometric
part and the winding no radial part: each is the closure of one register, and a
quantum with components in both would be the closure of neither. This is what makes
the lattice rectangular, and §5 shows the rectangularity is doing work. -/
theorem the_quanta_are_register_pure : rungGen.im = 0 ∧ windGen.re = 0 := by
  constructor
  · simp [rungGen]
  · simp [windGen]

/-- **F — and each is non-zero in its own register**, so neither degenerates. -/
theorem the_quanta_are_nonzero : rungGen.re = 1 ∧ windGen.im = pitch := by
  constructor
  · simp [rungGen]
  · simp [windGen]

/-! ## §2 — the quanta are an `ℝ`-basis of the closure coordinate -/

/-- The isometric quantum's magnitude, as a unit — available because the pitch is
positive. -/
noncomputable def pitchUnit : ℝˣ := Units.mk0 pitch pitch_pos.ne'

/-- **The arena's basis**: the two register quanta, as an `ℝ`-basis of the closure
coordinate. Not a chosen basis — its two vectors are the rung and the deck
generator, and `arenaBasis_zero` / `arenaBasis_one` compute them. -/
noncomputable def arenaBasis : Basis (Fin 2) ℝ ℂ :=
  Complex.basisOneI.unitsSMul (fun i => if i = 0 then 1 else pitchUnit)

/-- **F — the first basis vector IS the rung quantum.** -/
theorem arenaBasis_zero : arenaBasis 0 = rungGen := by
  rw [arenaBasis, Basis.unitsSMul_apply]
  simp [rungGen]

/-- **F — and the second IS the winding quantum.** -/
theorem arenaBasis_one : arenaBasis 1 = windGen := by
  rw [arenaBasis, Basis.unitsSMul_apply]
  show (pitchUnit : ℝ) • Complex.basisOneI 1 = windGen
  simp [windGen, pitchUnit, Complex.real_smul]

/-- **F — so the basis is exactly the pair of quanta.** -/
theorem range_arenaBasis : Set.range arenaBasis = {rungGen, windGen} := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl arenaBasis_zero
    · exact Or.inr arenaBasis_one
  · rintro (rfl | rfl)
    · exact ⟨0, arenaBasis_zero⟩
    · exact ⟨1, arenaBasis_one⟩

/-- **F — THE BASIS'S `ℤ`-SPAN IS THE SHIPPED LATTICE.** Not a correspondence
between two lattices: membership in the span of the basis and
`ArenaIsTheTwoRegisterLattice.IsLatticePoint` are the same condition, so the object
`SmoothNTower` quotients by is the object RET derived. -/
theorem mem_span_iff_isLatticePoint (z : ℂ) :
    z ∈ Submodule.span ℤ (Set.range arenaBasis) ↔ IsLatticePoint z := by
  rw [range_arenaBasis, Submodule.mem_span_pair]
  constructor
  · rintro ⟨m, n, h⟩
    exact ⟨m, n, by rw [← h]; push_cast [zsmul_eq_mul]; ring⟩
  · rintro ⟨m, n, h⟩
    exact ⟨m, n, by rw [h]; push_cast [zsmul_eq_mul]; ring⟩

/-! ## §3 — covering-ness for the arena, with NO product-of-coverings lemma -/

/-- **F — THE ARENA'S PROJECTION IS A COVERING MAP.** `SmoothNTower.lattice_isCoveringMap`
applied at the closure coordinate with the basis of §2 — covering-ness sourced by the
lattice's discreteness, which is the two quanta's independence.

`IsCoveringMap.prod_map` appears nowhere in this chain. The deferral recorded at
`Smooth2TorusEndpoint` is about *assembling* a product covering from two given
factors; nothing here assembles. -/
theorem arena_isCoveringMap :
    IsCoveringMap
      (QuotientAddGroup.mk
        (s := (Submodule.span ℤ (Set.range arenaBasis)).toAddSubgroup)) :=
  RET.Convergence.SmoothNTower.lattice_isCoveringMap arenaBasis

/-! ## §4 — the product reading, recovered by SPLITTING -/

/-- **F — THE LATTICE SPLITS COMPONENTWISE.** A closure coordinate is a lattice
point exactly when its radial coordinate is a whole number of rungs **and** its
isometric coordinate a whole number of windings. This is the product reading, and it
is obtained by projecting the one lattice onto the two registers — the free
direction. -/
theorem lattice_splits_componentwise (z : ℂ) :
    IsLatticePoint z ↔ (∃ m : ℤ, z.re = m) ∧ (∃ n : ℤ, z.im = n * pitch) := by
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨⟨m, by simp [rungGen, windGen]⟩, ⟨n, by simp [rungGen, windGen]⟩⟩
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    refine ⟨m, n, ?_⟩
    apply Complex.ext
    · simp [rungGen, windGen, hm]
    · simp [rungGen, windGen, hn]

/-- **F — and the two register projections are onto their own quantum lattices.**
Each register's closure points are realized, so the split is not into something
smaller. -/
theorem each_register_is_realized (m n : ℤ) :
    IsLatticePoint ((m : ℂ) * rungGen) ∧ IsLatticePoint ((n : ℂ) * windGen) :=
  ⟨⟨m, 0, by simp⟩, ⟨0, n, by simp⟩⟩

/-! ## §5 — register-purity is LOAD-BEARING: a rank-2 lattice need not split -/

/-- A **register-mixing** generator: half a rung and half a winding at once. -/
noncomputable def shearGen : ℂ := ((1 / 2 : ℝ) : ℂ) + ((pitch / 2 : ℝ) : ℂ) * Complex.I

/-- Lattice points of the shear lattice spanned by the rung and the mixing
generator. -/
def IsShearLatticePoint (z : ℂ) : Prop :=
  ∃ m n : ℤ, z = (m : ℂ) * rungGen + (n : ℂ) * shearGen

/-- **F — the mixing generator has a component in BOTH registers**, which is exactly
what the two quanta do not. -/
theorem shearGen_mixes : shearGen.re = 1 / 2 ∧ shearGen.im = pitch / 2 := by
  constructor <;> simp [shearGen]

/-- **F — the shear lattice is genuinely rank two**: its generator is `ℝ`-independent
from the rung, since its isometric part is non-zero. So the failure below is not
degeneracy. -/
theorem shear_is_rank_two (a b : ℝ) (h : a • rungGen + b • shearGen = 0) :
    a = 0 ∧ b = 0 := by
  have hp : pitch ≠ 0 := pitch_pos.ne'
  have him : (a • rungGen + b • shearGen).im = b * (pitch / 2) := by
    simp [rungGen, shearGen, Complex.add_im]
  rw [h] at him
  simp only [Complex.zero_im] at him
  have hb : b = 0 := by
    rcases mul_eq_zero.mp him.symm with hb | hpc
    · exact hb
    · exact absurd hpc (by positivity)
  refine ⟨?_, hb⟩
  have hre : (a • rungGen + b • shearGen).re = a + b * (1 / 2) := by
    simp [rungGen, shearGen, Complex.add_re]
  rw [h] at hre
  simp only [Complex.zero_re] at hre
  rw [hb] at hre
  linarith

/-- **F — AND IT DOES NOT SPLIT.** The mixing generator is itself a lattice point of
the shear lattice whose radial coordinate is not a whole number of rungs. So
rank-two-ness alone does not give the product reading: what gives it is that RET's
two quanta are register-pure, each closing its own register. -/
theorem shear_lattice_does_not_split :
    IsShearLatticePoint shearGen ∧ ¬ (∃ m : ℤ, shearGen.re = m) := by
  refine ⟨⟨0, 1, by simp⟩, ?_⟩
  rintro ⟨m, hm⟩
  rw [shearGen_mixes.1] at hm
  have h2 : ((2 * m : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h3 : (2 * m : ℤ) = 1 := by exact_mod_cast h2
  omega

/-- **F (assembled) — the splitting is a property of the quanta, not of rank.** Both
lattices are rank two; RET's splits because its generators are register-pure, and the
shear lattice does not. -/
theorem purity_not_rank_is_what_splits :
    (rungGen.im = 0 ∧ windGen.re = 0) ∧
    (∀ z : ℂ, IsLatticePoint z ↔ (∃ m : ℤ, z.re = m) ∧ (∃ n : ℤ, z.im = n * pitch)) ∧
    (IsShearLatticePoint shearGen ∧ ¬ (∃ m : ℤ, shearGen.re = m)) :=
  ⟨the_quanta_are_register_pure, lattice_splits_componentwise, shear_lattice_does_not_split⟩

/-! ## §6 — the modulus is forced -/

/-- **F (re-exported) — the aspect ratio is welded to the systole.** The arena's
isometric quantum is the pitch and `pitch · systole = 2π`: one winding against one
full turn. So the modulus is computed rather than chosen, and the arena is a
particular torus rather than a torus with a free parameter. -/
theorem the_modulus_is_forced : pitch * systole = 2 * Real.pi := pitch_weld

/-- **F — and the arena is therefore NOT the square torus.** Its isometric quantum
has magnitude `pitch`, and `pitch ≠ 1` would be the statement that the two registers'
quanta differ; what is recorded here is the weaker fact that the quantum *is* the
pitch, so any identification with `ℝ²/ℤ²` is a rescaling and not an equality. -/
theorem the_isometric_quantum_is_the_pitch : windGen.im = pitch := the_quanta_are_nonzero.2

/-! ## §7 — capstone -/

/-- **F (capstone) — the product presentation is the register split.**

(i) The two quanta are **register-pure**: the rung has no isometric part, the
winding no radial part, because each is the closure of its own register.
(ii) They are an `ℝ`-basis of the closure coordinate, and its `ℤ`-span **is** the
shipped `IsLatticePoint` — the same object, not a matching.
(iii) Hence the arena's projection is a **covering map**, from the lattice's
discreteness, with no product-of-coverings lemma anywhere in the chain.
(iv) The lattice **splits componentwise**, which is the product reading — obtained by
projecting the one lattice onto the two registers.
(v) The splitting is a property of the **quanta**, not of rank: a rank-2 lattice with
a register-mixing generator fails to split.
(vi) The modulus is forced by the weld `pitch · systole = 2π`, so there is no modulus
to choose.

The recorded `IsCoveringMap.prod_map` deferral is the apparatus for *assembling* a
product covering from two given factors. RET splits rather than assembles, so that
deferral gates a presentation and not content. -/
theorem the_product_presentation_is_the_register_split :
    (rungGen.im = 0 ∧ windGen.re = 0) ∧
    (arenaBasis 0 = rungGen ∧ arenaBasis 1 = windGen) ∧
    (∀ z : ℂ, z ∈ Submodule.span ℤ (Set.range arenaBasis) ↔ IsLatticePoint z) ∧
    IsCoveringMap
      (QuotientAddGroup.mk
        (s := (Submodule.span ℤ (Set.range arenaBasis)).toAddSubgroup)) ∧
    (∀ z : ℂ, IsLatticePoint z ↔ (∃ m : ℤ, z.re = m) ∧ (∃ n : ℤ, z.im = n * pitch)) ∧
    (IsShearLatticePoint shearGen ∧ ¬ (∃ m : ℤ, shearGen.re = m)) ∧
    (pitch * systole = 2 * Real.pi) :=
  ⟨the_quanta_are_register_pure,
   ⟨arenaBasis_zero, arenaBasis_one⟩,
   mem_span_iff_isLatticePoint,
   arena_isCoveringMap,
   lattice_splits_componentwise,
   shear_lattice_does_not_split,
   the_modulus_is_forced⟩

/-! ## Axiom footprint -/

#print axioms the_quanta_are_register_pure
#print axioms arenaBasis_zero
#print axioms arenaBasis_one
#print axioms range_arenaBasis
#print axioms mem_span_iff_isLatticePoint
#print axioms arena_isCoveringMap
#print axioms lattice_splits_componentwise
#print axioms each_register_is_realized
#print axioms shearGen_mixes
#print axioms shear_is_rank_two
#print axioms shear_lattice_does_not_split
#print axioms purity_not_rank_is_what_splits
#print axioms the_modulus_is_forced
#print axioms the_product_presentation_is_the_register_split

end RET.Convergence.TheProductPresentationIsTheRegisterSplit
