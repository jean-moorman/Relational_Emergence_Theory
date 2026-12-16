/-
Copyright (c) 2026 RET program. GPL-3.0.

# ArenaIsTheTwoRegisterLattice — the `SL₂(ℤ)`-on-`T²` arena from shipped content: the two registers
  each carry a `ℤ`, together a rank-2 lattice, so the arena IS the two-register closure coordinate
  modulo its own quanta; a lattice-preserving additive map is integral BY THAT PRESERVATION;
  invertibility forces `det = ±1`; and the DOUBLED level forces `det = +1` whatever the single step's
  orientation

`SL₂(ℤ) ⟳ T²` certifies four things: a **two-dimensional** arena, carrying a **rank-2 lattice**, a map
with **integer** coefficients, of **determinant one**. Each is native.

## §1–§3 — two registers, two quanta, one lattice

The closure coordinate is `ℂ` — radial ⊕ isometric — and it is two-dimensional because neither register
mediates its own binary (`MutualForcingNoSelfMediation`). Each register carries its own quantum:

  * **isometric** — the deck generator `windGen = pitch·i`: the spiral reading returns to the unit
    exactly on its `ℤ`-multiples (`windGen_is_the_deck`, from `BridgeCompositionIsProduct.spiralRead_eq_one_iff`);
  * **radial** — the rung `rungGen = 1`, one unit of scale-address depth, with closure quantum
    `φ² = scaleAddress 1`.

The two are `ℝ`-independent (`generators_are_independent`), so they span a **rank-2 lattice**. Register
coordinates are additive and reconstruct the coordinate exactly (`coord_add`, `coord_reconstructs`). A
rank-1 lattice — the deck alone — would give the cylinder `ℝ × S¹`; the second direction is the rung, so
the quotient is a torus. A rank-one lattice automorphism carries no rate (`RankOneCarriesNoRate`); the
rung is two legs (`TheLegsForceTheDoubling`); and `GenerativeLinearityForcing` gives the linearity of the
L2 flow.

## §4 — integrality is a consequence of lattice preservation

An additive map carrying lattice points to lattice points has integer coordinates on both generators
(`lattice_preserving_is_integral`) and is determined on the lattice by them
(`determined_by_the_generators`). The substrate ships that preservation once per register:
`TheReturnRetractsToTheWeld.forward_step_is_purely_isometric` (a forward step advances the winding by one
deck generator) and `HorizonCountEqualsMatterScale.cascade_step` (one rung multiplies the scale address
by one closure quantum).

## §5 — `det = ±1` from invertibility, `det = +1` from the doubling

Over `ℤ` an invertible matrix has a unit determinant (`invertible_over_the_lattice_forces_det_unit`),
and `det (M · M) = 1` whenever `det M = ±1` (`the_doubled_level_has_det_one`) — the doubled level is
determinant-one whatever the single step's orientation, which is
`CouplingLegsAndAmbientFaces.outward_sq_is_downward` at the level of determinants. On the shipped
matrix: `det Mφ = −1`, while `Mφ²` has determinant `1` and trace `3`
(`the_shipped_step_and_its_double`, `the_doubled_level_has_trace_three`).

## §6 — a register-diagonal map is never hyperbolic

A register-diagonal integer map with `det = 1` has trace exactly `±2`
(`register_diagonal_maps_are_not_hyperbolic`) — the trace of the collapsed radial pair
(`RadialBinaryCollapseIsTheTraceBoundary.the_boundary_is_two`) — while the shipped doubled level has
trace `3` (`mixing_is_what_makes_it_hyperbolic`). So a hyperbolic lattice automorphism mixes the
registers. That a lattice map realising the cascade's ladder is not register-diagonal is
`GenerationIsNotRegisterDiagonal`; that the generator's weld-centred face (`det 0`) and the arena element
(`det 1`) are one contraction at its limit and at its start, with diagonality basis-relative, is
`TheGeneratorsFaceIsTheFlowCompleted`.

## §7 — the boundary and the rate

The hyperbolicity boundary is derived (`the_boundary_is_derived`, from
`RadialBinaryCollapseIsTheTraceBoundary.genuinelyTwo_iff_exceeds_boundary`), and `φ²` is the minimal
hyperbolic eigenvalue for trace at least `3` (`the_rate_is_minimal`, from
`GenerativeRateMinimality.eigenvalue_ge_phiSq`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.RadialBinaryCollapseIsTheTraceBoundary
import RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.ArenaIsTheTwoRegisterLattice

open Complex
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (pitch pitch_pos pitch_weld spiralRead spiralRead_eq_one_iff)
open RET.Convergence.RadialBinaryCollapseIsTheTraceBoundary (traceOf)
open RET.Convergence.GL2ZMobiusOrbits (phi Mat Mφ det_Mφ Mφ_sq_explicit)

theorem pitch_ne : (pitch : ℝ) ≠ 0 := pitch_pos.ne'

/-! ## §1 — the two register quanta, as generators of the closure coordinate -/

/-- The **radial quantum**: one rung — one unit of scale-address depth. In the closure coordinate the
depth is the real part, so the rung generator is `1`. -/
noncomputable def rungGen : ℂ := 1

/-- The **isometric quantum**: one winding. `spiralRead_eq_one_iff` makes the reading's kernel exactly
`ℤ · (pitch·i)`, so this is the deck generator. -/
noncomputable def windGen : ℂ := (pitch : ℂ) * Complex.I

theorem rungGen_re : rungGen.re = 1 := by simp [rungGen]
theorem rungGen_im : rungGen.im = 0 := by simp [rungGen]
theorem windGen_re : windGen.re = 0 := by simp [windGen]
theorem windGen_im : windGen.im = pitch := by simp [windGen]

/-- **F — the winding generator is non-zero.** -/
theorem windGen_ne_zero : windGen ≠ 0 := by
  intro h
  have : windGen.im = 0 := by rw [h]; simp
  rw [windGen_im] at this
  exact pitch_ne this

/-- **F (re-exported) — the deck generator IS the reading's kernel.** The isometric quantum is not
chosen: the spiral reading returns to the unit exactly on the `ℤ`-multiples of it. -/
theorem windGen_is_the_deck (z : ℂ) :
    spiralRead z = 1 ↔ ∃ n : ℤ, z = (n : ℂ) * windGen :=
  spiralRead_eq_one_iff z

/-- **F — THE TWO GENERATORS ARE `ℝ`-INDEPENDENT.** One is purely real and the other purely
imaginary, and both are non-zero — so they span a rank-2 lattice in a two-real-dimensional space.
This is what makes the quotient a **torus** rather than a cylinder: a rank-1 lattice (the deck alone)
would leave `ℝ × S¹`. The second direction is the rung quantum. -/
theorem generators_are_independent (a b : ℝ) (h : a • rungGen + b • windGen = 0) :
    a = 0 ∧ b = 0 := by
  have hre : (a • rungGen + b • windGen).re = a := by
    simp [rungGen, windGen, Complex.add_re, Complex.smul_re]
  have him : (a • rungGen + b • windGen).im = b * pitch := by
    simp [rungGen, windGen, Complex.add_im, Complex.smul_im]
  rw [h] at hre him
  simp only [Complex.zero_re, Complex.zero_im] at hre him
  refine ⟨hre.symm, ?_⟩
  rcases mul_eq_zero.mp him.symm with hb | hp
  · exact hb
  · exact absurd hp pitch_ne

/-! ## §2 — coordinates in the two registers -/

/-- The **register coordinates** of a closure coordinate: how many rungs, and how many windings. -/
noncomputable def coord (z : ℂ) : ℝ × ℝ := (z.re, z.im / pitch)

theorem coord_rungGen : coord rungGen = (1, 0) := by
  simp [coord, rungGen]

theorem coord_windGen : coord windGen = (0, 1) := by
  simp [coord, windGen, div_self pitch_ne]

/-- **F — the coordinates are additive**, so composing advances adds register counts. This is the
bridge's own composition law read in the two registers. -/
theorem coord_add (z w : ℂ) :
    (coord (z + w)).1 = (coord z).1 + (coord w).1 ∧
    (coord (z + w)).2 = (coord z).2 + (coord w).2 := by
  constructor
  · simp [coord]
  · simp [coord, add_div]

/-- **F — and they reconstruct the coordinate exactly**, so nothing is lost by reading in the two
registers. -/
theorem coord_reconstructs (z : ℂ) :
    ((coord z).1 : ℂ) * rungGen + ((coord z).2 : ℂ) * windGen = z := by
  have hp : (pitch : ℂ) ≠ 0 := by simpa using pitch_ne
  have key : ((coord z).2 : ℂ) * windGen = (z.im : ℂ) * Complex.I := by
    unfold coord windGen
    rw [← mul_assoc]
    congr 1
    push_cast
    field_simp
  have hfst : ((coord z).1 : ℂ) = (z.re : ℂ) := rfl
  rw [key, hfst, rungGen, mul_one]
  exact Complex.re_add_im z

/-! ## §3 — the lattice, and the arena -/

/-- A closure coordinate is a **lattice point** when it is a whole number of rungs and a whole number
of windings — an integer combination of the two register quanta. -/
def IsLatticePoint (z : ℂ) : Prop := ∃ m n : ℤ, z = (m : ℂ) * rungGen + (n : ℂ) * windGen

theorem rungGen_is_lattice : IsLatticePoint rungGen := ⟨1, 0, by simp⟩

theorem windGen_is_lattice : IsLatticePoint windGen := ⟨0, 1, by simp⟩

theorem zero_is_lattice : IsLatticePoint 0 := ⟨0, 0, by simp⟩

/-- **F — the lattice is closed under addition.** -/
theorem lattice_add {z w : ℂ} (hz : IsLatticePoint z) (hw : IsLatticePoint w) :
    IsLatticePoint (z + w) := by
  obtain ⟨m₁, n₁, h₁⟩ := hz
  obtain ⟨m₂, n₂, h₂⟩ := hw
  refine ⟨m₁ + m₂, n₁ + n₂, ?_⟩
  rw [h₁, h₂]
  push_cast
  ring

/-! ## §4 — INTEGRALITY IS A CONSEQUENCE of lattice preservation -/

/-- **F — AN ADDITIVE LATTICE-PRESERVING MAP IS INTEGRAL.** Its values on the two register quanta are
integer combinations of those quanta — four integers, i.e. a `2×2` integer matrix. Nothing integral is
assumed of the map: integrality is read off the fact that it carries quanta to quanta.

The substrate ships exactly that preservation, once per register: a forward step advances the winding
by one deck generator, and a rung step multiplies the scale by exactly one closure quantum. -/
theorem lattice_preserving_is_integral (f : ℂ → ℂ)
    (hpres : ∀ z, IsLatticePoint z → IsLatticePoint (f z)) :
    (∃ a c : ℤ, f rungGen = (a : ℂ) * rungGen + (c : ℂ) * windGen) ∧
    (∃ b d : ℤ, f windGen = (b : ℂ) * rungGen + (d : ℂ) * windGen) := by
  constructor
  · obtain ⟨a, c, h⟩ := hpres rungGen rungGen_is_lattice
    exact ⟨a, c, h⟩
  · obtain ⟨b, d, h⟩ := hpres windGen windGen_is_lattice
    exact ⟨b, d, h⟩

/-- **F — and an additive map is DETERMINED on the lattice by its two generator values.** So the four
integers are the whole of it: the map is a `2×2` integer matrix on the arena. -/
theorem determined_by_the_generators (f : ℂ →+ ℂ) (m n : ℤ) :
    f ((m : ℂ) * rungGen + (n : ℂ) * windGen) = (m : ℤ) • f rungGen + (n : ℤ) • f windGen := by
  have h1 : ((m : ℂ) * rungGen) = (m : ℤ) • rungGen := by
    simp [zsmul_eq_mul]
  have h2 : ((n : ℂ) * windGen) = (n : ℤ) • windGen := by
    simp [zsmul_eq_mul]
  rw [h1, h2, map_add, map_zsmul, map_zsmul]

/-! ## §5 — `det = ±1` from invertibility, `det = +1` from the doubling -/

/-- **F — INVERTIBILITY OVER THE LATTICE FORCES A UNIT DETERMINANT**, and the units of `ℤ` are `±1`.
A map with an integer inverse cannot change the lattice's covolume by anything but a sign. -/
theorem invertible_over_the_lattice_forces_det_unit (M N : Matrix (Fin 2) (Fin 2) ℤ)
    (h : M * N = 1) : M.det = 1 ∨ M.det = -1 := by
  have hdet : M.det * N.det = 1 := by
    rw [← Matrix.det_mul, h, Matrix.det_one]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact Or.inl h1
  · exact Or.inr h1

/-- **F — THE DOUBLED LEVEL HAS `det = +1`, whatever the single step's orientation.** A square is
orientation-preserving because `(±1)² = 1`, so the arena's `det = 1` is the square of the single
step.

This is `CouplingLegsAndAmbientFaces.outward_sq_is_downward` at the level of determinants: the outward
leg reverses (`det Mφ = −1`, multiplier `−φ`) and composed with itself gives the downward leg
(`φ²`). -/
theorem the_doubled_level_has_det_one (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h : M.det = 1 ∨ M.det = -1) : (M * M).det = 1 := by
  rw [Matrix.det_mul]
  rcases h with h | h <;> rw [h] <;> ring

/-- **F — the shipped instance.** `det Mφ = −1` — the outward leg reverses — while the doubled level
`Mφ²` has determinant `1`, by the general fact above. -/
theorem the_shipped_step_and_its_double :
    Matrix.det Mφ = -1 ∧ Matrix.det (Mφ * Mφ) = 1 := by
  refine ⟨det_Mφ, ?_⟩
  exact the_doubled_level_has_det_one Mφ (Or.inr det_Mφ)

/-- **F — and the doubled level's trace is `3`**, the minimal hyperbolic value — computed on the
shipped matrix rather than posited. -/
theorem the_doubled_level_has_trace_three : Matrix.trace (Mφ * Mφ) = 3 := by
  rw [Mφ_sq_explicit]
  simp [Matrix.trace_fin_two]

/-! ## §6 — a diagonal map is never hyperbolic -/

/-- **F — A REGISTER-DIAGONAL `det = 1` INTEGER MAP SITS EXACTLY ON THE COLLAPSE BOUNDARY.** If the
map acts on each register separately — scaling the radial by `d₁` and the isometric by `d₂`, both
integers — then `det = d₁·d₂ = 1` forces `d₁ = d₂ = ±1`, so the trace is `±2`: precisely the value at
which the radial binary collapses onto its own mediator
(`RadialBinaryCollapseIsTheTraceBoundary.the_boundary_is_two`).

**So a diagonal map is never hyperbolic**: a hyperbolic lattice automorphism mixes the registers. -/
theorem register_diagonal_maps_are_not_hyperbolic (d₁ d₂ : ℤ) (h : d₁ * d₂ = 1) :
    d₁ + d₂ = 2 ∨ d₁ + d₂ = -2 := by
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · left; omega
  · right; omega

/-- **F — so the mixing is load-bearing.** A diagonal map's trace never exceeds the boundary, while
the shipped doubled level's trace is `3`, which does. The difference between them is exactly that the
shipped map is off-diagonal. -/
theorem mixing_is_what_makes_it_hyperbolic :
    (∀ d₁ d₂ : ℤ, d₁ * d₂ = 1 → d₁ + d₂ = 2 ∨ d₁ + d₂ = -2) ∧
    Matrix.trace (Mφ * Mφ) = 3 ∧
    Matrix.det (Mφ * Mφ) = 1 :=
  ⟨register_diagonal_maps_are_not_hyperbolic, the_doubled_level_has_trace_three,
   the_shipped_step_and_its_double.2⟩

/-! ## §7 — the boundary and the rate, re-exported at the point of use -/

/-- **F (re-exported) — the hyperbolicity boundary is derived**, not imported: `2` is where the radial
binary collapses onto its own mediator, and a genuine binary strictly exceeds it. -/
theorem the_boundary_is_derived {lam : ℝ} (h : 0 < lam) :
    RET.Convergence.RadialBinaryCollapseIsTheTraceBoundary.GenuinelyTwo lam ↔ 2 < traceOf lam :=
  RET.Convergence.RadialBinaryCollapseIsTheTraceBoundary.genuinelyTwo_iff_exceeds_boundary h

/-- **F (re-exported) — and `φ²` is the minimal hyperbolic eigenvalue** for trace at least `3`. -/
theorem the_rate_is_minimal {lam t : ℝ} (ht : 3 ≤ t) (hlam : 1 < lam)
    (hchar : lam ^ 2 - t * lam + 1 = 0) : phi ^ 2 ≤ lam :=
  RET.Convergence.GenerativeRateMinimality.eigenvalue_ge_phiSq lam t ht hlam hchar

/-! ## §8 — capstone -/

/-- **F (capstone) — the arena is the two-register lattice.**

(i) The closure coordinate is two-dimensional because neither register mediates its own binary; each
register carries its own quantum — the rung and the deck generator — and the two are `ℝ`-independent.
So they span a **rank-2 lattice**, and the arena is the coordinate modulo it: a torus, not an imported
`T²`. A rank-1 lattice would give a cylinder; the second direction is the rung.
(ii) Register coordinates are additive and reconstruct the coordinate exactly.
(iii) **Integrality is a consequence**: an additive map carrying lattice points to lattice points has
integer coefficients on both generators, and is determined on the lattice by them. Nothing integral is
assumed of the map.
(iv) Invertibility over the lattice forces `det = ±1`, and **the doubled level forces `det = +1`
whatever the single step's orientation** — `(±1)² = 1`. The shipped instance: `det Mφ = −1`, and
`Mφ²` has `det 1` and trace `3`.
(v) A register-**diagonal** `det = 1` integer map has trace exactly `±2` — on the collapse boundary —
so it is never hyperbolic. -/
theorem arena_is_the_two_register_lattice :
    (∀ a b : ℝ, a • rungGen + b • windGen = 0 → a = 0 ∧ b = 0) ∧
    (∀ z : ℂ, spiralRead z = 1 ↔ ∃ n : ℤ, z = (n : ℂ) * windGen) ∧
    (∀ z : ℂ, ((coord z).1 : ℂ) * rungGen + ((coord z).2 : ℂ) * windGen = z) ∧
    (∀ f : ℂ → ℂ, (∀ z, IsLatticePoint z → IsLatticePoint (f z)) →
      (∃ a c : ℤ, f rungGen = (a : ℂ) * rungGen + (c : ℂ) * windGen)) ∧
    (∀ M N : Matrix (Fin 2) (Fin 2) ℤ, M * N = 1 → M.det = 1 ∨ M.det = -1) ∧
    (∀ M : Matrix (Fin 2) (Fin 2) ℤ, M.det = 1 ∨ M.det = -1 → (M * M).det = 1) ∧
    (Matrix.det Mφ = -1 ∧ Matrix.det (Mφ * Mφ) = 1 ∧ Matrix.trace (Mφ * Mφ) = 3) ∧
    (∀ d₁ d₂ : ℤ, d₁ * d₂ = 1 → d₁ + d₂ = 2 ∨ d₁ + d₂ = -2) :=
  ⟨generators_are_independent,
   windGen_is_the_deck,
   coord_reconstructs,
   fun f hf => (lattice_preserving_is_integral f hf).1,
   invertible_over_the_lattice_forces_det_unit,
   the_doubled_level_has_det_one,
   ⟨det_Mφ, the_shipped_step_and_its_double.2, the_doubled_level_has_trace_three⟩,
   register_diagonal_maps_are_not_hyperbolic⟩

/-! ## Axiom footprint -/

#print axioms windGen_ne_zero
#print axioms windGen_is_the_deck
#print axioms generators_are_independent
#print axioms coord_rungGen
#print axioms coord_windGen
#print axioms coord_add
#print axioms coord_reconstructs
#print axioms lattice_add
#print axioms lattice_preserving_is_integral
#print axioms determined_by_the_generators
#print axioms invertible_over_the_lattice_forces_det_unit
#print axioms the_doubled_level_has_det_one
#print axioms the_shipped_step_and_its_double
#print axioms the_doubled_level_has_trace_three
#print axioms register_diagonal_maps_are_not_hyperbolic
#print axioms mixing_is_what_makes_it_hyperbolic
#print axioms the_boundary_is_derived
#print axioms the_rate_is_minimal
#print axioms arena_is_the_two_register_lattice

end RET.Convergence.ArenaIsTheTwoRegisterLattice
