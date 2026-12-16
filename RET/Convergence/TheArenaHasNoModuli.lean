/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheArenaHasNoModuli — both real parameters of the arena's modulus are computed: its
  real part is `0` because the quanta are register-pure, its imaginary part is the
  ambient's full turn over the generator's systole; so the arena sits at a determined
  point of what is classically a moduli space, that point is already reduced, it is
  not an orbifold point, and the generative element's Möbius action fixes no modulus
  at all — its two fixed points are the radial pair, and they are real

## The question

A complex torus `ℂ ⧸ (ℤ + τℤ)` classically carries a **modulus** `τ`, free in the
upper half-plane up to `SL₂(ℤ)`. It is a genuine parameter: the moduli space
`ℍ / SL₂(ℤ)` is one complex dimension of choice, and nothing internal to "a torus"
picks a point of it.

`ArenaIsTheTwoRegisterLattice` derives RET's arena as the closure coordinate modulo
the lattice spanned by the two register quanta. So the arena *is* such a torus, and
the question is immediate and sharp: **where in the moduli space does it sit, and is
anything about that locus forced?** If RET admitted a free modulus it would be
carrying exactly the kind of observer-supplied parameter Principle XI forbids.

It does not. Both real parameters of `τ` are computed, by two different pieces of
shipped content, and this module assembles them.

## §1–§3 — the modulus, computed

The modulus is the ratio of the two quanta, `τ = windGen / rungGen` — not a parameter
but a quotient of two derived quantities. Then:

* **`Re τ = 0`** — the winding quantum is purely isometric
  (`TheProductPresentationIsTheRegisterSplit.the_quanta_are_register_pure`), because
  it is the closure of the isometric register and of nothing else. The arena is
  therefore **rectangular**, which classically is one real condition on `τ` and here
  is the register-purity that also gave the product splitting.
* **`Im τ = pitch = 2π / systole`** — the weld `pitch · systole = 2π`, read as a
  ratio: the modulus's height is **the ambient's full turn divided by the
  generator's own step**. Both numerator and denominator are derived, so the height
  is too.

Together: `τ = i · (2π / systole) = i · π / log φ`. No parameter survives.

## §2b — and rectangularity is exactly where the orientation binary can act

The real part being `0` is not merely a normalisation. A reflection of one register
descends to the arena when the lattice is carried to itself by it, and register-pure
generators give that for **both** registers at once
(`both_register_reflections_descend`). It is also not automatic:
`a_mixing_lattice_admits_no_register_reflection` exhibits a lattice whose generator
sits at a third of a rung and which admits neither.

**Sufficiency, not equivalence — stated carefully.** Register-purity *gives* the
reflections; it is not *required* for them. A generator offset by exactly **half** a
rung also admits the radial reflection (`ℤ + ℤ(½ + iy)` is carried to itself by
`z ↦ −z̄`), which is why the refutation above is placed at a third of a rung and not a
half. So what is proved is that the arena's rectangularity buys the orientation
binary's action outright, and that a generic mixing lattice buys nothing — not that
rectangularity is the only way to have it.

## §4–§5 — where the point sits

* It is **already reduced**: `|Re τ| ≤ ½` and `‖τ‖ ≥ 1`, the standard fundamental
  domain, so the arena is presented at its own representative with no gauge-fixing
  step (`the_modulus_is_already_reduced`; the height bound is `1 < pitch`, i.e.
  `log φ < π`).
* It is **not an orbifold point**: `τ ≠ i` and `τ ≠ ρ`, the two points of `ℍ/SL₂(ℤ)`
  with extra automorphisms. This is a negative result and is reported as one — what
  distinguishes the arena's locus is the **real structure** of §2b, not exceptional
  symmetry.

## §6 — the generative element fixes no modulus

`GL2ZMobiusOrbits` is explicit that a matrix carries **two different actions** here,
and its Block 4 says so in its own words: Blocks 1–3's Möbius action on the θ-line is
the *rotation* story, while the cat map is the *automorphism*. They must not be run
together, so both are stated:

* as a **lattice automorphism**, `Mφ²` acts in the basis of the two quanta, so it is
  the same integer matrix whatever the lattice — which is why the generative rate
  `2 log φ` is a topological invariant and **does not see the modulus**;
* as a **Möbius map on moduli**, `Mφ` fixes `z` exactly when `z² = z + 1`
  (`mobius_fixed_iff`), whose two roots are the radial pair `φ` and `ψ`; and every
  root of that equation is **real** (`golden_root_is_real`, proved over `ℂ`, not
  assumed). So the generative element has **no fixed point in the upper half-plane**
  at all: its axis runs between the two radial branches along the boundary.

Hence the modulus is not fixed by the generator and could not have been: the two data
are independent, the rate coming from minimality and the modulus from the weld.

## Honest scope

F (0-sorry, no `native_decide`): the modulus and both its coordinates; that both
register reflections preserve the lattice and that a third-offset lattice admits
neither; the weld form `pitch = 2π / systole`; `1 < pitch` (via `log φ ≤ φ − 1 < 1 < π`);
the fundamental-domain bounds; `τ ≠ i` and `τ ≠ ρ`; the Möbius action of `Mφ`, its
fixed-point equation, that its roots are the radial pair, and that any root of that
equation over `ℂ` is real.

**NOT claimed.** That `ℍ / SL₂(ℤ)` *is* the moduli space of complex tori, that `i`
and `ρ` are its only orbifold points, or that the standard fundamental domain is a
fundamental domain — these are the classical facts the statements are read against,
cited and not formalized. What is proved is arithmetic about the derived `τ`: where
it sits relative to those named loci, and that it is determined. Also not claimed:
that the arena's `τ` is distinguished *among* rectangular tori — §5 reports the
opposite, that it is not an orbifold point.
-/

import RET.Convergence.TheProductPresentationIsTheRegisterSplit
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheArenaHasNoModuli

open Complex Module Submodule
open RET.Convergence.ArenaIsTheTwoRegisterLattice (rungGen windGen IsLatticePoint)
open RET.Convergence.TheProductPresentationIsTheRegisterSplit
  (lattice_splits_componentwise the_quanta_are_register_pure)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (pitch pitch_pos pitch_weld)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi systole systole_pos one_lt_phi)
open RET.Convergence.GL2ZMobiusOrbits (Mat Mφ psi phi_sq)

/-! ## §1 — the modulus is the RATIO of the two quanta -/

/-- The arena's **modulus**: the winding quantum measured in rungs. Classically a free
parameter of a complex torus; here a quotient of two derived quantities. -/
noncomputable def tau : ℂ := windGen / rungGen

/-- **F — the modulus is the winding quantum**, since the rung is the unit of the
radial register. -/
theorem tau_eq_windGen : tau = windGen := by
  unfold tau rungGen; ring

/-- **F — its real part vanishes and its height is the pitch.** -/
theorem tau_re_im : tau.re = 0 ∧ tau.im = pitch := by
  rw [tau_eq_windGen]
  exact ⟨the_quanta_are_register_pure.2, by simp [windGen]⟩

/-- **F — the modulus is in the upper half-plane**, so it is a modulus at all. -/
theorem tau_mem_upper_half : 0 < tau.im := by
  rw [tau_re_im.2]; exact pitch_pos

/-! ## §2 — `Re τ = 0` is register-purity, and it is where the orientation binary acts -/

/-- The **radial reflection**: negate the radial register, preserve the isometric.
This is the linear part of the shipped weld reflection, which flips the radial
displacement (`CouplingOutwardLegInstantiation.zUnifier_outward`, multiplier `−1`) and
leaves the frequency alone (`GCCSpectralCollapse`, `(zUnifier s).im = s.im`). -/
noncomputable def radialReflect (z : ℂ) : ℂ := -(starRingEnd ℂ z)

/-- The **isometric reflection**: preserve the radial register, negate the isometric. -/
noncomputable def isometricReflect (z : ℂ) : ℂ := starRingEnd ℂ z

theorem radialReflect_re (z : ℂ) : (radialReflect z).re = -z.re := by simp [radialReflect]
theorem radialReflect_im (z : ℂ) : (radialReflect z).im = z.im := by simp [radialReflect]
theorem isometricReflect_re (z : ℂ) : (isometricReflect z).re = z.re := by
  simp [isometricReflect]
theorem isometricReflect_im (z : ℂ) : (isometricReflect z).im = -z.im := by
  simp [isometricReflect]

/-- **F — BOTH REGISTER REFLECTIONS DESCEND TO THE ARENA.** Each carries the lattice
into itself, because the lattice splits componentwise and each reflection acts within
one register. Register-purity buys both at once. -/
theorem both_register_reflections_descend (z : ℂ) (h : IsLatticePoint z) :
    IsLatticePoint (radialReflect z) ∧ IsLatticePoint (isometricReflect z) := by
  rw [lattice_splits_componentwise] at h
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := h
  constructor
  · rw [lattice_splits_componentwise]
    exact ⟨⟨-m, by rw [radialReflect_re, hm]; push_cast; ring⟩,
           ⟨n, by rw [radialReflect_im]; exact hn⟩⟩
  · rw [lattice_splits_componentwise]
    exact ⟨⟨m, by rw [isometricReflect_re]; exact hm⟩,
           ⟨-n, by rw [isometricReflect_im, hn]; push_cast; ring⟩⟩

/-- A generator offset by a **third** of a rung — register-mixing, and not at a half
step either, so it is outside both the rectangular and the rhombic loci. -/
noncomputable def thirdGen : ℂ := ((1 / 3 : ℝ) : ℂ) + ((pitch : ℝ) : ℂ) * Complex.I

/-- The lattice spanned by the rung and that mixing generator. -/
def IsThirdLatticePoint (z : ℂ) : Prop :=
  ∃ m n : ℤ, z = (m : ℂ) * rungGen + (n : ℂ) * thirdGen

theorem thirdGen_re_im : thirdGen.re = 1 / 3 ∧ thirdGen.im = pitch := by
  constructor <;> simp [thirdGen]

/-- **F — A MIXING LATTICE ADMITS NO REGISTER REFLECTION.** The mixing generator is a
lattice point of the third-offset lattice, but its radial reflection is not: matching
the isometric coordinate forces the winding count, and the radial coordinate then
demands two thirds of a rung.

So `Re τ = 0` is doing work. It is not a normalisation of the presentation — it is the
condition under which the orientation binary acts on the arena at all. -/
theorem a_mixing_lattice_admits_no_register_reflection :
    IsThirdLatticePoint thirdGen ∧ ¬ IsThirdLatticePoint (radialReflect thirdGen) := by
  refine ⟨⟨0, 1, by simp⟩, ?_⟩
  rintro ⟨m, n, h⟩
  have hp : pitch ≠ 0 := pitch_pos.ne'
  have him : (radialReflect thirdGen).im
      = ((m : ℂ) * rungGen + (n : ℂ) * thirdGen).im := by rw [h]
  rw [radialReflect_im, thirdGen_re_im.2] at him
  simp only [rungGen, thirdGen, Complex.add_im, Complex.mul_im, Complex.mul_re,
    Complex.intCast_re, Complex.intCast_im, Complex.one_re, Complex.one_im,
    Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at him
  have hn : (n : ℝ) = 1 := by
    have : pitch = (n : ℝ) * pitch := by linarith
    field_simp at this
    linarith
  have hre : (radialReflect thirdGen).re
      = ((m : ℂ) * rungGen + (n : ℂ) * thirdGen).re := by rw [h]
  rw [radialReflect_re, thirdGen_re_im.1] at hre
  simp only [rungGen, thirdGen, Complex.add_re, Complex.mul_re,
    Complex.intCast_re, Complex.intCast_im, Complex.one_re, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre
  rw [hn] at hre
  have h3 : ((3 * m : ℤ) : ℝ) = -2 := by push_cast; linarith
  have h3' : (3 * m : ℤ) = -2 := by exact_mod_cast h3
  omega

/-! ## §3 — `Im τ` is the weld: the ambient's turn over the generator's step -/

/-- **F — the height is the full turn divided by the systole.** The weld
`pitch · systole = 2π`, solved for the pitch: the modulus's height is the ambient's
own closure measured in the generator's own steps. Both are derived, so the height is
not a scale that was chosen. -/
theorem tau_im_is_turn_over_systole : tau.im = 2 * Real.pi / systole := by
  rw [tau_re_im.2]
  field_simp [systole_pos.ne']
  linarith [pitch_weld]

/-- **F — equivalently, the modulus is `i · π / log φ`.** -/
theorem tau_eq : tau = ((pitch : ℝ) : ℂ) * Complex.I := by
  rw [tau_eq_windGen]; rfl

/-! ## §4 — the point is already reduced -/

theorem log_phi_pos : 0 < Real.log phi := Real.log_pos one_lt_phi

theorem phi_lt_two : phi < 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have : Real.sqrt 5 < 3 := by nlinarith
  unfold RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi
  linarith

/-- **F — `log φ < π`**, by the elementary bound `log x ≤ x − 1`: the generator's step
is smaller than the ambient's turn. This is what puts the modulus above the unit
circle. -/
theorem log_phi_lt_pi : Real.log phi < Real.pi := by
  have h1 : Real.log phi ≤ phi - 1 := Real.log_le_sub_one_of_pos (by linarith [one_lt_phi])
  have h2 : phi - 1 < 1 := by linarith [phi_lt_two]
  linarith [Real.pi_gt_three]

/-- **F — the modulus's height exceeds one.** -/
theorem one_lt_pitch : 1 < pitch := by
  have hlog := log_phi_pos
  show 1 < Real.pi / Real.log phi
  rw [lt_div_iff₀ hlog]
  linarith [log_phi_lt_pi]

theorem norm_tau : ‖tau‖ = pitch := by
  rw [tau_eq]
  simp [abs_of_pos pitch_pos]

/-- **F — THE MODULUS IS ALREADY REDUCED.** `|Re τ| ≤ ½` and `‖τ‖ ≥ 1`: the arena is
presented at its own representative in the standard fundamental domain, with no
gauge-fixing step between the derivation and the point.

(That this region is a fundamental domain for `SL₂(ℤ)` is the classical fact being
read against; what is proved is the arithmetic.) -/
theorem the_modulus_is_already_reduced : |tau.re| ≤ 1 / 2 ∧ 1 ≤ ‖tau‖ := by
  constructor
  · rw [tau_re_im.1]; norm_num
  · rw [norm_tau]; linarith [one_lt_pitch]

/-! ## §5 — but it is NOT an orbifold point -/

/-- The order-6 orbifold point of the modular orbifold. -/
noncomputable def rho : ℂ := ((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I

/-- **F — the arena's modulus is not the square torus.** `τ ≠ i`, since its height is
the pitch and the pitch exceeds one. -/
theorem tau_ne_I : tau ≠ Complex.I := by
  intro h
  have him : tau.im = 1 := by rw [h]; simp
  rw [tau_re_im.2] at him
  linarith [one_lt_pitch]

/-- **F — nor the hexagonal one.** `τ ≠ ρ`, since `ρ` has non-zero real part and the
arena's modulus has none — which is register-purity again. -/
theorem tau_ne_rho : tau ≠ rho := by
  intro h
  have hre : tau.re = -1 / 2 := by rw [h]; simp [rho]
  rw [tau_re_im.1] at hre
  norm_num at hre

/-- **F (assembled) — the locus is distinguished by its REAL STRUCTURE, not by extra
symmetry.** The modulus is neither orbifold point, so the arena carries no exceptional
automorphisms; what its locus does carry is the rectangularity of §2, which is exactly
the condition for the orientation binary to act. Reported as the negative result it
is. -/
theorem not_an_orbifold_point : tau ≠ Complex.I ∧ tau ≠ rho ∧ tau.re = 0 :=
  ⟨tau_ne_I, tau_ne_rho, tau_re_im.1⟩

/-! ## §6 — the generative element fixes no modulus

Two actions, and `GL2ZMobiusOrbits` Block 4 names the distinction itself — the Möbius
action on the θ-line is the rotation story, the cat map is the automorphism. Both are
stated here so they cannot be run together. -/

/-- The **Möbius action** of an integer matrix on the closure coordinate. -/
noncomputable def mobius (M : Mat) (z : ℂ) : ℂ :=
  ((M 0 0 : ℂ) * z + (M 0 1 : ℂ)) / ((M 1 0 : ℂ) * z + (M 1 1 : ℂ))

/-- **F — the generative element acts as `z ↦ (z + 1)/z`.** -/
theorem mobius_Mphi (z : ℂ) : mobius Mφ z = (z + 1) / z := by
  unfold mobius; simp [Mφ]

/-- **F — its fixed-point equation is the golden one.** -/
theorem mobius_fixed_iff (z : ℂ) (hz : z ≠ 0) :
    mobius Mφ z = z ↔ z ^ 2 = z + 1 := by
  rw [mobius_Mphi, div_eq_iff hz]
  constructor
  · intro h; rw [pow_two]; linear_combination -h
  · intro h; rw [pow_two] at h; linear_combination -h

/-- **F — EVERY ROOT OF THAT EQUATION IS REAL.** Over `ℂ`, not assumed: matching
imaginary parts forces either a vanishing imaginary part or a real part of `½`, and
the latter would need a negative square. -/
theorem golden_root_is_real (z : ℂ) (h : z ^ 2 = z + 1) : z.im = 0 := by
  have hre : z.re ^ 2 - z.im ^ 2 = z.re + 1 := by
    have := congrArg Complex.re h
    simpa [Complex.add_re, pow_two, Complex.mul_re] using this
  have him : 2 * z.re * z.im = z.im := by
    have := congrArg Complex.im h
    simp [Complex.add_im, pow_two, Complex.mul_im] at this
    linarith
  by_contra hne
  have hhalf : z.re = 1 / 2 := by
    have hz : z.im * (2 * z.re - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hz with h1 | h2
    · exact absurd h1 hne
    · linarith
  rw [hhalf] at hre
  nlinarith [sq_nonneg z.im]

/-- **F — SO THE GENERATIVE ELEMENT HAS NO FIXED MODULUS.** Any fixed point of its
Möbius action is real, hence not in the upper half-plane: the generator fixes no
torus's modulus, and in particular not the arena's. -/
theorem no_generative_fixed_modulus (z : ℂ) (hz : z ≠ 0) (hup : 0 < z.im) :
    mobius Mφ z ≠ z := by
  intro hfix
  have := golden_root_is_real z ((mobius_fixed_iff z hz).mp hfix)
  linarith

theorem psi_sq : psi ^ 2 = psi + 1 := by
  unfold RET.Convergence.GL2ZMobiusOrbits.psi
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5]

theorem phi_ne_zero : (phi : ℂ) ≠ 0 := by
  have : (0 : ℝ) < phi := by linarith [one_lt_phi]
  exact_mod_cast this.ne'

theorem psi_ne_zero : (psi : ℂ) ≠ 0 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h2 : (2 : ℝ) < Real.sqrt 5 := by nlinarith
  have : psi < 0 := by
    unfold RET.Convergence.GL2ZMobiusOrbits.psi; linarith
  exact_mod_cast this.ne

/-- **F — and the fixed points it does have are the RADIAL PAIR.** Both `φ` and `ψ`
are genuinely fixed by the generative element's Möbius action — not merely roots of
the equation — so the generator's axis on the boundary runs between the two radial
branches. Both are real, which is §6's point: the axis lies on `∂ℍ`. -/
theorem the_fixed_points_are_the_radial_pair :
    mobius Mφ (phi : ℂ) = (phi : ℂ) ∧ mobius Mφ (psi : ℂ) = (psi : ℂ) := by
  constructor
  · exact (mobius_fixed_iff _ phi_ne_zero).mpr
      (by exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) phi_sq)
  · exact (mobius_fixed_iff _ psi_ne_zero).mpr
      (by exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) psi_sq)

/-- **F — and both are real**, so neither is a modulus. -/
theorem the_radial_pair_is_real : (phi : ℂ).im = 0 ∧ (psi : ℂ).im = 0 := by
  constructor <;> simp

/-- **F — the arena's own modulus is not fixed by it.** An instance of the above at
the derived `τ`. -/
theorem tau_is_not_fixed : mobius Mφ tau ≠ tau := by
  refine no_generative_fixed_modulus tau ?_ tau_mem_upper_half
  intro h
  have : tau.im = 0 := by rw [h]; simp
  rw [tau_re_im.2] at this
  exact pitch_pos.ne' this

/-! ## §7 — capstone -/

/-- **F (capstone) — the arena has no moduli.**

(i) The modulus is the **ratio of the two quanta**, not a parameter.
(ii) Its real part is `0`, because the winding quantum is purely isometric — the same
register-purity that splits the lattice. That is not a normalisation: **both** register
reflections descend exactly because of it, and a lattice offset by a third of a rung
admits neither.
(iii) Its height is `2π / systole` — the ambient's full turn over the generator's own
step — by the weld. Both coordinates are therefore computed, and no parameter
survives.
(iv) The point is **already reduced**: `|Re τ| ≤ ½` and `‖τ‖ ≥ 1`.
(v) It is **not an orbifold point** (`τ ≠ i`, `τ ≠ ρ`), so the distinguished feature of
its locus is the real structure of (ii) and not exceptional symmetry.
(vi) And the generative element **fixes no modulus at all**: its Möbius fixed-point
equation is the golden one, every root of which is real, and those roots are the radial
pair. So the modulus and the generative rate are independent data — the rate by
minimality, the modulus by the weld. -/
theorem the_arena_has_no_moduli :
    (tau = windGen / rungGen) ∧
    (tau.re = 0 ∧ tau.im = pitch) ∧
    (∀ z : ℂ, IsLatticePoint z →
      IsLatticePoint (radialReflect z) ∧ IsLatticePoint (isometricReflect z)) ∧
    (IsThirdLatticePoint thirdGen ∧ ¬ IsThirdLatticePoint (radialReflect thirdGen)) ∧
    (tau.im = 2 * Real.pi / systole) ∧
    (|tau.re| ≤ 1 / 2 ∧ 1 ≤ ‖tau‖) ∧
    (tau ≠ Complex.I ∧ tau ≠ rho) ∧
    (∀ z : ℂ, z ≠ 0 → 0 < z.im → mobius Mφ z ≠ z) ∧
    (mobius Mφ (phi : ℂ) = (phi : ℂ) ∧ mobius Mφ (psi : ℂ) = (psi : ℂ)) :=
  ⟨rfl,
   tau_re_im,
   both_register_reflections_descend,
   a_mixing_lattice_admits_no_register_reflection,
   tau_im_is_turn_over_systole,
   the_modulus_is_already_reduced,
   ⟨tau_ne_I, tau_ne_rho⟩,
   no_generative_fixed_modulus,
   the_fixed_points_are_the_radial_pair⟩

/-! ## Axiom footprint -/

#print axioms tau_eq_windGen
#print axioms tau_re_im
#print axioms tau_mem_upper_half
#print axioms both_register_reflections_descend
#print axioms a_mixing_lattice_admits_no_register_reflection
#print axioms tau_im_is_turn_over_systole
#print axioms one_lt_pitch
#print axioms the_modulus_is_already_reduced
#print axioms tau_ne_I
#print axioms tau_ne_rho
#print axioms not_an_orbifold_point
#print axioms mobius_fixed_iff
#print axioms golden_root_is_real
#print axioms no_generative_fixed_modulus
#print axioms psi_sq
#print axioms the_fixed_points_are_the_radial_pair
#print axioms the_radial_pair_is_real
#print axioms tau_is_not_fixed
#print axioms the_arena_has_no_moduli

end RET.Convergence.TheArenaHasNoModuli
