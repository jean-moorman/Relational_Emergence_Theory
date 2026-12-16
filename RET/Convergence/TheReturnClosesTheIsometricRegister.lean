/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheReturnClosesTheIsometricRegister — the isometric register is not adopted, it is the return's own
  quotient: one forward step displaces it by exactly the pitch, the closure `fwd∘ret = id` displaces it
  by nothing, the identifications the return makes are exactly `pitch·ℤ`, and the register is therefore
  `ℝ ⧸ pitch·ℤ` — compact, with the line as its cover

## The derivation

**The isometric coordinate of a cascade term is its winding, read on the imaginary axis.**
`TheDeckIsTheDegreeSpectrum.winding g = deckHom (degree g)`, and the deck generator `pitch·i` is purely
imaginary, so `isoCoord g = (degree g) · pitch` (`isoCoord_eq_degree_mul_pitch`) — the return-loop degree
in pitch units, and nothing else.

**The step is the pitch, and the closure is zero.** A forward step advances the coordinate by exactly
`pitch`, a return step retracts it by exactly `pitch` (`isoCoord_fwd`, `isoCoord_ret`), and the closure
`fwd L (ret L x) = x` moves it not at all (`isoCoord_closure`) — `+pitch − pitch = 0`, which is
`GPNStrongIntegerBase.degree_respects` read on the imaginary axis. That is the whole content of "the
return closes": the loop's own arithmetic identifies a coordinate with itself one step on.

**So the identifications are exactly `pitch·ℤ`** — not a lattice chosen to quotient by:
`range_isoCoord_eq_lattice` proves the return's reachable displacements are precisely
`AddSubgroup.zmultiples pitch`, with containment from the degree's integrality and surjectivity from
`degree_surjective`. Nothing else is identified, and nothing in the lattice is missed.

**Hence the register.** `ℝ ⧸ pitch·ℤ = AddCircle pitch`: **compact** (`register_is_compact`), with the
line as a genuine **covering** space (`projection_is_a_covering_map`) — so there is no edge to leak
through, and the winding is visible upstairs and invisible downstairs
(`one_step_is_invisible`, `every_term_sits_at_the_bedrock`). The contrast that makes "closed" content
rather than vocabulary: the open line is **not** compact (`the_open_line_is_not_compact`), and a return
that displaced nothing would identify nothing (`a_zero_step_identifies_nothing`) — the step's being
non-zero is what produces the compactness, and it is the pitch.

**And the shipped circles are this register, by the proved change of variables.** Rescaling by the
systole carries it to the geometric `2π`-circle (`rescaling_is_the_systole`) — which is exactly
`pitch_weld : pitch · systole = 2π`, now doing work rather than sitting beside the construction — and
rescaling by `pitch⁻¹` carries it to the shipped `PhaseCircle = AddCircle 1`
(`phase_circle_is_the_register_in_pitch_units`). So `AddCircle` is not adopted here: it is the return's
degree lattice quotient, in whichever units one reads it.

**Which deck.** This is the **spiral** deck, generator `pitch·i` (`BridgeCompositionIsProduct`), as
`TheDeckIsTheDegreeSpectrum` requires one to say. The `ℝ/ℤ` deck is its image under the change of
variables above, not a second object.

ζ-free: no statement mentions ζ, and the import closure does not reach
`Mathlib.NumberTheory.LSeries.RiemannZeta`. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheDeckIsTheDegreeSpectrum
import RET.Convergence.RotationFlowEigenvalue
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.TheReturnClosesTheIsometricRegister

open RET.Convergence.GPNStrongReturnFlow (GenC ReturnRel)
open RET.Convergence.SevenCouplingTower (TowerLevel)
open RET.Convergence.GPNStrongIntegerBase
  (degree degree_irc degree_fwd degree_ret degree_respects degree_surjective)
open RET.Convergence.TheDeckIsTheDegreeSpectrum (winding winding_respects_closure)
open RET.Convergence.RotationFlowEigenvalue (PhaseCircle)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (pitch pitch_pos pitch_weld deckHom)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (systole systole_pos)

universe u

/-! ## §1 — the isometric coordinate: the winding, read on the imaginary axis -/

/-- The **isometric coordinate** of a cascade term: its winding's imaginary part. The deck generator is
purely imaginary, so this is the whole of the term's isometric content. -/
noncomputable def isoCoord {α : Type u} (g : GenC α) : ℝ := (winding g).im

/-- **F — the winding, unfolded.** -/
theorem winding_eq {α : Type u} (g : GenC α) :
    winding g = ((degree g : ℤ) : ℂ) * ((pitch : ℂ) * Complex.I) := rfl

/-- **F — THE COORDINATE IS THE DEGREE, IN PITCH UNITS.** `isoCoord g = degree g · pitch`: the return
loop's own step count, measured by the deck generator. Nothing is assigned — the deck generator is
`pitch·i` and the degree is the net step count, so their product's imaginary part is this. -/
theorem isoCoord_eq_degree_mul_pitch {α : Type u} (g : GenC α) :
    isoCoord g = (degree g : ℝ) * pitch := by
  unfold isoCoord
  rw [winding_eq]
  simp [Complex.mul_im, Complex.mul_re]

/-! ## §2 — the step is the pitch, and the closure is zero -/

/-- **F — the bedrock sits at the origin of the register.** -/
theorem isoCoord_irc {α : Type u} : isoCoord (GenC.irc : GenC α) = 0 := by
  rw [isoCoord_eq_degree_mul_pitch, degree_irc]; simp

/-- **F — ONE FORWARD STEP ADVANCES THE COORDINATE BY EXACTLY THE PITCH.** -/
theorem isoCoord_fwd {α : Type u} (L : TowerLevel) (x : GenC α) :
    isoCoord (GenC.fwd L x) = isoCoord x + pitch := by
  rw [isoCoord_eq_degree_mul_pitch, isoCoord_eq_degree_mul_pitch, degree_fwd]
  push_cast; ring

/-- **F — and one return step retracts it by exactly the pitch.** -/
theorem isoCoord_ret {α : Type u} (L : TowerLevel) (x : GenC α) :
    isoCoord (GenC.ret L x) = isoCoord x - pitch := by
  rw [isoCoord_eq_degree_mul_pitch, isoCoord_eq_degree_mul_pitch, degree_ret]
  push_cast; ring

/-- **F — SO THE CLOSURE DISPLACES NOTHING.** `fwd L (ret L x)` sits at the same isometric coordinate as
`x`: `+pitch − pitch = 0`. This is the return closing, read on the register it closes — the arithmetic
content of `degree_respects` on the imaginary axis. -/
theorem isoCoord_closure {α : Type u} (L : TowerLevel) (x : GenC α) :
    isoCoord (GenC.fwd L (GenC.ret L x)) = isoCoord x := by
  rw [isoCoord_fwd, isoCoord_ret]; ring

/-- **F — and the coordinate descends to the closed cascade.** It is invariant under the whole
return-flow congruence, not merely at the closure's own instance. -/
theorem isoCoord_respects_closure {α : Type u} {a b : GenC α} (h : ReturnRel a b) :
    isoCoord a = isoCoord b := by
  unfold isoCoord; rw [winding_respects_closure h]

/-! ## §3 — the identifications are EXACTLY the lattice `pitch·ℤ` -/

/-- **F — every reachable displacement is in the lattice.** The degree is an integer, so the coordinate
is an integer multiple of the pitch. -/
theorem isoCoord_mem_lattice {α : Type u} (g : GenC α) :
    isoCoord g ∈ AddSubgroup.zmultiples pitch := by
  rw [isoCoord_eq_degree_mul_pitch]
  exact ⟨degree g, by simp [zsmul_eq_mul]⟩

/-- **F — and every lattice point is reached.** From `degree_surjective`: the return loop realizes every
integer step count, hence every multiple of the pitch. -/
theorem lattice_is_realised {α : Type u} (n : ℤ) :
    ∃ g : GenC α, isoCoord g = (n : ℝ) * pitch := by
  obtain ⟨g, hg⟩ := (degree_surjective (α := α)) n
  exact ⟨g, by rw [isoCoord_eq_degree_mul_pitch, hg]⟩

/-- **F — THE IDENTIFICATIONS ARE EXACTLY `pitch·ℤ`.** The set of isometric displacements the return can
produce *is* the lattice — nothing outside it is reachable, and nothing inside it is missed. So the
lattice quotiented by below is not a structure chosen for the construction; it is the return's own
reach. -/
theorem range_isoCoord_eq_lattice {α : Type u} :
    Set.range (isoCoord : GenC α → ℝ) = (AddSubgroup.zmultiples pitch : Set ℝ) := by
  ext y
  constructor
  · rintro ⟨g, rfl⟩
    exact isoCoord_mem_lattice g
  · intro hy
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    obtain ⟨g, hg⟩ := lattice_is_realised (α := α) n
    exact ⟨g, by rw [hg, ← hn, zsmul_eq_mul]⟩

/-! ## §4 — the register: `ℝ ⧸ pitch·ℤ`, compact, with the line as its cover -/

instance pitchFact : Fact (0 < pitch) := ⟨pitch_pos⟩

/-- **The isometric register**: the coordinate modulo what the return identifies. Not an adopted circle
— the quotient of the line by the lattice §3 computes. -/
abbrev IsometricRegister : Type := AddCircle pitch

/-- **F — the register is COMPACT.** The closed scale has no outside: this is what the return buys, and
it is a consequence of the step being non-zero. -/
theorem register_is_compact : CompactSpace IsometricRegister := inferInstance

/-- **F — the open line is NOT compact.** The contrast that makes "closed" content rather than
vocabulary: before the identification there is an outside to leak into, and after it there is not. -/
theorem the_open_line_is_not_compact : ¬ CompactSpace ℝ := by
  rw [not_compactSpace_iff]; infer_instance

/-- **F — the projection is a COVERING MAP.** The line is a cover of the register, so nothing is lost
in the quotient and nothing is added: no boundary, no edge, the winding recoverable upstairs. -/
theorem projection_is_a_covering_map :
    IsCoveringMap ((↑) : ℝ → IsometricRegister) :=
  AddCircle.isCoveringMap_coe pitch

/-- **F — one step of the return is invisible in the register.** Advancing the coordinate by the pitch
changes nothing downstairs — which is the loop having closed. -/
theorem one_step_is_invisible (x : ℝ) :
    ((x + pitch : ℝ) : IsometricRegister) = (x : IsometricRegister) :=
  AddCircle.coe_add_period pitch x

/-- **F — and every cascade term sits at the bedrock's point.** However many steps a term has taken, its
isometric coordinate is the bedrock's in the closed register: the register is where the return has
happened, and the cover is where the count is still visible. -/
theorem every_term_sits_at_the_bedrock {α : Type u} (g : GenC α) :
    ((isoCoord g : ℝ) : IsometricRegister) = 0 := by
  rw [isoCoord_eq_degree_mul_pitch, AddCircle.coe_eq_zero_iff]
  exact ⟨degree g, by simp [zsmul_eq_mul]⟩

/-! ## §5 — the step's non-vanishing is load-bearing -/

/-- **F — the step is non-zero.** -/
theorem the_step_is_nonzero : pitch ≠ 0 := pitch_pos.ne'

/-- **F — a return that displaced nothing would identify nothing.** With a zero step the lattice is
trivial, so no quotient occurs and the register would be the open line — which §4 shows is not compact.
The closure is doing the work, and what it contributes is exactly the pitch. -/
theorem a_zero_step_identifies_nothing : AddSubgroup.zmultiples (0 : ℝ) = ⊥ :=
  AddSubgroup.zmultiples_zero_eq_bot

/-- **F — while the return's own lattice is non-trivial.** -/
theorem the_lattice_is_nontrivial : AddSubgroup.zmultiples pitch ≠ ⊥ := by
  intro h
  have hmem : pitch ∈ AddSubgroup.zmultiples pitch := AddSubgroup.mem_zmultiples pitch
  rw [h, AddSubgroup.mem_bot] at hmem
  exact the_step_is_nonzero hmem

/-! ## §6 — the shipped circles are this register, by the PROVED change of variables -/

/-- **F — the weld, rearranged.** `pitch⁻¹ · 2π = systole`, which is `pitch_weld` solved for the
rescaling factor. -/
theorem pitch_inv_mul_two_pi : pitch⁻¹ * (2 * Real.pi) = systole := by
  have hw := pitch_weld
  field_simp [the_step_is_nonzero]
  linarith [hw]

/-- The rescaling of the register onto the geometric `2π`-circle. -/
noncomputable def toGeometricCircle : IsometricRegister ≃+ AddCircle (2 * Real.pi) :=
  AddCircle.equivAddCircle pitch (2 * Real.pi) the_step_is_nonzero (by positivity)

/-- **F — AND THE RESCALING IS THE SYSTOLE.** Carrying the return's register to the geometric circle
multiplies the coordinate by the systole — which is `pitch_weld` doing work rather than standing beside
the construction. The register and the `2π`-circle are one object in two units. -/
theorem rescaling_is_the_systole (x : ℝ) :
    toGeometricCircle (x : IsometricRegister)
      = ((x * systole : ℝ) : AddCircle (2 * Real.pi)) := by
  show AddCircle.equivAddCircle pitch (2 * Real.pi) the_step_is_nonzero (by positivity)
      (x : AddCircle pitch) = _
  rw [AddCircle.equivAddCircle_apply_mk, pitch_inv_mul_two_pi]

/-- The rescaling onto the shipped `PhaseCircle = AddCircle 1`. -/
noncomputable def toPhaseCircle : IsometricRegister ≃+ PhaseCircle :=
  AddCircle.equivAddCircle pitch 1 the_step_is_nonzero one_ne_zero

/-- **F — THE SHIPPED PHASE CIRCLE IS THIS REGISTER, IN PITCH UNITS.** So `PhaseCircle` is not an
adopted arena: it is the return's degree lattice quotient with the pitch divided out. -/
theorem phase_circle_is_the_register_in_pitch_units (x : ℝ) :
    toPhaseCircle (x : IsometricRegister) = ((x * pitch⁻¹ : ℝ) : PhaseCircle) := by
  show AddCircle.equivAddCircle pitch 1 the_step_is_nonzero one_ne_zero
      (x : AddCircle pitch) = _
  rw [AddCircle.equivAddCircle_apply_mk]
  norm_num

/-! ## §7 — capstone -/

/-- **F (capstone) — the return closes the isometric register.**

(i) A cascade term's isometric coordinate is its return-loop degree in pitch units — the deck generator
is purely imaginary, so the winding contributes nothing else.
(ii) A forward step advances it by exactly the pitch, a return step retracts it by exactly the pitch,
and the closure `fwd∘ret = id` displaces it by nothing; the coordinate descends to the closed cascade.
(iii) The displacements the return can produce are **exactly** `pitch·ℤ` — nothing outside is reached
and nothing inside is missed — so the lattice is the return's own reach, not a chosen quotient.
(iv) Hence the register is `ℝ ⧸ pitch·ℤ`: compact, with the line as a covering space, one step
invisible downstairs and every term at the bedrock's point. The open line is not compact and a zero
step would identify nothing, so the closure is what produces the closedness.
(v) And the shipped circles are this register in other units: rescaling by the systole gives the
geometric `2π`-circle (the weld `pitch·systole = 2π`), rescaling by `pitch⁻¹` gives `PhaseCircle`. -/
theorem the_return_closes_the_isometric_register :
    (∀ {α : Type} (g : GenC α), isoCoord g = (degree g : ℝ) * pitch) ∧
    (∀ {α : Type} (L : TowerLevel) (x : GenC α),
      isoCoord (GenC.fwd L x) = isoCoord x + pitch ∧
      isoCoord (GenC.ret L x) = isoCoord x - pitch ∧
      isoCoord (GenC.fwd L (GenC.ret L x)) = isoCoord x) ∧
    (Set.range (isoCoord : GenC Empty → ℝ) = (AddSubgroup.zmultiples pitch : Set ℝ)) ∧
    (CompactSpace IsometricRegister) ∧
    (¬ CompactSpace ℝ) ∧
    (IsCoveringMap ((↑) : ℝ → IsometricRegister)) ∧
    (∀ x : ℝ, ((x + pitch : ℝ) : IsometricRegister) = (x : IsometricRegister)) ∧
    (∀ {α : Type} (g : GenC α), ((isoCoord g : ℝ) : IsometricRegister) = 0) ∧
    (AddSubgroup.zmultiples pitch ≠ ⊥ ∧ AddSubgroup.zmultiples (0 : ℝ) = ⊥) ∧
    (∀ x : ℝ, toGeometricCircle (x : IsometricRegister)
      = ((x * systole : ℝ) : AddCircle (2 * Real.pi))) ∧
    (∀ x : ℝ, toPhaseCircle (x : IsometricRegister) = ((x * pitch⁻¹ : ℝ) : PhaseCircle)) :=
  ⟨fun g => isoCoord_eq_degree_mul_pitch g,
   fun L x => ⟨isoCoord_fwd L x, isoCoord_ret L x, isoCoord_closure L x⟩,
   range_isoCoord_eq_lattice,
   register_is_compact,
   the_open_line_is_not_compact,
   projection_is_a_covering_map,
   one_step_is_invisible,
   fun g => every_term_sits_at_the_bedrock g,
   ⟨the_lattice_is_nontrivial, a_zero_step_identifies_nothing⟩,
   rescaling_is_the_systole,
   phase_circle_is_the_register_in_pitch_units⟩

/-! ## Axiom footprint -/

#print axioms isoCoord_eq_degree_mul_pitch
#print axioms isoCoord_irc
#print axioms isoCoord_fwd
#print axioms isoCoord_ret
#print axioms isoCoord_closure
#print axioms isoCoord_respects_closure
#print axioms isoCoord_mem_lattice
#print axioms lattice_is_realised
#print axioms range_isoCoord_eq_lattice
#print axioms register_is_compact
#print axioms the_open_line_is_not_compact
#print axioms projection_is_a_covering_map
#print axioms one_step_is_invisible
#print axioms every_term_sits_at_the_bedrock
#print axioms the_lattice_is_nontrivial
#print axioms pitch_inv_mul_two_pi
#print axioms rescaling_is_the_systole
#print axioms phase_circle_is_the_register_in_pitch_units
#print axioms the_return_closes_the_isometric_register

end RET.Convergence.TheReturnClosesTheIsometricRegister
