/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheDeckIsTheDegreeSpectrum — the deck lattice IS the return-loop degree, generator for generator;
  so an endomorphism of the base is multiplication by a degree, and an orbit trace is a degree —
  the minimal hyperbolic trace being exactly three forward steps

`GPNStrongIntegerBase` derives `ℤ` as the **degree** of the self-relation's return loop: `+1` per
forward step, `−1` per return, `0` at the bedrock, surjectively onto `ℤ` (`degree_surjective`).

**The winding map.** `winding g := deckHom (degree g)` (a definition: `deckHom ∘ degree`) places a
cascade term's degree on the spiral deck (`BridgeCompositionIsProduct`, generator `pitch·i`).

  · `winding_irc` — the bedrock sits at the deck's zero;
  · `one_forward_step_is_one_deck_generator` — a forward step advances the deck by exactly one
    generator, and `one_return_step_is_one_deck_generator_back` returns it;
  · `winding_respects_closure` — `fwd∘ret = id` moves the deck point not at all;
  · `every_deck_point_is_a_winding` — every deck point is realised, from `degree_surjective`;
  · `winding_separates_degrees` — distinct degrees give distinct deck points, from
    `deckHom_injective`.

**Which readings of the count are `deckHom`.** The deck lattice is exactly the set of points at
which the spiral reading closes, `spiralRead z = 1` (`the_deck_is_the_readings_closures`, from
`BridgeCompositionIsProduct.spiralRead_eq_one_iff`). Every additive `w : ℤ →+ ℂ` whose values are
exactly those closures (`Set.range w = {z | spiralRead z = 1}`) and whose value at `1` has positive
imaginary part is `deckHom` (`the_count_is_read_on_the_closures_in_one_way`; in the lattice form,
`the_count_is_read_on_the_deck_in_one_way`). These theorems quantify over maps `w`; that the values
of `w` are exactly the reading's closures is their hypothesis, and `0 < (w 1).im` fixes the
orientation. The passage count's own position on the cover is `deckHom` with no such hypothesis:
`depth (2m) · pitch · i = deckHom m` (`TheLiftIsTheDepth.the_passages_cover_position_is_the_deck`,
downstream of this module). That statement converts depth to the isometric axis by `pitch`; the
conversions under which the spiral closes exactly where the phase circle does are `pitch` and
`−pitch` (`TheLiftIsTheDepth.the_conversion_is_forced_up_to_orientation`), and it takes `pitch`.

**The same hypothesis in the kernel's vocabulary.** `ClosureResidue w` is defined as the deck
lattice modulo the closures `w` reaches (`deckHom.range ⧸ (w.range.addSubgroupOf deckHom.range)`).
It bears no `DistinguishingStructure` (the kernel's, `Q1ImpossibilityOfAbsenceTyped`) exactly when
every closure is reached, `deckHom.range ≤ w.range`
(`the_residue_bears_no_distinction_iff_every_closure_is_reached`, from
`Q2Undifferentiated.Q2_distinct_inhabitants_give_DS` and
`Q3SelfRelation.Q3_no_DistinguishingStructure_under_undetermined`). So
`one_generator_per_passage_from_no_unsourced_closure` takes, in place of the exhaustion
hypothesis, `spiralRead (w 1) = 1` and the hypothesis that `ClosureResidue w` bears no
distinguishing structure — GPN-strong's predicate applied to the closures `w` does not reach — and
concludes `w = deckHom`. By
the iff, the second hypothesis is the `⊇` half of `Set.range w = {z | spiralRead z = 1}`; the first
gives the `⊆` half.

Assembled as `the_deck_is_the_degree_spectrum`: the deck lattice and the degree spectrum are one
object, counted the same way. The `ℝ/ℤ` deck of `PhaseCircleUniversalCover` is related to this
spiral deck by the change of variables `pitch_weld : pitch · systole = 2π`.

**Hence integrality is a consequence.** An additive endomorphism of the base is multiplication by
its value at the generator (`base_endomorphism_is_multiplication`), and that value is a degree
(`endomorphism_coefficient_is_a_degree`). So the entries and the trace of an orbit matrix are
degrees (`entries_are_degrees`, `the_trace_is_a_degree`), and the minimal hyperbolic trace is three
forward steps of the return loop with no returns
(`the_minimal_hyperbolic_trace_is_three_forward_steps`), exhibited on the forced `det = +1` lift
(`trace_Mphi_sq_is_three`). The break's depth is the same kind of count
(`BreakDepthIsTheReturnCount.depth_is_the_return_degree`), and the trace boundary `2` with its
integer step is `RadialBinaryCollapseIsTheTraceBoundary`.

No domain term occurs in any statement.
-/

import RET.Convergence.GPNStrongIntegerBase
import RET.Convergence.GL2ZMobiusOrbits
import RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
import RET.Philosophy.Q2Undifferentiated
import RET.Philosophy.Q3SelfRelation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.TheDeckIsTheDegreeSpectrum

open RET.Convergence.GPNStrongReturnFlow (GenC)
open RET.Convergence.GPNStrongIntegerBase
  (degree degree_irc degree_fwd degree_ret degree_respects degree_surjective
   iterFwd iterRet degree_iterFwd degree_iterRet)
open RET.Convergence.SevenCouplingTower (TowerLevel)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (pitch pitch_pos deckHom deckHom_injective deckHom_range deckGen_ne_zero spiralRead
   spiralRead_eq_one_iff)
open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped (DistinguishingStructure)

universe u

/-! ## §1 — the winding map: a cascade term's degree, read on the deck -/

/-- **Definition — the winding** of a return-cascade term: `deckHom (degree g)`, its degree placed
on the deck lattice. Among additive maps `ℤ →+ ℂ` whose values are exactly the spiral reading's
closures, `deckHom` is the one whose value at `1` has positive imaginary part
(`the_count_is_read_on_the_closures_in_one_way`). -/
noncomputable def winding {α : Type u} (g : GenC α) : ℂ := deckHom (degree g)

/-- **F — the deck lattice is exactly the set of points at which the spiral reading closes**:
`(deckHom.range : Set ℂ) = {z | spiralRead z = 1}` (`spiralRead_eq_one_iff`). -/
theorem the_deck_is_the_readings_closures :
    (deckHom.range : Set ℂ) = {z | spiralRead z = 1} := by
  ext z
  rw [SetLike.mem_coe, AddMonoidHom.mem_range, Set.mem_setOf_eq, spiralRead_eq_one_iff]
  constructor <;> rintro ⟨n, hn⟩ <;> exact ⟨n, hn.symm⟩

/-- **F — THE COUNT IS READ ON THE DECK IN ONE WAY.** Every additive map `w : ℤ →+ ℂ` whose range is
the deck lattice `deckHom.range` and whose value at `1` has positive imaginary part is `deckHom`; so
`w 1` is the deck generator `pitch·i`. The hypothesis `w.range = deckHom.range` fixes `w 1` up to
sign, and `0 < (w 1).im` fixes the sign. -/
theorem the_count_is_read_on_the_deck_in_one_way (w : ℤ →+ ℂ) (honto : w.range = deckHom.range)
    (hfwd : 0 < (w 1).im) : w = deckHom := by
  have hp : 0 < pitch := pitch_pos
  have h1 : w 1 ∈ deckHom.range := by rw [← honto]; exact ⟨1, rfl⟩
  obtain ⟨m, hm⟩ := h1
  have h2 : deckHom 1 ∈ w.range := by rw [honto]; exact ⟨1, rfl⟩
  obtain ⟨n, hn⟩ := h2
  have hwn : w n = (n : ℂ) * w 1 := by
    rw [show n = n • (1 : ℤ) by simp, map_zsmul, zsmul_eq_mul]; simp
  rw [hwn, ← hm] at hn
  simp only [deckHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hn hm
  have hpi : (pitch : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hp.ne') Complex.I_ne_zero
  have hnm : ((n * m : ℤ) : ℂ) = 1 := by
    have : ((n : ℂ) * (m : ℂ) - 1) * ((pitch : ℂ) * Complex.I) = 0 := by linear_combination hn
    rcases mul_eq_zero.mp this with h | h
    · push_cast; linear_combination h
    · exact absurd h hpi
  have hnm' : n * m = 1 := by exact_mod_cast hnm
  have hm1 : m = 1 ∨ m = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hnm' with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  have hmpos : m = 1 := by
    rcases hm1 with h | h
    · exact h
    · exfalso
      have := hfwd
      rw [← hm, h] at this
      simp at this
      linarith
  apply AddMonoidHom.ext_int
  rw [← hm, hmpos]; rfl

/-- **F — the same, with the hypothesis read on the spiral reading**: every additive map
`w : ℤ →+ ℂ` whose values are exactly the points at which `spiralRead` closes,
`Set.range w = {z | spiralRead z = 1}`, and whose value at `1` has positive imaginary part is
`deckHom`. That the values of `w` are exactly the reading's closures is the hypothesis. -/
theorem the_count_is_read_on_the_closures_in_one_way (w : ℤ →+ ℂ)
    (hclos : Set.range w = {z | spiralRead z = 1}) (hfwd : 0 < (w 1).im) : w = deckHom := by
  refine the_count_is_read_on_the_deck_in_one_way w (SetLike.coe_injective ?_) hfwd
  rw [AddMonoidHom.coe_range, hclos, the_deck_is_the_readings_closures]

/-- **Definition — the closure residue of `w`**: the deck lattice `deckHom.range` (the spiral
reading's closures, `the_deck_is_the_readings_closures`) modulo the closures in the range of `w`;
two closures are identified when they differ by one `w` reaches. -/
abbrev ClosureResidue (w : ℤ →+ ℂ) : Type :=
  deckHom.range ⧸ (w.range.addSubgroupOf deckHom.range)

/-- **F — the closure residue of `w` bears no distinguishing structure exactly when every closure is
in the range of `w`**: `¬ Nonempty (DistinguishingStructure (ClosureResidue w)) ↔
deckHom.range ≤ w.range`. -/
theorem the_residue_bears_no_distinction_iff_every_closure_is_reached (w : ℤ →+ ℂ) :
    ¬ Nonempty (DistinguishingStructure (ClosureResidue w)) ↔ deckHom.range ≤ w.range := by
  constructor
  · intro h g hg
    by_contra hne
    have hdiff : (QuotientAddGroup.mk ⟨g, hg⟩ : ClosureResidue w) ≠ 0 := by
      intro h0
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
      exact hne h0
    exact h ⟨RET.Philosophy.Q2Undifferentiated.Q2_distinct_inhabitants_give_DS hdiff⟩
  · intro hle
    haveI : Subsingleton (ClosureResidue w) := by
      constructor
      intro a b
      induction a using QuotientAddGroup.induction_on with
      | H x =>
        induction b using QuotientAddGroup.induction_on with
        | H y =>
          rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
          exact hle (-x + y).2
    exact RET.Philosophy.Q3SelfRelation.Q3_no_DistinguishingStructure_under_undetermined

/-- **F — one generator per passage, from no closure without a source.** Every additive map
`w : ℤ →+ ℂ` with `spiralRead (w 1) = 1`, whose closure residue bears no distinguishing structure,
and whose value at `1` has positive imaginary part is `deckHom`.

The hypothesis `hgpn` is GPN-strong's predicate — bears no distinguishing structure — applied to
`ClosureResidue w`, the closures `w` does not reach. Under the conversion `pitch`, the passage
count's cover position is `deckHom` without `hgpn`
(`TheLiftIsTheDepth.the_passages_cover_position_is_the_deck`, downstream of this module). By
`the_residue_bears_no_distinction_iff_every_closure_is_reached`, `hgpn` is
equivalent to `deckHom.range ≤ w.range`, the `⊇` half of the hypothesis of
`the_count_is_read_on_the_closures_in_one_way`; `hclose` gives `w.range ≤ deckHom.range`, and the
proof concludes through `the_count_is_read_on_the_deck_in_one_way`. -/
theorem one_generator_per_passage_from_no_unsourced_closure (w : ℤ →+ ℂ)
    (hclose : spiralRead (w 1) = 1)
    (hgpn : ¬ Nonempty (DistinguishingStructure (ClosureResidue w)))
    (hfwd : 0 < (w 1).im) : w = deckHom := by
  have hle := (the_residue_bears_no_distinction_iff_every_closure_is_reached w).mp hgpn
  have hge : w.range ≤ deckHom.range := by
    rintro z ⟨n, rfl⟩
    have h1 : w 1 ∈ deckHom.range := by
      have : w 1 ∈ (deckHom.range : Set ℂ) := by
        rw [the_deck_is_the_readings_closures]; exact hclose
      exact this
    have : w n = n • w 1 := by
      rw [← map_zsmul, smul_eq_mul, mul_one]
    rw [this]
    exact AddSubgroup.zsmul_mem _ h1 n
  exact the_count_is_read_on_the_deck_in_one_way w (le_antisymm hge hle) hfwd

/-- **F — the bedrock sits at the deck's zero.** The GCC weld is degree `0`, and `0` on the deck. -/
theorem winding_irc {α : Type u} : winding (GenC.irc : GenC α) = 0 := by
  unfold winding; rw [degree_irc]; exact map_zero deckHom

/-- **F — ONE FORWARD STEP IS ONE DECK GENERATOR.** The return loop's forward step advances the deck
lattice by exactly the pitch generator: the two are counted the same way, step for step. -/
theorem one_forward_step_is_one_deck_generator {α : Type u} (L : TowerLevel) (x : GenC α) :
    winding (GenC.fwd L x) = winding x + (pitch : ℂ) * Complex.I := by
  unfold winding
  rw [degree_fwd, map_add]
  congr 1
  show deckHom 1 = _
  simp [deckHom]

/-- **F — and one return step is one generator back.** -/
theorem one_return_step_is_one_deck_generator_back {α : Type u} (L : TowerLevel) (x : GenC α) :
    winding (GenC.ret L x) = winding x - (pitch : ℂ) * Complex.I := by
  unfold winding
  rw [degree_ret, map_sub]
  congr 1
  show deckHom 1 = _
  simp [deckHom]

/-- **F — the closure moves the deck point not at all.** `fwd∘ret = id` is `+1 − 1 = 0` read on the
lattice, so the winding descends to the closed cascade exactly as the degree does. -/
theorem winding_respects_closure {α : Type u} {a b : GenC α}
    (h : RET.Convergence.GPNStrongReturnFlow.ReturnRel a b) : winding a = winding b := by
  unfold winding; rw [degree_respects h]

/-- **F — every point of the deck lattice is the winding of a cascade term.** From
`degree_surjective`: the deck is not merely indexed by integers, it is *realised* by the return
loop. -/
theorem every_deck_point_is_a_winding {α : Type u} (n : ℤ) :
    ∃ g : GenC α, winding g = deckHom n := by
  obtain ⟨g, hg⟩ := (degree_surjective (α := α)) n
  exact ⟨g, by unfold winding; rw [hg]⟩

/-- **F — and the correspondence is faithful**: distinct degrees give distinct deck points. -/
theorem winding_separates_degrees {α : Type u} {g h : GenC α} (hne : degree g ≠ degree h) :
    winding g ≠ winding h := fun hc => hne (deckHom_injective hc)

/-- **F (assembled) — THE DECK IS THE DEGREE SPECTRUM.** The bedrock is the deck's zero; a forward
step is one generator forward and a return one generator back; the closure moves nothing; every deck
point is realised; and distinct degrees stay distinct. The deck lattice and the return-loop degree
are one object, counted the same way — not two structures that happen to be indexed by `ℤ`. -/
theorem the_deck_is_the_degree_spectrum {α : Type u} :
    (winding (GenC.irc : GenC α) = 0) ∧
    (∀ (L : TowerLevel) (x : GenC α),
      winding (GenC.fwd L x) = winding x + (pitch : ℂ) * Complex.I) ∧
    (∀ (L : TowerLevel) (x : GenC α),
      winding (GenC.ret L x) = winding x - (pitch : ℂ) * Complex.I) ∧
    (∀ n : ℤ, ∃ g : GenC α, winding g = deckHom n) ∧
    Function.Injective deckHom :=
  ⟨winding_irc, one_forward_step_is_one_deck_generator,
   one_return_step_is_one_deck_generator_back, every_deck_point_is_a_winding, deckHom_injective⟩

/-! ## §2 — an endomorphism of the base is multiplication by a degree -/

/-- **F — an additive endomorphism of the base is multiplication by its value at the generator.** -/
theorem base_endomorphism_is_multiplication (f : ℤ →+ ℤ) (k : ℤ) : f k = k * f 1 := by
  have h : f (k • (1 : ℤ)) = k • f 1 := map_zsmul f k 1
  simpa [zsmul_eq_mul] using h

/-- **F — and that value is a degree.** So the coefficient of any endomorphism of the base is a
number of forward steps of the return loop: integrality here is a consequence, not a declaration. -/
theorem endomorphism_coefficient_is_a_degree {α : Type u} (f : ℤ →+ ℤ) :
    ∃ g : GenC α, degree g = f 1 := (degree_surjective (α := α)) (f 1)

/-! ## §3 — hence orbit entries and traces are degrees -/

open RET.Convergence.GL2ZMobiusOrbits (Mat Mφ Mφ_sq_explicit trace_Mφ)

/-- **F — every entry of an orbit matrix is a degree.** -/
theorem entries_are_degrees {α : Type u} (M : Mat) (i j : Fin 2) :
    ∃ g : GenC α, degree g = M i j := (degree_surjective (α := α)) (M i j)

/-- **F — THE TRACE IS A DEGREE.** An orbit matrix's trace is realised by the return loop, so the
integrality the spectral-gap argument uses is the return loop's own, not a declared coefficient
ring. -/
theorem the_trace_is_a_degree {α : Type u} (M : Mat) :
    ∃ g : GenC α, degree g = Matrix.trace M := (degree_surjective (α := α)) (Matrix.trace M)

/-- **F — the minimal hyperbolic trace is exactly THREE FORWARD STEPS.** `degree (iterFwd 3) = 3`:
the trace at which the minimal hyperbolic orbit sits is the degree of three forward steps of the
return loop with no returns. -/
theorem the_minimal_hyperbolic_trace_is_three_forward_steps {α : Type u} :
    degree (iterFwd 3 : GenC α) = 3 := by
  rw [degree_iterFwd]; norm_num

/-- **F (re-exported) — and `3` is the minimal hyperbolic trace.** -/
theorem three_is_the_minimal_hyperbolic_trace : ∀ t : ℤ, 2 < t → 3 ≤ t := by
  intro t ht; omega

/-- **F — the base map's trace is one forward step.** -/
theorem trace_Mphi_is_one : Matrix.trace Mφ = 1 := trace_Mφ

/-- **F — and the forced `det = +1` lift's trace is three.** The map whose orbit is the systole has
trace `3`, which by the above is three forward steps of the return loop. -/
theorem trace_Mphi_sq_is_three : Matrix.trace (Mφ * Mφ) = 3 := by
  rw [Mφ_sq_explicit]
  simp [Matrix.trace_fin_two]

/-- **F (assembled) — the systolic trace is three forward steps of the return loop.** The forced
orientation-preserving lift has trace `3`; `3` is the minimal hyperbolic trace; and `3` is the
degree of three forward steps. The trace side of the arithmetic is the return loop's own. -/
theorem the_systolic_trace_is_three_forward_steps {α : Type u} :
    Matrix.trace (Mφ * Mφ) = 3 ∧
    (∀ t : ℤ, 2 < t → 3 ≤ t) ∧
    degree (iterFwd 3 : GenC α) = 3 :=
  ⟨trace_Mphi_sq_is_three, three_is_the_minimal_hyperbolic_trace,
   the_minimal_hyperbolic_trace_is_three_forward_steps⟩

/-! ## §4 — capstone -/

/-- **F (capstone) — the deck is the degree spectrum, and the trace is a degree.**

(i) The winding map places a cascade term's degree on the deck: the bedrock at the deck's zero, a
forward step at exactly one generator forward, a return at one back, the closure moving nothing.
(ii) Every deck point is realised by the return loop, and distinct degrees stay distinct — so the
deck lattice and the degree spectrum are one object, counted the same way.
(iii) An additive endomorphism of the base is multiplication by its value at the generator, and that
value is a degree.
(iv) Hence orbit entries and traces are degrees, and the minimal hyperbolic trace `3` — the trace of
the forced `det = +1` lift, whose orbit is the systole — is the degree of three forward steps.
(v) Every additive map `ℤ →+ ℂ` onto the deck lattice whose value at `1` has positive imaginary
part is `deckHom`.
(vi) `ClosureResidue w` (a definition) bears no distinguishing structure exactly when
`deckHom.range ≤ w.range`.
(vii) Every additive map `w : ℤ →+ ℂ` with `spiralRead (w 1) = 1`, whose closure residue bears no
distinguishing structure, and whose value at `1` has positive imaginary part is `deckHom`. -/
theorem the_deck_is_the_degree_spectrum_capstone {α : Type u} :
    (winding (GenC.irc : GenC α) = 0) ∧
    (∀ (L : TowerLevel) (x : GenC α),
      winding (GenC.fwd L x) = winding x + (pitch : ℂ) * Complex.I) ∧
    (∀ n : ℤ, ∃ g : GenC α, winding g = deckHom n) ∧
    (∀ (f : ℤ →+ ℤ) (k : ℤ), f k = k * f 1) ∧
    (∀ M : Mat, ∃ g : GenC α, degree g = Matrix.trace M) ∧
    (Matrix.trace (Mφ * Mφ) = 3) ∧
    (degree (iterFwd 3 : GenC α) = 3) ∧
    (∀ w : ℤ →+ ℂ, w.range = deckHom.range → 0 < (w 1).im → w = deckHom) ∧
    (∀ w : ℤ →+ ℂ,
      ¬ Nonempty (DistinguishingStructure (ClosureResidue w)) ↔ deckHom.range ≤ w.range) ∧
    (∀ w : ℤ →+ ℂ, spiralRead (w 1) = 1 →
      ¬ Nonempty (DistinguishingStructure (ClosureResidue w)) → 0 < (w 1).im → w = deckHom) :=
  ⟨winding_irc, one_forward_step_is_one_deck_generator, every_deck_point_is_a_winding,
   base_endomorphism_is_multiplication, fun M => the_trace_is_a_degree M,
   trace_Mphi_sq_is_three, the_minimal_hyperbolic_trace_is_three_forward_steps,
   the_count_is_read_on_the_deck_in_one_way,
   the_residue_bears_no_distinction_iff_every_closure_is_reached,
   one_generator_per_passage_from_no_unsourced_closure⟩

/-! ## Axiom footprint -/

#print axioms the_deck_is_the_readings_closures
#print axioms the_count_is_read_on_the_deck_in_one_way
#print axioms the_count_is_read_on_the_closures_in_one_way
#print axioms the_residue_bears_no_distinction_iff_every_closure_is_reached
#print axioms one_generator_per_passage_from_no_unsourced_closure
#print axioms winding_irc
#print axioms one_forward_step_is_one_deck_generator
#print axioms one_return_step_is_one_deck_generator_back
#print axioms winding_respects_closure
#print axioms every_deck_point_is_a_winding
#print axioms winding_separates_degrees
#print axioms the_deck_is_the_degree_spectrum
#print axioms base_endomorphism_is_multiplication
#print axioms endomorphism_coefficient_is_a_degree
#print axioms entries_are_degrees
#print axioms the_trace_is_a_degree
#print axioms the_minimal_hyperbolic_trace_is_three_forward_steps
#print axioms trace_Mphi_is_one
#print axioms trace_Mphi_sq_is_three
#print axioms the_systolic_trace_is_three_forward_steps
#print axioms the_deck_is_the_degree_spectrum_capstone

end RET.Convergence.TheDeckIsTheDegreeSpectrum
