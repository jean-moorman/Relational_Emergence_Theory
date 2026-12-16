/-
Copyright (c) 2026 RET program. GPL-3.0.

# GenerationIsDiscreteFromAOneCellSeed — every return-cascade term is reached from a seed (`irc` or
  `raw a`) by finitely many steps, its isometric displacement is a whole number of pitches bounded by
  that step count, distinct displacements lie at least one pitch apart, and the seed's carrier is one
  cell at the unit of the scale ruler

## §1 — descent from a seed

`steps g` counts the `fwd`/`ret` constructors of `g : GenC α`; the bedrock `irc` and the raw seeds
`raw a` have none. So

  > `every_term_descends_from_a_seed` — `steps g = 0` exactly when `g` is `irc` or some `raw a`, and
  > `|degree g| ≤ steps g`;

and `steps g = n + 1` exactly when `g` is one `fwd` or `ret` on a term of `n` steps
(`steps_succ_iff`). The isometric coordinate is bounded by the steps: `|isoCoord g| ≤ steps g · pitch`
(`isoCoord_le_steps_mul_pitch`).

## §2 — the least quantum, and discreteness

`isoCoord g = degree g · pitch` (`TheReturnClosesTheIsometricRegister.isoCoord_eq_degree_mul_pitch`),
so

  > `generation_has_a_least_quantum` — a nonzero isometric coordinate has modulus at least `pitch`;
  > `generated_displacements_are_separated` — two distinct coordinates are at least `pitch` apart;
  > `generated_displacements_are_discrete` — the set of coordinates is a discrete subspace of `ℝ`.

The same separation holds for any additive map out of `ℤ` (`a_closing_step_has_discrete_image`):
distinct values are at least `|f 1|` apart.

## §3 — the spiral reading's closures

The reading `spiralRead` returns to `1` at `x · i` with `x > 0` only for `x ≥ pitch`
(`the_least_closing_displacement_is_one_pitch`), and `pitch · i` itself is a closure
(`one_pitch_closes`). A pair of coordinates reads the unit exactly on the deck
(`the_unit_reading_is_the_deck`, from `PairedSpiralTension.welded_iff_deck`), and the half-pitch reads
`−1` (`the_half_step_reads_minus_one`, from `PairedSpiralTension.mirror_at_half_deck`), so it is not a
closure. On the real axis the reading returns to `1` only at `0`
(`the_real_axis_has_no_closing_displacement`): the least closing quantum is on the imaginary axis
only.

## §4 — the seed

The maps from the arrow's source into its sink number one (`the_seed_is_one_cell`); the scale ruler
reads `1` at `0`, and `scaleAddress s · scaleAddress s = scaleAddress s` exactly at `s = 0`
(`the_ruler_self_relates_only_at_zero`). The sink's degree plus the least step is `2`, and a carrier
with a non-identity self-map has at least two elements
(`the_seed_is_the_least_nontrivial_degree`, from `MinimalityIsTheArrowsTwoEnds` and
`Move5MinimalBinary`).

These statements serve the prose of `TheReturnClosesTheIsometricRegister` and
`ThePitchIsTheLeastIsometricPeriod`.

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheReturnClosesTheIsometricRegister
import RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
import RET.Neuro.PairedSpiralTension
import RET.Philosophy.PriorityFromInitiality
import RET.Philosophy.MinimalityIsTheArrowsTwoEnds
import RET.Philosophy.Move5MinimalBinary
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.GenerationIsDiscreteFromAOneCellSeed

universe u

open RET.Convergence.GPNStrongReturnFlow (GenC)
open RET.Convergence.SevenCouplingTower (TowerLevel)
open RET.Convergence.GPNStrongIntegerBase (degree)
open RET.Convergence.TheReturnClosesTheIsometricRegister
  (isoCoord isoCoord_eq_degree_mul_pitch range_isoCoord_eq_lattice)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (spiralRead spiralRead_eq_one_iff pitch pitch_pos)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (scaleAddress scaleAddress_pos scaleAddress_injective systole systole_pos)
open RET.Neuro.PairedSpiralTension (Pair tension Welded welded_iff_deck mirror_at_half_deck)
open RET.Philosophy.PriorityFromInitiality (Source Sink initialMap_unique)

/-! ## §1 — descent from a seed -/

/-- The number of `fwd`/`ret` steps in a term: `0` at `irc` and at every `raw a`, one more per
`fwd` or `ret`. -/
def steps {α : Type u} : GenC α → ℕ
  | .irc     => 0
  | .raw _   => 0
  | .fwd _ x => steps x + 1
  | .ret _ x => steps x + 1

/-- **F — the terms of zero steps are exactly the seeds `irc` and `raw a`.** -/
theorem steps_eq_zero_iff {α : Type u} (g : GenC α) :
    steps g = 0 ↔ g = .irc ∨ ∃ a, g = .raw a := by
  cases g with
  | irc => simp [steps]
  | raw a => simp [steps]
  | fwd L x => simp [steps]
  | ret L x => simp [steps]

/-- **F — a term of `n + 1` steps is one `fwd` or `ret` on a term of `n` steps.** -/
theorem steps_succ_iff {α : Type u} (g : GenC α) (n : ℕ) :
    steps g = n + 1 ↔
      ∃ (L : TowerLevel) (x : GenC α), steps x = n ∧ (g = .fwd L x ∨ g = .ret L x) := by
  cases g with
  | irc => simp [steps]
  | raw a => simp [steps]
  | fwd L x =>
    simp only [steps, Nat.add_right_cancel_iff]
    constructor
    · intro h; exact ⟨L, x, h, Or.inl rfl⟩
    · rintro ⟨L', x', h, h' | h'⟩
      · cases h'; exact h
      · cases h'
  | ret L x =>
    simp only [steps, Nat.add_right_cancel_iff]
    constructor
    · intro h; exact ⟨L, x, h, Or.inr rfl⟩
    · rintro ⟨L', x', h, h' | h'⟩
      · cases h'
      · cases h'; exact h

/-- **F — the degree is bounded by the steps.** -/
theorem abs_degree_le_steps {α : Type u} (g : GenC α) : |degree g| ≤ (steps g : ℤ) := by
  induction g with
  | irc => simp [degree, steps]
  | raw a => simp [degree, steps]
  | fwd L x ih =>
    simp only [degree, steps]; push_cast
    calc |degree x + 1| ≤ |degree x| + |1| := abs_add_le _ _
      _ ≤ (steps x : ℤ) + 1 := by simp; exact ih
  | ret L x ih =>
    simp only [degree, steps]; push_cast
    calc |degree x - 1| ≤ |degree x| + |1| := abs_sub _ _
      _ ≤ (steps x : ℤ) + 1 := by simp; exact ih

/-- **F — EVERY TERM DESCENDS FROM A SEED.** The terms of zero steps are exactly `irc` and the `raw a`,
and a term's degree is at most its number of steps in modulus. -/
theorem every_term_descends_from_a_seed {α : Type u} (g : GenC α) :
    (steps g = 0 ↔ g = .irc ∨ ∃ a, g = .raw a) ∧ |degree g| ≤ (steps g : ℤ) :=
  ⟨steps_eq_zero_iff g, abs_degree_le_steps g⟩

/-- **F — the isometric coordinate is at most `steps · pitch` in modulus.** -/
theorem isoCoord_le_steps_mul_pitch {α : Type u} (g : GenC α) :
    |isoCoord g| ≤ (steps g : ℝ) * pitch := by
  rw [isoCoord_eq_degree_mul_pitch, abs_mul, abs_of_pos pitch_pos]
  have h : |(degree g : ℝ)| ≤ (steps g : ℝ) := by
    have := abs_degree_le_steps g
    exact_mod_cast this
  exact mul_le_mul_of_nonneg_right h pitch_pos.le

/-! ## §2 — the least quantum, and discreteness -/

private theorem one_le_abs_of_ne_zero {n : ℤ} (h : n ≠ 0) : (1 : ℝ) ≤ |(n : ℝ)| := by
  have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs h
  have : ((1 : ℤ) : ℝ) ≤ ((|n| : ℤ) : ℝ) := by exact_mod_cast h1
  simpa using this

/-- **F — GENERATION HAS A LEAST QUANTUM.** A nonzero isometric coordinate has modulus at least the
pitch. -/
theorem generation_has_a_least_quantum {α : Type u} (g : GenC α) (h : isoCoord g ≠ 0) :
    pitch ≤ |isoCoord g| := by
  rw [isoCoord_eq_degree_mul_pitch] at h ⊢
  have hd : degree g ≠ 0 := by
    intro hd; apply h; rw [hd]; simp
  rw [abs_mul, abs_of_pos pitch_pos]
  have := one_le_abs_of_ne_zero hd
  nlinarith [pitch_pos]

/-- **F — DISTINCT COORDINATES ARE AT LEAST ONE PITCH APART.** -/
theorem generated_displacements_are_separated {α : Type u} (g h : GenC α)
    (hne : isoCoord g ≠ isoCoord h) : pitch ≤ |isoCoord g - isoCoord h| := by
  rw [isoCoord_eq_degree_mul_pitch, isoCoord_eq_degree_mul_pitch] at hne ⊢
  have hd : degree g - degree h ≠ 0 := by
    intro hd; apply hne; rw [sub_eq_zero.mp hd]
  have hsub : (degree g : ℝ) * pitch - (degree h : ℝ) * pitch
      = ((degree g - degree h : ℤ) : ℝ) * pitch := by push_cast; ring
  rw [hsub, abs_mul, abs_of_pos pitch_pos]
  have := one_le_abs_of_ne_zero hd
  nlinarith [pitch_pos]

/-- **F — a subset of `ℝ` whose distinct points are at least `δ > 0` apart is discrete.** -/
theorem discreteTopology_of_separated {S : Set ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) : DiscreteTopology S := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro p
  rw [Metric.isOpen_singleton_iff]
  refine ⟨δ, hδ, fun q hq => ?_⟩
  by_contra hne
  have hsep := h q q.2 p p.2 (fun e => hne (Subtype.ext e))
  rw [Subtype.dist_eq, Real.dist_eq] at hq
  linarith

/-- **F — THE GENERATED DISPLACEMENTS ARE DISCRETE.** The set of isometric coordinates of the return
cascade is a discrete subspace of `ℝ`. -/
theorem generated_displacements_are_discrete {α : Type u} :
    DiscreteTopology (Set.range (isoCoord : GenC α → ℝ)) := by
  refine discreteTopology_of_separated pitch_pos ?_
  rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩ hne
  exact generated_displacements_are_separated g h hne

/-- **F — and that set is the lattice `pitch · ℤ`** (re-exported). -/
theorem generated_displacements_are_the_lattice {α : Type u} :
    Set.range (isoCoord : GenC α → ℝ) = (AddSubgroup.zmultiples pitch : Set ℝ) :=
  range_isoCoord_eq_lattice

/-- **F — AN ADDITIVE MAP OUT OF `ℤ` HAS SEPARATED VALUES.** Distinct values are at least `|f 1|`
apart. -/
theorem a_closing_step_has_discrete_image (f : ℤ →+ ℝ) :
    ∀ m n : ℤ, f m ≠ f n → |f 1| ≤ |f m - f n| := by
  intro m n hne
  have hf : ∀ k : ℤ, f k = (k : ℝ) * f 1 := by
    intro k
    have := map_zsmul f k 1
    simpa [zsmul_eq_mul] using this
  have hmn : m - n ≠ 0 := by
    intro h; apply hne; rw [sub_eq_zero.mp h]
  have hsub : f m - f n = ((m - n : ℤ) : ℝ) * f 1 := by rw [hf m, hf n]; push_cast; ring
  rw [hsub, abs_mul]
  have := one_le_abs_of_ne_zero hmn
  nlinarith [abs_nonneg (f 1)]

/-! ## §3 — the spiral reading's closures -/

/-- **F — one pitch on the imaginary axis is a closure.** -/
theorem one_pitch_closes : spiralRead ((pitch : ℂ) * Complex.I) = 1 :=
  (spiralRead_eq_one_iff _).mpr ⟨1, by push_cast; ring⟩

/-- **F — THE LEAST POSITIVE CLOSING DISPLACEMENT IS ONE PITCH.** -/
theorem the_least_closing_displacement_is_one_pitch (x : ℝ) (hx : 0 < x)
    (h : spiralRead ((x : ℂ) * Complex.I) = 1) : pitch ≤ x := by
  obtain ⟨n, hn⟩ := (spiralRead_eq_one_iff _).mp h
  have hxn : (x : ℂ) = (n : ℂ) * (pitch : ℂ) :=
    mul_right_cancel₀ Complex.I_ne_zero (by rw [hn]; ring)
  have hxr : x = (n : ℝ) * pitch := by exact_mod_cast hxn
  have hp := pitch_pos
  have hn0 : (0 : ℝ) < n := by
    by_contra hc
    have hc' : (n : ℝ) ≤ 0 := not_lt.mp hc
    nlinarith
  have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn0
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  nlinarith

/-- **F (re-exported) — a pair reads the unit exactly when its gap is on the deck.** -/
theorem the_unit_reading_is_the_deck (P : Pair) :
    Welded P ↔ ∃ n : ℤ, tension P = (n : ℂ) * ((pitch : ℂ) * Complex.I) :=
  welded_iff_deck P

/-- **F (re-exported) — the half-pitch reads `−1`.** -/
theorem the_half_step_reads_minus_one :
    spiralRead (((pitch / 2 : ℝ) : ℂ) * Complex.I) = -1 :=
  mirror_at_half_deck

/-- **F — so the half-pitch is not a closure.** -/
theorem the_half_step_does_not_close :
    spiralRead (((pitch / 2 : ℝ) : ℂ) * Complex.I) ≠ 1 := by
  rw [the_half_step_reads_minus_one]
  intro h
  have := congrArg Complex.re h
  norm_num at this

/-- **F — ON THE REAL AXIS THE READING RETURNS TO `1` ONLY AT `0`.** -/
theorem the_real_axis_has_no_closing_displacement (s : ℝ) :
    spiralRead (s : ℂ) = 1 ↔ s = 0 := by
  rw [spiralRead_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    have him := congrArg Complex.im hn
    simp [Complex.mul_re, Complex.mul_im] at hre him
    exact hre
  · rintro rfl
    exact ⟨0, by simp⟩

/-! ## §4 — the seed -/

/-- **F — THE SEED IS ONE CELL.** The maps from the arrow's source into its sink number one. -/
theorem the_seed_is_one_cell : Fintype.card (Source.{u} → Sink.{u}) = 1 := by
  haveI : Unique (Source.{u} → Sink.{u}) :=
    ⟨⟨fun e => e.elim⟩, fun f => (initialMap_unique Sink.{u}).elim _ _⟩
  exact Fintype.card_unique

/-- **F — the ruler reads `1` at `0`.** -/
theorem the_ruler_reads_one_at_zero : scaleAddress 0 = 1 := by
  unfold scaleAddress; simp

/-- **F — THE RULER SELF-RELATES ONLY AT ZERO.** `scaleAddress s · scaleAddress s = scaleAddress s`
exactly when `s = 0`. -/
theorem the_ruler_self_relates_only_at_zero (s : ℝ) :
    scaleAddress s * scaleAddress s = scaleAddress s ↔ s = 0 := by
  have hpos := scaleAddress_pos s
  constructor
  · intro h
    have hz : scaleAddress s * (scaleAddress s - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hz with h0 | h1
    · exact absurd h0 hpos.ne'
    · have h1' : scaleAddress s = scaleAddress 0 := by
        rw [the_ruler_reads_one_at_zero]; linarith
      exact scaleAddress_injective h1'
  · rintro rfl
    rw [the_ruler_reads_one_at_zero, mul_one]

/-- **F — the seed is one cell at the ruler's self-related unit.** -/
theorem the_seed_is_one_cell_at_the_self_related_unit :
    Fintype.card (Source.{u} → Sink.{u}) = 1 ∧ scaleAddress 0 = 1 ∧
    (∀ s : ℝ, scaleAddress s * scaleAddress s = scaleAddress s ↔ s = 0) :=
  ⟨the_seed_is_one_cell, the_ruler_reads_one_at_zero, the_ruler_self_relates_only_at_zero⟩

/-- **F — THE LEAST NONTRIVIAL DEGREE.** The sink's degree plus the least step is `2`; a carrier
with a non-identity self-map has at least two elements; and a carrier admits one exactly when it is
neither end of the arrow. -/
theorem the_seed_is_the_least_nontrivial_degree :
    Fintype.card Sink.{u} + 1 = 2 ∧
    (∀ (α : Type) [Fintype α] (f : α → α), f ≠ id → 2 ≤ Fintype.card α) ∧
    (∀ (α : Type u) [Fintype α], (∃ f : α → α, f ≠ id) ↔
      ¬ RET.Philosophy.MinimalityIsTheArrowsTwoEnds.IsAnEnd α) :=
  ⟨RET.Philosophy.MinimalityIsTheArrowsTwoEnds.two_is_the_sink_plus_the_step,
   fun α _ f hf => RET.Philosophy.Move5MinimalBinary.move5_lower_bound α f hf,
   fun α _ => RET.Philosophy.MinimalityIsTheArrowsTwoEnds.nontrivial_self_relation_iff_not_an_end α⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — generation is discrete from a one-cell seed.**

(i) The terms of zero steps are exactly `irc` and the `raw a`; every term's degree is at most its
steps in modulus, and its isometric coordinate at most `steps · pitch`.
(ii) A nonzero isometric coordinate has modulus at least the pitch; distinct coordinates are at least
one pitch apart; the set of coordinates is discrete and equals `pitch · ℤ`.
(iii) Any additive map out of `ℤ` has values at least `|f 1|` apart when distinct.
(iv) On the imaginary axis the least positive closure is one pitch, which closes; the half-pitch
reads `−1`; on the real axis only `0` closes.
(v) The seed's carrier `Source → Sink` is one cell; the ruler reads `1` at `0` and self-relates only
there; the sink's degree plus the least step is `2`, the least size of a carrier with a non-identity
self-map. -/
theorem generation_is_discrete_from_a_one_cell_seed :
    (∀ g : GenC Empty, (steps g = 0 ↔ g = .irc ∨ ∃ a, g = .raw a) ∧
      |degree g| ≤ (steps g : ℤ) ∧ |isoCoord g| ≤ (steps g : ℝ) * pitch) ∧
    (∀ g : GenC Empty, isoCoord g ≠ 0 → pitch ≤ |isoCoord g|) ∧
    (∀ g h : GenC Empty, isoCoord g ≠ isoCoord h → pitch ≤ |isoCoord g - isoCoord h|) ∧
    DiscreteTopology (Set.range (isoCoord : GenC Empty → ℝ)) ∧
    Set.range (isoCoord : GenC Empty → ℝ) = (AddSubgroup.zmultiples pitch : Set ℝ) ∧
    (∀ (f : ℤ →+ ℝ) (m n : ℤ), f m ≠ f n → |f 1| ≤ |f m - f n|) ∧
    (spiralRead ((pitch : ℂ) * Complex.I) = 1 ∧
      ∀ x : ℝ, 0 < x → spiralRead ((x : ℂ) * Complex.I) = 1 → pitch ≤ x) ∧
    spiralRead (((pitch / 2 : ℝ) : ℂ) * Complex.I) = -1 ∧
    (∀ s : ℝ, spiralRead (s : ℂ) = 1 ↔ s = 0) ∧
    (Fintype.card (Source.{u} → Sink.{u}) = 1 ∧ scaleAddress 0 = 1 ∧
      ∀ s : ℝ, scaleAddress s * scaleAddress s = scaleAddress s ↔ s = 0) ∧
    (Fintype.card Sink.{u} + 1 = 2 ∧
      ∀ (α : Type) [Fintype α] (f : α → α), f ≠ id → 2 ≤ Fintype.card α) :=
  ⟨fun g => ⟨steps_eq_zero_iff g, abs_degree_le_steps g, isoCoord_le_steps_mul_pitch g⟩,
   generation_has_a_least_quantum,
   generated_displacements_are_separated,
   generated_displacements_are_discrete,
   range_isoCoord_eq_lattice,
   a_closing_step_has_discrete_image,
   ⟨one_pitch_closes, the_least_closing_displacement_is_one_pitch⟩,
   the_half_step_reads_minus_one,
   the_real_axis_has_no_closing_displacement,
   the_seed_is_one_cell_at_the_self_related_unit,
   ⟨the_seed_is_the_least_nontrivial_degree.{u}.1,
    the_seed_is_the_least_nontrivial_degree.{u}.2.1⟩⟩

/-! ## Axiom footprint -/

#print axioms steps_eq_zero_iff
#print axioms steps_succ_iff
#print axioms abs_degree_le_steps
#print axioms every_term_descends_from_a_seed
#print axioms isoCoord_le_steps_mul_pitch
#print axioms generation_has_a_least_quantum
#print axioms generated_displacements_are_separated
#print axioms discreteTopology_of_separated
#print axioms generated_displacements_are_discrete
#print axioms generated_displacements_are_the_lattice
#print axioms a_closing_step_has_discrete_image
#print axioms one_pitch_closes
#print axioms the_least_closing_displacement_is_one_pitch
#print axioms the_unit_reading_is_the_deck
#print axioms the_half_step_reads_minus_one
#print axioms the_half_step_does_not_close
#print axioms the_real_axis_has_no_closing_displacement
#print axioms the_seed_is_one_cell
#print axioms the_ruler_reads_one_at_zero
#print axioms the_ruler_self_relates_only_at_zero
#print axioms the_seed_is_one_cell_at_the_self_related_unit
#print axioms the_seed_is_the_least_nontrivial_degree
#print axioms generation_is_discrete_from_a_one_cell_seed

end RET.Convergence.GenerationIsDiscreteFromAOneCellSeed
