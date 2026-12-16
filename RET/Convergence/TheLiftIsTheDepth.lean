/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheLiftIsTheDepth — the depth lifts the phase from the phase circle to the line with whole
  part the number of returns taken, and is the only map `ℕ → ℝ` that does; after `m`
  passages, `depth` times `pitch` on the spiral's isometric axis is `deckHom m`;
  `spiralRead ((t · c) · i) = 1` exactly when `t` is `0` on the phase circle holds for `c = pitch`
  and `c = −pitch` and no other `c`; within one passage the spiral closes first at its end; on
  `[0, depth 1 · pitch]` the radial part of the spiral's isometric reading is antitone; `legStep` is
  `depth 1` plus `depth 1 · pitch · i`; and a cascade term's winding at degree `n ≥ 0` is
  `depth (2n) · pitch · i`

## §1 — the lift is the depth

The whole part of `depth k` is `returnsTaken k`, the number of return legs among the first `k`
legs (`depth_floor_eq_returnsTaken`, from
`ThePassageCountIsTheReturnCount.the_passage_count_is_the_return_count` with
`carried 1 d = ⌊d / 1⌋`). The image of `depth k` on the phase circle is `phase k`
(`TheLandingsAreThePassageCount.phase_is_the_depth_on_the_circle`). Any `L : ℕ → ℝ` whose image on
the phase circle is `phase k` and whose whole part is `returnsTaken k`, at every `k`, is `depth`
(`the_lift_is_the_depth`). That half holds of any two reals with one image on the phase circle and
one whole part: their residues at modulus `1` lie in `[0, 1)` and have that one image
(`TheLandingsAreThePassageCount.the_circle_reads_the_residue`), so they are equal; their carried
digits are their whole parts, so they are equal; and the carry is injective
(`WeldIsCarryNotErasure.carry_injective` at modulus `1`). What is specific to `depth` is the first
half: its image on the phase circle is `phase k` and its whole part is `returnsTaken k`.

## §2 — one passage advances one pitch, on the deck

`depth (2m) · pitch · i = deckHom m` (`the_passages_cover_position_is_the_deck`, from
`ThePassageCountIsTheReturnCount.depth_even`), and from `m` passages to `m + 1` it advances by
`pitch · i` (`one_passage_advances_one_pitch`).

## §3 — the conversion, the first closure, and the direction clause

`spiralRead ((t · pitch) · i) = 1` exactly when `t` is `0` on the phase circle
(`the_spiral_closes_exactly_where_the_circle_does`, from
`BridgeCompositionIsProduct.spiralRead_eq_one_iff`). A real `c` satisfies the same equivalence for
every `t` exactly when `c = pitch` or `c = −pitch` (`the_conversion_is_forced_up_to_orientation`):
`t = 1` gives `c = n · pitch`; `t = ½` excludes `n = 0`; `t = 1 / n` gives `1 / n` an integer, so
`n = ±1`.

So `spiralRead ((depth k · pitch) · i) = 1` exactly when `k` is even
(`the_cover_position_closes_exactly_after_whole_passages`, with
`TheLandingsAreThePassageCount.phase_eq_zero_iff`); no `t` with `0 < t < depth 2` has
`spiralRead ((t · pitch) · i) = 1` (`within_one_passage_the_spiral_closes_first_at_its_end`); and on
`[0, depth 1 · pitch]` the map `θ ↦ (spiralRead (θ · i)).re` is antitone
(`over_the_forward_leg_the_reading_keeps_its_direction`, from `depth 1 · pitch = pitch / 2` and
`TheSpiralReadingIsForced.the_winding_is_a_winding_reading` at `pitch`, through
`the_winding_at_the_pitch_is_the_spiral`).

## §4 — the first leg, one passage, and the cascade's winding

`TheArrowsEndsForceTheReflection.legStep` is `depth 1 + (depth 1 · pitch) · i`
(`legStep_is_the_first_legs_position`), and two of it are `depth 2 + (depth 2 · pitch) · i`
(`two_legs_are_one_passages_position`, through
`TheArrowsEndsForceTheReflection.two_legs_are_one_closure`). `deckHom 1` is `depth 2 · pitch · i`
(`deckHom_one_is_one_passages_cover_position`). A cascade term `g` with `degree g = n`, `n : ℕ`, has
`TheDeckIsTheDegreeSpectrum.winding g = depth (2n) · pitch · i`
(`the_winding_is_the_cover_position`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheLandingsAreThePassageCount
import RET.Convergence.TheSpiralReadingIsForced

namespace RET.Convergence.TheLiftIsTheDepth

open Complex
open RET.Convergence.RotationFlowEigenvalue (PhaseCircle)
open RET.Convergence.TheLandingsAreThePassageCount
  (phase phase_is_the_depth_on_the_circle phase_eq_zero_iff the_circle_reads_the_residue)
open RET.Convergence.ThePassageCountIsTheReturnCount
  (depth depth_eq depth_even returnsTaken the_passage_count_is_the_return_count)
open RET.Neuro.WeldIsCarryNotErasure (residue carried carry_injective)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (pitch pitch_pos spiralRead spiralRead_eq_one_iff spiralRead_zero deckHom)
open RET.Convergence.TheSpiralReadingIsForced
  (the_winding_is_a_winding_reading the_winding_at_the_pitch_is_the_spiral)
open RET.Convergence.PhaseCircleDoubleCoverSqrt (half_ne_zero)
open RET.Convergence.GPNStrongIntegerBase (degree)
open RET.Convergence.GPNStrongReturnFlow (GenC)
open RET.Convergence.TheDeckIsTheDegreeSpectrum (winding)
open RET.Convergence.TheArrowsEndsForceTheReflection (legStep two_legs_are_one_closure)

/-! ## §1 — the lift is the depth -/

/-- **F — the depth's whole part is the number of returns taken.** -/
theorem depth_floor_eq_returnsTaken (k : ℕ) : ⌊depth k⌋ = (returnsTaken k : ℤ) := by
  have h := the_passage_count_is_the_return_count k
  unfold carried at h
  rwa [div_one] at h

/-- **F — THE LIFT IS THE DEPTH.** The depth lifts the phase from the phase circle to the line,
with whole part the number of returns taken; and any `L : ℕ → ℝ` that lifts the phase with whole
part the number of returns taken is the depth. The second half is the carry's injectivity at
modulus `1` (`WeldIsCarryNotErasure.carry_injective`): the phase fixes the residue and the returns
taken fix the carried digit. -/
theorem the_lift_is_the_depth :
    (∀ k : ℕ, ((depth k : ℝ) : PhaseCircle) = phase k ∧ ⌊depth k⌋ = (returnsTaken k : ℤ)) ∧
    ∀ L : ℕ → ℝ, (∀ k, ((L k : ℝ) : PhaseCircle) = phase k) →
      (∀ k, ⌊L k⌋ = (returnsTaken k : ℤ)) → L = depth := by
  refine ⟨fun k => ⟨(phase_is_the_depth_on_the_circle k).symm, depth_floor_eq_returnsTaken k⟩, ?_⟩
  intro L hcirc hfloor
  funext k
  have hres_mem : ∀ x : ℝ, residue 1 x ∈ Set.Ico (0 : ℝ) (0 + 1) := fun x => by
    have h : residue 1 x = Int.fract x := by unfold residue Int.fract; rw [div_one, one_mul]
    rw [h, zero_add]; exact ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hres : residue 1 (L k) = residue 1 (depth k) := by
    refine (AddCircle.coe_eq_coe_iff_of_mem_Ico (hres_mem _) (hres_mem _)).mp ?_
    rw [the_circle_reads_the_residue, the_circle_reads_the_residue, hcirc k,
      phase_is_the_depth_on_the_circle]
  have hcar : carried 1 (L k) = carried 1 (depth k) := by
    unfold carried; rw [div_one, div_one, hfloor k, depth_floor_eq_returnsTaken k]
  exact carry_injective 1 (Prod.ext hres hcar)

/-! ## §2 — one passage advances one pitch, on the deck -/

/-- **F — the cover position after `m` passages, read on the spiral's isometric axis, is
`deckHom m`.** -/
theorem the_passages_cover_position_is_the_deck (m : ℕ) :
    ((depth (2 * m) * pitch : ℝ) : ℂ) * I = deckHom m := by
  rw [depth_even]; simp [deckHom]; ring

/-- **F — one passage advances the cover position by `pitch · i`.** -/
theorem one_passage_advances_one_pitch (m : ℕ) :
    ((depth (2 * (m + 1)) * pitch : ℝ) : ℂ) * I - ((depth (2 * m) * pitch : ℝ) : ℂ) * I =
      (pitch : ℂ) * I := by
  rw [the_passages_cover_position_is_the_deck, the_passages_cover_position_is_the_deck]
  simp [deckHom]; ring

/-! ## §3 — the conversion, the first closure, and the direction clause -/

/-- **F — the spiral's isometric axis closes exactly where the phase circle does**:
`spiralRead ((t · pitch) · i) = 1` exactly when `t` is `0` on the phase circle. -/
theorem the_spiral_closes_exactly_where_the_circle_does (t : ℝ) :
    spiralRead (((t * pitch : ℝ) : ℂ) * I) = 1 ↔ (t : PhaseCircle) = 0 := by
  rw [spiralRead_eq_one_iff, AddCircle.coe_eq_zero_iff]
  have hp : pitch ≠ 0 := pitch_pos.ne'
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have him := congrArg Complex.im hn
    simp at him
    rcases him with h | h
    · rw [h]; simp
    · exact absurd h hp
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    simp at hn
    rw [← hn]; push_cast; ring

/-- **F — THE CONVERSION IS FORCED, UP TO ORIENTATION**: a real `c` under which the spiral's
isometric axis closes exactly where the phase circle does is `pitch` or `−pitch`. -/
theorem the_conversion_is_forced_up_to_orientation (c : ℝ) :
    (∀ t : ℝ, spiralRead (((t * c : ℝ) : ℂ) * I) = 1 ↔ (t : PhaseCircle) = 0) ↔
      c = pitch ∨ c = -pitch := by
  have hp : pitch ≠ 0 := pitch_pos.ne'
  constructor
  · intro hc
    obtain ⟨n, hn⟩ := (spiralRead_eq_one_iff _).mp ((hc 1).mpr (by simp))
    have hcn : c = n * pitch := by
      have him := congrArg Complex.im hn
      simp at him
      linarith
    have hn0 : n ≠ 0 := by
      rintro rfl
      have h := (hc (1 / 2)).mp (by rw [hcn]; simpa using spiralRead_zero)
      exact half_ne_zero h
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
    have hstep : spiralRead ((((1 / (n : ℝ)) * c : ℝ) : ℂ) * I) = 1 := by
      rw [hcn, show 1 / (n : ℝ) * (n * pitch) = pitch by field_simp]
      exact (spiralRead_eq_one_iff _).mpr ⟨1, by simp⟩
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp ((hc _).mp hstep)
    simp only [zsmul_eq_mul, mul_one] at hm
    have hmn : m * n = 1 := by
      have : (m : ℝ) * n = 1 := by rw [hm]; field_simp
      exact_mod_cast this
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hmn with ⟨-, h⟩ | ⟨-, h⟩
    · left; rw [hcn, h]; simp
    · right; rw [hcn, h]; simp
  · rintro (rfl | rfl) t
    · exact the_spiral_closes_exactly_where_the_circle_does t
    · rw [show t * -pitch = (-t) * pitch by ring, the_spiral_closes_exactly_where_the_circle_does,
        AddCircle.coe_neg, neg_eq_zero]

/-- **F — the cover position after `k` legs closes the spiral exactly at an even `k`.** -/
theorem the_cover_position_closes_exactly_after_whole_passages (k : ℕ) :
    spiralRead (((depth k * pitch : ℝ) : ℂ) * I) = 1 ↔ Even k := by
  rw [the_spiral_closes_exactly_where_the_circle_does, ← phase_is_the_depth_on_the_circle,
    phase_eq_zero_iff]

/-- **F — WITHIN ONE PASSAGE NO POINT BEFORE ITS END CLOSES THE SPIRAL**: no `t` with
`0 < t < depth 2` has `spiralRead ((t · pitch) · i) = 1`. At `depth 2` itself the spiral closes
(`the_cover_position_closes_exactly_after_whole_passages` at `k = 2`). -/
theorem within_one_passage_the_spiral_closes_first_at_its_end (t : ℝ) (h0 : 0 < t)
    (h1 : t < depth 2) : spiralRead (((t * pitch : ℝ) : ℂ) * I) ≠ 1 := by
  rw [show depth 2 = 1 by rw [depth_eq]; norm_num] at h1
  intro h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp
    ((the_spiral_closes_exactly_where_the_circle_does t).mp h)
  simp only [zsmul_eq_mul, mul_one] at hn
  have h0' : (0 : ℝ) < n := by linarith
  have h1' : (n : ℝ) < 1 := by linarith
  have : (0 : ℤ) < n := by exact_mod_cast h0'
  have : n < (1 : ℤ) := by exact_mod_cast h1'
  omega

/-- **F — OVER THE FIRST LEG THE RADIAL PART NEVER TURNS BACK**: on `[0, depth 1 · pitch]`, the
span of the first leg (`legAt 0`, the forward leg), the radial part of the spiral's isometric
reading is antitone. The proof rewrites `depth 1 · pitch` as `pitch / 2` and uses the winding
reading at `pitch`. -/
theorem over_the_forward_leg_the_reading_keeps_its_direction :
    AntitoneOn (fun θ : ℝ => (spiralRead ((θ : ℂ) * I)).re) (Set.Icc 0 (depth 1 * pitch)) := by
  rw [show depth 1 * pitch = pitch / 2 by rw [depth_eq]; ring]
  intro a ha b hb hab
  simp only [← the_winding_at_the_pitch_is_the_spiral]
  exact (the_winding_is_a_winding_reading pitch_pos).the_leg_carries_the_direction ha hb hab

/-! ## §4 — the first leg, one passage, and the cascade's winding -/

/-- **F — `legStep` is the first leg's position in the closure coordinate**: its real part is the
depth after one leg and its imaginary part is the cover position after one leg,
`depth 1 · pitch`. -/
theorem legStep_is_the_first_legs_position :
    legStep = ((depth 1 : ℝ) : ℂ) + ((depth 1 * pitch : ℝ) : ℂ) * I := by
  unfold legStep
  rw [depth_eq]; push_cast; ring

/-- **F — two legs are one passage's position**: `depth 2` and `depth 2 · pitch`. -/
theorem two_legs_are_one_passages_position :
    legStep + legStep = ((depth 2 : ℝ) : ℂ) + ((depth 2 * pitch : ℝ) : ℂ) * I := by
  rw [two_legs_are_one_closure, depth_eq]; push_cast; ring

/-- **F — `deckHom 1` is the cover position after one passage.** -/
theorem deckHom_one_is_one_passages_cover_position :
    deckHom 1 = ((depth 2 * pitch : ℝ) : ℂ) * I := by
  have h := the_passages_cover_position_is_the_deck 1
  simpa using h.symm

/-- **F — the winding of a cascade term of degree `n ≥ 0` is the cover position after `n`
passages.** -/
theorem the_winding_is_the_cover_position {α : Type} (g : GenC α) (n : ℕ)
    (h : degree g = n) : winding g = ((depth (2 * n) * pitch : ℝ) : ℂ) * I := by
  rw [the_passages_cover_position_is_the_deck]; unfold winding; rw [h]

/-! ## §5 — capstone -/

/-- **F (capstone) — the lift is the depth.**
(i) The depth's image on the phase circle is `phase k` and its whole part is `returnsTaken k`; any
`L : ℕ → ℝ` with both properties at every `k` is `depth`.
(ii) `depth (2m) · pitch · i = deckHom m`, and from `m` passages to `m + 1` it advances by
`pitch · i`.
(iii) `spiralRead ((t · c) · i) = 1 ↔ (t : PhaseCircle) = 0` for every `t` exactly when
`c = pitch` or `c = −pitch`.
(iv) `spiralRead ((depth k · pitch) · i) = 1` exactly when `k` is even; no `t` with
`0 < t < depth 2` has `spiralRead ((t · pitch) · i) = 1`; and on `[0, depth 1 · pitch]` the radial
part of `θ ↦ spiralRead (θ · i)` is antitone.
(v) `legStep = depth 1 + (depth 1 · pitch) · i`; `deckHom 1 = depth 2 · pitch · i`; and a cascade
term of degree `n : ℕ` has winding `depth (2n) · pitch · i`. -/
theorem the_lift_is_the_depth_capstone {α : Type} :
    ((∀ k : ℕ, ((depth k : ℝ) : PhaseCircle) = phase k ∧ ⌊depth k⌋ = (returnsTaken k : ℤ)) ∧
      ∀ L : ℕ → ℝ, (∀ k, ((L k : ℝ) : PhaseCircle) = phase k) →
        (∀ k, ⌊L k⌋ = (returnsTaken k : ℤ)) → L = depth) ∧
    (∀ m : ℕ, ((depth (2 * m) * pitch : ℝ) : ℂ) * I = deckHom m) ∧
    (∀ m : ℕ, ((depth (2 * (m + 1)) * pitch : ℝ) : ℂ) * I -
      ((depth (2 * m) * pitch : ℝ) : ℂ) * I = (pitch : ℂ) * I) ∧
    (∀ c : ℝ, (∀ t : ℝ, spiralRead (((t * c : ℝ) : ℂ) * I) = 1 ↔ (t : PhaseCircle) = 0) ↔
      c = pitch ∨ c = -pitch) ∧
    (∀ k : ℕ, spiralRead (((depth k * pitch : ℝ) : ℂ) * I) = 1 ↔ Even k) ∧
    (∀ t : ℝ, 0 < t → t < depth 2 → spiralRead (((t * pitch : ℝ) : ℂ) * I) ≠ 1) ∧
    AntitoneOn (fun θ : ℝ => (spiralRead ((θ : ℂ) * I)).re) (Set.Icc 0 (depth 1 * pitch)) ∧
    legStep = ((depth 1 : ℝ) : ℂ) + ((depth 1 * pitch : ℝ) : ℂ) * I ∧
    deckHom 1 = ((depth 2 * pitch : ℝ) : ℂ) * I ∧
    (∀ (g : GenC α) (n : ℕ), degree g = n → winding g = ((depth (2 * n) * pitch : ℝ) : ℂ) * I) :=
  ⟨the_lift_is_the_depth, the_passages_cover_position_is_the_deck, one_passage_advances_one_pitch,
   the_conversion_is_forced_up_to_orientation,
   the_cover_position_closes_exactly_after_whole_passages,
   within_one_passage_the_spiral_closes_first_at_its_end,
   over_the_forward_leg_the_reading_keeps_its_direction, legStep_is_the_first_legs_position,
   deckHom_one_is_one_passages_cover_position, the_winding_is_the_cover_position⟩

/-! ## Axiom footprint -/

#print axioms depth_floor_eq_returnsTaken
#print axioms the_lift_is_the_depth
#print axioms the_passages_cover_position_is_the_deck
#print axioms one_passage_advances_one_pitch
#print axioms the_spiral_closes_exactly_where_the_circle_does
#print axioms the_conversion_is_forced_up_to_orientation
#print axioms the_cover_position_closes_exactly_after_whole_passages
#print axioms within_one_passage_the_spiral_closes_first_at_its_end
#print axioms over_the_forward_leg_the_reading_keeps_its_direction
#print axioms legStep_is_the_first_legs_position
#print axioms two_legs_are_one_passages_position
#print axioms deckHom_one_is_one_passages_cover_position
#print axioms the_winding_is_the_cover_position
#print axioms the_lift_is_the_depth_capstone

end RET.Convergence.TheLiftIsTheDepth
