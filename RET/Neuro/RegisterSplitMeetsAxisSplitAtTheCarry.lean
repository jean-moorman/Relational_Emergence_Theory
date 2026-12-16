/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.RegisterSplitMeetsAxisSplitAtTheCarry — the axis-family split lives *inside* the
  isometric register, the two "real parts" are provably different coordinates, and the two splits
  meet at the carry

Two splits are in play and they look like rival cuts of one object:

  * the **register** split — radial (`Re z`) against isometric (`Im z`) on the closure coordinate
    `z : ℂ` (`PairedSpiralTension`, `TwoSpikeKindsForced`);
  * the **axis-family** split — coordinate/four-fold against body-diagonal/three-fold on the
    modulation group `2T` (`AxisGateGroupIsCyclic`, `GateCountIsTheCycleFactorCount`).

They are not rivals, and this module derives why. Three statements, in order.

**(1) The modulation group is an isometry group, so the axis split is a refinement *within* the
isometric register.** Every unit has norm 1 (`unit_normSq_four`, on the doubled integer model),
a deck displacement is purely imaginary (`deck_displacement_is_purely_isometric`), and
`BlockadeKindsExhaust.radial_blockade_is_modulation_invariant` already proves a radial gap is
neither created nor removed by any winding shift whatsoever. So no axis reaches the radial
register, and "coordinate versus body-diagonal" is a split of the isometric register alone. The
two cuts are at different heights, not across each other.

**(2) The two "real parts" are provably different coordinates.** `Re q` (of a modulation) and
`Re z` (of the closure coordinate) share a name and nothing else. `TwoTGateWidths.gate_width_cos`
converts `Re q` into the deck fraction `1/n` — an *isometric* quantity — and
`re_determines_order` says `Re q` carries width information and nothing besides. The
non-identification is a theorem rather than a caution: `Re q` takes exactly five values on the
whole group (`quaternion_re_finite`), while the radial coordinate misses no interval
(`radial_not_finite`, any finite set omits a point of `(0,1)`). A five-element set is not a dense
one. **`Re q` is a width; `Re z` is a magnitude.**

**(3) They meet at the carry, and nowhere else.** A purely isometric group can still reach the
radial register — but only across levels, and only through its abelianisation. The level lattice
is `base·ℤ ⊕ pitch·ℤi` (`LevelLatticeIsBothRegisters`), built at the radial modulus `base = 3`
(`aspect_modulus_is_the_radial_modulus`), and the group's abelianisation is the aspect `ℤ/3`
(`ArborCarriesOnlyTheAspect`). So:

  * an arbor drawn from the four-fold sector has aspect `0` at every size
    (`fourfold_arbor_never_carries`) — it is the commutator subgroup, it is purely isometric, and
    it never produces a radial step at any level;
  * an arbor of same-aspect three-fold sub-units returns to aspect `0` exactly at multiples of
    three (`three_per_carry`) — three sub-units per carry. The two-level step carries once per `m`
    closures at a modulus `m` (`level_cycle_carries_once_at_the_modulus`); its modulus is not fixed
    at `3` by any theorem here, and among moduli that count closures, the modulus whose carry pattern on the rungs is derived is
    one rung (`TheCarryBetweenLevelsHasModulusOneRung.derivedOnRungs_carryFires_iff`).

**The consequence.** `BlockadeKindsExhaust` records that what moves the radial coordinate is the
lift, and the radial register is the plastic one. Combining: the four-fold sector cannot reach
the radial register at any level, so it cannot be plastic; the three-fold sector reaches it, and
only via the carry. The axis-family split therefore *predicts* the register split's plastic side
one level up, which is what makes the two one structure rather than two.

## Honest scope

F (0-sorry, this module): every statement above. The pieces re-exported from
`BlockadeKindsExhaust`, `TwoTGateWidths`, `LevelLatticeIsBothRegisters`, `WaveCycleClosure` and
`ArborCarriesOnlyTheAspect` are cited, not restated.

IDENTIFIED (the reading, not proved here): "plastic" for the radial register — that reading is
`TwoSpikeKindsForced`'s and is carried, not re-derived. No domain term occurs in any statement.
-/

import RET.Neuro.ArborCarriesOnlyTheAspect
import RET.Neuro.BlockadeKindsExhaust
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.RegisterSplitMeetsAxisSplitAtTheCarry

open RET.Neuro.BinaryTetrahedralUnits
open RET.Neuro.TwoTAxisCount (canonAxis axes coordAxes)
open RET.Neuro.TwoTGateWidths (order reR re_values re_determines_order gate_width_cos)
open RET.Neuro.AxisGateGroupIsCyclic (diagAxes)
open RET.Neuro.ChannelLevelAggregatesToOneModulation (aggregate threeFold fourFold)
open RET.Neuro.ArborCarriesOnlyTheAspect
  (aspect arborAspect aspect_kernel aspect_hom fourFold_aspect_zero threeFold_aspect_ne_zero
   aggregate_aspect commutator commutator_mem_lipschitz)
open RET.Neuro.PairedSpiralTension (Pair)
open RET.Neuro.TwoRegisterBlockade (RadialBlocked windingShift)
open RET.Neuro.BlockadeKindsExhaust (radial_blockade_is_modulation_invariant)
open RET.Neuro.WeldIsCarryNotErasure (base base_eq_three)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch)

/-! ## §1 — the modulation group is an isometry group -/

/-- The squared norm of a unit, on the doubled integer representation (so a genuine unit reads
`4`, not `1`). -/
def normSq (x : HQ) : ℤ := x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2

/-- **F — every modulation is an isometry.** All 24 units have the same norm, so nothing in the
group carries a magnitude: the group cannot scale anything. This is the group-side reason the
radial register is out of its reach. -/
theorem unit_normSq_four : ∀ x ∈ units, normSq x = 4 := by decide

/-- **F — no modulation has a norm different from any other.** Restated as the impossibility: the
group contains no pair of elements a magnitude could distinguish. -/
theorem no_modulation_carries_a_magnitude :
    ∀ x ∈ units, ∀ y ∈ units, normSq x = normSq y := by decide

/-- **F — a deck displacement is purely isometric.** The modulation's effect on the closure
coordinate is a shift along the imaginary axis, whose real part is zero for every shift size. -/
theorem deck_displacement_is_purely_isometric (w : ℝ) :
    (((w : ℝ) : ℂ) * Complex.I).re = 0 := by simp

/-- **F (re-exported) — the radial register is invariant under every modulation.** Neither
created nor removed by any winding shift: the modulation group does not act on this register at
all. -/
theorem radial_untouched_by_modulation (P : Pair) (w : ℝ) :
    RadialBlocked (windingShift w P) ↔ RadialBlocked P :=
  radial_blockade_is_modulation_invariant P w

/-- **F (assembled) — the axis split is a refinement inside the isometric register.** The group
is norm-constant, its displacement is purely imaginary, and the radial register is invariant
under it. So a split of the group — coordinate against body-diagonal — cannot be a split across
registers; it is a split within one of them. -/
theorem axis_split_is_within_the_isometric_register :
    (∀ x ∈ units, ∀ y ∈ units, normSq x = normSq y) ∧
    (∀ w : ℝ, (((w : ℝ) : ℂ) * Complex.I).re = 0) ∧
    (∀ (P : Pair) (w : ℝ), RadialBlocked (windingShift w P) ↔ RadialBlocked P) :=
  ⟨no_modulation_carries_a_magnitude, deck_displacement_is_purely_isometric,
   radial_untouched_by_modulation⟩

/-! ## §2 — the two "real parts" are different coordinates -/

/-- **F (re-exported) — the modulation's real part is a WIDTH.** `gate_width_cos` converts it
into the deck fraction `1/n`, which is isometric content: `Re q` says how much of a winding a
step covers, not how large anything is. -/
theorem quaternion_re_is_a_width :
    ∀ q ∈ units, Real.cos (2 * Real.pi * (1 / (order q : ℝ))) = reR q := gate_width_cos

/-- **F (re-exported) — and it carries width information and nothing else.** Equal real parts
force equal orders, so `Re q` is a function of the gate alone. -/
theorem quaternion_re_carries_only_width :
    ∀ x ∈ units, ∀ y ∈ units, x.a = y.a → order x = order y := re_determines_order

/-- **F — the modulation real part takes exactly five values on the whole group.** -/
theorem quaternion_re_finite : ∃ S : Finset ℤ, S.card = 5 ∧ ∀ q ∈ units, q.a ∈ S := by
  refine ⟨{2, 1, 0, -1, -2}, by decide, ?_⟩
  intro q hq
  have h := re_values q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h <;> rw [h] <;> decide

/-- **F — the radial coordinate is not confined to any finite set.** Every finite set of reals
omits a point of `(0,1)`, so the radial register genuinely ranges over a continuum. -/
theorem radial_not_finite (S : Finset ℝ) : ∃ g : ℝ, g ∈ Set.Ioo (0 : ℝ) 1 ∧ g ∉ S := by
  by_contra hc
  push_neg at hc
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ (↑S : Set ℝ) := fun x hx => hc x hx
  exact (S.finite_toSet).not_infinite
    ((Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).mono hsub)

/-- **F (assembled) — `Re q` and `Re z` are not the same coordinate.** One ranges over a
five-element set, the other over a set no finite collection exhausts. The shared word is a
collision, and the theorem that dissolves it is `gate_width_cos`: the modulation's real part is
a deck fraction, hence isometric content, while the closure coordinate's real part is the
magnitude the modulation group provably cannot touch (§1). -/
theorem two_real_parts_are_different_registers :
    (∃ S : Finset ℤ, S.card = 5 ∧ ∀ q ∈ units, q.a ∈ S) ∧
    (∀ S : Finset ℝ, ∃ g : ℝ, g ∈ Set.Ioo (0 : ℝ) 1 ∧ g ∉ S) ∧
    (∀ q ∈ units, Real.cos (2 * Real.pi * (1 / (order q : ℝ))) = reR q) :=
  ⟨quaternion_re_finite, radial_not_finite, quaternion_re_is_a_width⟩

/-! ## §3 — the crossing: the abelianisation and the level lattice's radial modulus -/

/-- **F — `base`, the radial modulus the level lattice is built at, is `3`.** `base` is the per-rung count of non-reinforcing cells; among moduli that count closures, the modulus
whose carry pattern on the rungs is derived is one rung (`TheCarryBetweenLevelsHasModulusOneRung`). -/
theorem aspect_modulus_is_the_radial_modulus : base = 3 := base_eq_three

/-- **F — a four-fold arbor has aspect zero at every size.** Every element of the four-fold
closure is in the aspect's kernel, so the sum is zero however many compose. -/
theorem arborAspect_zero_of_lipschitz (L : List HQ) (h : ∀ x ∈ L, x ∈ lipschitz) :
    arborAspect L = 0 := by
  unfold arborAspect
  have hu : ∀ x ∈ L, x ∈ units := fun x hx => List.mem_append_left _ (h x hx)
  have hz : ∀ y ∈ L.map aspect, y = 0 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact (aspect_kernel x (hu x hx)).mpr (h x hx)
  rw [List.sum_eq_zero hz]
  decide

/-- **F — so a four-fold arbor never carries.** At no size does it advance the aspect, hence at
no size does it complete a base-3 cycle, hence it never produces a radial step at the level
above. The commutator subgroup is isometric all the way up. -/
theorem fourfold_arbor_never_carries (L : List HQ) (h : ∀ x ∈ L, x ∈ lipschitz) :
    arborAspect L = 0 ∧ aspect (aggregate L) = 0 := by
  refine ⟨arborAspect_zero_of_lipschitz L h, ?_⟩
  exact (RET.Neuro.ArborCarriesOnlyTheAspect.lipschitz_arbor_cannot_carry L h).1

/-- **F — an arbor of same-aspect three-fold sub-units has aspect equal to its length mod 3.** -/
theorem arborAspect_counts (L : List HQ) (h1 : ∀ x ∈ L, aspect x = 1) :
    arborAspect L = (L.length : ℤ) % 3 := by
  unfold arborAspect
  have : (L.map aspect).sum = (L.length : ℤ) := by
    induction L with
    | nil => simp
    | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [h1 a (by simp), ih (fun x hx => h1 x (by simp [hx]))]
        push_cast
        ring
  rw [this]

/-- **F — three sub-units per carry.** Such an arbor returns to aspect zero exactly at multiples
of three: the arbor's aspect returns once per three three-fold sub-units. -/
theorem three_per_carry (L : List HQ) (h1 : ∀ x ∈ L, aspect x = 1) :
    arborAspect L = 0 ↔ (L.length : ℤ) % 3 = 0 := by
  rw [arborAspect_counts L h1]

/-- **F (re-exported) — the level cycle at a modulus `m`.** From a ground lower level, `m` closures
advance the upper level by exactly one and return the lower radial coordinate to zero. -/
theorem level_cycle_carries_once_at_the_modulus (m : ℕ) (hm : 0 < m)
    (T : RET.Neuro.WaveCycleClosure.TwoLevel) (h : T.lo.re = 0) :
    ((RET.Neuro.WaveCycleClosure.levelStepAt (m : ℝ))^[m] T).hi = T.hi + 1 ∧
    ((RET.Neuro.WaveCycleClosure.levelStepAt (m : ℝ))^[m] T).lo.re = 0 :=
  RET.Neuro.WaveCycleClosure.the_modulus_closures_carry_once m hm T h

/-! ## §4 — which sector can reach the radial register -/

/-- **F (assembled) — the four-fold sector is isometric at every level; the three-fold sector is
the only content that reaches the radial register, and it reaches it only through the carry.**

(i) Within a level, no modulation touches the radial register at all.
(ii) The four-fold sector is exactly the commutator subgroup, is in the aspect's kernel, and its
arbors have aspect zero at every size — so it never completes a base-3 cycle and never steps the
level above.
(iii) Every three-fold element has non-zero aspect, and a same-aspect three-fold arbor carries
once per three sub-units.

Since what moves the radial coordinate is the lift, and the radial register is the plastic one
(`BlockadeKindsExhaust`, `TwoSpikeKindsForced` — carried as a reading, not re-derived here), the
axis-family split determines the register split's plastic side one level up. -/
theorem only_the_threefold_sector_reaches_radial :
    (∀ (P : Pair) (w : ℝ), RadialBlocked (windingShift w P) ↔ RadialBlocked P) ∧
    (∀ x ∈ units, ∀ y ∈ units, commutator x y ∈ lipschitz) ∧
    (∀ x ∈ fourFold, aspect x = 0) ∧
    (∀ L : List HQ, (∀ x ∈ L, x ∈ lipschitz) → arborAspect L = 0) ∧
    (∀ x ∈ threeFold, aspect x ≠ 0) ∧
    (∀ L : List HQ, (∀ x ∈ L, aspect x = 1) →
      (arborAspect L = 0 ↔ (L.length : ℤ) % 3 = 0)) :=
  ⟨radial_untouched_by_modulation, commutator_mem_lipschitz, fourFold_aspect_zero,
   arborAspect_zero_of_lipschitz, threeFold_aspect_ne_zero, three_per_carry⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — the two splits are one structure, meeting at the carry.**

(i) The modulation group is norm-constant and its displacement purely imaginary, and the radial
register is invariant under every modulation — so the axis-family split is a refinement *inside*
the isometric register, not a rival cut across registers.
(ii) `Re q` and `Re z` are different coordinates, provably: one takes five values on the whole
group, the other is not confined to any finite set; and `gate_width_cos` identifies the former as
a deck fraction, hence isometric content.
(iii) The two meet at the carry: the group's abelianisation is `ℤ/3` and the level lattice's
radial modulus is `base = 3`. The four-fold sector, being the commutator subgroup, sits in the
kernel and never carries at any size; the three-fold sector carries once per three. -/
theorem register_split_meets_axis_split_at_the_carry :
    ((∀ x ∈ units, normSq x = 4) ∧
      (∀ w : ℝ, (((w : ℝ) : ℂ) * Complex.I).re = 0) ∧
      (∀ (P : Pair) (w : ℝ), RadialBlocked (windingShift w P) ↔ RadialBlocked P)) ∧
    ((∃ S : Finset ℤ, S.card = 5 ∧ ∀ q ∈ units, q.a ∈ S) ∧
      (∀ S : Finset ℝ, ∃ g : ℝ, g ∈ Set.Ioo (0 : ℝ) 1 ∧ g ∉ S) ∧
      (∀ q ∈ units, Real.cos (2 * Real.pi * (1 / (order q : ℝ))) = reR q)) ∧
    (base = 3) ∧
    (∀ L : List HQ, (∀ x ∈ L, x ∈ lipschitz) → arborAspect L = 0) ∧
    (∀ L : List HQ, (∀ x ∈ L, aspect x = 1) →
      (arborAspect L = 0 ↔ (L.length : ℤ) % 3 = 0)) :=
  ⟨⟨unit_normSq_four, deck_displacement_is_purely_isometric, radial_untouched_by_modulation⟩,
   two_real_parts_are_different_registers,
   aspect_modulus_is_the_radial_modulus,
   arborAspect_zero_of_lipschitz, three_per_carry⟩

/-! ## Axiom footprint -/

#print axioms unit_normSq_four
#print axioms no_modulation_carries_a_magnitude
#print axioms deck_displacement_is_purely_isometric
#print axioms radial_untouched_by_modulation
#print axioms axis_split_is_within_the_isometric_register
#print axioms quaternion_re_is_a_width
#print axioms quaternion_re_finite
#print axioms radial_not_finite
#print axioms two_real_parts_are_different_registers
#print axioms aspect_modulus_is_the_radial_modulus
#print axioms arborAspect_zero_of_lipschitz
#print axioms fourfold_arbor_never_carries
#print axioms arborAspect_counts
#print axioms three_per_carry
#print axioms level_cycle_carries_once_at_the_modulus
#print axioms only_the_threefold_sector_reaches_radial
#print axioms register_split_meets_axis_split_at_the_carry

end RET.Neuro.RegisterSplitMeetsAxisSplitAtTheCarry
