/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheGranularCouplingCarriesTheLegsOnTheirPositions — the ambient drives each of the three views; each
  view's position is its relating's depth-2 address, `D ↦ iH`, `S ↦ jH`, `B ↦ kH = iH · jH`, the ambient
  `↦ 1`; carried onto the positions of `D` and `S`, a passage's two legs compose with themselves into
  a pure ambient content, their cross-composition lands on the bridge's position and its two orders
  cancel; at the weld the carried legs square to `−2 (log φ)²`, each leg to `−(log φ)²`

## §1 — the views' positions

The ambient has a forward generator step into each of the three views
(`DirectedSkeletonAndTheBridgeCut.ambient_drives_every_view`). Each vertex carries a relating
(`TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.ends`), and the relating's two bits are a depth-2 address
(`TrinaryIsTheDepthTwoBitAddress.addrOf`). The ambient's address is `1`; the forward leg's view `D` is
at `iH`, the return leg's view `S` at `jH`, and the bridge `B` at `kH`, which is `iH · jH`
(`the_views_positions`).

## §2 — the carry onto the positions

`carry d b s` places the contents `d`, `b`, `s` along the positions of `D`, `B`, `S`, over the reals. It
identifies nothing: equal carries have equal contents (`carry_injective`). `carriedLegs p` carries a
passage split at depth `p`: the forward leg's radial reading `systole · p` at `D`, the return leg's
`systole · (1 − p)` at `S`, and `0` at `B`. It is the sum of the two legs carried alone
(`carriedLegs_split`).

## §3 — the self-composition

The carried legs composed with themselves are a pure ambient content, minus the sum of the two legs'
squares (`the_self_composition_is_the_sum_of_the_legs`). The forward leg composed with the return leg
lands on the bridge's position `kH`, with coefficient `systole² · p (1 − p)`
(`the_cross_composition_is_at_the_bridge`), and the return leg composed with the forward leg is its
negative (`the_cross_compositions_cancel`).

## §4 — at the weld

If reversing every cell is the ends' exchange on the ruler, the split is `½`
(`TheThreeLivesWithinTheRung.reversal_is_the_ends_exchange_iff_half`), and the carried legs square to
`−2 (log φ)²` (`the_carried_legs_at_the_weld`); each leg alone squares to `−(log φ)²`
(`each_leg_at_the_weld`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.ThePositionsAreTheAnticommutingUnits
import RET.Convergence.TheThreeLivesWithinTheRung
import RET.Neuro.DirectedSkeletonAndTheBridgeCut

namespace RET.Convergence.TheGranularCouplingCarriesTheLegsOnTheirPositions

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
open RET.Convergence.ThePositionsAreTheAnticommutingUnits
  (kH oneH pureQ pureQ_inj conj_CD conjR square_is_minus_the_norm)
open RET.Convergence.TrinaryIsTheDepthTwoBitAddress (addrOf)
open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds (ends Cell rev)
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi systole)
open RET.Convergence.TheThreeLivesWithinTheRung (span reversal_is_the_ends_exchange_iff_half)
open RET.Convergence.RHConverterFixedPointAssembly (feScale)
open RET.Neuro.DirectedSkeletonAndTheBridgeCut (GenStep ambient_drives_every_view)

/-! ## §1 — the views' positions -/

/-- **F — the ambient drives each of the three views.** -/
theorem the_ambient_drives_each_view :
    GenStep Vertex.A Vertex.D ∧ GenStep Vertex.A Vertex.B ∧ GenStep Vertex.A Vertex.S :=
  ambient_drives_every_view

/-- **F — each view's position is its relating's address.** The ambient is at `1`, `D` at `iH`, `S`
at `jH`, `B` at `kH`, and `kH = iH · jH`. -/
theorem the_views_positions :
    addrOf (ends .A) = oneH ∧ addrOf (ends .D) = iH ∧ addrOf (ends .S) = jH ∧
    addrOf (ends .B) = kH ∧ kH = iH * jH := by
  decide

/-! ## §2 — the carry onto the positions -/

/-- Contents `d`, `b`, `s` placed along the positions of `D`, `B`, `S` (`iH`, `kH`, `jH`). -/
def carry (d b s : ℝ) : CD (CD ℝ) := pureQ d s b

/-- **F — the carry identifies nothing.** -/
theorem carry_injective {d b s d' b' s' : ℝ} (h : carry d b s = carry d' b' s') :
    d = d' ∧ b = b' ∧ s = s' := by
  obtain ⟨h1, h2, h3⟩ := pureQ_inj h
  exact ⟨h1, h3, h2⟩

/-- A passage split at depth `p`: the forward leg's radial reading at `D`, the return leg's at `S`,
nothing at `B`. -/
noncomputable def carriedLegs (p : ℝ) : CD (CD ℝ) := carry (systole * p) 0 (systole * (1 - p))

/-- The forward leg alone, at `D`. -/
noncomputable def forwardAtD (p : ℝ) : CD (CD ℝ) := carry (systole * p) 0 0

/-- The return leg alone, at `S`. -/
noncomputable def returnAtS (p : ℝ) : CD (CD ℝ) := carry 0 0 (systole * (1 - p))

/-- **F — the carried passage is the sum of its two legs carried alone.** -/
theorem carriedLegs_split (p : ℝ) : carriedLegs p = forwardAtD p + returnAtS p := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp [carriedLegs, forwardAtD, returnAtS, carry, pureQ]

/-! ## §3 — the self-composition -/

/-- **F — THE CARRIED LEGS COMPOSED WITH THEMSELVES ARE A PURE AMBIENT CONTENT**: minus the sum of the
two legs' squares. -/
theorem the_self_composition_is_the_sum_of_the_legs (p : ℝ) :
    carriedLegs p * carriedLegs p =
      (⟨⟨-((systole * p) ^ 2 + (systole * (1 - p)) ^ 2), 0⟩, 0⟩ : CD (CD ℝ)) := by
  rw [carriedLegs, carry, square_is_minus_the_norm conjR]
  refine CD.ext (CD.ext ?_ rfl) rfl
  show -(systole * p * (systole * p) + systole * (1 - p) * (systole * (1 - p)) + 0 * 0) = _
  ring

/-- **F — THE FORWARD LEG COMPOSED WITH THE RETURN LEG LANDS ON THE BRIDGE'S POSITION**, with
coefficient `systole² · p (1 − p)`. -/
theorem the_cross_composition_is_at_the_bridge (p : ℝ) :
    forwardAtD p * returnAtS p = carry 0 (systole ^ 2 * (p * (1 - p))) 0 := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [forwardAtD, returnAtS, carry, pureQ, re_mul, im_mul, re_add, im_add, conj_CD,
      conjR, sub_eq_add_neg, re_neg, im_neg] <;> ring

/-- **F — THE TWO ORDERS CANCEL**: the return leg composed with the forward leg is the negative. -/
theorem the_cross_compositions_cancel (p : ℝ) :
    returnAtS p * forwardAtD p = -(forwardAtD p * returnAtS p) := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [forwardAtD, returnAtS, carry, pureQ, re_mul, im_mul, re_add, im_add, conj_CD,
      conjR, sub_eq_add_neg, re_neg, im_neg] <;> ring

/-! ## §4 — at the weld -/

/-- **F — AT THE WELD THE CARRIED LEGS SQUARE TO `−2 (log φ)²`.** The split is forced to `½` by
reversal being the ends' exchange. -/
theorem the_carried_legs_at_the_weld (p : ℝ) (hp : 0 ≤ p)
    (hrev : ∀ c : Cell, span p (rev c) = feScale '' span p c) :
    carriedLegs p * carriedLegs p = (⟨⟨-(2 * Real.log phi ^ 2), 0⟩, 0⟩ : CD (CD ℝ)) := by
  have h := (reversal_is_the_ends_exchange_iff_half p hp).mp hrev
  subst h
  rw [the_self_composition_is_the_sum_of_the_legs]
  refine CD.ext (CD.ext ?_ rfl) rfl
  show -((systole * (1 / 2)) ^ 2 + (systole * (1 - 1 / 2)) ^ 2) = -(2 * Real.log phi ^ 2)
  unfold systole; ring

/-- **F — at the weld each leg alone squares to `−(log φ)²`.** -/
theorem each_leg_at_the_weld :
    forwardAtD (1 / 2) * forwardAtD (1 / 2) = (⟨⟨-(Real.log phi ^ 2), 0⟩, 0⟩ : CD (CD ℝ)) ∧
    returnAtS (1 / 2) * returnAtS (1 / 2) = (⟨⟨-(Real.log phi ^ 2), 0⟩, 0⟩ : CD (CD ℝ)) := by
  constructor
  · rw [forwardAtD, carry, square_is_minus_the_norm conjR]
    refine CD.ext (CD.ext ?_ rfl) rfl
    show -(systole * (1 / 2) * (systole * (1 / 2)) + 0 * 0 + 0 * 0) = _
    unfold systole; ring
  · rw [returnAtS, carry, square_is_minus_the_norm conjR]
    refine CD.ext (CD.ext ?_ rfl) rfl
    show -(0 * 0 + systole * (1 - 1 / 2) * (systole * (1 - 1 / 2)) + 0 * 0) = _
    unfold systole; ring

/-! ## §5 — capstone -/

/-- **F (capstone) — the legs carried on their positions.**
(i) The ambient drives each of the three views, and each view's position is its relating's address:
`1`, `iH`, `jH`, `kH = iH · jH` for `A`, `D`, `S`, `B`.
(ii) The carry identifies nothing.
(iii) The carried legs composed with themselves are a pure ambient content, minus the sum of the
legs' squares.
(iv) The forward leg composed with the return leg lands on the bridge's position, and the two orders
cancel.
(v) At the forced split the carried legs square to `−2 (log φ)²`, and each leg alone to
`−(log φ)²`. -/
theorem the_granular_coupling_carries_the_legs_on_their_positions :
    (GenStep Vertex.A Vertex.D ∧ GenStep Vertex.A Vertex.B ∧ GenStep Vertex.A Vertex.S) ∧
    (addrOf (ends .A) = oneH ∧ addrOf (ends .D) = iH ∧ addrOf (ends .S) = jH ∧
      addrOf (ends .B) = kH ∧ kH = iH * jH) ∧
    (∀ d b s d' b' s' : ℝ, carry d b s = carry d' b' s' → d = d' ∧ b = b' ∧ s = s') ∧
    (∀ p : ℝ, carriedLegs p * carriedLegs p =
      (⟨⟨-((systole * p) ^ 2 + (systole * (1 - p)) ^ 2), 0⟩, 0⟩ : CD (CD ℝ))) ∧
    (∀ p : ℝ, forwardAtD p * returnAtS p = carry 0 (systole ^ 2 * (p * (1 - p))) 0 ∧
      returnAtS p * forwardAtD p = -(forwardAtD p * returnAtS p)) ∧
    (∀ p : ℝ, 0 ≤ p → (∀ c : Cell, span p (rev c) = feScale '' span p c) →
      carriedLegs p * carriedLegs p = (⟨⟨-(2 * Real.log phi ^ 2), 0⟩, 0⟩ : CD (CD ℝ))) ∧
    (forwardAtD (1 / 2) * forwardAtD (1 / 2) = (⟨⟨-(Real.log phi ^ 2), 0⟩, 0⟩ : CD (CD ℝ)) ∧
      returnAtS (1 / 2) * returnAtS (1 / 2) = (⟨⟨-(Real.log phi ^ 2), 0⟩, 0⟩ : CD (CD ℝ))) :=
  ⟨the_ambient_drives_each_view, the_views_positions,
   fun _ _ _ _ _ _ h => carry_injective h,
   the_self_composition_is_the_sum_of_the_legs,
   fun p => ⟨the_cross_composition_is_at_the_bridge p, the_cross_compositions_cancel p⟩,
   the_carried_legs_at_the_weld, each_leg_at_the_weld⟩

/-! ## Axiom footprint -/

#print axioms the_views_positions
#print axioms carry_injective
#print axioms the_self_composition_is_the_sum_of_the_legs
#print axioms the_cross_composition_is_at_the_bridge
#print axioms the_cross_compositions_cancel
#print axioms the_carried_legs_at_the_weld
#print axioms each_leg_at_the_weld
#print axioms the_granular_coupling_carries_the_legs_on_their_positions

end RET.Convergence.TheGranularCouplingCarriesTheLegsOnTheirPositions
