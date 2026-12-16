/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheCarryIsSplitAtTheCollapsesWeld — the leg exchange on the positions is the trinary's exchange
  `D ↔ S` acting there, and it fixes the carried passage `carriedLegs p` exactly when `p` is the
  real part of `gccCollapse`'s output; the mean of a content and its leg exchange sends every
  carried passage to the passage carried at that point, and fixes a carried passage exactly there;
  the carry turns the ends' exchange `zUnifier` into the leg exchange and `reconcile zUnifier` into
  that mean; on the carried content `carryContent s`, the leg exchange fixes it exactly when
  `gccCollapse` fixes `s`, and the mean of it is the carried content of `gccCollapse s`; the forward
  leg's unit times the return leg's is the unit at `B`, the only vertex whose unit is that product,
  and `carryContent` places `systole * s.im` on it

## §1 — the leg exchange

`legExchange` is defined on `CD (CD ℝ)`: the contents at the positions of `D` (`iH`) and `S` (`jH`)
exchanged, the contents at `B` (`kH`) and at the ambient's position (`1`) kept
(`TheGranularCouplingCarriesTheLegsOnTheirPositions.the_views_positions`). On a carry it exchanges
the `D` and `S` contents (`legExchange_carry`), and it is an involution (`legExchange_involutive`).

## §1b — the trinary's exchange on the positions

`ofReadings r` is defined as the content with readings `r` (`readAt`,
`TheViewsContentsComposeOnTheirPositions`) at the vertices' positions, and `onPositions σ x` as the
content whose reading at `v` is that of `x` at `σ v`. The leg exchange is
`onPositions trinaryExchange` (`legExchange_is_the_trinarys_exchange`), and a relabelling respecting
the relatings acts on the positions as the identity or as the leg exchange
(`every_symmetry_of_the_relatings_on_the_positions`, from
`TheTrinarysOnlyExchangeIsTheReversal.respects_iff`).

## §2 — GCC → granular

`legExchange (carriedLegs p) = carriedLegs p` exactly when `p = (gccCollapse s).re`, for every `s`
(`the_carry_treats_the_legs_alike_exactly_at_the_collapses_weld`), and so does every symmetry of the
relatings other than the identity (`every_nontrivial_symmetry_fixes_the_carry_exactly_at_the_weld`).
On a content `s`: the leg exchange fixes `carriedLegs s.re` exactly when `gccCollapse s = s`
(`the_carry_of_a_content_is_symmetric_iff_the_collapse_fixes_it`). `carryAtTheWeld s` is defined as
`carriedLegs (gccCollapse s).re`.

## §3 — {GCC, granular} → phase

`reconcileLegs` is defined on `CD (CD ℝ)`: the contents at `D` and `S` both replaced by their mean,
the contents at `B` and at the ambient's position kept. Twice `reconcileLegs x` is
`x + legExchange x` (`reconcileLegs_is_the_mediator`); it is the only map with that property
(`the_legs_mediator_is_unique`), and it is idempotent (`reconcileLegs_idempotent`).
For every `s` and `p`, `reconcileLegs (carriedLegs p) = carryAtTheWeld s`
(`phase_identifies_every_carry_with_the_carry_at_the_weld`), and
`reconcileLegs (carriedLegs p) = carriedLegs p` exactly when `p = (gccCollapse s).re`
(`phase_fixes_the_carry_exactly_at_the_weld`).

## §3b — the cover's exchange and phase, carried

The passage carried at the real part of `zUnifier s` is the leg exchange of the passage carried at
`s.re` (`the_carry_turns_the_ends_exchange_into_the_leg_exchange`), and the passage carried at the
real part of `reconcile zUnifier s` is `reconcileLegs` of it
(`the_carry_turns_the_cover_phase_into_the_positions_phase`). So `reconcileLegs (carriedLegs s.re) =
carriedLegs (gccCollapse s).re` (`phase_after_carriedLegs_is_carriedLegs_after_the_collapse`).

## §4 — at the weld

At `p = (gccCollapse s).re` the leg exchange sends the forward leg carried alone to the return leg
carried alone, and the two legs carried alone have one square
(`at_the_weld_the_carried_legs_agree`).

## §5 — the closure's position

`carriedLegs` carries the forward leg at the position of `D` and the return leg at the position of
`S`. The composite is taken in the traversal's order, forward leg first, which is the kernel's
order: the leg after the forward leg is the return leg
(`TheTwoLegsAreTheMinimalBinary.the_leg_after_the_forward_leg`), and the doubling's: its first lift
lands on `D` and its second on `S`
(`TheBridgeIsTheCopyOfTheForwardLeg.D_precedes_S_in_the_doubling_and_the_traversal`, downstream of
this module). For the doubling product as it is written, the forward-first product is the doubling's
copy of `D`'s position onto `S`'s, the other order is the doubling's reversal of `D`'s position, and
conjugation exchanges the two orders (`TheBridgeIsTheCopyOfTheForwardLeg`). In the forward-first
order the product of the legs' units is the unit at `B`, `atView D 1 * atView S 1 = atView B 1`
(`the_legs_compose_to_the_bridge`), and `B` is the only vertex whose unit is that product
(`the_closures_position_is_the_bridge`). In the reverse order the product is `-(atView B 1)`
(`the_legs_compose_to_the_bridge_in_either_order`), which is no vertex's unit
(`the_return_first_product_is_no_vertexs_unit`). Through `the_closures_position_is_the_bridge`, a
vertex whose unit is the forward-first product is fixed by `trinaryExchange`
(`the_closures_vertex_is_fixed_by_the_exchange`) and its unit squares to `−1`
(`the_closures_unit_squares_to_minus_one_of_position`); the same two facts stated on `B` are
`the_exchange_fixes_the_closures_position` and `the_closures_unit_squares_to_minus_one`. The
characterization by the exchange and the square converges on the same vertex: `B` is the only vertex
at which `atView v 1` squares to `−1` and which `trinaryExchange` fixes
(`the_bridge_is_the_only_position_squaring_to_minus_one_fixed_by_the_exchange`).

## §5b — the carried content

`carryContent s` is defined as `carry (systole * s.re) (systole * s.im) (systole * (1 - s.re))`:
`systole * s.re` at the position of `D`, `systole * s.im` at the position of `B`,
`systole * (1 - s.re)` at the position of `S`. `carryAtTheClosure s` is defined as
`carriedLegs s.re` plus `systole * s.im` times the product of the legs' units in traversal order,
`atView D 1 * atView S 1`; it is `carryContent s` (`carryAtTheClosure_eq_carryContent`). So the
isometric reading `systole * s.im` sits at the forward-first product of the carried legs' units,
which is the unit at `B` (`the_closures_position_is_the_bridge`). The order sets the sign of
`systole * s.im` at `B`: with the return leg's unit on the left the same construction is
`carryContent (conj s)` (`the_return_first_carry_is_the_carried_conjugate`). For the doubling
product as it is written, the forward-first product is the doubling's copy and the other order its
reversal, exchanged by conjugation
(`TheBridgeIsTheCopyOfTheForwardLeg.the_bridge_is_the_copy_of_D_onto_S`,
`the_other_order_is_the_reversal_of_D`, `the_reversal_exchanges_the_two_orders`, downstream of this
module). The gcc → granular and phase statements on
`carryContent` below also hold on `carriedLegs s.re`, which carries no imaginary part
(`the_carry_of_a_content_is_symmetric_iff_the_collapse_fixes_it`,
`phase_after_carriedLegs_is_carriedLegs_after_the_collapse`). `carryContent` is injective
(`carryContent_injective`), it extends `carriedLegs`
(`carriedLegs_eq_carryContent : carriedLegs p = carryContent p`), and it turns `zUnifier` into the
leg exchange (`carryContent_zUnifier`). For every `s`:
`legExchange (carryContent s) = carryContent s ↔ gccCollapse s = s`
(`the_carry_is_symmetric_iff_the_collapse_fixes`), and
`reconcileLegs (carryContent s) = carryContent (gccCollapse s)`
(`phase_after_the_carry_is_the_carry_after_the_collapse`); contents of distinct imaginary parts have
distinct `carryContent (gccCollapse ·)` (`the_carried_collapse_separates_heights`).

## §5c — the same vertex by the exchange and the square

`carryAt v s` is defined as `carriedLegs s.re + atView v (systole * s.im)`; `carryAt B s =
carryContent s` (`carryAt_bridge`). For a vertex `v`: `carryAt v (zUnifier s) =
legExchange (carryAt v s)` for every `s` and `atView v 1` squares to `−1` exactly when `v = B`
(`the_isometric_reading_sits_at_the_bridge`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheGranularCouplingCarriesTheLegsOnTheirPositions
import RET.Convergence.GCCSpectralCollapse
import RET.Convergence.MirrorFaceReconciliation
import RET.Convergence.TheViewsContentsComposeOnTheirPositions
import RET.Convergence.TheTrinarysOnlyExchangeIsTheReversal

namespace RET.Convergence.TheCarryIsSplitAtTheCollapsesWeld

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
open RET.Convergence.ThePositionsAreTheAnticommutingUnits (pureQ)
open RET.Convergence.TheGranularCouplingCarriesTheLegsOnTheirPositions
  (carry carry_injective carriedLegs forwardAtD returnAtS each_leg_at_the_weld)
open RET.Convergence.GCCSpectralCollapse (gccCollapse gccCollapse_fixed_iff_onLine)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (systole systole_pos)
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Convergence.TheViewsContentsComposeOnTheirPositions
  (atView readAt squares_to_minus_one_iff_view)
open RET.Convergence.TheTrinarysOnlyExchangeIsTheReversal
  (RespectsRelatings respects_iff trinaryExchange)
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier)
open RET.Convergence.MirrorFaceReconciliation (reconcile reconcile_FE_eq_gccCollapse)

/-! ## §1 — the leg exchange -/

/-- **Definition — the leg exchange on the positions.** The contents at the positions of `D` (`iH`)
and `S` (`jH`) are exchanged; the contents at `B` (`kH`) and at the ambient's position (`1`) are
kept. It is proved to be the trinary's exchange `D ↔ S` — the only relabelling other than the
identity that respects the relatings — read on the positions
(`legExchange_is_the_trinarys_exchange`, `every_symmetry_of_the_relatings_on_the_positions`;
`TheTrinarysOnlyExchangeIsTheReversal.respects_iff`, `the_exchange_is_not_the_identity`). -/
def legExchange (x : CD (CD ℝ)) : CD (CD ℝ) := ⟨⟨x.re.re, x.im.re⟩, ⟨x.re.im, x.im.im⟩⟩

/-- **F — on a carry, the leg exchange exchanges the `D` and `S` contents.** -/
theorem legExchange_carry (d b s : ℝ) : legExchange (carry d b s) = carry s b d := rfl

/-- **F — the leg exchange is an involution.** -/
theorem legExchange_involutive (x : CD (CD ℝ)) : legExchange (legExchange x) = x := rfl

/-! ## §1b — the leg exchange is the trinary's exchange, read on the positions -/

/-- **Definition — the content with the given readings at the vertices' positions**: `r A` on the
real unit, `r D`, `r S`, `r B` on the slots `readAt` reads at `D`, `S`, `B`. -/
def ofReadings (r : Vertex → ℝ) : CD (CD ℝ) := ⟨⟨r .A, r .D⟩, ⟨r .S, r .B⟩⟩

/-- **F — a content is the content with its own readings.** -/
theorem ofReadings_readAt (x : CD (CD ℝ)) : ofReadings (readAt x) = x := rfl

/-- **Definition — a relabelling of the vertices acting on the positions**: the content whose
reading at `v` is the reading of `x` at `σ v`. -/
def onPositions (σ : Equiv.Perm Vertex) (x : CD (CD ℝ)) : CD (CD ℝ) :=
  ofReadings (fun v => readAt x (σ v))

/-- **F — the identity relabelling acts as the identity.** -/
theorem onPositions_one (x : CD (CD ℝ)) : onPositions 1 x = x := rfl

/-- **F — THE LEG EXCHANGE IS THE TRINARY'S EXCHANGE `D ↔ S` (`trinaryExchange`), ACTING ON THE
POSITIONS.** -/
theorem legExchange_is_the_trinarys_exchange : legExchange = onPositions trinaryExchange := by
  funext x
  rfl

/-- **F — a relabelling that respects the relatings acts on the positions as the identity or as the
leg exchange** (`TheTrinarysOnlyExchangeIsTheReversal.respects_iff`). -/
theorem every_symmetry_of_the_relatings_on_the_positions (σ : Equiv.Perm Vertex)
    (h : RespectsRelatings σ) : onPositions σ = id ∨ onPositions σ = legExchange := by
  rcases (respects_iff σ).mp h with rfl | rfl
  · exact Or.inl (funext onPositions_one)
  · exact Or.inr legExchange_is_the_trinarys_exchange.symm

/-! ## §2 — GCC → granular: the carried passage is fixed by the leg exchange exactly at the weld -/

/-- **F — THE CARRY TREATS THE LEGS ALIKE EXACTLY AT THE COLLAPSE'S WELD.** For every `s`, the leg
exchange fixes the carried passage `carriedLegs p` exactly when `p` is the real part of
`gccCollapse s`. -/
theorem the_carry_treats_the_legs_alike_exactly_at_the_collapses_weld (s : ℂ) (p : ℝ) :
    legExchange (carriedLegs p) = carriedLegs p ↔ p = (gccCollapse s).re := by
  rw [carriedLegs, legExchange_carry]
  have hs : systole ≠ 0 := systole_pos.ne'
  constructor
  · intro h
    obtain ⟨h1, -, -⟩ := carry_injective h
    have : p = 1 - p := mul_left_cancel₀ hs h1.symm
    simp [gccCollapse]; linarith
  · intro h
    simp [gccCollapse] at h
    subst h
    norm_num

/-- **F — every symmetry of the relatings other than the identity fixes the carried passage
`carriedLegs p` exactly when `p` is the real part of `gccCollapse s`.** -/
theorem every_nontrivial_symmetry_fixes_the_carry_exactly_at_the_weld (σ : Equiv.Perm Vertex)
    (h : RespectsRelatings σ) (hσ : σ ≠ 1) (s : ℂ) (p : ℝ) :
    onPositions σ (carriedLegs p) = carriedLegs p ↔ p = (gccCollapse s).re := by
  rcases (respects_iff σ).mp h with rfl | rfl
  · exact absurd rfl hσ
  · rw [← legExchange_is_the_trinarys_exchange]
    exact the_carry_treats_the_legs_alike_exactly_at_the_collapses_weld s p

/-- **F — GCC → granular, on a content: the leg exchange fixes the passage carried at `s.re` exactly
when `gccCollapse` fixes `s`.** -/
theorem the_carry_of_a_content_is_symmetric_iff_the_collapse_fixes_it (s : ℂ) :
    legExchange (carriedLegs s.re) = carriedLegs s.re ↔ gccCollapse s = s := by
  rw [the_carry_treats_the_legs_alike_exactly_at_the_collapses_weld s, gccCollapse_fixed_iff_onLine]
  simp [gccCollapse]

/-- **Definition — the passage carried at the collapse's weld**: `carriedLegs` at the real part of
`gccCollapse s`. -/
noncomputable def carryAtTheWeld (s : ℂ) : CD (CD ℝ) := carriedLegs (gccCollapse s).re

/-! ## §3 — {GCC, granular} → phase -/

/-- **Definition — the legs' mean on the positions.** The contents at `D` and `S` are both replaced
by their mean; the contents at `B` and at the ambient's position are kept. -/
noncomputable def reconcileLegs (x : CD (CD ℝ)) : CD (CD ℝ) :=
  ⟨⟨x.re.re, (x.re.im + x.im.re) / 2⟩, ⟨(x.re.im + x.im.re) / 2, x.im.im⟩⟩

/-- **F — `reconcileLegs x` is the mediator of `x` and its leg exchange**: twice it is their sum. -/
theorem reconcileLegs_is_the_mediator (x : CD (CD ℝ)) :
    reconcileLegs x + reconcileLegs x = x + legExchange x := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;> simp [reconcileLegs, legExchange]
  ring

/-- **F — and it is the only such map**: a map `R` with `R x + R x = x + legExchange x` for every
`x` is `reconcileLegs`. -/
theorem the_legs_mediator_is_unique {R : CD (CD ℝ) → CD (CD ℝ)}
    (h : ∀ x, R x + R x = x + legExchange x) : R = reconcileLegs := by
  funext x
  have h1 : R x + R x = reconcileLegs x + reconcileLegs x := by
    rw [h x, reconcileLegs_is_the_mediator]
  have e1 := congrArg (fun z : CD (CD ℝ) => z.re.re) h1
  have e2 := congrArg (fun z : CD (CD ℝ) => z.re.im) h1
  have e3 := congrArg (fun z : CD (CD ℝ) => z.im.re) h1
  have e4 := congrArg (fun z : CD (CD ℝ) => z.im.im) h1
  simp only [re_add, im_add] at e1 e2 e3 e4
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;> linarith

/-- **F — `reconcileLegs` is idempotent.** -/
theorem reconcileLegs_idempotent (x : CD (CD ℝ)) :
    reconcileLegs (reconcileLegs x) = reconcileLegs x := by
  unfold reconcileLegs
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;> simp

/-- **F — `reconcileLegs` sends every carried passage to the passage carried at the collapse's
weld**, for every `s` and every split `p`. -/
theorem phase_identifies_every_carry_with_the_carry_at_the_weld (s : ℂ) (p : ℝ) :
    reconcileLegs (carriedLegs p) = carryAtTheWeld s := by
  unfold reconcileLegs carryAtTheWeld
  rw [carriedLegs, carriedLegs]
  simp only [gccCollapse]
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp [carry, pureQ] <;> ring

/-- **F — `reconcileLegs` fixes a carried passage exactly when its split is the real part of
`gccCollapse s`.** -/
theorem phase_fixes_the_carry_exactly_at_the_weld (s : ℂ) (p : ℝ) :
    reconcileLegs (carriedLegs p) = carriedLegs p ↔ p = (gccCollapse s).re := by
  rw [phase_identifies_every_carry_with_the_carry_at_the_weld s p, carryAtTheWeld]
  have hs : systole ≠ 0 := systole_pos.ne'
  constructor
  · intro h
    obtain ⟨h1, -, -⟩ := carry_injective h
    exact (mul_left_cancel₀ hs h1).symm
  · intro h; rw [h]

/-! ## §3b — the carry turns the cover's exchange and phase into the positions' -/

/-- **F — the carry turns the ends' exchange `zUnifier` into the leg exchange**: the passage carried
at the real part of `zUnifier s` is the leg exchange of the passage carried at `s.re`. -/
theorem the_carry_turns_the_ends_exchange_into_the_leg_exchange (s : ℂ) :
    carriedLegs (zUnifier s).re = legExchange (carriedLegs s.re) := by
  rw [carriedLegs, carriedLegs, legExchange_carry]
  simp [zUnifier]

/-- **F — and the cover's phase `reconcile zUnifier` into `reconcileLegs`**: the passage carried at
the real part of `reconcile zUnifier s` is `reconcileLegs` of the passage carried at `s.re`. -/
theorem the_carry_turns_the_cover_phase_into_the_positions_phase (s : ℂ) :
    carriedLegs (reconcile zUnifier s).re = reconcileLegs (carriedLegs s.re) := by
  rw [reconcile_FE_eq_gccCollapse]
  unfold reconcileLegs carriedLegs
  simp only [gccCollapse]
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;> simp [carry, pureQ] <;> ring

/-- **F — on `carriedLegs`: `reconcileLegs` of the passage carried at `s.re` is the passage carried
at the real part of `gccCollapse s`.** -/
theorem phase_after_carriedLegs_is_carriedLegs_after_the_collapse (s : ℂ) :
    reconcileLegs (carriedLegs s.re) = carriedLegs (gccCollapse s).re := by
  rw [← the_carry_turns_the_cover_phase_into_the_positions_phase, reconcile_FE_eq_gccCollapse]

/-! ## §4 — at the weld -/

/-- **F — at the weld the carried legs agree.** At `p = (gccCollapse s).re` the leg exchange sends
the forward leg carried alone to the return leg carried alone, and the two have one square. -/
theorem at_the_weld_the_carried_legs_agree (s : ℂ) :
    legExchange (forwardAtD (gccCollapse s).re) = returnAtS (gccCollapse s).re ∧
    forwardAtD (gccCollapse s).re * forwardAtD (gccCollapse s).re =
      returnAtS (gccCollapse s).re * returnAtS (gccCollapse s).re := by
  simp only [gccCollapse]
  refine ⟨?_, ?_⟩
  · rw [forwardAtD, returnAtS, legExchange_carry]
    norm_num
  · rw [each_leg_at_the_weld.1, each_leg_at_the_weld.2]

/-! ## §5 — the closure's position: the product of the carried legs' units -/

/-- **F — the unit at the forward leg's position `D` times the unit at the return leg's position `S`
is the unit at `B`.** The product is taken in the traversal's order, forward leg first, the kernel's
order (`TheTwoLegsAreTheMinimalBinary.the_leg_after_the_forward_leg`). For the doubling product
as it is written, it is the doubling's copy of `D`'s position onto `S`'s
(`TheBridgeIsTheCopyOfTheForwardLeg.the_bridge_is_the_copy_of_D_onto_S`, downstream of this
module). The reverse order gives `-(atView B 1)`
(`the_legs_compose_to_the_bridge_in_either_order`). -/
theorem the_legs_compose_to_the_bridge :
    atView Vertex.D 1 * atView Vertex.S 1 = atView Vertex.B 1 := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [atView, carry, pureQ, re_mul, im_mul, re_add, im_add,
      RET.Convergence.ThePositionsAreTheAnticommutingUnits.conj_CD,
      RET.Convergence.ThePositionsAreTheAnticommutingUnits.conjR, sub_eq_add_neg, re_neg,
      im_neg] <;> ring

/-- **F — in the other order, the unit at `S` times the unit at `D` is the negative of the unit at
`B`.** -/
theorem the_legs_compose_to_the_bridge_in_either_order :
    atView Vertex.S 1 * atView Vertex.D 1 = -(atView Vertex.B 1) := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [atView, carry, pureQ, re_mul, im_mul, re_add, im_add,
      RET.Convergence.ThePositionsAreTheAnticommutingUnits.conj_CD,
      RET.Convergence.ThePositionsAreTheAnticommutingUnits.conjR, sub_eq_add_neg, re_neg,
      im_neg] <;> ring

/-- **F — in the return-first order the legs' product is no vertex's unit**:
`atView v 1 ≠ atView S 1 * atView D 1` for every `v`. -/
theorem the_return_first_product_is_no_vertexs_unit (v : Vertex) :
    atView v 1 ≠ atView Vertex.S 1 * atView Vertex.D 1 := by
  rw [the_legs_compose_to_the_bridge_in_either_order]
  intro h
  have h1 := congrArg (fun x : CD (CD ℝ) => x.re.re) h
  have h2 := congrArg (fun x : CD (CD ℝ) => x.re.im) h
  have h3 := congrArg (fun x : CD (CD ℝ) => x.im.re) h
  have h4 := congrArg (fun x : CD (CD ℝ) => x.im.im) h
  cases v <;> simp [atView, carry, pureQ] at h1 h2 h3 h4
  linarith

/-- **F — `B` is the only vertex whose unit is the forward-first product of the legs' units**:
`atView v 1 = atView D 1 * atView S 1 ↔ v = B`. The order is the traversal's, forward leg first
(`the_legs_compose_to_the_bridge`); in the return-first order the product is `-(atView B 1)`, which
is no vertex's unit (`the_return_first_product_is_no_vertexs_unit`). -/
theorem the_closures_position_is_the_bridge (v : Vertex) :
    atView v 1 = atView Vertex.D 1 * atView Vertex.S 1 ↔ v = Vertex.B := by
  rw [the_legs_compose_to_the_bridge]
  constructor
  · intro h
    have h1 := congrArg (fun x : CD (CD ℝ) => x.re.re) h
    have h2 := congrArg (fun x : CD (CD ℝ) => x.re.im) h
    have h3 := congrArg (fun x : CD (CD ℝ) => x.im.re) h
    cases v <;> simp [atView, carry, pureQ] at h1 h2 h3 ⊢
  · rintro rfl; rfl

/-- **F — `trinaryExchange` fixes `B`.** The statement is on `B`; the proof is `decide`. For every
vertex whose unit is the forward-first product of the legs' units, the same follows through
`the_closures_position_is_the_bridge` (`the_closures_vertex_is_fixed_by_the_exchange`). -/
theorem the_exchange_fixes_the_closures_position : trinaryExchange Vertex.B = Vertex.B := by
  decide

/-- **F — the unit at `B` squares to `−1`.** The statement is on `B`; the proof is
`squares_to_minus_one_iff_view`. For every vertex whose unit is the forward-first product of the
legs' units, the same follows through `the_closures_position_is_the_bridge`
(`the_closures_unit_squares_to_minus_one_of_position`). -/
theorem the_closures_unit_squares_to_minus_one :
    atView Vertex.B 1 * atView Vertex.B 1 = (⟨⟨-1, 0⟩, 0⟩ : CD (CD ℝ)) :=
  (squares_to_minus_one_iff_view _).mpr (by decide)

/-- **F — corollary of `the_closures_position_is_the_bridge`: a vertex whose unit is the
forward-first product of the legs' units is fixed by `trinaryExchange`.** -/
theorem the_closures_vertex_is_fixed_by_the_exchange (v : Vertex)
    (h : atView v 1 = atView Vertex.D 1 * atView Vertex.S 1) : trinaryExchange v = v := by
  obtain rfl := (the_closures_position_is_the_bridge v).mp h
  exact the_exchange_fixes_the_closures_position

/-- **F — corollary of `the_closures_position_is_the_bridge`: the unit of a vertex whose unit is the
forward-first product of the legs' units squares to `−1`.** -/
theorem the_closures_unit_squares_to_minus_one_of_position (v : Vertex)
    (h : atView v 1 = atView Vertex.D 1 * atView Vertex.S 1) :
    atView v 1 * atView v 1 = (⟨⟨-1, 0⟩, 0⟩ : CD (CD ℝ)) := by
  obtain rfl := (the_closures_position_is_the_bridge v).mp h
  exact the_closures_unit_squares_to_minus_one

/-- **F — among the vertices, `B` is the only one at which `atView v 1` squares to `−1` and which
`trinaryExchange` fixes**: the characterization by the exchange and the square gives the same
vertex as `the_closures_position_is_the_bridge`. -/
theorem the_bridge_is_the_only_position_squaring_to_minus_one_fixed_by_the_exchange (v : Vertex) :
    (atView v 1 * atView v 1 = (⟨⟨-1, 0⟩, 0⟩ : CD (CD ℝ)) ∧ trinaryExchange v = v) ↔
      v = Vertex.B := by
  rw [squares_to_minus_one_iff_view]
  revert v
  decide

/-! ## §5b — the carried content -/

/-- **Definition — the carried content** of `s : ℂ`: `systole * s.re` at the position of `D`,
`systole * s.im` at the position of `B`, `systole * (1 - s.re)` at the position of `S`. The
isometric reading `systole * s.im` sits at the forward-first product of the carried legs' units,
which is the unit at `B` (`carryAtTheClosure_eq_carryContent`,
`the_closures_position_is_the_bridge`); `trinaryExchange` fixes `B` and its unit squares to `−1`
(`the_exchange_fixes_the_closures_position`, `the_closures_unit_squares_to_minus_one`), and the
characterization by the exchange and the square gives the same vertex
(`the_bridge_is_the_only_position_squaring_to_minus_one_fixed_by_the_exchange`,
`the_isometric_reading_sits_at_the_bridge`). -/
noncomputable def carryContent (s : ℂ) : CD (CD ℝ) :=
  carry (systole * s.re) (systole * s.im) (systole * (1 - s.re))

/-- **Definition — the content carried with its isometric reading at the product of the legs'
units**: `carriedLegs s.re` plus `systole * s.im` (on the real unit, `atView A`) times
`atView D 1 * atView S 1`. The product is taken in the traversal's order, forward leg first
(`TheTwoLegsAreTheMinimalBinary.the_leg_after_the_forward_leg`), and it sets the sign of
`systole * s.im` at `B`: for the doubling product as it is written, the forward-first product is
the doubling's copy of `D`'s position onto `S`'s, the reverse product is the doubling's reversal,
`-(atView B 1)` (`the_legs_compose_to_the_bridge_in_either_order`), with which the same
construction is `carryContent (conj s)` (`the_return_first_carry_is_the_carried_conjugate`), and
conjugation exchanges the two orders (`TheBridgeIsTheCopyOfTheForwardLeg`, downstream of this
module). -/
noncomputable def carryAtTheClosure (s : ℂ) : CD (CD ℝ) :=
  carriedLegs s.re + atView Vertex.A (systole * s.im) * (atView Vertex.D 1 * atView Vertex.S 1)

/-- **F — `carryAtTheClosure s = carryContent s`.** -/
theorem carryAtTheClosure_eq_carryContent (s : ℂ) : carryAtTheClosure s = carryContent s := by
  unfold carryAtTheClosure carryContent carriedLegs
  rw [the_legs_compose_to_the_bridge]
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [atView, carry, pureQ, re_mul, im_mul, re_add, im_add,
      RET.Convergence.ThePositionsAreTheAnticommutingUnits.conj_CD,
      RET.Convergence.ThePositionsAreTheAnticommutingUnits.conjR, re_zero, im_zero, sub_eq_add_neg,
      re_neg, im_neg] <;> ring

/-- **F — with the legs' product in the return-first order, the same construction is the carried
content of the conjugate**: `carriedLegs s.re + atView A (systole * s.im) *
(atView S 1 * atView D 1) = carryContent (conj s)`. -/
theorem the_return_first_carry_is_the_carried_conjugate (s : ℂ) :
    carriedLegs s.re + atView Vertex.A (systole * s.im) * (atView Vertex.S 1 * atView Vertex.D 1) =
      carryContent ((starRingEnd ℂ) s) := by
  unfold carryContent carriedLegs
  rw [the_legs_compose_to_the_bridge_in_either_order]
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp [atView, carry, pureQ, RET.Convergence.ThePositionsAreTheAnticommutingUnits.conj_CD,
      RET.Convergence.ThePositionsAreTheAnticommutingUnits.conjR]

/-- **F — `carryContent` is injective.** -/
theorem carryContent_injective : Function.Injective carryContent := by
  intro s t h
  obtain ⟨h1, h2, -⟩ := carry_injective h
  have hs : systole ≠ 0 := systole_pos.ne'
  exact Complex.ext (mul_left_cancel₀ hs h1) (mul_left_cancel₀ hs h2)

/-- **F — `carriedLegs p` is the carried content of the real number `p`.** -/
theorem carriedLegs_eq_carryContent (p : ℝ) : carriedLegs p = carryContent (p : ℂ) := by
  simp [carriedLegs, carryContent]

/-- **F — the carry turns the ends' exchange `zUnifier` into the leg exchange**:
`carryContent (zUnifier s) = legExchange (carryContent s)`. -/
theorem carryContent_zUnifier (s : ℂ) :
    carryContent (zUnifier s) = legExchange (carryContent s) := by
  rw [carryContent, carryContent, legExchange_carry]
  simp [zUnifier]

/-- **F — gcc → granular: the leg exchange fixes `carryContent s` exactly when `gccCollapse` fixes
`s`.** -/
theorem the_carry_is_symmetric_iff_the_collapse_fixes (s : ℂ) :
    legExchange (carryContent s) = carryContent s ↔ gccCollapse s = s := by
  rw [← carryContent_zUnifier, carryContent_injective.eq_iff, gccCollapse_fixed_iff_onLine,
    RET.Convergence.RHConverterFixedPointAssembly.zUnifier_fixed_locus]

/-- **F — {gcc, granular} → phase: for every `s`,
`reconcileLegs (carryContent s) = carryContent (gccCollapse s)`.** -/
theorem phase_after_the_carry_is_the_carry_after_the_collapse (s : ℂ) :
    reconcileLegs (carryContent s) = carryContent (gccCollapse s) := by
  unfold reconcileLegs carryContent
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;> simp [carry, pureQ, gccCollapse] <;> ring

/-- **F — contents with distinct imaginary parts have distinct `carryContent (gccCollapse ·)`.** -/
theorem the_carried_collapse_separates_heights (s t : ℂ) (h : s.im ≠ t.im) :
    carryContent (gccCollapse s) ≠ carryContent (gccCollapse t) := by
  intro he
  exact h (by simpa [gccCollapse] using congrArg Complex.im (carryContent_injective he))

/-! ## §5c — the same vertex by the exchange and the square -/

/-- **Definition — a content carried with its isometric reading at the position of `v`**:
`carriedLegs s.re + atView v (systole * s.im)`. -/
noncomputable def carryAt (v : Vertex) (s : ℂ) : CD (CD ℝ) :=
  carriedLegs s.re + atView v (systole * s.im)

/-- **F — at `B` it is `carryContent`.** -/
theorem carryAt_bridge (s : ℂ) : carryAt Vertex.B s = carryContent s := by
  unfold carryAt carryContent carriedLegs
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp [atView, carry, pureQ]

/-- **F — `carryAt v` turns the ends' exchange `zUnifier` into the leg exchange, and `atView v 1`
squares to `−1`, exactly when `v = B`.** -/
theorem the_isometric_reading_sits_at_the_bridge (v : Vertex) :
    ((∀ s : ℂ, carryAt v (zUnifier s) = legExchange (carryAt v s)) ∧
      atView v 1 * atView v 1 = (⟨⟨-1, 0⟩, 0⟩ : CD (CD ℝ))) ↔ v = Vertex.B := by
  constructor
  · rintro ⟨hex, hsq⟩
    have hA : v ≠ Vertex.A := (squares_to_minus_one_iff_view v).mp hsq
    have hs : systole ≠ 0 := systole_pos.ne'
    cases v with
    | A => exact absurd rfl hA
    | B => rfl
    | D =>
      exfalso
      have h := congrArg (fun x : CD (CD ℝ) => x.re.im) (hex Complex.I)
      simp [carryAt, carriedLegs, legExchange, atView, carry, pureQ, zUnifier] at h
      exact hs (by linarith)
    | S =>
      exfalso
      have h := congrArg (fun x : CD (CD ℝ) => x.im.re) (hex Complex.I)
      simp [carryAt, carriedLegs, legExchange, atView, carry, pureQ, zUnifier] at h
      exact hs (by linarith)
  · rintro rfl
    refine ⟨fun s => ?_, (squares_to_minus_one_iff_view _).mpr (by decide)⟩
    rw [carryAt_bridge, carryAt_bridge]
    exact carryContent_zUnifier s

/-! ## §6 — capstone -/

/-- **F (capstone) — the carry is split at the collapse's weld.**
(i) The leg exchange (a definition) exchanges the `D` and `S` contents of a carry and is an
involution.
(ii) For every `s`, it fixes `carriedLegs p` exactly when `p = (gccCollapse s).re`.
(iii) `reconcileLegs` (a definition) is the mediator of a content and its leg exchange, the only map
that is, and is idempotent.
(iv) For every `s` and `p`, `reconcileLegs (carriedLegs p) = carryAtTheWeld s` (a definition:
`carriedLegs (gccCollapse s).re`), and `reconcileLegs` fixes `carriedLegs p` exactly when
`p = (gccCollapse s).re`.
(v) At that split the leg exchange sends the forward leg carried alone to the return leg carried
alone, and the two have one square.
(vi) The leg exchange is `onPositions trinaryExchange` (a definition: the relabelling acting on the
readings at the positions), and every relabelling respecting the relatings acts on the positions as
the identity or as the leg exchange.
(vii) For every `s`: the leg exchange fixes `carriedLegs s.re` exactly when `gccCollapse s = s`; the
passages carried at the real parts of `zUnifier s` and of `reconcile zUnifier s` are the leg
exchange and `reconcileLegs` of `carriedLegs s.re`; and `reconcileLegs (carriedLegs s.re) =
carriedLegs (gccCollapse s).re`.
(viii) `atView D 1 * atView S 1 = atView B 1`, `atView S 1 * atView D 1 = -(atView B 1)`, and `B`
is the only vertex whose unit is `atView D 1 * atView S 1`; `trinaryExchange` fixes `B` and
`atView B 1` squares to `−1`; `B` is the only vertex at which `atView v 1` squares to `−1` and which
`trinaryExchange` fixes. `carryAtTheClosure s` (a definition: `systole * s.im` times the legs'
forward-first product, plus `carriedLegs s.re`) is `carryContent s`. `carryContent` (a
definition) is injective and `carriedLegs p = carryContent p`; for every
`s`, `carryContent (zUnifier s) = legExchange (carryContent s)`, the leg exchange fixes
`carryContent s` exactly when `gccCollapse s = s`, and
`reconcileLegs (carryContent s) = carryContent (gccCollapse s)`; distinct imaginary parts give
distinct `carryContent (gccCollapse ·)`.
(ix) `carryAt B s = carryContent s` (`carryAt` a definition), and `carryAt v` turns `zUnifier` into
the leg exchange with `atView v 1` squaring to `−1` exactly when `v = B`.
(x) A vertex whose unit is `atView D 1 * atView S 1` is fixed by `trinaryExchange` and its unit
squares to `−1`; `atView S 1 * atView D 1` is no vertex's unit; and with the product in that order
the construction of `carryAtTheClosure` gives `carryContent (conj s)`. -/
theorem the_carry_is_split_at_the_collapses_weld :
    (∀ d b s : ℝ, legExchange (carry d b s) = carry s b d) ∧
    (∀ x : CD (CD ℝ), legExchange (legExchange x) = x) ∧
    (∀ (s : ℂ) (p : ℝ), legExchange (carriedLegs p) = carriedLegs p ↔ p = (gccCollapse s).re) ∧
    (∀ x : CD (CD ℝ), reconcileLegs x + reconcileLegs x = x + legExchange x) ∧
    (∀ R : CD (CD ℝ) → CD (CD ℝ), (∀ x, R x + R x = x + legExchange x) → R = reconcileLegs) ∧
    (∀ x : CD (CD ℝ), reconcileLegs (reconcileLegs x) = reconcileLegs x) ∧
    (∀ (s : ℂ) (p : ℝ), reconcileLegs (carriedLegs p) = carryAtTheWeld s) ∧
    (∀ (s : ℂ) (p : ℝ), reconcileLegs (carriedLegs p) = carriedLegs p ↔ p = (gccCollapse s).re) ∧
    (∀ s : ℂ, legExchange (forwardAtD (gccCollapse s).re) = returnAtS (gccCollapse s).re ∧
      forwardAtD (gccCollapse s).re * forwardAtD (gccCollapse s).re =
        returnAtS (gccCollapse s).re * returnAtS (gccCollapse s).re) ∧
    legExchange = onPositions trinaryExchange ∧
    (∀ σ : Equiv.Perm Vertex, RespectsRelatings σ →
      onPositions σ = id ∨ onPositions σ = legExchange) ∧
    (∀ s : ℂ, legExchange (carriedLegs s.re) = carriedLegs s.re ↔ gccCollapse s = s) ∧
    (∀ s : ℂ, carriedLegs (zUnifier s).re = legExchange (carriedLegs s.re)) ∧
    (∀ s : ℂ, carriedLegs (reconcile zUnifier s).re = reconcileLegs (carriedLegs s.re)) ∧
    (∀ s : ℂ, reconcileLegs (carriedLegs s.re) = carriedLegs (gccCollapse s).re) ∧
    atView Vertex.D 1 * atView Vertex.S 1 = atView Vertex.B 1 ∧
    atView Vertex.S 1 * atView Vertex.D 1 = -(atView Vertex.B 1) ∧
    (∀ v : Vertex, atView v 1 = atView Vertex.D 1 * atView Vertex.S 1 ↔ v = Vertex.B) ∧
    trinaryExchange Vertex.B = Vertex.B ∧
    atView Vertex.B 1 * atView Vertex.B 1 = (⟨⟨-1, 0⟩, 0⟩ : CD (CD ℝ)) ∧
    (∀ v : Vertex, (atView v 1 * atView v 1 = (⟨⟨-1, 0⟩, 0⟩ : CD (CD ℝ)) ∧
      trinaryExchange v = v) ↔ v = Vertex.B) ∧
    (∀ s : ℂ, carryAtTheClosure s = carryContent s) ∧
    Function.Injective carryContent ∧
    (∀ p : ℝ, carriedLegs p = carryContent (p : ℂ)) ∧
    (∀ s : ℂ, carryContent (zUnifier s) = legExchange (carryContent s)) ∧
    (∀ s : ℂ, legExchange (carryContent s) = carryContent s ↔ gccCollapse s = s) ∧
    (∀ s : ℂ, reconcileLegs (carryContent s) = carryContent (gccCollapse s)) ∧
    (∀ s t : ℂ, s.im ≠ t.im → carryContent (gccCollapse s) ≠ carryContent (gccCollapse t)) ∧
    (∀ s : ℂ, carryAt Vertex.B s = carryContent s) ∧
    (∀ v : Vertex, ((∀ s : ℂ, carryAt v (zUnifier s) = legExchange (carryAt v s)) ∧
      atView v 1 * atView v 1 = (⟨⟨-1, 0⟩, 0⟩ : CD (CD ℝ))) ↔ v = Vertex.B) ∧
    (∀ v : Vertex, atView v 1 = atView Vertex.D 1 * atView Vertex.S 1 → trinaryExchange v = v) ∧
    (∀ v : Vertex, atView v 1 = atView Vertex.D 1 * atView Vertex.S 1 →
      atView v 1 * atView v 1 = (⟨⟨-1, 0⟩, 0⟩ : CD (CD ℝ))) ∧
    (∀ v : Vertex, atView v 1 ≠ atView Vertex.S 1 * atView Vertex.D 1) ∧
    (∀ s : ℂ, carriedLegs s.re +
      atView Vertex.A (systole * s.im) * (atView Vertex.S 1 * atView Vertex.D 1) =
        carryContent ((starRingEnd ℂ) s)) :=
  ⟨legExchange_carry, legExchange_involutive,
   the_carry_treats_the_legs_alike_exactly_at_the_collapses_weld,
   reconcileLegs_is_the_mediator, fun _ h => the_legs_mediator_is_unique h,
   reconcileLegs_idempotent,
   phase_identifies_every_carry_with_the_carry_at_the_weld,
   phase_fixes_the_carry_exactly_at_the_weld, at_the_weld_the_carried_legs_agree,
   legExchange_is_the_trinarys_exchange, every_symmetry_of_the_relatings_on_the_positions,
   the_carry_of_a_content_is_symmetric_iff_the_collapse_fixes_it,
   the_carry_turns_the_ends_exchange_into_the_leg_exchange,
   the_carry_turns_the_cover_phase_into_the_positions_phase,
   phase_after_carriedLegs_is_carriedLegs_after_the_collapse,
   the_legs_compose_to_the_bridge, the_legs_compose_to_the_bridge_in_either_order,
   the_closures_position_is_the_bridge, the_exchange_fixes_the_closures_position,
   the_closures_unit_squares_to_minus_one,
   the_bridge_is_the_only_position_squaring_to_minus_one_fixed_by_the_exchange,
   carryAtTheClosure_eq_carryContent,
   carryContent_injective,
   carriedLegs_eq_carryContent, carryContent_zUnifier,
   the_carry_is_symmetric_iff_the_collapse_fixes,
   phase_after_the_carry_is_the_carry_after_the_collapse,
   the_carried_collapse_separates_heights, carryAt_bridge, the_isometric_reading_sits_at_the_bridge,
   the_closures_vertex_is_fixed_by_the_exchange, the_closures_unit_squares_to_minus_one_of_position,
   the_return_first_product_is_no_vertexs_unit, the_return_first_carry_is_the_carried_conjugate⟩

/-! ## Axiom footprint -/

#print axioms legExchange_carry
#print axioms legExchange_involutive
#print axioms ofReadings_readAt
#print axioms onPositions_one
#print axioms legExchange_is_the_trinarys_exchange
#print axioms every_symmetry_of_the_relatings_on_the_positions
#print axioms the_carry_treats_the_legs_alike_exactly_at_the_collapses_weld
#print axioms every_nontrivial_symmetry_fixes_the_carry_exactly_at_the_weld
#print axioms the_carry_of_a_content_is_symmetric_iff_the_collapse_fixes_it
#print axioms reconcileLegs_is_the_mediator
#print axioms the_legs_mediator_is_unique
#print axioms reconcileLegs_idempotent
#print axioms phase_identifies_every_carry_with_the_carry_at_the_weld
#print axioms phase_fixes_the_carry_exactly_at_the_weld
#print axioms the_carry_turns_the_ends_exchange_into_the_leg_exchange
#print axioms the_carry_turns_the_cover_phase_into_the_positions_phase
#print axioms phase_after_carriedLegs_is_carriedLegs_after_the_collapse
#print axioms at_the_weld_the_carried_legs_agree
#print axioms the_legs_compose_to_the_bridge
#print axioms the_legs_compose_to_the_bridge_in_either_order
#print axioms the_return_first_product_is_no_vertexs_unit
#print axioms the_closures_position_is_the_bridge
#print axioms the_exchange_fixes_the_closures_position
#print axioms the_closures_unit_squares_to_minus_one
#print axioms the_closures_vertex_is_fixed_by_the_exchange
#print axioms the_closures_unit_squares_to_minus_one_of_position
#print axioms the_bridge_is_the_only_position_squaring_to_minus_one_fixed_by_the_exchange
#print axioms carryAtTheClosure_eq_carryContent
#print axioms the_return_first_carry_is_the_carried_conjugate
#print axioms carryContent_injective
#print axioms carriedLegs_eq_carryContent
#print axioms carryContent_zUnifier
#print axioms the_carry_is_symmetric_iff_the_collapse_fixes
#print axioms phase_after_the_carry_is_the_carry_after_the_collapse
#print axioms the_carried_collapse_separates_heights
#print axioms carryAt_bridge
#print axioms the_isometric_reading_sits_at_the_bridge
#print axioms the_carry_is_split_at_the_collapses_weld

end RET.Convergence.TheCarryIsSplitAtTheCollapsesWeld
