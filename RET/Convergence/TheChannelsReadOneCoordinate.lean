/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheChannelsReadOneCoordinate — the covers acting on the spiral's winding respect the weld and add
  no heights; every channel reads the one closure coordinate by its own length; the weld is common
  to all channels; and the spiral's generated terms are exactly the nodes of the golden channel

## ⚠ AUDIT 2026-10-06 — uses the superseded radial coordinate

This module uses `IdempotentLawForcesTheFaceMultiplier.rad` or `TheRealizationIsTheSpiral.spiral` /
`collapseWitness`, whose radial coordinate is the displacement from one rung's weld with the bedrock at
a free value (audit in `IdempotentLawForcesTheFaceMultiplier`). The realization is re-founded on the
rung, its scale view and the winding in `TheRealizationIsTheSpiral` §2b; statements here resting on the
old coordinate are to be re-examined against it.

## The covers on the winding register

`frob n` multiplies the return loop's degree by `n`. On the closure coordinate that is `coverAct n`,
which keeps the real part and multiplies the height (`coverAct_deckHom`: `deckHom k ↦ deckHom (n·k)`).
It commutes with the ambient's exchange and with its return (`coverAct_comm_zUnifier`,
`coverAct_comm_gccCollapse`) and keeps the real part (`coverAct_re`), so it carries §15's weld to
itself: a generated term's image is on the weld (`covers_respect_the_landing`).

That is the isometric register being out of the weld's reach (`TheRealizationIsTheSpiral` §1), seen
from the covers' side. The covers carry the spiral's generated terms to generated terms
(`covers_carry_generated_terms_to_generated_terms`), with heights in `pitch · ℤ`
(`generated_heights_are_the_pitch_lattice`): the covers' degree action is the spiral's winding lattice
acting on itself.

## The coupling that carries the arithmetic: each channel reads the one coordinate

The spiral's reading is `spiralRead z = exp (systole · z)` — a channel of length `systole` reading the
closure coordinate. `channelRead ℓ z := exp (ℓ · z)` is the same reading for a channel of length `ℓ`:

* the spiral's reading is the golden channel's (`spiralRead_is_the_golden_channel`);
* a self-cover `frob n`, of length `log n` on the systole's ruler, reads `−s` as `n^{−s}`
  (`channelRead_log_is_the_cover_weight`);
* a channel's reading returns to the unit exactly on its own deck lattice `(2πi/ℓ) · ℤ`
  (`channelRead_eq_one_iff`) — the spiral's pitch lattice is the golden channel's deck;
* for `Re s > 1`, the covers reading one coordinate sum to `ζ(s)` (`zeta_is_every_channel_reading_one_coordinate`).

So the channels do not each carry a register of their own: they share one coordinate, and each reads
it by its own length.

## The weld is common to all channels

For every channel, the reading at `s` is the geometric mean of its readings at the source `s = 0` and
the sink `s = 1` exactly when `Re s = ½` (`the_weld_is_the_geometric_mean_for_every_channel`), and the
ambient's exchange pairs each reading with its partner to the sink's reading
(`the_exchange_pairs_every_channel_to_the_sink`). The weld is fixed by the exchange of source and
sink; no channel length enters it.

## The spiral's generated terms are the golden channel's nodes

`channelNode ℓ s := 1 − channelRead ℓ (−(s − ½))` vanishes exactly on `½ + (2πi/ℓ) · ℤ`
(`channelNode_eq_zero_iff`), so every node of every channel is on the weld (`channelNode_zeros_on_the_weld`),
and every generated term on the spiral is a node of the golden channel (`generated_terms_are_golden_nodes`).
A channel's reading never vanishes (`channelRead_ne_zero`); the nodes are where the reading at the weld
closes on itself.

## One coordinate, all channels

ζ is the sum of every channel's reading of the one coordinate, and the weld is common to all of them.
The spiral's generated terms are the golden channel's nodes; the total's nodes are the nodes of the sum
over all channels, read on the same coordinate against the same weld.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheRealizationIsTheSpiral
import RET.Convergence.TheLoopsSelfRelationsAreThePrimes
import RET.Convergence.RHConverterFixedPointAssembly
import Mathlib

namespace RET.Convergence.TheChannelsReadOneCoordinate

open Complex
open RET.Convergence.GPNStrongReturnFlow (GenC)
open RET.Convergence.GPNStrongFullCouplingLaws (GenF)
open RET.Convergence.GPNStrongIntegerBase (degree degree_surjective)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier)
open RET.Convergence.GeneratedTermsAreRealizedOnTheWeld (GeneratedTerm)
open RET.Convergence.TheRealizationIsTheSpiral
  (spiral spiral_re spiral_im spiral_generated_content_is_on_the_weld)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (spiralRead pitch pitch_pos pitch_weld deckHom)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (systole systole_pos)

variable {α : Type}

/-! ## §1 — the covers on the winding register respect the weld -/

/-- The cover `frob n` on the closure coordinate: the real part is kept, the height is multiplied by
`n` — the degree multiplied by `n`, read on the winding register. -/
noncomputable def coverAct (n : ℕ) (z : ℂ) : ℂ := ⟨z.re, n * z.im⟩

@[simp] theorem coverAct_re (n : ℕ) (z : ℂ) : (coverAct n z).re = z.re := rfl
@[simp] theorem coverAct_im (n : ℕ) (z : ℂ) : (coverAct n z).im = n * z.im := rfl

/-- **F — on the deck, the cover multiplies the winding number.** -/
theorem coverAct_deckHom (n : ℕ) (k : ℤ) : coverAct n (deckHom k) = deckHom ((n : ℤ) * k) := by
  apply Complex.ext <;> simp [deckHom]
  ring

/-- **F — the cover commutes with the ambient's exchange.** -/
theorem coverAct_comm_zUnifier (n : ℕ) (z : ℂ) :
    coverAct n (zUnifier z) = zUnifier (coverAct n z) := by
  apply Complex.ext <;> simp [zUnifier]

/-- **F — the cover commutes with the ambient's return.** -/
theorem coverAct_comm_gccCollapse (n : ℕ) (z : ℂ) :
    coverAct n (gccCollapse z) = gccCollapse (coverAct n z) := by
  apply Complex.ext <;> simp [gccCollapse]

/-- **F — THE COVERS RESPECT THE LANDING.** The image of a generated term under any cover is on the
weld. -/
theorem covers_respect_the_landing (n : ℕ) (c : ℝ) {q : GenF α} (h : GeneratedTerm q) (g : GenC α) :
    (coverAct n (spiral c q g)).re = 1 / 2 := by
  rw [coverAct_re]
  exact spiral_generated_content_is_on_the_weld c h g

/-- **F — the covers carry spiral points to spiral points**: the image of `spiral c q g` is
`spiral c q g'` for a winding `g'` of degree `n · degree g`. -/
theorem covers_carry_generated_terms_to_generated_terms (n : ℕ) (c : ℝ) (q : GenF α) (g : GenC α) :
    ∃ g' : GenC α, degree g' = (n : ℤ) * degree g ∧ coverAct n (spiral c q g) = spiral c q g' := by
  obtain ⟨g', hg'⟩ := (degree_surjective (α := α)) ((n : ℤ) * degree g)
  refine ⟨g', hg', ?_⟩
  apply Complex.ext
  · rw [coverAct_re, spiral_re, spiral_re]
  · rw [coverAct_im, spiral_im, spiral_im, hg']
    push_cast
    ring

/-- **F — so the heights stay in the pitch lattice.** Every height the covers reach from the spiral
is an integer multiple of the pitch. -/
theorem generated_heights_are_the_pitch_lattice (n : ℕ) (c : ℝ) (q : GenF α) (g : GenC α) :
    ∃ k : ℤ, (coverAct n (spiral c q g)).im = (k : ℝ) * pitch :=
  ⟨(n : ℤ) * degree g, by rw [coverAct_im, spiral_im]; push_cast; ring⟩

/-! ## §2 — each channel reads the one coordinate by its own length -/

/-- The **reading of a channel of length `ℓ`** on the closure coordinate. -/
noncomputable def channelRead (ℓ : ℝ) (z : ℂ) : ℂ := Complex.exp ((ℓ : ℂ) * z)

/-- **F — the spiral's reading is the golden channel's.** -/
theorem spiralRead_is_the_golden_channel (z : ℂ) : spiralRead z = channelRead systole z := rfl

/-- **F — a channel's reading never vanishes.** -/
theorem channelRead_ne_zero (ℓ : ℝ) (z : ℂ) : channelRead ℓ z ≠ 0 := Complex.exp_ne_zero _

/-- **F — the cover `frob n`, of length `log n`, reads `−s` as `n^{−s}`.** -/
theorem channelRead_log_is_the_cover_weight (n : ℕ) (hn : n ≠ 0) (s : ℂ) :
    channelRead (Real.log n) (-s) = (n : ℂ) ^ (-s) := by
  rw [RET.Convergence.DynamicalZetaFromPrimeOrbits.natCast_cpow_eq_orbit_exp n hn s]
  unfold channelRead
  ring_nf

/-- **F — a channel returns to the unit exactly on its own deck lattice** `(2πi/ℓ) · ℤ`. -/
theorem channelRead_eq_one_iff (ℓ : ℝ) (hℓ : ℓ ≠ 0) (z : ℂ) :
    channelRead ℓ z = 1 ↔ ∃ k : ℤ, z = (k : ℂ) * (2 * Real.pi * Complex.I / ℓ) := by
  have hℓc : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ
  unfold channelRead
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by field_simp; linear_combination hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hk]; field_simp⟩

/-- **F — the spiral's pitch lattice is the golden channel's deck.** -/
theorem the_pitch_lattice_is_the_golden_deck (k : ℤ) :
    (k : ℂ) * (2 * Real.pi * Complex.I / (systole : ℂ)) = deckHom k := by
  have hs : (systole : ℂ) ≠ 0 := by exact_mod_cast systole_pos.ne'
  have hw : (2 * Real.pi : ℂ) = (pitch : ℂ) * (systole : ℂ) := by exact_mod_cast pitch_weld.symm
  show _ = (k : ℂ) * ((pitch : ℂ) * Complex.I)
  rw [show (2 * Real.pi * Complex.I : ℂ) = (2 * Real.pi : ℂ) * Complex.I by ring, hw]
  field_simp

/-- **F — ζ IS EVERY CHANNEL READING ONE COORDINATE.** For `Re s > 1`, the self-covers `frob (n+1)`,
each reading `−s` by its own length, sum to `ζ(s)`. -/
theorem zeta_is_every_channel_reading_one_coordinate {s : ℂ} (hs : 1 < s.re) :
    ∑' n : ℕ, channelRead (Real.log ((n + 1 : ℕ) : ℝ)) (-s) = riemannZeta s := by
  rw [← RET.Convergence.TheLoopsSelfRelationsAreThePrimes.zeta_is_the_sum_over_the_self_covers hs]
  congr 1
  funext n
  unfold channelRead RET.Convergence.TheLoopsSelfRelationsAreThePrimes.lengthOf
  ring_nf

/-! ## §3 — the weld is common to all channels -/

theorem norm_channelRead (ℓ : ℝ) (z : ℂ) : ‖channelRead ℓ z‖ = Real.exp (ℓ * z.re) := by
  unfold channelRead
  rw [Complex.norm_exp]
  congr 1
  simp

/-- **F — THE WELD IS THE GEOMETRIC MEAN, FOR EVERY CHANNEL.** A channel's reading at `s` is the
geometric mean of its readings at the source `0` and the sink `1` exactly when `Re s = ½`. -/
theorem the_weld_is_the_geometric_mean_for_every_channel (ℓ : ℝ) (hℓ : ℓ ≠ 0) (s : ℂ) :
    ‖channelRead ℓ (-s)‖ ^ 2 = ‖channelRead ℓ 0‖ * ‖channelRead ℓ (-1)‖ ↔ s.re = 1 / 2 := by
  rw [norm_channelRead, norm_channelRead, norm_channelRead, ← Real.exp_nat_mul, ← Real.exp_add]
  simp only [neg_re, zero_re, one_re, mul_zero]
  rw [Real.exp_eq_exp]
  constructor
  · intro h
    have : ℓ * (2 * s.re - 1) = 0 := by push_cast at h; linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hℓ
    · linarith
  · intro h
    rw [h]
    push_cast
    ring

/-- **F — the exchange pairs every channel's reading to the sink's.** For every channel, the reading
at `s` times the reading at its exchange partner `zUnifier s` is the reading at the sink. -/
theorem the_exchange_pairs_every_channel_to_the_sink (ℓ : ℝ) (s : ℂ) :
    ‖channelRead ℓ (-(zUnifier s))‖ * ‖channelRead ℓ (-s)‖ = ‖channelRead ℓ (-1)‖ := by
  rw [norm_channelRead, norm_channelRead, norm_channelRead, ← Real.exp_add]
  congr 1
  simp [zUnifier]
  ring

/-! ## §4 — the spiral's generated terms are the golden channel's nodes -/

/-- The **node function of a channel**: `1` minus the channel's reading measured from the weld. -/
noncomputable def channelNode (ℓ : ℝ) (s : ℂ) : ℂ := 1 - channelRead ℓ (-(s - 1 / 2))

/-- **F — a channel's nodes are its deck lattice placed on the weld.** -/
theorem channelNode_eq_zero_iff (ℓ : ℝ) (hℓ : ℓ ≠ 0) (s : ℂ) :
    channelNode ℓ s = 0 ↔ ∃ k : ℤ, s = 1 / 2 + (k : ℂ) * (2 * Real.pi * Complex.I / ℓ) := by
  unfold channelNode
  rw [sub_eq_zero, eq_comm, channelRead_eq_one_iff ℓ hℓ]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨-k, by push_cast; linear_combination -hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨-k, by rw [hk]; push_cast; ring⟩

/-- **F — every node of every channel is on the weld.** -/
theorem channelNode_zeros_on_the_weld (ℓ : ℝ) (hℓ : ℓ ≠ 0) (s : ℂ) (h : channelNode ℓ s = 0) :
    s.re = 1 / 2 := by
  obtain ⟨k, hk⟩ := (channelNode_eq_zero_iff ℓ hℓ s).mp h
  rw [hk]
  have : ((k : ℂ) * (2 * Real.pi * Complex.I / ℓ)).re = 0 := by
    rw [show (2 * Real.pi * Complex.I / ℓ : ℂ) = ((2 * Real.pi / ℓ : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    simp
  simp [this]

/-- **F — THE SPIRAL'S GENERATED TERMS ARE THE GOLDEN CHANNEL'S NODES.** Every generated term, at every
winding and every bedrock scale, is a node of the golden channel. -/
theorem generated_terms_are_golden_nodes (c : ℝ) {q : GenF α} (h : GeneratedTerm q) (g : GenC α) :
    channelNode systole (spiral c q g) = 0 := by
  rw [channelNode_eq_zero_iff systole systole_pos.ne']
  refine ⟨degree g, ?_⟩
  rw [the_pitch_lattice_is_the_golden_deck]
  apply Complex.ext
  · rw [spiral_generated_content_is_on_the_weld c h g]
    simp [deckHom]
  · rw [spiral_im]
    simp [deckHom]

/-- **F — and every golden node is a height on the spiral's lattice, placed on the weld.** -/
theorem golden_nodes_are_the_weld_lattice (s : ℂ) :
    channelNode systole s = 0 ↔ ∃ k : ℤ, s = 1 / 2 + deckHom k := by
  rw [channelNode_eq_zero_iff systole systole_pos.ne']
  simp only [the_pitch_lattice_is_the_golden_deck]

/-! ## §5 — capstone -/

/-- **F (capstone) — THE CHANNELS READ ONE COORDINATE.**

(i) The covers act on the winding register, commute with the ambient's exchange and return, and keep
generated terms on the weld; the heights they reach stay in the pitch lattice.
(ii) The spiral's reading is the golden channel's, and each self-cover reads the same coordinate by
its own length; for `Re s > 1` those readings sum to `ζ(s)`.
(iii) For every channel, the weld is where the reading is the geometric mean of source and sink.
(iv) The spiral's generated terms are the golden channel's nodes, and every channel's nodes are on the
weld. -/
theorem the_channels_read_one_coordinate :
    (∀ (n : ℕ) (z : ℂ), coverAct n (zUnifier z) = zUnifier (coverAct n z) ∧
      coverAct n (gccCollapse z) = gccCollapse (coverAct n z)) ∧
    (∀ (n : ℕ) (c : ℝ) (q : GenF α), GeneratedTerm q → ∀ g : GenC α,
      (coverAct n (spiral c q g)).re = 1 / 2 ∧
      ∃ k : ℤ, (coverAct n (spiral c q g)).im = (k : ℝ) * pitch) ∧
    (∀ z : ℂ, spiralRead z = channelRead systole z) ∧
    (∀ s : ℂ, 1 < s.re →
      ∑' n : ℕ, channelRead (Real.log ((n + 1 : ℕ) : ℝ)) (-s) = riemannZeta s) ∧
    (∀ (ℓ : ℝ), ℓ ≠ 0 → ∀ s : ℂ,
      ‖channelRead ℓ (-s)‖ ^ 2 = ‖channelRead ℓ 0‖ * ‖channelRead ℓ (-1)‖ ↔ s.re = 1 / 2) ∧
    (∀ (ℓ : ℝ), ℓ ≠ 0 → ∀ s : ℂ, channelNode ℓ s = 0 → s.re = 1 / 2) ∧
    (∀ (c : ℝ) (q : GenF α), GeneratedTerm q → ∀ g : GenC α,
      channelNode systole (spiral c q g) = 0) :=
  ⟨fun n z => ⟨coverAct_comm_zUnifier n z, coverAct_comm_gccCollapse n z⟩,
   fun n c q h g => ⟨covers_respect_the_landing n c h g,
     generated_heights_are_the_pitch_lattice n c q g⟩,
   spiralRead_is_the_golden_channel,
   fun _ hs => zeta_is_every_channel_reading_one_coordinate hs,
   the_weld_is_the_geometric_mean_for_every_channel,
   channelNode_zeros_on_the_weld,
   fun c _ h g => generated_terms_are_golden_nodes c h g⟩

/-! ## Axiom footprint -/

#print axioms coverAct_deckHom
#print axioms coverAct_comm_zUnifier
#print axioms coverAct_comm_gccCollapse
#print axioms covers_respect_the_landing
#print axioms covers_carry_generated_terms_to_generated_terms
#print axioms generated_heights_are_the_pitch_lattice
#print axioms spiralRead_is_the_golden_channel
#print axioms channelRead_log_is_the_cover_weight
#print axioms channelRead_eq_one_iff
#print axioms the_pitch_lattice_is_the_golden_deck
#print axioms zeta_is_every_channel_reading_one_coordinate
#print axioms the_weld_is_the_geometric_mean_for_every_channel
#print axioms the_exchange_pairs_every_channel_to_the_sink
#print axioms channelNode_eq_zero_iff
#print axioms channelNode_zeros_on_the_weld
#print axioms generated_terms_are_golden_nodes
#print axioms golden_nodes_are_the_weld_lattice
#print axioms the_channels_read_one_coordinate

end RET.Convergence.TheChannelsReadOneCoordinate
