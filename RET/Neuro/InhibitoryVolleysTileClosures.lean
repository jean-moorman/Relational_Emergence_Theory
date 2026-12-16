/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.InhibitoryVolleysTileClosures — one backward volley splits a population into a
  verge cohort coherent within the quantum and a delayed cohort excluded for the quantum, so
  closures tile; and only the gate kind can co-act silently

The synchronization question, typed by the locus map before it is derived: order-4 content
routes to the emission coupling and provably cannot prevent a closure, so the gate kind is not
what evicts decks.  The object splits into two layers:

**Layer 1 — deck tiling (this module's ℝ core, width-generic).**  A *volley* is one backward
step of width `w` delivered across a population (`backStep`, shipped).  Then, by nothing but
the rebound/eviction dichotomy:

  * the population splits exactly by remainder (`verge_iff_remainder_le`): rebounded units and
    only they are left within `w` of closure;
  * the verge cohort's internal gaps are **exactly preserved** (`verge_gap_preserved`) and its
    spread is below the quantum (`verge_coherent`);
  * the delayed cohort is excluded from closure for exactly one quantum of common advance
    (`delayed_excluded_for_the_quantum`), while the verge cohort closes within it
    (`verge_closes_within_the_quantum`, threshold exact in `volleys_tile_closures`).

So closures bunch into windows of width `w` separated by dead zones of width `w`: **the volley
tiles the closure stream**, with the tile quantum the delivered width — `⅓`/`⅙` for the apical
kinds, `¼` for the shaft's own discharge (the mediation's quantum,
`MutualForcingNoSelfMediation.isometric_mediator_is_quarter_systole`).  Nothing here is a
model: every statement is the deck circle's arithmetic.

**Layer 2 — silent co-action (the 2T core, re-exported).**  A population can hold a *standing*
common rhythm only if its members' simultaneous bilateral action leaves no residue on shared
targets, and that is the shipped `MirrorPoleSynchrony` content: the composite `q·(−q)` is the
identity exactly on the order-4 class (`gate_coaction_is_silent`), while on central kinds the
residue is the mirror itself and on axial kinds an order-6 element
(`other_kinds_leave_residue`).  So the emission-gate kind is the unique kind whose population
can co-act without cross-contaminating — the possibility condition for a synchronous gate
population pacing what crosses.

## Honest scope

Forced here: the single-volley tiling (ℝ, complete) and the silent-co-action uniqueness (2T,
re-exported).  **Open, stated as open: asymptotic entrainment** — that repeated volleys drive
arbitrary initial dispersions to a single phase-locked state is a multi-volley dynamical claim
this module does not prove; the single-volley theorems bound one step of it.  Identified, not
derived: that measured gamma is this tiling.  The registered instrument signatures are the
tiling's own: closure-time bunching into windows of the delivered width, dead zones of the
same width behind each volley, and the two-layer prediction that closure tiling runs at the
apical widths while act-stream pacing runs at the emission gate — separable measurements.
-/

import RET.Neuro.InhibitionIsTheNegativeGenerator
import RET.Neuro.MirrorPoleSynchrony
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.InhibitoryVolleysTileClosures

open RET.Neuro.InhibitionIsTheNegativeGenerator (backStep eviction_regime rebound_regime)

/-! ## §1 — the volley's dichotomy is exact, in the remainder register -/

/-- **The remainder after a volley, both regimes.**  Rebounded: `w − D` (within the quantum).
Delayed: `1 − D + w` (grew by exactly the quantum). -/
theorem remainder_after_volley (w D : ℝ) :
    (D < w → 1 - backStep w D = w - D) ∧ (¬ D < w → 1 - backStep w D = 1 - D + w) := by
  constructor
  · intro h; rw [rebound_regime w D h]; ring
  · intro h; rw [eviction_regime w D h]; ring

/-- **The verge cohort is exactly the small-remainder cohort.**  A unit sits within one quantum
of closure after the volley precisely when it was rebounded — the volley sorts the population
by remainder with no overlap. -/
theorem verge_iff_remainder_le (w D : ℝ) (h0 : 0 ≤ D) (h1 : D < 1) (hw : 0 < w) :
    (1 - backStep w D ≤ w ↔ D < w) := by
  constructor
  · intro h
    by_contra hc
    have he := (remainder_after_volley w D).2 hc
    linarith
  · intro h
    have hr := (remainder_after_volley w D).1 h
    linarith

/-! ## §2 — the verge cohort is coherent: gaps exactly preserved, spread below the quantum -/

/-- **The volley preserves the verge cohort's internal gaps exactly.**  Rebounding is a common
translation on the cohort, so no relational content is disturbed in collecting it. -/
theorem verge_gap_preserved (w D₁ D₂ : ℝ) (h₁ : D₁ < w) (h₂ : D₂ < w) :
    backStep w D₁ - backStep w D₂ = D₁ - D₂ := by
  rw [rebound_regime w D₁ h₁, rebound_regime w D₂ h₂]; ring

/-- **And its spread is below the quantum**: every pair of rebounded units sits within `w` of
each other at the verge. -/
theorem verge_coherent (w D₁ D₂ : ℝ) (h₁0 : 0 ≤ D₁) (h₁ : D₁ < w) (h₂0 : 0 ≤ D₂)
    (h₂ : D₂ < w) : |backStep w D₁ - backStep w D₂| < w := by
  rw [verge_gap_preserved w D₁ D₂ h₁ h₂, abs_sub_lt_iff]
  constructor <;> linarith

/-! ## §3 — the tile: the next quantum of advance closes exactly the verge -/

/-- **The delayed cohort is excluded for exactly one quantum.**  No evicted unit closes within
the next `a < w` of common advance: the dead zone behind a volley has width the quantum. -/
theorem delayed_excluded_for_the_quantum (w D a : ℝ) (h1 : D < 1) (hD : ¬ D < w)
    (ha : a < w) : backStep w D + a < 1 := by
  rw [eviction_regime w D hD]
  linarith

/-- **The verge cohort closes within the quantum**: each rebounded unit's remainder is at most
`w`, attained under at most one quantum of common advance. -/
theorem verge_closes_within_the_quantum (w D : ℝ) (h0 : 0 ≤ D) (h : D < w) :
    1 - backStep w D ≤ w := by
  have hr := (remainder_after_volley w D).1 h
  linarith

/-- **The threshold is exact**: a rebounded unit closes under common advance `a` precisely when
`a` covers its (preserved) offset — closures inside the window occur in the cohort's original
order, compressed into one tile. -/
theorem verge_closure_threshold (w D a : ℝ) (h : D < w) :
    (1 ≤ backStep w D + a ↔ w - D ≤ a) := by
  rw [rebound_regime w D h]
  constructor <;> intro <;> linarith

/-! ## §4 — layer 2: only the gate kind co-acts silently -/

open RET.Neuro.BinaryTetrahedralUnits RET.Neuro.TwoTGateWidths

/-- **Bilateral co-action is silent exactly on the gate kind** (re-export): a modulation and
its mirror partner compose to the identity precisely at order 4 — the one class on which a
population can act in unison on shared targets and leave them unmodulated. -/
theorem gate_coaction_is_silent :
    ∀ q ∈ units, (RET.Neuro.MirrorPoleSynchrony.bilateral q = one ↔ order q = 4) :=
  RET.Neuro.MirrorPoleSynchrony.mirror_partner_cancels_iff_order_four

/-- **Every other kind leaves a residue** (re-export): the mirror itself on the central kinds,
an order-6 element on the axial ones.  A non-gate population cannot hold a standing common
rhythm without marching its targets. -/
theorem other_kinds_leave_residue :
    (∀ q ∈ units, (order q = 1 ∨ order q = 2) →
      RET.Neuro.MirrorPoleSynchrony.bilateral q = negOne) ∧
    (∀ q ∈ units, (order q = 3 ∨ order q = 6) →
      order (RET.Neuro.MirrorPoleSynchrony.bilateral q) = 6) :=
  ⟨RET.Neuro.MirrorPoleSynchrony.bilateral_central_is_mirror,
   RET.Neuro.MirrorPoleSynchrony.bilateral_axial_has_order_six⟩

/-! ## §5 — capstone -/

/-- **Inhibitory volleys tile closures, and only the gate kind co-acts silently.**
(i) A volley sorts a population exactly by remainder: rebounded units and only they sit within
one quantum of closure.
(ii) The verge cohort's gaps are exactly preserved and its spread is below the quantum.
(iii) The delayed cohort is excluded for exactly one quantum, while the verge closes within
it, in original order: closures bunch into a tile of width the quantum with a dead zone of the
same width behind it.
(iv) Bilateral co-action is residue-free exactly at order 4 — the emission-gate kind is the
unique kind whose population can pace shared targets in unison without modulating them. -/
theorem inhibitory_volleys_tile_closures :
    (∀ w D : ℝ, 0 ≤ D → D < 1 → 0 < w → (1 - backStep w D ≤ w ↔ D < w)) ∧
    (∀ w D₁ D₂ : ℝ, D₁ < w → D₂ < w →
      backStep w D₁ - backStep w D₂ = D₁ - D₂) ∧
    (∀ w D a : ℝ, D < 1 → ¬ D < w → a < w → backStep w D + a < 1) ∧
    (∀ w D a : ℝ, D < w → (1 ≤ backStep w D + a ↔ w - D ≤ a)) ∧
    (∀ q ∈ units, (RET.Neuro.MirrorPoleSynchrony.bilateral q = one ↔ order q = 4)) :=
  ⟨verge_iff_remainder_le, verge_gap_preserved, delayed_excluded_for_the_quantum,
   verge_closure_threshold, gate_coaction_is_silent⟩

/-! ## Axiom footprint -/

#print axioms remainder_after_volley
#print axioms verge_iff_remainder_le
#print axioms verge_gap_preserved
#print axioms verge_coherent
#print axioms delayed_excluded_for_the_quantum
#print axioms verge_closes_within_the_quantum
#print axioms verge_closure_threshold
#print axioms gate_coaction_is_silent
#print axioms other_kinds_leave_residue
#print axioms inhibitory_volleys_tile_closures

end RET.Neuro.InhibitoryVolleysTileClosures
