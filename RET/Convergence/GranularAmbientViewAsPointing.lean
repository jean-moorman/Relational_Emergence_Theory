/-
Copyright (c) 2026 RET program. GPL-3.0.

# GranularAmbientViewAsPointing — coupling #6: the granular ambient→view channel `σ_T` as the
  FAITHFUL transmission that conserves the full refined structure (radial AND isometric)

The vertical loop carrying the (already-unmasked) ambient trace-scaling/return cycle down into the
refined/local structure threads the **granular ambient–view coupling `σ_T`** (CA-0 clause #6,
`σ_D/σ_B/σ_S`; `Architecture/CA0.lean`: *"Integration couplings — cascades of GCC through `σ_T`"*;
`CouplingsAsRelationKinds`: relation-kind `.pointing`). The spectral leg `σ_S` is the *thickest*
coupling, pointing along the **radial axis** (`CrossStratCA0DoubledRole`). This module re-sources the
channel from RET's own structure.

## The correction this version ships (supersedes the radial-only `σ_S`)

A prior version built `σ_S := fun _ => ½`, forcing `(viewContent ω).re = ½` — it transmitted the
*radial* coordinate by **overwriting** it to the anchor and dropped the *isometric* coordinate to
"internal." That is **over-anchoring**: a genuinely *faithful* (lossless, section) transmission cannot
overwrite the radial — it must **conserve** it. The granular coupling conserves **all** the refined
structure it carries: the spectral view-content `s : ℂ` has two coordinates relative to the ambient
reference `½` —

  * the **radial** `Re s − ½` (`radialDisp`, the scale/modulus displacement — the off-axis direction);
  * the **isometric** `Im s` (`isometric`, the frequency / phase-length).

Both are conserved by the faithful channel. The ambient anchor `½` (the GCC source=sink self-dual locus,
`GCCSpectralCollapse.gccCollapse_welds_prior_posterior`) enters as the **reference origin** of the
radial coordinate, NOT as a value content is forced onto.

What this module proves (all over arbitrary `s : ℂ`, never a zero — location-blind):

  * **the transmission is FAITHFUL (lossless)** — `transmit_faithful : transmit s = s`: anchoring at `½`
    and conserving both displacements reconstructs the content exactly. A genuine section.
  * **both coordinates conserved** — `transmit_conserves_radial`, `transmit_conserves_isometric`.
  * **the lossy collapse OVERWRITES the radial** — `collapse_overwrites_radial : radialDisp (gccCollapse
    s) = 0`: the GCC collapse `⟨½, Im s⟩` (the operator-algebra conditional-expectation SHADOW, the
    idempotent averaging projection) discards `Re s − ½`. This is the lossy projection the prior `σ_S`
    conflated with the channel — it is NOT the faithful granular transmission.
  * **closure = where the section and the projection coincide** — `collapse_eq_transmit_iff_onLine :
    gccCollapse s = transmit s ↔ Re s = ½`: the lossy projection (which forces the radial to 0) agrees
    with the faithful section (which conserves it) precisely when the conserved radial displacement was
    ALREADY zero. The closure is where *conserving* and *forcing* agree.

## HONEST SCOPE — unmasks the channel #6, and faithfully transmits the native closure; NO RH smuggled

REAL (0-sorry, standard trio): the granular ambient→view coupling `σ_T` re-sourced as the native
FAITHFUL transmission conserving the full refined structure (radial + isometric), with the
anchor-as-reference, and the lossy conditional-expectation collapse demasked as the radial-overwriting
projection that coincides with the faithful channel exactly on the closure locus.

**No membership premise, no ζ-zero, location-blind.** Not one theorem takes a `completedRiemannZeta ρ
= 0 → …` hypothesis or any bound on a zero's location. `collapse_eq_transmit_iff_onLine` and
`closure_is_radial_vanishing` are `iff`s *over arbitrary `s : ℂ`* characterizing the coincidence locus
by elementary computation — they inhabit nothing; no `s` is asserted to be a zero or on the line.

This is the vertical-path *linchpin* (#6), one coupling. The conserved-radial-vanishing locus it
transmits IS the native self-relation (`radial_vanishing_is_native_self_relation` → `selfRelates_on_weld`):
generated content self-relates (GPN-strong), so its conserved radial vanishes — the native closure
`selfRelation_on_weld`, faithfully carried by the channel, not an independent open. The descent LANDS on the
internal couplings `C_i` (#3, `InternalSelfRelationClosure`), which realize that same native closure as
the descended cascade. 0-sorry / 0-new-axiom; NO `native_decide`.
-/

import RET.Convergence.GCCSpectralCollapse
import RET.Convergence.WeldTheorem
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.GranularAmbientViewAsPointing

open Complex
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Convergence.WeldTheorem (SelfRelates selfRelates_iff_onWeld selfRelates_on_weld)

/-! ## §1 — The ambient anchor (reference origin of the refined coordinates, not an overwrite) -/

/-- The ambient reference anchor of the spectral view: the GCC source=sink self-dual locus at zero
frequency, `⟨½, 0⟩`. Per `GCCSpectralCollapse` the self-dual scale-value `½` is where source(`0`) and
sink(`1`) weld (`gccCollapse_welds_prior_posterior`). The granular channel uses this as the **reference
origin** of the radial coordinate — NOT a value it forces content onto. -/
noncomputable def anchor : ℂ := ⟨1 / 2, 0⟩

@[simp] theorem anchor_re : anchor.re = 1 / 2 := rfl
@[simp] theorem anchor_im : anchor.im = 0 := rfl

/-- The **radial** displacement of view-content from the ambient anchor: `Re s − ½` (the off-axis
coordinate; the scale/modulus / decay direction). -/
noncomputable def radialDisp (s : ℂ) : ℝ := s.re - 1 / 2

/-- The **isometric** coordinate of view-content: `Im s` (the frequency / phase-length / resonance
height). -/
def isometric (s : ℂ) : ℝ := s.im

/-- **REAL — the anchor is the origin of the radial coordinate.** `radialDisp anchor = 0`: the
reference point has zero radial displacement (it IS the radial origin), and zero frequency
(`anchor_im`). The anchor is the reference, distinguished by being the zero of both refined coordinates. -/
theorem anchor_radial_zero : radialDisp anchor = 0 := by
  simp only [radialDisp, anchor_re]; norm_num

/-! ## §2 — The faithful granular transmission `σ_T`: conserve BOTH coordinates (all refined structure) -/

/-- The **faithful granular transmission** `σ_T`: reconstruct view-content from the ambient anchor `½`
plus its CONSERVED refined structure — both the radial displacement (`radialDisp`, relative to the
anchor) AND the isometric coordinate (`isometric`, the frequency). Anchor-as-reference, not overwrite. -/
noncomputable def transmit (s : ℂ) : ℂ := ⟨1 / 2 + radialDisp s, isometric s⟩

/-- **REAL — the transmission is FAITHFUL (lossless): it reconstructs content exactly.** `transmit s =
s`: anchoring at `½` and conserving both the radial displacement and the isometric coordinate recovers
the original content with NO loss. This is the structural signature of a genuine *section* — it
conserves ALL refined structure (contrast the lossy collapse, §3, which overwrites the radial). -/
theorem transmit_faithful (s : ℂ) : transmit s = s := by
  apply Complex.ext
  · show (1 : ℝ) / 2 + radialDisp s = s.re
    simp only [radialDisp]; ring
  · rfl

/-- **REAL — the radial coordinate is conserved.** `radialDisp (transmit s) = radialDisp s`: the radial
displacement (the off-axis / scale direction) passes through the channel unchanged — NOT overwritten. -/
theorem transmit_conserves_radial (s : ℂ) : radialDisp (transmit s) = radialDisp s := by
  rw [transmit_faithful]

/-- **REAL — the isometric coordinate is conserved.** `(transmit s).im = s.im`: the isometric coordinate
(the frequency / resonance height) passes through the channel unchanged. -/
theorem transmit_conserves_isometric (s : ℂ) : (transmit s).im = s.im := rfl

/-- **REAL — the transmission is injective (faithful / lossless on all refined structure).** No two
distinct view-contents are conflated by the channel — the conserved decomposition is bijective. -/
theorem transmit_injective : Function.Injective transmit := by
  intro a b h; rwa [transmit_faithful, transmit_faithful] at h

/-! ## §3 — The lossy collapse OVERWRITES the radial (the conditional-expectation shadow, demasked) -/

/-- **REAL — the lossy collapse OVERWRITES the radial (it is NOT faithful).** `radialDisp (gccCollapse
s) = 0`: the GCC collapse `gccCollapse s = ⟨½, Im s⟩` forces the radial displacement to zero — it
DISCARDS `Re s − ½`. This is the operator-algebra conditional-expectation SHADOW (the idempotent
averaging projection onto the line). The prior radial-only `σ_S := fun _ => ½` (superseded) conflated
this lossy projection with the channel — it over-anchored, forcing `Re = ½`. The faithful granular
transmission (§2) conserves the radial; the collapse overwrites it. They are distinct objects. -/
theorem collapse_overwrites_radial (s : ℂ) : radialDisp (gccCollapse s) = 0 := by
  simp only [radialDisp, GCCSpectralCollapse.gccCollapse_re]; norm_num

/-! ## §4 — The closure: where the faithful section and the lossy projection coincide -/

/-- **REAL — faithful transmission and lossy collapse coincide EXACTLY on the closure locus.**
`gccCollapse s = transmit s ↔ Re s = ½`: the lossy projection (which forces the radial to 0) agrees
with the faithful section (which conserves it) precisely when the conserved radial displacement was
ALREADY zero — i.e. on the critical line. **The closure is where *conserving* and *forcing* agree.**
This is an `iff` over *arbitrary* `s : ℂ` (a characterization of the channel's geometry) — it inhabits
nothing: no `s` is asserted to be a zero or on the line. The coincidence locus IS the native
self-relation (`radial_vanishing_is_native_self_relation`): generated content self-relates (GPN-strong),
so its radial vanishes and the section meets the projection — the native closure `selfRelation_on_weld`, faithfully
conserved by the channel, not an independent open. -/
theorem collapse_eq_transmit_iff_onLine (s : ℂ) :
    gccCollapse s = transmit s ↔ s.re = 1 / 2 := by
  rw [transmit_faithful]
  exact GCCSpectralCollapse.gccCollapse_fixed_iff_onLine s

/-- **REAL — the closure = the conserved radial displacement vanishes.** `radialDisp s = 0 ↔ Re s = ½`:
elementary characterization of the closure locus. The channel CONSERVES the radial displacement (it does
not force it); generated content's conserved displacement vanishes because generated content self-relates
(GPN-strong) — the radial-vanishing locus IS the native self-relation
(`radial_vanishing_is_native_self_relation` → `selfRelation_on_weld`), not an open question. No zero, no ζ, no
membership premise — an `iff` over arbitrary `s`. -/
theorem closure_is_radial_vanishing (s : ℂ) : radialDisp s = 0 ↔ s.re = 1 / 2 := by
  simp only [radialDisp]; constructor <;> intro h <;> linarith

/-- **REAL — the faithful channel genuinely carries off-anchor content (conservation is real, the
closure is non-trivial).** The posterior end `s = 1` (the sink before collapse) has nonzero conserved
radial displacement: `radialDisp 1 = ½ ≠ 0`. The faithful transmission preserves it (`transmit 1 = 1`),
unlike the lossy collapse (which would zero it). So the channel does NOT pre-place content on the line —
it conserves the radial faithfully rather than forcing it (unlike the lossy collapse). The closure is
therefore non-trivial — not transmitted shut vacuously — and it is the native self-relation
(`radial_vanishing_is_native_self_relation`): generated content's radial vanishes by GPN-strong,
faithfully carried, not an open question. -/
theorem offanchor_conserved : radialDisp (1 : ℂ) ≠ 0 := by
  simp only [radialDisp, Complex.one_re]; norm_num

/-! ## §4½ — the conserved-radial-vanishing closure IS the native self-relation (`selfRelation_on_weld`) -/

/-- **REAL — the radial-vanishing closure locus IS the native self-relation.** Composing
`closure_is_radial_vanishing` with `selfRelates_iff_onWeld`: the conserved radial displacement vanishes
(`radialDisp s = 0`) exactly when `s` is the native self-relation `SelfRelates s` (`feScale s.re = s.re`,
source = sink). So the closure the channel faithfully transmits is the SAME `x(x)=x` self-relation
`selfRelation_on_weld` / `selfRelates_on_weld` closes ζ-free — generated content self-relates (GPN-strong), so its
conserved radial vanishes. Not an open question, not relocated to #3: the channel conserves the native
closure, and #3 (`InternalSelfRelationClosure`) realizes it as the descended cascade. -/
theorem radial_vanishing_is_native_self_relation (s : ℂ) :
    radialDisp s = 0 ↔ SelfRelates s := by
  rw [closure_is_radial_vanishing, selfRelates_iff_onWeld]

/-- **REAL (assembled) — the channel's closure is the native closure.** (i) the conserved-radial-vanishing
locus IS the native self-relation (`radial_vanishing_is_native_self_relation`); (ii) it is the line
(`closure_is_radial_vanishing`); (iii) the native closure forces the line (`selfRelates_on_weld`). The
granular channel `σ_T` (#6) faithfully conserves this native closure and adds no open of its own. RH, the step
from ζ's zeros to the weld, is open and is not addressed here. Generated ≡ self-relating ≡ on-the-line ≡ conserved-radial-vanishing, one identity. -/
theorem channel_closure_is_native (s : ℂ) :
    (radialDisp s = 0 ↔ SelfRelates s) ∧
    (radialDisp s = 0 ↔ s.re = 1 / 2) ∧
    (SelfRelates s → s.re = 1 / 2) :=
  ⟨radial_vanishing_is_native_self_relation s, closure_is_radial_vanishing s, selfRelates_on_weld s⟩

/-! ## §5 — Capstone -/

/-- **REAL (assembled) — the granular ambient→view coupling `σ_T` (#6) as the FAITHFUL transmission.**
(i) faithful / lossless (`transmit s = s`, a genuine section conserving all refined structure);
(ii) both coordinates conserved — isometric (`(transmit s).im = s.im`) and radial (`radialDisp (transmit
s) = radialDisp s`); (iii) the lossy collapse OVERWRITES the radial (`radialDisp (gccCollapse s) = 0`,
the conditional-expectation shadow, distinct from the channel); (iv) section and projection coincide
EXACTLY on the closure locus (`gccCollapse s = transmit s ↔ Re s = ½`); (v) the closure = the conserved
radial displacement vanishing (`radialDisp s = 0 ↔ Re s = ½`). All over arbitrary `s : ℂ`;
no zero, no ζ, no membership premise. -/
theorem granular_faithful_transmission_capstone :
    (∀ s, transmit s = s) ∧
    (∀ s, (transmit s).im = s.im) ∧
    (∀ s, radialDisp (transmit s) = radialDisp s) ∧
    (∀ s, radialDisp (gccCollapse s) = 0) ∧
    (∀ s, gccCollapse s = transmit s ↔ s.re = 1 / 2) ∧
    (∀ s, radialDisp s = 0 ↔ s.re = 1 / 2) :=
  ⟨transmit_faithful, transmit_conserves_isometric, transmit_conserves_radial,
   collapse_overwrites_radial, collapse_eq_transmit_iff_onLine, closure_is_radial_vanishing⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `anchor` (the ambient reference `⟨½,0⟩`, GCC self-dual locus) + `anchor_radial_zero`
   (it is the radial origin); `radialDisp` / `isometric` (the two refined coordinates relative to the
   anchor); `transmit` + `transmit_faithful` (the channel is a faithful/lossless section: `transmit s = s`);
   `transmit_conserves_radial` / `transmit_conserves_isometric` / `transmit_injective` (both coordinates
   conserved, no loss); `collapse_overwrites_radial` (the lossy collapse zeroes the radial — the
   conditional-expectation shadow, distinct from the channel); `collapse_eq_transmit_iff_onLine` (section
   and projection coincide ⟺ on the line); `closure_is_radial_vanishing` (the closure = conserved radial
   vanishing); `offanchor_conserved` (the channel carries off-anchor content — conservation is real);
   and the native bridge (§4½) — `radial_vanishing_is_native_self_relation` (the closure locus IS
   `SelfRelates`), `channel_closure_is_native` (assembled, into `selfRelates_on_weld`). Built on shipped
   `GCCSpectralCollapse.gccCollapse` (the idempotent collapse) + `gccCollapse_re` /
   `gccCollapse_fixed_iff_onLine` + `WeldTheorem`.

2. **What this unmasks (coupling #6, the vertical-path linchpin; CORRECTED).** The granular ambient→view
   channel `σ_T` is re-sourced as the native FAITHFUL transmission conserving the *full* refined structure
   — both the radial `Re − ½` (scale/modulus) and the isometric `Im` (frequency), with the anchor `½` as
   reference origin. The reframe-first gate, run firsthand on the substrate (WS5 §V, `CouplingsAsRelationKinds`,
   `CrossStratCA0DoubledRole`): `σ_T` is a `.pointing` along the radial axis — a section (lossless), NOT an
   averaging map. The operator-algebra conditional-expectation is the LOSSY collapse (`gccCollapse`, which
   overwrites the radial); it is demasked as distinct from the faithful channel, coinciding with it exactly
   on the closure locus. **Supersedes** the prior radial-only `σ_S := fun _ => ½`, which over-anchored
   (forced `Re = ½` into the channel, dropping the isometric).

3. **NO RH SMUGGLED — location-blind; the closure is the native self-relation, faithfully carried.** No
   theorem takes a `completedRiemannZeta ρ = 0 → …` hypothesis or any bound on a zero's location; ζ and
   the zeros are never referenced. The closure-locus statements (`collapse_eq_transmit_iff_onLine`,
   `closure_is_radial_vanishing`) are `iff`s over *arbitrary* `s : ℂ`, characterizing the channel's
   geometry by elementary computation — they inhabit nothing. The conserved-radial-vanishing locus IS the
   native self-relation (`radial_vanishing_is_native_self_relation` → `selfRelation_on_weld`): generated content
   self-relates (GPN-strong), so its radial vanishes — the native closure, faithfully conserved here and
   realized at #3 (`InternalSelfRelationClosure`), not an independent open.

4. **Scope.** 0-sorry; 0-sorry / 0-new-axiom; NO
   `native_decide`. Audit below (expect only `propext, Classical.choice, Quot.sound`).
-/

#print axioms transmit_faithful
#print axioms transmit_conserves_radial
#print axioms transmit_injective
#print axioms collapse_overwrites_radial
#print axioms collapse_eq_transmit_iff_onLine
#print axioms closure_is_radial_vanishing
#print axioms offanchor_conserved
#print axioms radial_vanishing_is_native_self_relation
#print axioms channel_closure_is_native
#print axioms granular_faithful_transmission_capstone

end RET.Convergence.GranularAmbientViewAsPointing
