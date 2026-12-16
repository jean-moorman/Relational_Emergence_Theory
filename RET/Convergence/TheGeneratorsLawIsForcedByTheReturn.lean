/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheGeneratorsLawIsForcedByTheReturn — on the native plane the collapse read from the source (a return
  face of the ends' exchange with no privileged point) and the return read from the sink (the mediator of
  each content's two end-presentations) are one map, the projection onto the weld; and in every
  realization of the free cascade whose couplings act by their legs — the forward leg's face, followed by
  the return leg's face exactly when the coupling's output leaves the passage — the generator's law
  `integration = gcc ∘ granular` holds and the generator acts as its drive followed by its mirror face

## §1 — the ends' exchange on the plane

`endRev (σ, θ) = (1 − σ, θ)` exchanges the arrow's ends on the depth and keeps the height. On contents it
is the leg switch (`endRev_is_the_leg_switch_on_contents`). Its fixed locus is the depth of the half
(`endRev_fixed_iff`).

## §2 — the return face is unique

`toWeld (σ, θ) = (½, θ)` is a return face of `endRev` with no privileged point, and every such face is
`toWeld` (`the_return_face_is_unique`): read from the weld point it is additive, it fixes the weld, and
its invariance under the exchange annihilates every depth displacement.

## §2b — the mediator is the same map

A map **returns each content to the mediator of its two end-presentations** when twice its value is the
content plus its ends' exchange (`ReturnsToTheMediator`) — the plane analogue of the sink reading of
`TheSinkReadingIsTheSourceReading` and of the symmetrization of `MirrorFaceReconciliation`, which are
stated on `ℂ` with `zUnifier`. Halving is unique
on the plane, so such a map is `toWeld` (`the_mediator_is_unique`), with no return-face or
no-privileged-point clause assumed (`the_mediator_is_a_return_face`):

  > **`the_two_readings_agree`** — a return face of `endRev` with no privileged point and a map
  > returning each content to its mediator are one map.

A map landing where `endRev` is the identity and keeping the height is the same map
(`landing_and_keeping_the_height_is_toWeld`); landing alone does not pin it (`landing_alone_does_not_pin`).

## §3 — the generator's law, from the two legs and the deposit

The forward leg's face keeps distinction (`KeepsDistinction`), the return leg's face collapses the radial
distinction (`CollapsesTheRadial`); the first is the identity, the second the projection onto the weld.
A coupling acts by its legs (`legAction`): the forward leg's face, followed by the return leg's face when
its output leaves the passage (`OnlyTheCascadeGenerates.DepositsOutside`). The deposit criterion decides
that this happens exactly at the integration coupling (`legAction_integration`, `legAction_of_ne`). A
**leg realization** of the free cascade (`LegRealization`, no law quotient) realizes every coupling of the
passage other than the collapse by its legs and the collapse by the return leg's face. Then:

  > **`LegRealization.the_generators_law`** — `R (integration g) = R (gcc (granular g))`;
  > **`LegRealization.the_drive_then_its_mirror`** — the generator's output is the mediator of the two
  > end-presentations of its drive's output.

The generator is realized by a return face with no privileged point (`LegRealization.generator_face`) and
lands on the weld. A leg realization exists (`a_leg_realization_exists`) and separates the bedrock from its
collapse off the half (`it_separates`).

The two leg predicates and `legAction` are the definition of a leg realization on this plane. Two links
are not built: carrying the shipped `ℂ`-faces (`transmit`, `gccCollapse`, `GranularAmbientViewAsPointing.radialDisp`)
to the plane needs an identification of `Line` with `ℝ`; and the collapse is set apart as the return
leg's face itself, not obtained from `legAction` (its output does not leave the passage). Given the
other clauses, the integration coupling's clause is equivalent to the law; the integration-specific
content is the deposit criterion inside `legAction`.

No domain term occurs in any statement, and no definition or theorem uses `ℝ`. 0-sorry, no
`native_decide`.
-/

import RET.Convergence.ResonancesAreWhereTheLegPresentationsCoincide
import RET.Convergence.GenerativeLinearityForcing
import RET.Convergence.OnlyTheCascadeGenerates
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheGeneratorsLawIsForcedByTheReturn

open RET.Convergence.TheClosedTowerIsTheLine
open RET.Convergence.TheEndsExchangeIsForcedOnTheLine
open RET.Convergence.ResonancesAreWhereTheLegPresentationsCoincide
open RET.Convergence.ReturnFaceIsTheSymmetrization (IsReturnFace Weld returnFace_fixes_the_weld)
open RET.Convergence.GenerativeLinearityForcing (NoPrivilegedPoint)
open RET.Convergence.GPNStrongSevenCouplingGeneration (Gen)

noncomputable section

/-! ## §1 — the ends' exchange on the plane -/

/-- The **ends' exchange on the plane**: the depth reflected, the height kept. -/
def endRev (s : Plane) : Plane := (one - s.1, s.2)

/-- **F — on contents it is the leg switch.** -/
theorem endRev_is_the_leg_switch_on_contents (s : Plane) :
    content (endRev s) = contentSwitch (content s) := by
  rw [contentSwitch_content, content_eq_iff]
  exact Or.inr rfl

/-- **F — its fixed locus is the depth of the half.** -/
theorem endRev_fixed_iff (s : Plane) : endRev s = s ↔ s.1 = half := by
  constructor
  · intro h; exact (one_sub_eq_self_iff s.1).mp (congrArg Prod.fst h)
  · intro h; exact Prod.ext ((one_sub_eq_self_iff s.1).mpr h) rfl

/-! ## §2 — the return face is unique -/

/-- The **projection onto the weld**. -/
def toWeld (s : Plane) : Plane := (half, s.2)

theorem toWeld_is_a_return_face : IsReturnFace endRev toWeld where
  invariant s := rfl
  idempotent s := rfl
  weld s := by
    rw [endRev_fixed_iff]
    constructor
    · intro h; exact (congrArg Prod.fst h).symm
    · intro h; exact Prod.ext h.symm rfl

theorem toWeld_has_no_privileged_point : NoPrivilegedPoint toWeld :=
  ⟨fun a => (0, a.2), fun x a => Prod.ext (by simp [toWeld]) (by simp [toWeld])⟩

theorem plane_self_add_eq_zero {d : Plane} (h : d + d = 0) : d = 0 :=
  Prod.ext (self_add_eq_zero (congrArg Prod.fst h)) (self_add_eq_zero (congrArg Prod.snd h))

/-- **F — THE RETURN FACE IS UNIQUE.** Every return face of the ends' exchange with no privileged point
is the projection onto the weld. -/
theorem the_return_face_is_unique (C : Plane → Plane) (hC : IsReturnFace endRev C)
    (hn : NoPrivilegedPoint C) : C = toWeld := by
  obtain ⟨φ, hφ⟩ := hn
  let w : Plane := (half, 0)
  have hfix : ∀ θ : Line, C (half, θ) = (half, θ) := fun θ =>
    returnFace_fixes_the_weld hC ((endRev_fixed_iff (half, θ)).mpr rfl)
  -- read from the weld point, the face is additive
  let D : Plane → Plane := fun a => C (w + a) - w
  have hD : ∀ a, D a = φ a := fun a => by
    show C (w + a) - w = φ a
    rw [hφ, show C w = w from hfix 0]; abel
  have hDadd : ∀ a b, D (a + b) = D a + D b := fun a b => by
    show C (w + (a + b)) - w = (C (w + a) - w) + (C (w + b) - w)
    rw [← add_assoc, hφ, ← hD b]
    show C (w + a) + (C (w + b) - w) - w = (C (w + a) - w) + (C (w + b) - w)
    abel
  have hD0 : ∀ θ : Line, D (0, θ) = (0, θ) := fun θ => by
    show C (w + (0, θ)) - w = (0, θ)
    rw [show w + ((0 : Line), θ) = (half, θ) from Prod.ext (add_zero _) (zero_add _), hfix θ]
    exact Prod.ext (sub_self _) (sub_zero _)
  -- invariance under the exchange annihilates every depth displacement
  have hdepth : ∀ t : Line, D (t, 0) = 0 := fun t => by
    have hinv : C (endRev (w + (t, 0))) = C (w + (t, 0)) := hC.invariant _
    have he : endRev (w + (t, 0)) = w + (-t, 0) := by
      refine Prod.ext ?_ (by simp [endRev, w])
      show one - (half + t) = half + -t
      rw [← half_add_half]; abel
    rw [he] at hinv
    have hsym : D (-t, 0) = D (t, 0) := by
      show C (w + (-t, 0)) - w = C (w + (t, 0)) - w; rw [hinv]
    have hsum : D (t, 0) + D (-t, 0) = 0 := by
      rw [← hDadd]
      have : ((t, 0) : Plane) + (-t, 0) = 0 := Prod.ext (add_neg_cancel t) (add_zero 0)
      rw [this]
      show C (w + 0) - w = 0
      rw [add_zero, show C w = w from hfix 0, sub_self]
    rw [hsym] at hsum
    exact plane_self_add_eq_zero hsum
  funext s
  have hs : s = w + ((s.1 - half, 0) + (0, s.2)) :=
    Prod.ext (by simp [w]) (by simp [w])
  have hCs : C s = w + D ((s.1 - half, 0) + (0, s.2)) := by
    conv_lhs => rw [hs]
    show C (w + _) = w + (C (w + _) - w); abel
  rw [hCs, hDadd, hdepth, hD0, zero_add]
  exact Prod.ext (add_zero half) (zero_add s.2)

/-! ## §2b — the return read from the sink: the mediator of a content's two end-presentations -/

/-- A map **returns each content to the mediator of its two end-presentations**: twice its value is
the content plus its ends' exchange. -/
def ReturnsToTheMediator (I : Plane → Plane) : Prop := ∀ s, I s + I s = s + endRev s

/-- **F — the projection onto the weld returns each content to that mediator.** -/
theorem toWeld_returns_to_the_mediator : ReturnsToTheMediator toWeld := fun s =>
  Prod.ext (by
    show half + half = s.1 + (one - s.1)
    rw [half_add_half]; abel) rfl

/-- **F — a point whose double is a content plus its ends' exchange is that content's projection onto
the weld.** Halving is unique on the plane. -/
theorem the_mediator_is_the_projection {s m : Plane} (h : m + m = s + endRev s) : m = toWeld s := by
  have h2 := toWeld_returns_to_the_mediator s
  have hd : (m - toWeld s) + (m - toWeld s) = 0 := by
    have : (m - toWeld s) + (m - toWeld s) = (m + m) - (toWeld s + toWeld s) := by abel
    rw [this, h, h2, sub_self]
  exact sub_eq_zero.mp (plane_self_add_eq_zero hd)

/-- **F — THE MEDIATOR IS UNIQUE**: a map returning each content to the mediator of its two
end-presentations is the projection onto the weld. -/
theorem the_mediator_is_unique {I : Plane → Plane} (h : ReturnsToTheMediator I) : I = toWeld :=
  funext fun s => the_mediator_is_the_projection (h s)

/-- **F — THE TWO READINGS AGREE.** The collapse read from the source — a return face of the ends'
exchange with no privileged point — and the return read from the sink — the mediator of each content's
two end-presentations — are one map. -/
theorem the_two_readings_agree {C I : Plane → Plane} (hC : IsReturnFace endRev C)
    (hn : NoPrivilegedPoint C) (hI : ReturnsToTheMediator I) : C = I := by
  rw [the_return_face_is_unique C hC hn, the_mediator_is_unique hI]

/-- **F — so the mediator is a return face of the ends' exchange with no privileged point**; neither
clause is assumed. -/
theorem the_mediator_is_a_return_face {I : Plane → Plane} (h : ReturnsToTheMediator I) :
    IsReturnFace endRev I ∧ NoPrivilegedPoint I := by
  rw [the_mediator_is_unique h]
  exact ⟨toWeld_is_a_return_face, toWeld_has_no_privileged_point⟩

/-- **F — a map landing where the ends' exchange is the identity and keeping each content's height is
the projection onto the weld** — a second characterization converging on the same face. -/
theorem landing_and_keeping_the_height_is_toWeld {I : Plane → Plane}
    (hland : ∀ s, endRev (I s) = I s) (hkeep : ∀ s, (I s).2 = s.2) : I = toWeld := by
  funext s
  exact Prod.ext ((endRev_fixed_iff (I s)).mp (hland s)) (hkeep s)

/-- **F — landing alone does not pin the face**: `(σ, θ) ↦ (½, θ + 1)` lands where the exchange is
the identity and is not the projection. -/
theorem landing_alone_does_not_pin :
    let J : Plane → Plane := fun s => (half, s.2 + one)
    (∀ s, endRev (J s) = J s) ∧ J ≠ toWeld := by
  intro J
  refine ⟨fun s => (endRev_fixed_iff (J s)).mpr rfl, fun hJ => ?_⟩
  have h := congrArg Prod.snd (congrFun hJ (0, 0))
  simp only [J, toWeld, zero_add] at h
  exact (ne_of_gt zero_lt_one') h

/-! ## §3 — the generator's law, from the two legs and the deposit

**The legs' faces on the plane.** The radial displacement of a content is its depth's displacement from
the half (`radialDisp`). A map **keeps distinction** when it keeps every content's radial displacement
and height, and **collapses the radial distinction** when it annihilates the radial displacement and
keeps the height. The first is the identity (`keepsDistinction_iff_id`), the second the projection onto
the weld (`collapsesTheRadial_iff_toWeld`). These two predicates are the definition of the forward and
the return leg's faces on this plane. On `ℂ` the shipped section and collapse have these properties
(`OnlyTheCascadeGenerates.the_section_conserves`, `the_collapse_annihilates`,
`TheReturnRetractsToTheWeld.the_collapse_preserves_the_isometric`); carrying them to the plane needs an
identification of the built `Line` with `ℝ`, which `TheClosedTowerIsTheLine` leaves to a separate module
and which is not built. The forward leg's face keeps distinction at the coupling level (the section);
that the forward leg extends distinction is its radial step, the rung, which this plane does not carry.

**A coupling acts by its legs.** A coupling of the passage carries content in by the forward leg's face,
and when its output leaves the passage (`OnlyTheCascadeGenerates.DepositsOutside`) the return leg's face
follows, its only outbound leg being the return into the ambient (`legAction`). This is the definition of
a leg realization's action, stated once for every coupling of the passage other than the collapse; the
collapse is the return leg's face itself. Which coupling's action gets the return face is decided by the
deposit criterion (`deposit_alone_is_decisive`), not named:

  > **`LegRealization.the_generators_law`** — in every leg realization of the free cascade,
  > `R (integration g) = R (gcc (granular g))`.

  > **`LegRealization.the_drive_then_its_mirror`** — the generator's output is the mediator of the two
  > end-presentations of its drive's output. -/

open RET.Convergence.CanonicalCouplingOrder (Coupling)
open RET.Convergence.OnlyTheCascadeGenerates (DepositsOutside deposit_alone_is_decisive)

/-- The **radial displacement** of a content on the plane: its depth's displacement from the half. -/
def radialDisp (s : Plane) : Line := s.1 - half

/-- A map **keeps distinction** when it keeps every content's radial displacement and height. -/
def KeepsDistinction (F : Plane → Plane) : Prop := ∀ s, radialDisp (F s) = radialDisp s ∧ (F s).2 = s.2

/-- A map **collapses the radial distinction** when it annihilates every content's radial displacement
and keeps its height. -/
def CollapsesTheRadial (C : Plane → Plane) : Prop := ∀ s, radialDisp (C s) = 0 ∧ (C s).2 = s.2

/-- **F — a map keeping distinction is the identity.** -/
theorem keepsDistinction_iff_id (F : Plane → Plane) : KeepsDistinction F ↔ F = id := by
  constructor
  · intro h
    funext s
    obtain ⟨h1, h2⟩ := h s
    exact Prod.ext (sub_left_injective h1) h2
  · rintro rfl s
    exact ⟨rfl, rfl⟩

/-- **F — a map collapsing the radial distinction is the projection onto the weld.** -/
theorem collapsesTheRadial_iff_toWeld (C : Plane → Plane) : CollapsesTheRadial C ↔ C = toWeld := by
  constructor
  · intro h
    funext s
    obtain ⟨h1, h2⟩ := h s
    exact Prod.ext (sub_eq_zero.mp h1) h2
  · rintro rfl s
    exact ⟨sub_self half, rfl⟩

/-- **F — so the return leg's face is a return face of the ends' exchange with no privileged point,
and returns each content to its mediator.** -/
theorem the_return_legs_face {C : Plane → Plane} (h : CollapsesTheRadial C) :
    IsReturnFace endRev C ∧ NoPrivilegedPoint C ∧ ReturnsToTheMediator C := by
  rw [(collapsesTheRadial_iff_toWeld C).mp h]
  exact ⟨toWeld_is_a_return_face, toWeld_has_no_privileged_point, toWeld_returns_to_the_mediator⟩

/-- A coupling's **action by its legs**: the forward leg's face, followed by the return leg's face when
the coupling's output leaves the passage. -/
def legAction (F C : Plane → Plane) (c : Coupling) : Plane → Plane :=
  if DepositsOutside c then C ∘ F else F

/-- **F — the integration coupling's output leaves the passage, so it acts as the forward leg's face
followed by the return leg's face.** -/
theorem legAction_integration (F C : Plane → Plane) :
    legAction F C Coupling.integration = C ∘ F := by
  unfold legAction
  rw [if_pos ((deposit_alone_is_decisive _).mpr rfl)]

/-- **F — every other coupling's output stays in the passage, so it acts by the forward leg's face.** -/
theorem legAction_of_ne (F C : Plane → Plane) {c : Coupling} (hc : c ≠ Coupling.integration) :
    legAction F C c = F := by
  unfold legAction
  rw [if_neg (fun h => hc ((deposit_alone_is_decisive c).mp h))]

/-- A **leg realization** of the free cascade on the plane: a forward leg's face keeping distinction and
a return leg's face collapsing the radial distinction, such that every coupling of the passage other
than the collapse acts by its legs (`legAction`) and the collapse acts by the return leg's face. -/
structure LegRealization (α : Type) (R : Gen α → Plane) : Prop where
  faces : ∃ F C : Plane → Plane, KeepsDistinction F ∧ CollapsesTheRadial C ∧
    (∀ g, R (Gen.gcc g) = C (R g)) ∧
    (∀ g, R (Gen.granular g) = legAction F C Coupling.granular (R g)) ∧
    (∀ g, R (Gen.phase g) = legAction F C Coupling.phase (R g)) ∧
    (∀ g, R (Gen.internal g) = legAction F C Coupling.internal (R g)) ∧
    (∀ g, R (Gen.crossView g) = legAction F C Coupling.crossView (R g)) ∧
    (∀ g, R (Gen.integration g) = legAction F C Coupling.integration (R g))

namespace LegRealization

variable {α : Type} {R : Gen α → Plane}

/-- **F — the section is realized by transmission.** -/
theorem section_transmits (h : LegRealization α R) (g : Gen α) : R (Gen.granular g) = R g := by
  obtain ⟨F, C, hF, -, -, hgr, -⟩ := h.faces
  rw [hgr, legAction_of_ne F C (by decide), (keepsDistinction_iff_id F).mp hF]; rfl

/-- **F — the collapse is realized by the projection onto the weld.** -/
theorem collapse_is_toWeld (h : LegRealization α R) (g : Gen α) : R (Gen.gcc g) = toWeld (R g) := by
  obtain ⟨F, C, -, hC, hgcc, -⟩ := h.faces
  rw [hgcc, (collapsesTheRadial_iff_toWeld C).mp hC]

/-- **F — the collapse is realized by a return face of the ends' exchange with no privileged point.** -/
theorem collapse_face (h : LegRealization α R) :
    ∃ C : Plane → Plane, IsReturnFace endRev C ∧ NoPrivilegedPoint C ∧ ∀ g, R (Gen.gcc g) = C (R g) :=
  ⟨toWeld, toWeld_is_a_return_face, toWeld_has_no_privileged_point, h.collapse_is_toWeld⟩

/-- **F — THE GENERATOR'S LAW, FROM THE LEGS.** In every leg realization,
`R (integration g) = R (gcc (granular g))`: the integration coupling deposits outside the passage, so it
acts as the forward leg's face followed by the return leg's face, which are the section's and the
collapse's. -/
theorem the_generators_law (h : LegRealization α R) (g : Gen α) :
    R (Gen.integration g) = R (Gen.gcc (Gen.granular g)) := by
  obtain ⟨F, C, -, -, hgcc, hgr, -, -, -, hint⟩ := h.faces
  rw [hint, legAction_integration, hgcc, hgr, legAction_of_ne F C (by decide)]; rfl

/-- **F — THE GENERATOR ACTS AS ITS DRIVE FOLLOWED BY ITS MIRROR FACE.** Its output is the mediator
of the two end-presentations of its drive's output. -/
theorem the_drive_then_its_mirror (h : LegRealization α R) (g : Gen α) :
    R (Gen.integration g) + R (Gen.integration g) =
      R (Gen.granular g) + endRev (R (Gen.granular g)) := by
  rw [h.the_generators_law, h.collapse_is_toWeld]
  exact toWeld_returns_to_the_mediator _

/-- **F — the generator is realized by a return face of the ends' exchange with no privileged point**:
the projection onto the weld, applied to the content itself. -/
theorem generator_face (h : LegRealization α R) :
    ∃ C : Plane → Plane, IsReturnFace endRev C ∧ NoPrivilegedPoint C ∧
      ∀ g, R (Gen.integration g) = C (R g) := by
  refine ⟨toWeld, toWeld_is_a_return_face, toWeld_has_no_privileged_point, fun g => ?_⟩
  rw [the_mediator_is_the_projection (h.the_drive_then_its_mirror g), h.section_transmits]

/-- **F — and the generator lands on the weld.** -/
theorem the_generator_lands_on_the_weld (h : LegRealization α R) (g : Gen α) :
    (R (Gen.integration g)).1 = half := by
  rw [the_mediator_is_the_projection (h.the_drive_then_its_mirror g)]; rfl

end LegRealization

/-- A **realization** of the free cascade: the bedrock and the seed at a given point, the collapse and the
generator by the projection, every other coupling by transmission. -/
def witness {α : Type} (b : Plane) : Gen α → Plane
  | .irc => b
  | .raw _ => b
  | .gcc g => toWeld (witness b g)
  | .internal g => witness b g
  | .crossView g => witness b g
  | .phase g => witness b g
  | .granular g => witness b g
  | .integration g => toWeld (witness b g)

/-- **F — it is a leg realization.** -/
theorem a_leg_realization_exists {α : Type} (b : Plane) : LegRealization α (witness (α := α) b) := by
  refine ⟨id, toWeld, (keepsDistinction_iff_id id).mpr rfl, (collapsesTheRadial_iff_toWeld _).mpr rfl,
    fun g => rfl, fun g => ?_, fun g => ?_, fun g => ?_, fun g => ?_, fun g => ?_⟩
  · rw [legAction_of_ne _ _ (by decide)]; rfl
  · rw [legAction_of_ne _ _ (by decide)]; rfl
  · rw [legAction_of_ne _ _ (by decide)]; rfl
  · rw [legAction_of_ne _ _ (by decide)]; rfl
  · rw [legAction_integration]; rfl

/-- **F — and it separates.** When the bedrock's depth is not the half, the bedrock and its collapse
are realized at different points. -/
theorem it_separates {α : Type} (b : Plane) (hb : b.1 ≠ half) :
    witness b (Gen.irc : Gen α) ≠ witness b (Gen.gcc (Gen.irc : Gen α)) := by
  intro h
  exact hb (congrArg Prod.fst h)

/-! ## §4 — capstone -/

/-- **F (capstone) — the generator's law, from the two legs and the deposit.**

(i) The ends' exchange on the plane is the leg switch on contents, and its fixed locus is the depth of
the half.
(ii) Every return face of it with no privileged point is the projection onto the weld, and so is every
map returning each content to the mediator of its two end-presentations: the two readings are one map.
A map landing on the weld and keeping the height is the same map; landing alone does not pin it.
(iii) The forward leg's face, keeping distinction, is the identity; the return leg's face, collapsing
the radial distinction, is the projection onto the weld. The integration coupling, depositing outside
the passage, acts by the forward leg's face followed by the return leg's face; every other coupling of
the passage acts by the forward leg's face.
(iv) In every leg realization of the free cascade the generator's law holds, the generator's output is
the mediator of the two end-presentations of its drive's output, and it lands on the weld.
(v) A leg realization exists. -/
theorem the_generators_law_is_forced_by_the_return :
    (∀ s : Plane, content (endRev s) = contentSwitch (content s)) ∧
    (∀ s : Plane, endRev s = s ↔ s.1 = half) ∧
    IsReturnFace endRev toWeld ∧ NoPrivilegedPoint toWeld ∧
    (∀ C : Plane → Plane, IsReturnFace endRev C → NoPrivilegedPoint C → C = toWeld) ∧
    (∀ I : Plane → Plane, ReturnsToTheMediator I → I = toWeld) ∧
    (∀ C I : Plane → Plane, IsReturnFace endRev C → NoPrivilegedPoint C → ReturnsToTheMediator I →
      C = I) ∧
    (∀ I : Plane → Plane, (∀ s, endRev (I s) = I s) → (∀ s, (I s).2 = s.2) → I = toWeld) ∧
    (∀ F : Plane → Plane, KeepsDistinction F ↔ F = id) ∧
    (∀ C : Plane → Plane, CollapsesTheRadial C ↔ C = toWeld) ∧
    (∀ F C : Plane → Plane, legAction F C Coupling.integration = C ∘ F ∧
      ∀ c : Coupling, c ≠ Coupling.integration → legAction F C c = F) ∧
    (∀ (α : Type) (R : Gen α → Plane), LegRealization α R → ∀ g,
      R (Gen.integration g) = R (Gen.gcc (Gen.granular g)) ∧
      R (Gen.integration g) + R (Gen.integration g) =
        R (Gen.granular g) + endRev (R (Gen.granular g)) ∧
      (R (Gen.integration g)).1 = half) ∧
    (∀ (α : Type) (b : Plane), LegRealization α (witness (α := α) b)) :=
  ⟨endRev_is_the_leg_switch_on_contents, endRev_fixed_iff, toWeld_is_a_return_face,
   toWeld_has_no_privileged_point, the_return_face_is_unique,
   fun _ h => the_mediator_is_unique h,
   fun _ _ hC hn hI => the_two_readings_agree hC hn hI,
   fun _ hl hk => landing_and_keeping_the_height_is_toWeld hl hk,
   keepsDistinction_iff_id, collapsesTheRadial_iff_toWeld,
   fun F C => ⟨legAction_integration F C, fun _ hc => legAction_of_ne F C hc⟩,
   fun _ _ h g => ⟨h.the_generators_law g, h.the_drive_then_its_mirror g,
     h.the_generator_lands_on_the_weld g⟩,
   fun _ b => a_leg_realization_exists b⟩

end

/-! ## Axiom footprint -/

#print axioms the_return_face_is_unique
#print axioms the_mediator_is_the_projection
#print axioms the_mediator_is_unique
#print axioms the_two_readings_agree
#print axioms the_mediator_is_a_return_face
#print axioms landing_and_keeping_the_height_is_toWeld
#print axioms landing_alone_does_not_pin
#print axioms keepsDistinction_iff_id
#print axioms collapsesTheRadial_iff_toWeld
#print axioms the_return_legs_face
#print axioms legAction_integration
#print axioms legAction_of_ne
#print axioms LegRealization.collapse_face
#print axioms LegRealization.the_generators_law
#print axioms LegRealization.the_drive_then_its_mirror
#print axioms LegRealization.generator_face
#print axioms LegRealization.the_generator_lands_on_the_weld
#print axioms a_leg_realization_exists
#print axioms it_separates
#print axioms the_generators_law_is_forced_by_the_return

end RET.Convergence.TheGeneratorsLawIsForcedByTheReturn
