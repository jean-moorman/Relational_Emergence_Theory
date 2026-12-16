/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheArrowsEndsForceTheReflection — the reflection on the real axis is the exchange of the arrow's two
  ends: an exchange that swaps the ends and carries every forward advance to the return that undoes it
  is `σ ↦ a + b − σ`, and a map swapping two distinct ends with no privileged point that reverses the
  passage's direction is such an exchange; its weld is the ends' midpoint in every placement
  of the ends; read through any bridge reading it is the multiplicative exchange; and at the arrow's
  own ends it is `feScale`, which discharges `RestrictsToTheEndsExchange`

`TheSinkReadingIsTheSourceReading.the_exchange_is_forced_at_every_height` takes
`RestrictsToTheEndsExchange E` — `E σ = 1 − σ` on the real axis — as its first hypothesis. This
module replaces it by: `E` carries the real axis to itself and acts there as an exchange of the
arrow's two ends. The formula `1 − σ` is then derived from two facts about the arrow `0 → 1`:

* **its ends.** The source has degree `0` and the sink degree `1` (`source_degree`,
  `sink_degree`). Maps out of a finite carrier exist at every carrier exactly when its degree is `0`
  (`out_automatic_iff_degree_zero`), and maps into it exactly when its degree is positive
  (`in_automatic_iff_degree_pos`). At an end of the arrow, degree `0` is the empty end, out of which
  maps are automatic, and degree `1` the inhabited end, into which maps are automatic
  (`at_an_end_degree_is_the_automatic_direction`); read through the exchange, degree `0` is the
  degree whose exchange is `1` (`out_automatic_iff_exchanged_degree_one`).
* **the return undoes the forward advance.** An exchange of the ends carries each forward advance
  `x ↦ x + t` of the ruler to its return `x ↦ x − t` (`reverses_is_forward_to_return`), and that
  return composed after the advance is the identity (`return_undoes_forward`).

From these, `endsExchange_iff`: the exchange is `σ ↦ a + b − σ`. At the arrow's own ends it is
`feScale` (`at_the_arrows_ends`), and `RestrictsToTheEndsExchange` follows
(`restrictsToTheEndsExchange_from_the_arrow`), so the reflection on `ℂ` is forced with the arrow's
ends in place of the coordinate formula (`the_exchange_is_forced_by_the_arrow`). §11 removes the
remaining hypothesis that the exchange carries the real axis to itself: stated on the closure
coordinate, the ends fix the depth of the source's image and the weld fixes its winding
(`the_exchange_is_forced_on_the_closure_coordinate`). §12 removes the homogeneity premise
`NoPrivilegedPoint E`: the realized collapse fixes the weld point at every height, and an exchange of
the ends fixing the weld line is the reflection
(`the_exchange_is_forced_from_the_ends_and_the_realized_collapse`). §13 states the exchange as the
ambient's own — the same at every winding height, with prior and posterior coinciding somewhere —
and that alone is the reflection (`ambientExchange_is_zUnifier`); the realization, the weld line,
the absence of a privileged point and the real axis all follow (`ambientExchange_consequences`).
§14 states the collapse as the ambient's too — a return face of the exchange that keeps each point's
height — and it is `gccCollapse`, with its realization along every admitted leg following
(`the_ambients_exchange_and_collapse_are_forced`). §15 states the generator's face as the ambient's
return — landing where prior is posterior, keeping the height — which is the collapse; any
realization of the generator by a map landing in the ambient's weld puts every generated term at real
part `½` (`generated_content_is_on_the_ambient_exchanges_weld`).

## ⚠ AUDIT 2026-10-06 — uses the superseded radial coordinate

This module uses `IdempotentLawForcesTheFaceMultiplier.rad` or `TheRealizationIsTheSpiral.spiral` /
`collapseWitness`, whose radial coordinate is the displacement from one rung's weld with the bedrock at
a free value (audit in `IdempotentLawForcesTheFaceMultiplier`). The realization is re-founded on the
rung, its scale view and the winding in `TheRealizationIsTheSpiral` §2b; statements here resting on the
old coordinate are to be re-examined against it.

## Placement and orientation

The weld of the exchange is the midpoint of the ends (`endsExchange_fixed_iff`), which the
symmetrization reaches from every point (`symmetrization_lands_at_the_midpoint`). An affine change of
placement carries an exchange of the ends to an exchange of the placed ends
(`endsExchange_covariant`); the transport between any two placements carries the ends to the ends
and the weld to the weld (`every_placement_carries_the_weld`); and exchanging the labels of the two
ends changes nothing (`endsExchange_symm`). So the weld is the ends' midpoint whatever placement and
orientation is used, and `½` is its value when the source is placed at `0` and the sink at `1`.

## The two registers

The real axis of the closure coordinate is the depth ruler (`the_real_axis_is_the_depth_ruler`).
Through any bridge reading the exchange satisfies `R(e x) · R(x) = R(a) · R(b)`
(`the_exchange_read_multiplicatively`): on the scale register it is `y ↦ R(a)·R(b)/y`, fixed at the
geometric mean.

## What is proved (0-sorry, no `native_decide`)

Every statement named above, and the capstone `the_arrows_ends_force_the_reflection`.
-/

import RET.Convergence.TheSinkReadingIsTheSourceReading
import RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
import RET.Convergence.TheReturnClosesTheIsometricRegister
import RET.Convergence.CouplingLegsAndAmbientFaces
import RET.Convergence.MutualForcingNoSelfMediation
import RET.Neuro.ClosureCycleIsForcedAtEveryLevel
import RET.Convergence.TheLegRestsOnlyAtTheOrigin
import RET.Convergence.ThePitchIsTheLeastIsometricPeriod
import RET.Convergence.TheCircleForcesTheWindingReading
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheArrowsEndsForceTheReflection

open RET.Philosophy.PriorityFromInitiality (Source Sink)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (out_automatic_iff_isEmpty in_automatic_iff_nonempty)
open RET.Philosophy.MinimalityIsTheArrowsTwoEnds
  (IsAnEnd source_degree sink_degree the_ends_are_distinct trivial_degree_iff_is_an_end)
open RET.Convergence.RHConverterFixedPointAssembly (feScale zUnifier)
open RET.Convergence.GenerativeLinearityForcing (NoPrivilegedPoint)
open RET.Convergence.TheSinkReadingIsTheSourceReading
  (RestrictsToTheEndsExchange the_exchange_is_forced_at_every_height AdmittedLeg)
open RET.Convergence.ReturnFaceIsTheSymmetrization (IsReturnFace)
open RET.Convergence.GPNStrongReturnFlow (GenC)
open RET.Convergence.GPNStrongFullCouplingLaws (GenF gccF)
open RET.Convergence.IdempotentLawForcesTheFaceMultiplier (Realizes collapseWitness)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (Reading spiralRead spiralRead_ofReal)

/-! ## §1 — the arrow's ends: degree `0` is the empty end, degree `1` the inhabited end -/

/-- **F — maps out of a finite carrier exist at every carrier exactly when its degree is `0`.** -/
theorem out_automatic_iff_degree_zero (β : Type) [Fintype β] :
    (∀ γ : Type, Nonempty (β → γ)) ↔ Fintype.card β = 0 := by
  rw [out_automatic_iff_isEmpty, Fintype.card_eq_zero_iff]

/-- **F — maps into a finite carrier exist at every carrier exactly when its degree is positive.** -/
theorem in_automatic_iff_degree_pos (β : Type) [Fintype β] :
    (∀ γ : Type, Nonempty (γ → β)) ↔ 0 < Fintype.card β := by
  rw [in_automatic_iff_nonempty, Fintype.card_pos_iff]

/-- **F — read through the exchange, degree `0` is the degree whose exchange is `1`.** Maps out of a
finite carrier are automatic exactly when `feScale` of its degree is `1`. -/
theorem out_automatic_iff_exchanged_degree_one (β : Type) [Fintype β] :
    (∀ γ : Type, Nonempty (β → γ)) ↔ feScale (Fintype.card β : ℝ) = 1 := by
  rw [out_automatic_iff_degree_zero]
  unfold feScale
  constructor
  · intro h0
    rw [h0]
    norm_num
  · intro h1
    have h0 : (Fintype.card β : ℝ) = 0 := by linarith
    exact_mod_cast h0

/-- **F — at an end of the arrow, degree `0` is the empty end and degree `1` the inhabited end.** For a
carrier equivalent to the source or the sink: maps out of it are automatic exactly when its degree is
`0`, and maps into it are automatic exactly when its degree is `1`. -/
theorem at_an_end_degree_is_the_automatic_direction (β : Type) [Fintype β] (h : IsAnEnd β) :
    ((∀ γ : Type, Nonempty (β → γ)) ↔ Fintype.card β = 0) ∧
    ((∀ γ : Type, Nonempty (γ → β)) ↔ Fintype.card β = 1) := by
  have hle : Fintype.card β ≤ 1 := (trivial_degree_iff_is_an_end β).mpr h
  refine ⟨out_automatic_iff_degree_zero β, ?_⟩
  rw [in_automatic_iff_degree_pos]
  omega

/-- **F — the two ends, both readings.** The source has degree `0` and maps out of it are automatic;
the sink has degree `1` and maps into it are automatic; the two ends are distinct. -/
theorem the_ends_in_both_readings :
    (Fintype.card Source.{0} = 0 ∧ ∀ γ : Type, Nonempty (Source.{0} → γ)) ∧
    (Fintype.card Sink.{0} = 1 ∧ ∀ γ : Type, Nonempty (γ → Sink.{0})) ∧
    ¬ Nonempty (Source.{0} ≃ Sink.{0}) :=
  ⟨⟨source_degree, (out_automatic_iff_degree_zero _).mpr source_degree⟩,
   ⟨sink_degree, (in_automatic_iff_degree_pos _).mpr (by rw [sink_degree]; norm_num)⟩,
   the_ends_are_distinct⟩

/-! ## §2 — the exchange of the ends, forced -/

/-- An exchange **reverses** the ruler when it carries each forward advance by `t` to the return by
`t`. -/
def Reverses (e : ℝ → ℝ) : Prop := ∀ x t : ℝ, e (x + t) = e x - t

/-- An **exchange of the ends** `a` and `b`: it carries `a` to `b` and reverses. -/
structure EndsExchange (a b : ℝ) (e : ℝ → ℝ) : Prop where
  swaps : e a = b
  reverses : Reverses e

/-- **F — reversing IS carrying each forward advance to its return.** `e ∘ (· + t) = (· − t) ∘ e`
for every advance `t`. -/
theorem reverses_is_forward_to_return (e : ℝ → ℝ) :
    Reverses e ↔ ∀ t : ℝ, e ∘ (fun x => x + t) = (fun x => x + -t) ∘ e := by
  constructor
  · intro h t
    funext x
    simp only [Function.comp]
    rw [h x t]
    ring
  · intro h x t
    have hx := congrFun (h t) x
    simp only [Function.comp] at hx
    rw [hx]
    ring

/-- **F — and the return after the advance is the identity.** -/
theorem return_undoes_forward (t : ℝ) : (fun x : ℝ => x + -t) ∘ (fun x => x + t) = id := by
  funext x
  simp

/-- **F — a reversing map is `σ ↦ c − σ` for one constant `c`.** -/
theorem reverses_iff_reflection (e : ℝ → ℝ) : Reverses e ↔ ∃ c : ℝ, ∀ x, e x = c - x := by
  constructor
  · intro h
    refine ⟨e 0, fun x => ?_⟩
    have hx := h 0 x
    rw [zero_add] at hx
    exact hx
  · rintro ⟨c, hc⟩ x t
    rw [hc, hc]
    ring

/-- **F — THE EXCHANGE OF THE ENDS IS FORCED: it is `σ ↦ a + b − σ`.** -/
theorem endsExchange_iff (a b : ℝ) (e : ℝ → ℝ) :
    EndsExchange a b e ↔ ∀ x, e x = a + b - x := by
  constructor
  · rintro ⟨hs, hr⟩
    obtain ⟨c, hc⟩ := (reverses_iff_reflection e).mp hr
    have hca : c = a + b := by
      have ha := hc a
      rw [hs] at ha
      linarith
    intro x
    rw [hc, hca]
  · intro h
    exact ⟨by rw [h]; ring, (reverses_iff_reflection e).mpr ⟨a + b, h⟩⟩

/-- **F — it carries `b` back to `a`.** -/
theorem endsExchange_swaps_back {a b : ℝ} {e : ℝ → ℝ} (h : EndsExchange a b e) : e b = a := by
  rw [(endsExchange_iff a b e).mp h]
  ring

/-- **F — it is an involution.** -/
theorem endsExchange_involutive {a b : ℝ} {e : ℝ → ℝ} (h : EndsExchange a b e) (x : ℝ) :
    e (e x) = x := by
  rw [(endsExchange_iff a b e).mp h, (endsExchange_iff a b e).mp h]
  ring

/-- **F — its only fixed point is the midpoint of the ends.** -/
theorem endsExchange_fixed_iff {a b : ℝ} {e : ℝ → ℝ} (h : EndsExchange a b e) (x : ℝ) :
    e x = x ↔ x = (a + b) / 2 := by
  rw [(endsExchange_iff a b e).mp h]
  constructor <;> intro hx <;> linarith

/-- **F — the symmetrization lands at the midpoint from every point.** -/
theorem symmetrization_lands_at_the_midpoint {a b : ℝ} {e : ℝ → ℝ} (h : EndsExchange a b e)
    (x : ℝ) : (x + e x) / 2 = (a + b) / 2 := by
  rw [(endsExchange_iff a b e).mp h]
  ring

/-- **F — an exchange of the ends has no privileged point.** Its increment is `t ↦ −t`, the same at
every base point. -/
theorem endsExchange_noPrivilegedPoint {a b : ℝ} {e : ℝ → ℝ} (h : EndsExchange a b e) :
    NoPrivilegedPoint e :=
  ⟨fun t => -t, fun x t => by rw [h.reverses x t]; ring⟩

/-- **F — THE `reverses` CLAUSE FOLLOWS FROM THE NATIVE ONES.** A map of the ruler that swaps two
distinct ends, privileges no point, and reverses the passage's direction is an exchange of the ends:
its increment is additive and directed, hence linear
(`TheCircleForcesTheWindingReading.directed_additive_is_linear`), and the two ends fix its slope at
`−1`. -/
theorem endsExchange_of_the_ends {a b : ℝ} (hab : a ≠ b) {e : ℝ → ℝ} (h1 : e a = b) (h2 : e b = a)
    (hn : NoPrivilegedPoint e) (hdir : Antitone e) : EndsExchange a b e := by
  obtain ⟨φ, hφ⟩ := hn
  have hφ0 : ∀ t, φ t = e t - e 0 := fun t => by have := hφ 0 t; rw [zero_add] at this; linarith
  let g : ℝ →+ ℝ :=
    { toFun := fun x => e x - e 0
      map_zero' := sub_self _
      map_add' := fun x y => by
        show e (x + y) - e 0 = (e x - e 0) + (e y - e 0)
        rw [hφ x y, hφ0 y]; ring }
  have hg : Antitone g := fun x y hxy => by
    show e y - e 0 ≤ e x - e 0
    linarith [hdir hxy]
  have hlin : ∀ x, e x - e 0 = x * (e 1 - e 0) := fun x =>
    RET.Convergence.TheCircleForcesTheWindingReading.directed_additive_is_linear g (Or.inr hg) x
  have hk : e 1 - e 0 = -1 := by
    have ha := hlin a; have hb := hlin b
    rw [h1] at ha; rw [h2] at hb
    have : (a - b) * (e 1 - e 0 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hab
    · linarith
  refine ⟨h1, fun x t => ?_⟩
  have hx := hlin x; have hxt := hlin (x + t)
  rw [hk] at hx hxt
  linarith

/-! ## §3 — orientation and placement -/

/-- **F — the labels of the two ends can be exchanged.** An exchange of `a` and `b` is an exchange of
`b` and `a`. -/
theorem endsExchange_symm {a b : ℝ} {e : ℝ → ℝ} : EndsExchange a b e ↔ EndsExchange b a e := by
  rw [endsExchange_iff, endsExchange_iff]
  constructor <;> intro h x <;> rw [h] <;> ring

/-- An affine **placement** `x ↦ u·x + v`. -/
def place (u v x : ℝ) : ℝ := u * x + v

/-- **F — an exchange of the ends, carried by a placement, is an exchange of the placed ends.** -/
theorem endsExchange_covariant {a b u v : ℝ} (hu : u ≠ 0) {e : ℝ → ℝ} (h : EndsExchange a b e) :
    EndsExchange (place u v a) (place u v b) (fun y => place u v (e ((y - v) / u))) := by
  rw [endsExchange_iff] at h ⊢
  intro y
  rw [h]
  unfold place
  field_simp
  ring

/-- **F — a placement carries the midpoint of the ends to the midpoint of the placed ends.** -/
theorem place_midpoint (u v a b : ℝ) : place u v ((a + b) / 2) = (place u v a + place u v b) / 2 := by
  unfold place
  ring

/-- The **transport** between two placements of the ends. -/
noncomputable def transport (a b a' b' x : ℝ) : ℝ := a' + (x - a) * ((b' - a') / (b - a))

/-- **F — the transport between any two placements carries the ends to the ends and the weld to the
weld.** -/
theorem every_placement_carries_the_weld {a b : ℝ} (a' b' : ℝ) (hab : a ≠ b) :
    transport a b a' b' a = a' ∧ transport a b a' b' b = b' ∧
    transport a b a' b' ((a + b) / 2) = (a' + b') / 2 := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  refine ⟨?_, ?_, ?_⟩ <;> unfold transport
  · ring
  · field_simp
    ring
  · field_simp
    ring

/-! ## §4 — the two registers -/

/-- **F (re-exported) — the real axis of the closure coordinate is the depth ruler.** -/
theorem the_real_axis_is_the_depth_ruler (s : ℝ) :
    spiralRead (s : ℂ) =
      ((RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.scaleAddress s
        : ℝ) : ℂ) :=
  spiralRead_ofReal s

/-- **F — read through any bridge reading, the exchange is multiplicative.**
`R(e x) · R(x) = R(a) · R(b)`. -/
theorem the_exchange_read_multiplicatively {M : Type*} [CommMonoid M] (R : Reading ℝ M)
    {a b : ℝ} {e : ℝ → ℝ} (h : EndsExchange a b e) (x : ℝ) :
    R.read (e x) * R.read x = R.read a * R.read b := by
  rw [(endsExchange_iff a b e).mp h, ← R.compose, ← R.compose]
  congr 1
  ring

/-! ## §5 — at the arrow's own ends: `feScale`, and `RestrictsToTheEndsExchange` -/

/-- **F — at the arrow's own ends the exchange is `feScale`.** -/
theorem at_the_arrows_ends (e : ℝ → ℝ) :
    EndsExchange (Fintype.card Source.{0} : ℝ) (Fintype.card Sink.{0} : ℝ) e ↔
      ∀ σ, e σ = feScale σ := by
  rw [endsExchange_iff, source_degree, sink_degree]
  unfold feScale
  constructor <;> intro h σ <;> rw [h] <;> push_cast <;> ring

/-- **F — so its weld is `½`, in either orientation.** -/
theorem the_arrows_weld (e : ℝ → ℝ)
    (h : EndsExchange (Fintype.card Source.{0} : ℝ) (Fintype.card Sink.{0} : ℝ) e ∨
      EndsExchange (Fintype.card Sink.{0} : ℝ) (Fintype.card Source.{0} : ℝ) e) (x : ℝ) :
    e x = x ↔ x = 1 / 2 := by
  have h' : EndsExchange (Fintype.card Source.{0} : ℝ) (Fintype.card Sink.{0} : ℝ) e := by
    rcases h with h | h
    · exact h
    · exact endsExchange_symm.mpr h
  rw [endsExchange_fixed_iff h', source_degree, sink_degree]
  norm_num

/-- **F — `RestrictsToTheEndsExchange`, from the arrow.** A map on `ℂ` that carries the real axis to
itself, acting there as an exchange of the arrow's ends, restricts to `feScale`. -/
theorem restrictsToTheEndsExchange_from_the_arrow (E : ℂ → ℂ) (e : ℝ → ℝ)
    (hreal : ∀ σ : ℝ, E (σ : ℂ) = ((e σ : ℝ) : ℂ))
    (hends : EndsExchange (Fintype.card Source.{0} : ℝ) (Fintype.card Sink.{0} : ℝ) e) :
    RestrictsToTheEndsExchange E := by
  intro σ
  rw [hreal, (at_the_arrows_ends e).mp hends σ]

/-- **F — THE REFLECTION ON `ℂ`, FORCED WITH THE ARROW'S ENDS IN PLACE OF THE COORDINATE FORMULA.**
`the_exchange_is_forced_at_every_height` with its first hypothesis discharged by
`restrictsToTheEndsExchange_from_the_arrow`. -/
theorem the_exchange_is_forced_by_the_arrow {α : Type} (c : ℝ) (E C : ℂ → ℂ) (e : ℝ → ℝ)
    (hreal : ∀ σ : ℝ, E (σ : ℂ) = ((e σ : ℝ) : ℂ))
    (hends : EndsExchange (Fintype.card Source.{0} : ℝ) (Fintype.card Sink.{0} : ℝ) e)
    (hnpp : NoPrivilegedPoint E) (hC : IsReturnFace E C)
    (hleg : ∀ W : GenC α → ℂ, AdmittedLeg W → ∀ g : GenC α,
      Realizes gccF C (fun q : GenF α => collapseWitness c q + W g)) :
    ∀ s, E s = zUnifier s :=
  the_exchange_is_forced_at_every_height c E C
    (restrictsToTheEndsExchange_from_the_arrow E e hreal hends) hnpp hC hleg

/-! ## §6 — capstone -/

/-- **F (capstone) — the arrow's ends force the reflection.**

(i) At an end of the arrow, degree `0` is the empty end, out of which maps are automatic, and degree
`1` the inhabited end, into which maps are automatic.
(ii) Reversing is carrying each forward advance to the return that undoes it.
(iii) An exchange of the ends is `σ ↦ a + b − σ`; its only fixed point is the midpoint, which the
symmetrization reaches from every point; it has no privileged point.
(iv) The labels of the ends can be exchanged, and the transport between any two placements carries
the ends to the ends and the weld to the weld.
(v) Through any bridge reading the exchange is multiplicative.
(vi) At the arrow's own ends the exchange is `feScale`, with weld `½` in either orientation, and
`RestrictsToTheEndsExchange` follows. -/
theorem the_arrows_ends_force_the_reflection :
    (∀ (β : Type) [Fintype β], IsAnEnd β →
      ((∀ γ : Type, Nonempty (β → γ)) ↔ Fintype.card β = 0) ∧
      ((∀ γ : Type, Nonempty (γ → β)) ↔ Fintype.card β = 1)) ∧
    (∀ e : ℝ → ℝ, Reverses e ↔ ∀ t : ℝ, e ∘ (fun x => x + t) = (fun x => x + -t) ∘ e) ∧
    (∀ (a b : ℝ) (e : ℝ → ℝ), EndsExchange a b e ↔ ∀ x, e x = a + b - x) ∧
    (∀ (a b : ℝ) (e : ℝ → ℝ), EndsExchange a b e → ∀ x, e x = x ↔ x = (a + b) / 2) ∧
    (∀ (a b : ℝ) (e : ℝ → ℝ), EndsExchange a b e ↔ EndsExchange b a e) ∧
    (∀ a b a' b' : ℝ, a ≠ b → transport a b a' b' ((a + b) / 2) = (a' + b') / 2) ∧
    (∀ e : ℝ → ℝ,
      EndsExchange (Fintype.card Source.{0} : ℝ) (Fintype.card Sink.{0} : ℝ) e ↔
        ∀ σ, e σ = feScale σ) ∧
    (∀ (E : ℂ → ℂ) (e : ℝ → ℝ), (∀ σ : ℝ, E (σ : ℂ) = ((e σ : ℝ) : ℂ)) →
      EndsExchange (Fintype.card Source.{0} : ℝ) (Fintype.card Sink.{0} : ℝ) e →
        RestrictsToTheEndsExchange E) :=
  ⟨fun β _ h => at_an_end_degree_is_the_automatic_direction β h,
   reverses_is_forward_to_return,
   endsExchange_iff,
   fun a b e h x => endsExchange_fixed_iff h x,
   fun a b e => endsExchange_symm,
   fun a b a' b' hab => (every_placement_carries_the_weld a' b' hab).2.2,
   at_the_arrows_ends,
   restrictsToTheEndsExchange_from_the_arrow⟩

/-! # Part II — the advance the exchange reverses is the return cascade's own step

Part I's `Reverses` is stated for translations of the depth ruler. Part II shows those translations
are the return cascade's own steps, in three theorems:

* **§7 the legs.** The outward leg is the advance `legStep = ½ + ½·pitch·i` of the closure
  coordinate: its reading is `−φ` (`spiralRead_legStep`); its return is `−legStep`, read as `ψ`
  (`spiralRead_return_leg_is_psi`); two legs are one full closure `1 + pitch·i`, read as `φ²`
  (`two_legs_are_one_closure`, `spiralRead_two_legs`). Its real part is the depth advance `½`, and an
  exchange of the ends carries it to its return (`the_exchange_carries_each_leg_to_its_return`).
* **§8 the loop step.** A return-cascade term lifted along the full-closure diagonal,
  `coverLift g = degree g · (1 + pitch·i)`, advances by two legs per forward step and retreats by two
  per return (`coverLift_fwd`, `coverLift_ret`), is invariant under the closure
  (`coverLift_respects`), reads as the rung scale `scaleAddress (degree g)`
  (`coverLift_reads_the_rung`), and differs from the spiral's winding by whole rungs
  (`coverLift_and_winding_differ_by_whole_rungs`). And it is forced: any lift that is `0` at the
  bedrock and the seed, unchanged by the closure, multiplies the reading at each forward step by a
  leg's generator stretch that does not retreat, and advances its isometric part forward by no more
  than any positive isometric period, is `coverLift` (`the_lift_by_the_loops_steps_is_coverLift`); the
  factor `φ²` (`LiftsByTheLoopsSteps.full_closure`) and the advance by the pitch
  (`LiftsByTheLoopsSteps.winds_once`) are theorems. The factor `φ²` is exactly one rung of depth
  (`full_closure_factor_is_one_rung`) and fixes the step's winding up to whole turns
  (`full_closure_fixes_the_winding_up_to_whole_turns`); winding once makes the isometric part the
  loop's own winding (`the_isometric_part_is_the_winding`, through
  `TheRealizationIsTheSpiral.the_isometric_leg_is_unique`).
* **§9 the continuum.** Reversing only the legs' lattice of advances does not force the reflection
  (`legs_alone_do_not_force`); the ruler's forced content includes an advance off that lattice, the
  mediator `√φ = scaleAddress ¼` (`the_mediator_is_an_advance_off_the_leg_lattice`); and reversing
  every advance carrying one scale to another is exactly `Reverses`
  (`reversesEveryScaleAdvance_iff`). So an exchange of the ends stated through the ruler's own
  advances is Part I's exchange (`endsExchangeOfTheRuler_iff`), and the reflection on `ℂ` is forced
  from it (`the_exchange_is_forced_by_the_arrows_ruler`). -/

open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (pitch pitch_pos pitch_weld spiralRead_add spiralRead_zero spiralRead_eq_one_iff)
open RET.Convergence.GPNStrongIntegerBase (degree degree_fwd degree_ret degree_respects)
open RET.Convergence.GPNStrongReturnFlow (ReturnRel)
open RET.Convergence.SevenCouplingTower (TowerLevel)
open RET.Convergence.TheDeckIsTheDegreeSpectrum (winding)

/-- The ruler's `φ` (`UniversalScaleAddressOneParameter.phi`). -/
local notation "φr" => RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi
/-- The ruler's generator, the systole. -/
local notation "sys" => RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.systole
/-- The scale address. -/
local notation "addrS" => RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.scaleAddress

/-! ## §7 — the legs are advances of the closure coordinate -/

/-- The **outward leg's advance** on the closure coordinate: half a rung and half a winding. It is
`depth 1 + (depth 1 · pitch) · i`, the first leg's depth and cover position
(`TheLiftIsTheDepth.legStep_is_the_first_legs_position`, downstream of this module). -/
noncomputable def legStep : ℂ := (1 / 2 : ℂ) + (1 / 2 : ℂ) * ((pitch : ℂ) * Complex.I)

/-- **F — its depth part is `½`.** -/
theorem legStep_re : legStep.re = 1 / 2 := by
  simp [legStep]

/-- **F — its winding part is half a pitch.** -/
theorem legStep_im : legStep.im = pitch / 2 := by
  simp [legStep]
  ring

/-- **F — THE OUTWARD LEG IS THE ADVANCE `legStep`.** Its reading is `−φ`: the systole takes the
half-rung to `log φ` and, by `pitch · systole = 2π`, the half-winding to `π`. -/
theorem spiralRead_legStep : spiralRead legStep = -((φr : ℝ) : ℂ) := by
  have hs : ((sys : ℝ) : ℂ) = 2 * ((Real.log φr : ℝ) : ℂ) := by
    show ((2 * Real.log φr : ℝ) : ℂ) = _
    push_cast; ring
  have hw : ((pitch : ℝ) : ℂ) * ((sys : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by
    exact_mod_cast pitch_weld
  have h1 : ((sys : ℝ) : ℂ) * legStep = ((Real.log φr : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I := by
    unfold legStep
    linear_combination (1 / 2 : ℂ) * hs + (1 / 2 : ℂ) * Complex.I * hw
  unfold spiralRead
  rw [h1, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp,
    Real.exp_log RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection.phi_pos]
  ring

/-- **F — its return is the advance `−legStep`, which undoes it.** -/
theorem spiralRead_return_leg : spiralRead (-legStep) * spiralRead legStep = 1 := by
  rw [← spiralRead_add, neg_add_cancel, spiralRead_zero]

/-- **F — and the return reads as `ψ`**, the inverse of the outward leg's `−φ`
(`CouplingLegsAndAmbientFaces.psi_is_inv_outward`). -/
theorem spiralRead_return_leg_is_psi :
    spiralRead (-legStep) = ((RET.Convergence.GL2ZMobiusOrbits.psi : ℝ) : ℂ) := by
  have hφ : (φr : ℝ) = RET.Convergence.GL2ZMobiusOrbits.phi := rfl
  have hp : RET.Convergence.GL2ZMobiusOrbits.psi * (-RET.Convergence.GL2ZMobiusOrbits.phi) = 1 :=
    RET.Convergence.CouplingLegsAndAmbientFaces.psi_is_inv_outward
  have hpc : ((RET.Convergence.GL2ZMobiusOrbits.psi : ℝ) : ℂ) * (-((φr : ℝ) : ℂ)) = 1 := by
    rw [hφ]; exact_mod_cast hp
  have hne : (-((φr : ℝ) : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < φr :=
      RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection.phi_pos
    exact neg_ne_zero.mpr (by exact_mod_cast this.ne')
  have h := spiralRead_return_leg
  rw [spiralRead_legStep] at h
  exact mul_right_cancel₀ hne (h.trans hpc.symm)

/-- **F — two legs are one full closure**: one rung and one winding. -/
theorem two_legs_are_one_closure : legStep + legStep = 1 + (pitch : ℂ) * Complex.I := by
  unfold legStep; ring

/-- **F — read as `φ²`**, the full-closure multiplier. -/
theorem spiralRead_two_legs : spiralRead (legStep + legStep) = ((φr ^ 2 : ℝ) : ℂ) := by
  rw [spiralRead_add, spiralRead_legStep]
  push_cast
  ring

/-- **F — an exchange of the ends carries each leg's depth advance to its return.** -/
theorem the_exchange_carries_each_leg_to_its_return {a b : ℝ} {e : ℝ → ℝ} (h : EndsExchange a b e)
    (x : ℝ) : e (x + legStep.re) = e x + (-legStep).re := by
  rw [h.reverses x, Complex.neg_re]
  ring

/-! ## §8 — the return cascade's step, on the cover and on the weld -/

/-- The **cover lift** of a return-cascade term: its degree taken along the full-closure diagonal
`1 + pitch·i`. -/
noncomputable def coverLift {α : Type} (g : GenC α) : ℂ :=
  ((degree g : ℤ) : ℂ) * (1 + (pitch : ℂ) * Complex.I)

/-- **F — a forward step advances the cover lift by two legs.** -/
theorem coverLift_fwd {α : Type} (L : TowerLevel) (x : GenC α) :
    coverLift (GenC.fwd L x) = coverLift x + (legStep + legStep) := by
  unfold coverLift
  rw [two_legs_are_one_closure, degree_fwd]
  push_cast
  ring

/-- **F — a return step retreats it by two legs.** -/
theorem coverLift_ret {α : Type} (L : TowerLevel) (x : GenC α) :
    coverLift (GenC.ret L x) = coverLift x - (legStep + legStep) := by
  unfold coverLift
  rw [two_legs_are_one_closure, degree_ret]
  push_cast
  ring

/-- **F — the closure `fwd ∘ ret = id` moves it not at all.** -/
theorem coverLift_respects {α : Type} {a b : GenC α} (h : ReturnRel a b) :
    coverLift a = coverLift b := by
  unfold coverLift
  rw [degree_respects h]

/-- **F — its depth part is the degree: one rung per net forward step.** -/
theorem coverLift_re {α : Type} (g : GenC α) : (coverLift g).re = (degree g : ℝ) := by
  simp [coverLift]

/-- **F — its winding part is the spiral's winding.** -/
theorem coverLift_im {α : Type} (g : GenC α) : (coverLift g).im = (winding g).im := by
  rw [RET.Convergence.TheReturnClosesTheIsometricRegister.winding_eq]
  simp [coverLift]

/-- **F — it reads as the rung scale.** The winding part reads `1`, so the reading is
`scaleAddress (degree g)`. -/
theorem coverLift_reads_the_rung {α : Type} (g : GenC α) :
    spiralRead (coverLift g) = ((addrS (degree g : ℝ) : ℝ) : ℂ) := by
  have hsplit : coverLift g
      = (((degree g : ℝ)) : ℂ) + ((degree g : ℤ) : ℂ) * ((pitch : ℂ) * Complex.I) := by
    unfold coverLift; push_cast; ring
  have hwind : spiralRead (((degree g : ℤ) : ℂ) * ((pitch : ℂ) * Complex.I)) = 1 :=
    (spiralRead_eq_one_iff _).mpr ⟨degree g, rfl⟩
  rw [hsplit, spiralRead_add, hwind, mul_one, spiralRead_ofReal]

/-- Two points of the closure coordinate **differ by whole rungs** when their difference is an
integer on the depth axis. -/
def DifferByWholeRungs (z w : ℂ) : Prop := ∃ n : ℤ, z - w = (n : ℂ)

/-- **F — the cover lift and the spiral's winding differ by whole rungs**: by the degree. -/
theorem coverLift_and_winding_differ_by_whole_rungs {α : Type} (g : GenC α) :
    DifferByWholeRungs (coverLift g) (winding g) := by
  refine ⟨degree g, ?_⟩
  rw [RET.Convergence.TheReturnClosesTheIsometricRegister.winding_eq]
  unfold coverLift
  ring

open RET.Convergence.TheLegRestsOnlyAtTheOrigin (IsALegsGeneratorStretch isALegsGeneratorStretch_iff)
open RET.Convergence.ThePitchIsTheLeastIsometricPeriod
  (IsometricPeriod isometric_period_iff pitch_is_the_least_isometric_period)

/-- A lift of the return cascade into the closure coordinate is **a lift by the loop's own steps**
when it is `0` at the bedrock and at the seed, is unchanged by the closure `fwd ∘ ret = id`, multiplies
the reading at each forward step by a leg's generator stretch that does not retreat, and advances its
isometric part at each forward step forward and by no more than any positive isometric period.

The non-retreat clause `1 ≤ r` is not derived here: it selects the expanding member of the generator's
pair `{φ², φ⁻²}` (`the_contracting_stretch_is_a_legs_too`). Its native ground is that the forward leg
extends distinction — the radial register cannot mediate itself and so cannot cross back
(`MutualForcingNoSelfMediation`); deriving the clause from that is open.

The clause `advances_least` bounds each forward step's isometric advance by every positive isometric
period, so by the least one, the pitch (`pitch_is_the_least_isometric_period`). `winding` is
defined as `deckHom ∘ degree`, so the winding of a cascade term of degree `n : ℕ` is
`depth (2n) · pitch · i` (`TheLiftIsTheDepth.the_winding_is_the_cover_position`, downstream of this
module); `coverLift`'s imaginary part is the winding's (`coverLift_im`). -/
structure LiftsByTheLoopsSteps {α : Type} (W : GenC α → ℂ) : Prop where
  bedrock : W GenC.irc = 0
  seed : ∀ a : α, W (GenC.raw a) = 0
  closure : ∀ a b : GenC α, ReturnRel a b → W a = W b
  stretches_by_a_leg : ∀ (L : TowerLevel) (x : GenC α), ∃ r : ℝ, 1 ≤ r ∧ IsALegsGeneratorStretch r ∧
    spiralRead (W (GenC.fwd L x)) = (r : ℂ) * spiralRead (W x)
  advances_forward : ∀ (L : TowerLevel) (x : GenC α), 0 < (W (GenC.fwd L x)).im - (W x).im
  advances_least : ∀ (L : TowerLevel) (x : GenC α) (κ : ℝ), 0 < κ → IsometricPeriod κ →
    (W (GenC.fwd L x)).im - (W x).im ≤ κ

/-- **F — one forward step multiplies the reading by `φ²`**: a leg's generator stretch that does not
retreat is `φ²` (`TheLegRestsOnlyAtTheOrigin.isALegsGeneratorStretch_iff`). -/
theorem LiftsByTheLoopsSteps.full_closure {α : Type} {W : GenC α → ℂ} (h : LiftsByTheLoopsSteps W)
    (L : TowerLevel) (x : GenC α) :
    spiralRead (W (GenC.fwd L x)) = ((φr ^ 2 : ℝ) : ℂ) * spiralRead (W x) := by
  obtain ⟨r, hr1, hr, hW⟩ := h.stretches_by_a_leg L x
  have hφ : r = RET.Convergence.GL2ZMobiusOrbits.phi ^ 2 := (isALegsGeneratorStretch_iff hr1).mp hr
  rw [hW, hφ]
  rfl

/-- **F — the non-retreat clause is load-bearing**: `ψ² = φ⁻²`, the generator's contracting
eigenvalue, is also a leg's generator stretch, and it is below one. -/
theorem the_contracting_stretch_is_a_legs_too :
    IsALegsGeneratorStretch (RET.Convergence.GL2ZMobiusOrbits.psi ^ 2) ∧
      RET.Convergence.GL2ZMobiusOrbits.psi ^ 2 < 1 := by
  open RET.Convergence.GL2ZMobiusOrbits in
  refine ⟨⟨Mφ, ![psi, 1], det_Mφ, RET.Convergence.TheLegRestsOnlyAtTheOrigin.Mφ_rests_only_at_the_origin,
    fun h => by simpa using congrFun h 1, ?_⟩, ?_⟩
  · have hs : psi * psi = psi + 1 := by
      have h1 := phi_add_psi; have h2 := phi_mul_psi; nlinarith
    ext i; fin_cases i <;>
      simp [Mφ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> nlinarith
  · have h1 := phi_add_psi; have h2 := phi_mul_psi; have h3 := one_lt_phi
    nlinarith

/-- **F — the full-closure factor fixes a step's winding up to whole turns.** If the reading is
multiplied by `φ²`, the isometric part advances by a whole number of pitches: the reading cannot see
whole windings, so the least-advance clause selects the deck generator among the advances it allows. -/
theorem full_closure_fixes_the_winding_up_to_whole_turns (z w : ℂ)
    (h : spiralRead w = ((φr ^ 2 : ℝ) : ℂ) * spiralRead z) :
    ∃ n : ℤ, w.im = z.im + n * pitch := by
  have h1 : spiralRead (1 : ℂ) = ((φr ^ 2 : ℝ) : ℂ) := by
    have h1' := spiralRead_ofReal 1
    push_cast at h1'
    rw [h1', RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection.scaleAddress_one]
  have hz : spiralRead (z + 1) ≠ 0 := Complex.exp_ne_zero _
  have hsplit : spiralRead (w - (z + 1)) * spiralRead (z + 1) = spiralRead w := by
    rw [← spiralRead_add]
    ring_nf
  have h2 : spiralRead (w - (z + 1)) = 1 := by
    rw [h, spiralRead_add, h1] at hsplit
    have hsplit' : spiralRead (w - (z + 1)) * spiralRead (z + 1)
        = 1 * spiralRead (z + 1) := by
      rw [spiralRead_add, h1, hsplit]
      ring
    exact mul_right_cancel₀ hz hsplit'
  obtain ⟨n, hn⟩ := (spiralRead_eq_one_iff _).mp h2
  refine ⟨n, ?_⟩
  have him := congrArg Complex.im hn
  simp at him
  linarith

/-- **F — ONE FORWARD STEP WINDS ONCE.** Its isometric advance is an isometric period, since the
reading is multiplied by `φ²`; it is positive and no larger than any positive period, so it is the least
one, the pitch (`ThePitchIsTheLeastIsometricPeriod.pitch_is_the_least_isometric_period`). -/
theorem LiftsByTheLoopsSteps.winds_once {α : Type} {W : GenC α → ℂ} (h : LiftsByTheLoopsSteps W)
    (L : TowerLevel) (x : GenC α) : (W (GenC.fwd L x)).im = (W x).im + pitch := by
  obtain ⟨n, hn⟩ := full_closure_fixes_the_winding_up_to_whole_turns _ _ (h.full_closure L x)
  have hper : IsometricPeriod ((W (GenC.fwd L x)).im - (W x).im) :=
    (isometric_period_iff _).mpr ⟨n, by linarith⟩
  have hpos := h.advances_forward L x
  have hκ := (pitch_is_the_least_isometric_period _ hpos).mp
    ⟨hper, fun κ' hκ' hp => h.advances_least L x κ' hκ' hp⟩
  linarith

/-- **F — THE ISOMETRIC PART IS THE WINDING**, by `the_isometric_leg_is_unique`: it is `0` at the
bedrock and the seed, advances one pitch per forward step, and retreats one pitch per return, the
last from the closure. -/
theorem the_isometric_part_is_the_winding {α : Type} {W : GenC α → ℂ} (h : LiftsByTheLoopsSteps W)
    (g : GenC α) : (W g).im = (winding g).im := by
  let V : GenC α → ℂ := fun g => (((W g).im : ℝ) : ℂ) * Complex.I
  have hret : ∀ (L : TowerLevel) (x : GenC α), (W (GenC.ret L x)).im = (W x).im - pitch := by
    intro L x
    have hc := h.closure _ _ (ReturnRel.close L x)
    have hw := h.winds_once L (GenC.ret L x)
    rw [hc] at hw
    linarith
  have hV := RET.Convergence.TheRealizationIsTheSpiral.the_isometric_leg_is_unique V
    (by simp [V, h.bedrock])
    (fun a => by simp [V, h.seed a])
    (fun L x => by
      simp only [V]
      rw [h.winds_once]
      push_cast
      ring)
    (fun L x => by
      simp only [V]
      rw [hret]
      push_cast
      ring)
    g
  have him := congrArg Complex.im hV
  simpa [V] using him

/-- **F — a forward step's factor `φ²` is one rung of depth.** If the reading is multiplied by `φ²`,
the depth part advances by exactly `1`. -/
theorem full_closure_factor_is_one_rung (z w : ℂ)
    (h : spiralRead w = ((φr ^ 2 : ℝ) : ℂ) * spiralRead z) : w.re = z.re + 1 := by
  have hn := congrArg norm h
  unfold spiralRead at hn
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (pow_pos RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection.phi_pos 2),
    ← RET.Neuro.ClosureCycleIsForcedAtEveryLevel.radial_gain_is_phi_squared, ← Real.exp_add] at hn
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hn
  have hsys : (sys : ℝ) ≠ 0 :=
    RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.systole_pos.ne'
  have he := Real.exp_injective hn
  have : sys * (w.re - (z.re + 1)) = 0 := by linarith
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hsys
  · linarith

/-- **F — THE LIFT BY THE LOOP'S OWN STEPS IS FORCED: it is `coverLift`.** Its depth part is the
degree, by induction on the cascade: `0` at the bedrock and the seed, `+1` per forward step from the
full-closure factor, `−1` per return from the closure; and its isometric part is the winding. -/
theorem the_lift_by_the_loops_steps_is_coverLift {α : Type} {W : GenC α → ℂ}
    (h : LiftsByTheLoopsSteps W) (g : GenC α) : W g = coverLift g := by
  have hre : ∀ g : GenC α, (W g).re = (degree g : ℝ) := by
    intro g
    induction g with
    | irc => rw [h.bedrock]; simp [RET.Convergence.GPNStrongIntegerBase.degree_irc]
    | raw a => rw [h.seed a]; simp [degree]
    | fwd L x ih =>
        rw [full_closure_factor_is_one_rung _ _ (h.full_closure L x), ih, degree_fwd]
        push_cast; ring
    | ret L x ih =>
        have hc := h.closure _ _ (ReturnRel.close L x)
        have hstep := full_closure_factor_is_one_rung _ _ (h.full_closure L (GenC.ret L x))
        rw [hc, ih] at hstep
        rw [degree_ret]
        push_cast
        linarith
  apply Complex.ext
  · rw [hre, coverLift_re]
  · rw [the_isometric_part_is_the_winding h, coverLift_im]

/-- **F — and `coverLift` is such a lift**, so the uniqueness is not vacuous. -/
theorem coverLift_lifts_by_the_loops_steps {α : Type} : LiftsByTheLoopsSteps (coverLift (α := α)) where
  bedrock := by simp [coverLift, RET.Convergence.GPNStrongIntegerBase.degree_irc]
  seed := fun a => by simp [coverLift, degree]
  closure := fun a b hab => coverLift_respects hab
  stretches_by_a_leg := fun L x => by
    have h1 : (1 : ℝ) ≤ RET.Convergence.GL2ZMobiusOrbits.phi ^ 2 := by
      have := RET.Convergence.GL2ZMobiusOrbits.one_lt_phi; nlinarith
    refine ⟨RET.Convergence.GL2ZMobiusOrbits.phi ^ 2, h1, (isALegsGeneratorStretch_iff h1).mpr rfl, ?_⟩
    rw [coverLift_fwd, spiralRead_add, spiralRead_two_legs]
    push_cast; ring_nf; rfl
  advances_forward := fun L x => by
    rw [coverLift_fwd, Complex.add_im, two_legs_are_one_closure]
    simp [pitch_pos]
  advances_least := fun L x κ hκ hp => by
    rw [coverLift_fwd, Complex.add_im, two_legs_are_one_closure]
    have := ((pitch_is_the_least_isometric_period pitch pitch_pos).mpr rfl).2 κ hκ hp
    simpa using this

/-! ## §9 — the continuum of advances -/

/-- A map **reverses the legs' lattice**: every advance by a whole number of leg depths. -/
def ReversesLegLattice (e : ℝ → ℝ) : Prop :=
  ∀ (x : ℝ) (n : ℤ), e (x + n * legStep.re) = e x - n * legStep.re

/-- **F — THE LEGS ALONE DO NOT FORCE THE REFLECTION.** `σ ↦ 1 − σ + sin(4πσ)` reverses every
advance on the legs' lattice and carries the source to the sink, and is not `σ ↦ 1 − σ`. -/
theorem legs_alone_do_not_force :
    ∃ e : ℝ → ℝ, ReversesLegLattice e ∧ e 0 = 1 ∧ ¬ (∀ x, e x = 1 - x) := by
  refine ⟨fun x => 1 - x + Real.sin (4 * Real.pi * x), ?_, ?_, ?_⟩
  · intro x n
    simp only [legStep_re]
    have h : 4 * Real.pi * (x + n * (1 / 2)) = 4 * Real.pi * x + n * (2 * Real.pi) := by ring
    rw [h, Real.sin_add_int_mul_two_pi]
    ring
  · simp
  · intro h
    have h8 := h (1 / 8)
    simp only at h8
    have hs : Real.sin (4 * Real.pi * (1 / 8)) = 1 := by
      rw [show 4 * Real.pi * (1 / 8) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    rw [hs] at h8
    linarith

/-- **F — the ruler's forced content includes an advance off the legs' lattice.** The isometric
pair's mediator is `√φ = scaleAddress ¼`, and `¼` is not a whole number of leg depths. -/
theorem the_mediator_is_an_advance_off_the_leg_lattice :
    Real.sqrt φr = addrS (1 / 4) ∧ ¬ ∃ n : ℤ, (1 / 4 : ℝ) = n * legStep.re := by
  refine ⟨RET.Convergence.MutualForcingNoSelfMediation.isometric_mediator_is_quarter_systole, ?_⟩
  rintro ⟨n, hn⟩
  rw [legStep_re] at hn
  exact RET.Convergence.MutualForcingNoSelfMediation.quarter_off_presentation_lattice
    ⟨n, by rw [hn]; ring⟩

/-- A map **reverses every scale advance**: every advance of the ruler that carries a scale `σ` to a
scale `τ`, of depth `log (τ/σ) / systole`. -/
def ReversesEveryScaleAdvance (e : ℝ → ℝ) : Prop :=
  ∀ σ τ : ℝ, 0 < σ → 0 < τ → ∀ x : ℝ,
    e (x + Real.log (τ / σ) / sys) = e x - Real.log (τ / σ) / sys

/-- **F — REVERSING EVERY SCALE ADVANCE IS `Reverses`.** Every real depth is the advance between
two scales, since the ruler reaches every positive scale. -/
theorem reversesEveryScaleAdvance_iff (e : ℝ → ℝ) : ReversesEveryScaleAdvance e ↔ Reverses e := by
  have hsys : (sys : ℝ) ≠ 0 :=
    RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.systole_pos.ne'
  constructor
  · intro h x t
    have ht : Real.log (addrS t / 1) / sys = t := by
      rw [div_one]
      show Real.log (Real.exp (sys * t)) / sys = t
      rw [Real.log_exp]
      field_simp
    have := h 1 (addrS t) one_pos
      (RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.scaleAddress_pos t) x
    rw [ht] at this
    exact this
  · intro h σ τ hσ hτ x
    exact h x _

/-- An **exchange of the arrow's ends through the ruler's own advances**: it carries `a` to `b` and
reverses every scale advance. -/
def EndsExchangeOfTheRuler (a b : ℝ) (e : ℝ → ℝ) : Prop := e a = b ∧ ReversesEveryScaleAdvance e

/-- **F — it is Part I's exchange of the ends.** -/
theorem endsExchangeOfTheRuler_iff (a b : ℝ) (e : ℝ → ℝ) :
    EndsExchangeOfTheRuler a b e ↔ EndsExchange a b e := by
  unfold EndsExchangeOfTheRuler
  rw [reversesEveryScaleAdvance_iff]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.swaps, h.reverses⟩⟩

/-- **F — THE REFLECTION ON `ℂ`, FORCED FROM THE ARROW'S ENDS AND THE RULER'S OWN ADVANCES.** -/
theorem the_exchange_is_forced_by_the_arrows_ruler {α : Type} (c : ℝ) (E C : ℂ → ℂ) (e : ℝ → ℝ)
    (hreal : ∀ σ : ℝ, E (σ : ℂ) = ((e σ : ℝ) : ℂ))
    (hends : EndsExchangeOfTheRuler (Fintype.card Source.{0} : ℝ) (Fintype.card Sink.{0} : ℝ) e)
    (hnpp : NoPrivilegedPoint E) (hC : IsReturnFace E C)
    (hleg : ∀ W : GenC α → ℂ, AdmittedLeg W → ∀ g : GenC α,
      Realizes gccF C (fun q : GenF α => collapseWitness c q + W g)) :
    ∀ s, E s = zUnifier s :=
  the_exchange_is_forced_by_the_arrow c E C e hreal
    ((endsExchangeOfTheRuler_iff _ _ e).mp hends) hnpp hC hleg

/-! ## §10 — capstone of Part II -/

/-- **F (capstone) — the advance the exchange reverses is the return cascade's own step.**

(i) The outward leg is the advance `½ + ½·pitch·i`, read as `−φ`; its return is the negative advance,
read as `ψ`; two legs are the full closure `1 + pitch·i`, read as `φ²`. An exchange of the ends
carries each leg's depth advance to its return.
(ii) A return-cascade term lifted along the full-closure diagonal advances by two legs per forward
step, retreats by two per return, is invariant under the closure, reads as the rung scale of its
degree, and differs from the spiral's winding by whole rungs; and every lift by the loop's own steps
is that lift.
(iii) Reversing only the legs' lattice does not force the reflection; the mediator `√φ` is an advance
off that lattice; and reversing every scale advance is exactly `Reverses`, so the exchange stated
through the ruler's own advances is Part I's. -/
theorem the_advance_is_the_return_cascades_step :
    (spiralRead legStep = -((φr : ℝ) : ℂ) ∧
      spiralRead (-legStep) = ((RET.Convergence.GL2ZMobiusOrbits.psi : ℝ) : ℂ) ∧
      legStep + legStep = 1 + (pitch : ℂ) * Complex.I ∧
      spiralRead (legStep + legStep) = ((φr ^ 2 : ℝ) : ℂ)) ∧
    (∀ (a b : ℝ) (e : ℝ → ℝ), EndsExchange a b e → ∀ x, e (x + legStep.re) = e x + (-legStep).re) ∧
    (∀ {α : Type} (L : TowerLevel) (x : GenC α),
      coverLift (GenC.fwd L x) = coverLift x + (legStep + legStep) ∧
      coverLift (GenC.ret L x) = coverLift x - (legStep + legStep)) ∧
    (∀ {α : Type} (a b : GenC α), ReturnRel a b → coverLift a = coverLift b) ∧
    (∀ {α : Type} (g : GenC α), spiralRead (coverLift g) = ((addrS (degree g : ℝ) : ℝ) : ℂ)) ∧
    (∀ {α : Type} (g : GenC α), DifferByWholeRungs (coverLift g) (winding g)) ∧
    (∀ z w : ℂ, spiralRead w = ((φr ^ 2 : ℝ) : ℂ) * spiralRead z →
      ∃ n : ℤ, w.im = z.im + n * pitch) ∧
    (∀ {α : Type} (W : GenC α → ℂ), LiftsByTheLoopsSteps W → ∀ g, (W g).im = (winding g).im) ∧
    (∀ {α : Type} (W : GenC α → ℂ), LiftsByTheLoopsSteps W → ∀ g, W g = coverLift g) ∧
    (∀ {α : Type}, LiftsByTheLoopsSteps (coverLift (α := α))) ∧
    (∃ e : ℝ → ℝ, ReversesLegLattice e ∧ e 0 = 1 ∧ ¬ (∀ x, e x = 1 - x)) ∧
    (¬ ∃ n : ℤ, (1 / 4 : ℝ) = n * legStep.re) ∧
    (∀ e : ℝ → ℝ, ReversesEveryScaleAdvance e ↔ Reverses e) ∧
    (∀ (a b : ℝ) (e : ℝ → ℝ), EndsExchangeOfTheRuler a b e ↔ EndsExchange a b e) :=
  ⟨⟨spiralRead_legStep, spiralRead_return_leg_is_psi, two_legs_are_one_closure,
    spiralRead_two_legs⟩,
   fun a b e h x => the_exchange_carries_each_leg_to_its_return h x,
   fun L x => ⟨coverLift_fwd L x, coverLift_ret L x⟩,
   fun a b h => coverLift_respects h,
   fun g => coverLift_reads_the_rung g,
   fun g => coverLift_and_winding_differ_by_whole_rungs g,
   full_closure_fixes_the_winding_up_to_whole_turns,
   fun W h g => the_isometric_part_is_the_winding h g,
   fun W h g => the_lift_by_the_loops_steps_is_coverLift h g,
   coverLift_lifts_by_the_loops_steps,
   legs_alone_do_not_force,
   the_mediator_is_an_advance_off_the_leg_lattice.2,
   reversesEveryScaleAdvance_iff,
   endsExchangeOfTheRuler_iff⟩

/-! ## §11 — the exchange keeps the real axis in place: the ends fix the depth, the weld fixes the winding

Parts I–II took `hreal`: the exchange carries the real axis to itself. Here the exchange of the ends
is stated on the closure coordinate itself (`EndsExchangeOnC`): it carries the source to a point that
reads as the sink, and each depth advance to its return, at every point of `ℂ`. Then:

* the points that read as the sink are exactly `1 + n·pitch·i` (`reads_as_the_sink_iff`), so the
  ends fix the depth part of `E 0` and leave its winding free up to whole turns;
* each lift gives a candidate, the glide `z ↦ 1 + n·pitch·i − z̄`, which is an exchange of the ends
  (`every_glide_is_an_ends_exchange`) and fixes no point unless `n = 0`
  (`glide_fixes_nothing`), hence has no return face (`glide_has_no_return_face`);
* a fixed point at winding zero forces `E 0 = 1` (`a_weld_at_winding_zero_forces_the_sink`), and
  then `E` restricts to `feScale` (`restricts_from_the_ends_and_the_weld`);
* the realized collapse supplies that fixed point (`the_realized_collapse_is_a_weld_at_winding_zero`),
  so the reflection on `ℂ` is forced with no `hreal` (`the_exchange_is_forced_on_the_closure_coordinate`). -/

open RET.Convergence.TheSinkReadingIsTheSourceReading (flowedLeg every_flow_translate_is_admitted)
open RET.Convergence.ReturnFaceIsTheSymmetrization
  (Weld returnFace_maps_into_weld no_returnFace_of_fixedPointFree)
open RET.Convergence.GPNStrongSevenCouplingGeneration (Gen)
open RET.Convergence.IdempotentLawForcesTheFaceMultiplier (collapseWitness_im)

/-- An **exchange of the arrow's ends on the closure coordinate**: it carries the source to a point
that reads as the sink, and carries each depth advance to its return at every point. -/
structure EndsExchangeOnC (E : ℂ → ℂ) : Prop where
  source_to_sink :
    spiralRead (E (Fintype.card Source.{0} : ℂ)) = spiralRead (Fintype.card Sink.{0} : ℂ)
  reverses : ∀ (z : ℂ) (t : ℝ), E (z + (t : ℂ)) = E z - (t : ℂ)

/-- **F — the sink reads as `φ²`.** -/
theorem the_sink_reads_phi_sq : spiralRead (1 : ℂ) = ((φr ^ 2 : ℝ) : ℂ) := by
  have h := spiralRead_ofReal 1
  push_cast at h
  rw [h, RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection.scaleAddress_one]

/-- **F — THE POINTS THAT READ AS THE SINK ARE EXACTLY `1 + n·pitch·i`.** The ends fix the depth
part; the winding is fixed only up to whole turns. -/
theorem reads_as_the_sink_iff (w : ℂ) :
    spiralRead w = spiralRead 1 ↔ ∃ n : ℤ, w = 1 + (n : ℂ) * ((pitch : ℂ) * Complex.I) := by
  constructor
  · intro h
    have hsplit : spiralRead (w - 1) * spiralRead 1 = spiralRead w := by
      rw [← spiralRead_add]; ring_nf
    have hne : spiralRead (1 : ℂ) ≠ 0 := Complex.exp_ne_zero _
    have h1 : spiralRead (w - 1) = 1 := by
      rw [h] at hsplit
      exact mul_right_cancel₀ hne (hsplit.trans (one_mul _).symm)
    obtain ⟨n, hn⟩ := (spiralRead_eq_one_iff _).mp h1
    exact ⟨n, by rw [← hn]; ring⟩
  · rintro ⟨n, rfl⟩
    rw [spiralRead_add, (spiralRead_eq_one_iff _).mpr ⟨n, rfl⟩, mul_one]

/-- **F — on the real axis the exchange is `σ ↦ E 0 − σ`.** -/
theorem endsExchangeOnC_on_the_real_axis {E : ℂ → ℂ} (h : EndsExchangeOnC E) (σ : ℝ) :
    E (σ : ℂ) = E 0 - (σ : ℂ) := by
  have := h.reverses 0 σ
  rwa [zero_add] at this

/-- **F — the source goes to one of the sink's lifts.** -/
theorem source_goes_to_a_sink_lift {E : ℂ → ℂ} (h : EndsExchangeOnC E) :
    ∃ n : ℤ, E 0 = 1 + (n : ℂ) * ((pitch : ℂ) * Complex.I) := by
  have hs := h.source_to_sink
  rw [source_degree, sink_degree] at hs
  push_cast at hs
  exact (reads_as_the_sink_iff _).mp hs

/-! ### the lifts as candidates: the glides -/

/-- The **glide** at winding `n`: the exchange of the ends that sends the source to the sink's
`n`-th lift. -/
noncomputable def glide (n : ℤ) (z : ℂ) : ℂ :=
  1 + (n : ℂ) * ((pitch : ℂ) * Complex.I) - (starRingEnd ℂ) z

/-- **F — every glide is an exchange of the ends on the closure coordinate.** So the conditions of
`EndsExchangeOnC` alone admit one candidate per whole winding. -/
theorem every_glide_is_an_ends_exchange (n : ℤ) : EndsExchangeOnC (glide n) where
  source_to_sink := by
    rw [source_degree, sink_degree]
    push_cast
    unfold glide
    rw [map_zero, sub_zero]
    exact (reads_as_the_sink_iff _).mpr ⟨n, rfl⟩
  reverses := fun z t => by
    unfold glide
    rw [map_add, Complex.conj_ofReal]
    ring

/-- **F — the glide at winding `0` is `zUnifier`.** -/
theorem glide_zero_is_zUnifier : glide 0 = zUnifier := by
  funext z
  simp [glide, zUnifier]

/-- **F — A GLIDE AT NONZERO WINDING FIXES NO POINT.** Its winding part moves every point by
`n·pitch`. -/
theorem glide_fixes_nothing {n : ℤ} (hn : n ≠ 0) (z : ℂ) : glide n z ≠ z := by
  intro h
  have him := congrArg Complex.im h
  simp [glide] at him
  rcases him with h0 | h0
  · exact hn h0
  · exact pitch_pos.ne' h0

/-- **F — so it has no return face.** The prior↔posterior identification cannot be hosted by a glide
at nonzero winding. -/
theorem glide_has_no_return_face {n : ℤ} (hn : n ≠ 0) (C : ℂ → ℂ) : ¬ IsReturnFace (glide n) C :=
  no_returnFace_of_fixedPointFree (glide_fixes_nothing hn) C

/-! ### the weld picks the winding -/

/-- **F — A FIXED POINT AT WINDING ZERO FORCES `E 0 = 1`.** The ends give `E 0 = 1 + n·pitch·i`;
at a real fixed point `p`, `E p = E 0 − p`, whose winding part is `n·pitch`; the fixed point has
winding `0`, so `n = 0`. Only the winding of the fixed point is used, not its depth. -/
theorem a_weld_at_winding_zero_forces_the_sink {E : ℂ → ℂ} (h : EndsExchangeOnC E)
    (p : ℂ) (hp : p.im = 0) (hfix : E p = p) : E 0 = 1 := by
  obtain ⟨n, hn⟩ := source_goes_to_a_sink_lift h
  have hpr : p = ((p.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hp]
  have hEp : E p = E 0 - ((p.re : ℝ) : ℂ) := by
    rw [hpr]; exact endsExchangeOnC_on_the_real_axis h p.re
  rw [hfix, hn] at hEp
  have him := congrArg Complex.im hEp
  simp [hp] at him
  have hnz : n = 0 := by
    rcases him with h0 | h0
    · exact h0
    · exact absurd h0 pitch_pos.ne'
  rw [hn, hnz]
  simp

/-- **F — `RestrictsToTheEndsExchange`, from the ends and a weld at winding zero.** -/
theorem restricts_from_the_ends_and_the_weld {E : ℂ → ℂ} (h : EndsExchangeOnC E)
    (p : ℂ) (hp : p.im = 0) (hfix : E p = p) : RestrictsToTheEndsExchange E := by
  intro σ
  rw [endsExchangeOnC_on_the_real_axis h σ, a_weld_at_winding_zero_forces_the_sink h p hp hfix]
  unfold feScale
  push_cast
  ring

/-- **F — THE REALIZED COLLAPSE IS A WELD AT WINDING ZERO.** If a return face `C` of `E` realizes the
coupling quotient's collapse along the loop's own winding, the collapsed bedrock term at the bedrock
winding is fixed by `E` and has winding `0`. -/
theorem the_realized_collapse_is_a_weld_at_winding_zero {α : Type} (c : ℝ) {E C : ℂ → ℂ}
    (hC : IsReturnFace E C)
    (hleg : ∀ W : GenC α → ℂ, AdmittedLeg W → ∀ g : GenC α,
      Realizes gccF C (fun q : GenF α => collapseWitness c q + W g)) :
    ∃ p : ℂ, p.im = 0 ∧ E p = p := by
  let q0 : GenF α := GenF.mk Gen.irc
  let W0 : GenC α → ℂ := flowedLeg 0
  have hreal := hleg W0 (every_flow_translate_is_admitted 0) GenC.irc q0
  simp only at hreal
  refine ⟨collapseWitness c (gccF q0) + W0 GenC.irc, ?_, ?_⟩
  · simp [W0, flowedLeg, collapseWitness_im,
      RET.Convergence.TheRealizationIsTheSpiral.winding_irc_zero]
  · rw [hreal]
    exact returnFace_maps_into_weld hC _

/-- **F — THE REFLECTION ON `ℂ`, FORCED WITHOUT `hreal`.** The exchange of the arrow's ends stated on
the closure coordinate, together with the return-face hypotheses the forcing already takes, is
`zUnifier`. -/
theorem the_exchange_is_forced_on_the_closure_coordinate {α : Type} (c : ℝ) (E C : ℂ → ℂ)
    (hE : EndsExchangeOnC E) (hnpp : NoPrivilegedPoint E) (hC : IsReturnFace E C)
    (hleg : ∀ W : GenC α → ℂ, AdmittedLeg W → ∀ g : GenC α,
      Realizes gccF C (fun q : GenF α => collapseWitness c q + W g)) :
    ∀ s, E s = zUnifier s := by
  obtain ⟨p, hp, hfix⟩ := the_realized_collapse_is_a_weld_at_winding_zero c hC hleg
  exact the_exchange_is_forced_at_every_height c E C
    (restricts_from_the_ends_and_the_weld hE p hp hfix) hnpp hC hleg

/-- **F (capstone of §11) — the exchange keeps the real axis in place.**

(i) The points that read as the sink are exactly `1 + n·pitch·i`: the ends fix the depth of `E 0`,
and its winding up to whole turns.
(ii) Every such lift is the source's image under some exchange of the ends, the glide at winding
`n`; the glide at winding `0` is `zUnifier`; every other glide fixes no point and has no return face.
(iii) A fixed point at winding zero forces `E 0 = 1`, hence `E` restricts to `feScale`.
(iv) The realized collapse supplies that fixed point, so the reflection on `ℂ` is forced with no
hypothesis about the real axis. -/
theorem the_exchange_keeps_the_real_axis_in_place :
    (∀ w : ℂ, spiralRead w = spiralRead 1 ↔ ∃ n : ℤ, w = 1 + (n : ℂ) * ((pitch : ℂ) * Complex.I)) ∧
    (∀ n : ℤ, EndsExchangeOnC (glide n)) ∧
    glide 0 = zUnifier ∧
    (∀ n : ℤ, n ≠ 0 → ∀ C : ℂ → ℂ, ¬ IsReturnFace (glide n) C) ∧
    (∀ E : ℂ → ℂ, EndsExchangeOnC E → ∀ p : ℂ, p.im = 0 → E p = p → E 0 = 1) ∧
    (∀ E : ℂ → ℂ, EndsExchangeOnC E → ∀ p : ℂ, p.im = 0 → E p = p →
      RestrictsToTheEndsExchange E) :=
  ⟨reads_as_the_sink_iff, every_glide_is_an_ends_exchange, glide_zero_is_zUnifier,
   fun n hn C => glide_has_no_return_face hn C,
   fun E h p hp hfix => a_weld_at_winding_zero_forces_the_sink h p hp hfix,
   fun E h p hp hfix => restricts_from_the_ends_and_the_weld h p hp hfix⟩

/-! ## §12 — the exchange treats every winding alike: the weld line and the flow, with no
homogeneity premise

`the_exchange_is_forced_at_every_height` takes `NoPrivilegedPoint E`. Here it is not taken:

* an exchange of the ends on the closure coordinate that fixes every point `⟨½, t⟩` of the weld line
  is `zUnifier` (`fixing_the_weld_line_forces_zUnifier`): each point is its height's weld point plus a
  depth offset, the weld point is fixed, and the offset is reversed;
* the realized collapse fixes the weld line at every height (`the_realized_collapse_fixes_the_weld_line`):
  the loop's legs are admitted at every real base (`every_flow_translate_is_admitted`), each realized
  collapsed term is fixed by `E`, and the depth of those terms is `½`, derived from the ends and the
  weld at winding zero rather than read from the realization;
* so the reflection on `ℂ` is forced from the exchange of the ends and the realized collapse alone
  (`the_exchange_is_forced_from_the_ends_and_the_realized_collapse`), and `NoPrivilegedPoint E` is a
  consequence (`no_privileged_point_is_a_consequence`). -/

/-- **F — FIXING THE WELD LINE FORCES `zUnifier`.** An exchange of the ends on the closure coordinate
that fixes the weld point at every height is `zUnifier`: each point is its height's weld point plus a
depth offset, and the exchange fixes the one and reverses the other. -/
theorem fixing_the_weld_line_forces_zUnifier {E : ℂ → ℂ} (h : EndsExchangeOnC E)
    (hfix : ∀ t : ℝ, E ⟨1 / 2, t⟩ = ⟨1 / 2, t⟩) (s : ℂ) : E s = zUnifier s := by
  have hs : s = (⟨1 / 2, s.im⟩ : ℂ) + ((s.re - 1 / 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  have h1 : E s = (⟨1 / 2, s.im⟩ : ℂ) - ((s.re - 1 / 2 : ℝ) : ℂ) := by
    conv_lhs => rw [hs]
    rw [h.reverses, hfix]
  rw [h1]
  apply Complex.ext
  · simp [zUnifier]; ring
  · simp [zUnifier]

/-- **F — THE REALIZED COLLAPSE FIXES THE WELD LINE AT EVERY HEIGHT.** For each real base `u`, the
leg translated by `u` is admitted, so the collapsed bedrock term realized along it is fixed by `E`; its
winding is `u` and its depth is the same at every `u`. At `u = 0` it is a real fixed point, so the
ends give `E 0 = 1` and its depth is `½`. -/
theorem the_realized_collapse_fixes_the_weld_line {α : Type} (c : ℝ) {E C : ℂ → ℂ}
    (hE : EndsExchangeOnC E) (hC : IsReturnFace E C)
    (hleg : ∀ W : GenC α → ℂ, AdmittedLeg W → ∀ g : GenC α,
      Realizes gccF C (fun q : GenF α => collapseWitness c q + W g)) (t : ℝ) :
    E ⟨1 / 2, t⟩ = ⟨1 / 2, t⟩ := by
  let q0 : GenF α := GenF.mk Gen.irc
  let p : ℝ → ℂ := fun u => collapseWitness c (gccF q0) + flowedLeg (α := α) u GenC.irc
  have hpfix : ∀ u, E (p u) = p u := by
    intro u
    have hr := hleg (flowedLeg u) (every_flow_translate_is_admitted u) GenC.irc q0
    simp only at hr
    show E (collapseWitness c (gccF q0) + flowedLeg u GenC.irc)
      = collapseWitness c (gccF q0) + flowedLeg u GenC.irc
    rw [hr]
    exact returnFace_maps_into_weld hC _
  have hpre : ∀ u, (p u).re = (collapseWitness c (gccF q0)).re := by
    intro u
    simp [p, flowedLeg, RET.Convergence.TheRealizationIsTheSpiral.winding_re]
  have hpim : ∀ u, (p u).im = u := by
    intro u
    simp [p, flowedLeg, collapseWitness_im,
      RET.Convergence.TheRealizationIsTheSpiral.winding_irc_zero]
  have hp0 : p 0 = (((collapseWitness c (gccF q0)).re : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [hpre]; simp
    · rw [hpim]; simp
  have hE0 : E 0 = 1 :=
    a_weld_at_winding_zero_forces_the_sink hE (p 0) (by rw [hpim]) (hpfix 0)
  have hhalf : (collapseWitness c (gccF q0)).re = 1 / 2 := by
    have h1 := hpfix 0
    rw [hp0, endsExchangeOnC_on_the_real_axis hE, hE0] at h1
    have h2 := congrArg Complex.re h1
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at h2
    linarith
  have hpt : p t = ⟨1 / 2, t⟩ := by
    apply Complex.ext
    · rw [hpre, hhalf]
    · rw [hpim]
  rw [← hpt]
  exact hpfix t

/-- **F — THE REFLECTION ON `ℂ`, FORCED FROM THE ENDS AND THE REALIZED COLLAPSE.** No homogeneity
premise and no hypothesis about the real axis. -/
theorem the_exchange_is_forced_from_the_ends_and_the_realized_collapse {α : Type} (c : ℝ)
    (E C : ℂ → ℂ) (hE : EndsExchangeOnC E) (hC : IsReturnFace E C)
    (hleg : ∀ W : GenC α → ℂ, AdmittedLeg W → ∀ g : GenC α,
      Realizes gccF C (fun q : GenF α => collapseWitness c q + W g)) :
    ∀ s, E s = zUnifier s :=
  fixing_the_weld_line_forces_zUnifier hE (the_realized_collapse_fixes_the_weld_line c hE hC hleg)

/-- **F — `NoPrivilegedPoint E` IS A CONSEQUENCE.** The forced exchange is `zUnifier`, whose
increments do not depend on the base point. -/
theorem no_privileged_point_is_a_consequence {α : Type} (c : ℝ) (E C : ℂ → ℂ)
    (hE : EndsExchangeOnC E) (hC : IsReturnFace E C)
    (hleg : ∀ W : GenC α → ℂ, AdmittedLeg W → ∀ g : GenC α,
      Realizes gccF C (fun q : GenF α => collapseWitness c q + W g)) :
    NoPrivilegedPoint E := by
  have hEq : E = zUnifier :=
    funext (the_exchange_is_forced_from_the_ends_and_the_realized_collapse c E C hE hC hleg)
  rw [hEq]
  exact RET.Convergence.TheSinkReadingIsTheSourceReading.zUnifier_meets_the_conditions.2.2

/-- **F (capstone of §12) — the exchange treats every winding alike.**

(i) An exchange of the ends on the closure coordinate that fixes the weld point at every height is
`zUnifier`.
(ii) The realized collapse, along the loop's legs at every real base, fixes the weld point at every
height, its depth `½` derived from the ends and the weld at winding zero.
(iii) So the reflection on `ℂ` is forced from the exchange of the ends and the realized collapse, and
the absence of a privileged point is a consequence rather than a premise. -/
theorem the_exchange_treats_every_winding_alike :
    (∀ E : ℂ → ℂ, EndsExchangeOnC E → (∀ t : ℝ, E ⟨1 / 2, t⟩ = ⟨1 / 2, t⟩) →
      ∀ s, E s = zUnifier s) ∧
    (∀ {α : Type} (c : ℝ) (E C : ℂ → ℂ), EndsExchangeOnC E → IsReturnFace E C →
      (∀ W : GenC α → ℂ, AdmittedLeg W → ∀ g : GenC α,
        Realizes gccF C (fun q : GenF α => collapseWitness c q + W g)) →
      (∀ t : ℝ, E ⟨1 / 2, t⟩ = ⟨1 / 2, t⟩) ∧ (∀ s, E s = zUnifier s) ∧ NoPrivilegedPoint E) :=
  ⟨fun E h hfix s => fixing_the_weld_line_forces_zUnifier h hfix s,
   fun c E C hE hC hleg =>
     ⟨the_realized_collapse_fixes_the_weld_line c hE hC hleg,
      the_exchange_is_forced_from_the_ends_and_the_realized_collapse c E C hE hC hleg,
      no_privileged_point_is_a_consequence c E C hE hC hleg⟩⟩

/-! ## §13 — the ambient's exchange: the same at every winding height, and prior is posterior

The winding heights are the ambient's own return loop (`GPNStrongIntegerBase`,
`TheReturnClosesTheIsometricRegister`), and passing between heights is the ambient's own flow
(`the_translate_is_the_flow`). So the ambient's exchange of its prior and posterior is the same at
every height, and — the ambient being both prior and posterior — it has a point where the two roles
coincide. `AmbientExchange` states the exchange of the arrow's ends with these two clauses, and:

* it is the reflection, directly (`ambientExchange_is_zUnifier`), with no realization, no
  homogeneity premise and no hypothesis about the real axis;
* each clause carries weight: every glide at nonzero winding is an exchange of the ends, the same at
  every height, and has no fixed point (`the_prior_is_posterior_clause_is_load_bearing`); the point
  exchange `s ↦ 1 − s` is an exchange of the ends with a fixed point that is not the same at every
  height (`the_same_at_every_height_clause_is_load_bearing`);
* `RestrictsToTheEndsExchange`, the weld line, the absence of a privileged point, and the collapse as
  its return face realized along every admitted leg are consequences
  (`ambientExchange_consequences`). -/

open RET.Convergence.TheSinkReadingIsTheSourceReading
  (zUnifier_meets_the_conditions feFull_ne_zUnifier gccCollapse_realized_with_every_admitted_leg)
open RET.Convergence.RHConverterFixedPointAssembly (feFull zUnifier_fixed_locus)

/-- The **ambient's exchange**: an exchange of the arrow's ends on the closure coordinate that is the
same at every winding height, and whose prior and posterior coincide somewhere. -/
structure AmbientExchange (E : ℂ → ℂ) : Prop where
  ends : EndsExchangeOnC E
  same_at_every_height :
    ∀ (z : ℂ) (t : ℝ), E (z + (t : ℂ) * Complex.I) = E z + (t : ℂ) * Complex.I
  prior_is_posterior : ∃ p : ℂ, E p = p

/-- **F — the prior=posterior point can be taken at winding zero.** Carried down by the flow. -/
theorem ambientExchange_real_fixed_point {E : ℂ → ℂ} (h : AmbientExchange E) :
    ∃ x : ℝ, E (x : ℂ) = (x : ℂ) := by
  obtain ⟨p, hp⟩ := h.prior_is_posterior
  refine ⟨p.re, ?_⟩
  have h1 := h.same_at_every_height (p.re : ℂ) p.im
  rw [Complex.re_add_im, hp] at h1
  have h2 : E (p.re : ℂ) = p - (p.im : ℂ) * Complex.I := by linear_combination -h1
  rw [h2]
  have h3 := Complex.re_add_im p
  linear_combination -h3

/-- **F — the source goes to the sink at the same height.** -/
theorem ambientExchange_source_to_sink {E : ℂ → ℂ} (h : AmbientExchange E) : E 0 = 1 := by
  obtain ⟨x, hx⟩ := ambientExchange_real_fixed_point h
  exact a_weld_at_winding_zero_forces_the_sink h.ends (x : ℂ) (by simp) hx

/-- **F — THE AMBIENT'S EXCHANGE IS THE REFLECTION.** Each point is a depth plus a height; the flow
carries the height through, and on the real axis the exchange is `σ ↦ 1 − σ`. -/
theorem ambientExchange_is_zUnifier {E : ℂ → ℂ} (h : AmbientExchange E) (s : ℂ) :
    E s = zUnifier s := by
  have h1 := h.same_at_every_height (s.re : ℂ) s.im
  rw [Complex.re_add_im, endsExchangeOnC_on_the_real_axis h.ends,
    ambientExchange_source_to_sink h] at h1
  rw [h1]
  apply Complex.ext <;> simp [zUnifier]

/-- **F — and the reflection is the ambient's exchange**, so the characterization is not vacuous. -/
theorem zUnifier_is_an_ambient_exchange : AmbientExchange zUnifier where
  ends := by
    rw [← glide_zero_is_zUnifier]
    exact every_glide_is_an_ends_exchange 0
  same_at_every_height := fun z t => by
    unfold zUnifier
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  prior_is_posterior := ⟨(1 / 2 : ℂ), (zUnifier_fixed_locus _).mpr (by norm_num)⟩

/-! ### each clause carries weight -/

/-- **F — every glide is the same at every height.** -/
theorem glide_is_same_at_every_height (n : ℤ) (z : ℂ) (t : ℝ) :
    glide n (z + (t : ℂ) * Complex.I) = glide n z + (t : ℂ) * Complex.I := by
  unfold glide
  rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- **F — WITHOUT PRIOR=POSTERIOR, the glides remain.** At every nonzero winding the glide is an
exchange of the ends and the same at every height, and fixes no point. -/
theorem the_prior_is_posterior_clause_is_load_bearing (n : ℤ) (hn : n ≠ 0) :
    EndsExchangeOnC (glide n) ∧
    (∀ (z : ℂ) (t : ℝ), glide n (z + (t : ℂ) * Complex.I) = glide n z + (t : ℂ) * Complex.I) ∧
    ¬ ∃ p : ℂ, glide n p = p :=
  ⟨every_glide_is_an_ends_exchange n, glide_is_same_at_every_height n,
   fun ⟨p, hp⟩ => glide_fixes_nothing hn p hp⟩

/-- **F — WITHOUT THE SAME AT EVERY HEIGHT, the point exchange remains.** `s ↦ 1 − s` is an exchange
of the ends with a fixed point, is not the same at every height, and is not the reflection. -/
theorem the_same_at_every_height_clause_is_load_bearing :
    EndsExchangeOnC feFull ∧ (∃ p : ℂ, feFull p = p) ∧
    ¬ (∀ (z : ℂ) (t : ℝ), feFull (z + (t : ℂ) * Complex.I) = feFull z + (t : ℂ) * Complex.I) ∧
    feFull ≠ zUnifier := by
  refine ⟨⟨?_, ?_⟩, ⟨(1 / 2 : ℂ), by unfold feFull; norm_num⟩, ?_, feFull_ne_zUnifier⟩
  · rw [source_degree, sink_degree]
    push_cast
    simp [feFull]
  · intro z t
    unfold feFull
    ring
  · intro h
    have h1 := congrArg Complex.im (h 0 1)
    simp [feFull] at h1
    norm_num at h1

/-! ### what follows from the ambient's exchange -/

/-- **F — THE EARLIER HYPOTHESES ARE CONSEQUENCES.** The ambient's exchange restricts to `feScale` on
the real axis, fixes the weld point at every height, has no privileged point, has the collapse as a
return face, and that return face realizes the coupling quotient's collapse along every admitted leg
at every bedrock scale. -/
theorem ambientExchange_consequences {E : ℂ → ℂ} (h : AmbientExchange E) :
    RestrictsToTheEndsExchange E ∧
    (∀ t : ℝ, E ⟨1 / 2, t⟩ = ⟨1 / 2, t⟩) ∧
    NoPrivilegedPoint E ∧
    IsReturnFace E RET.Convergence.GCCSpectralCollapse.gccCollapse ∧
    (∀ {α : Type} (c : ℝ) (W : GenC α → ℂ), AdmittedLeg W → ∀ g : GenC α,
      Realizes gccF RET.Convergence.GCCSpectralCollapse.gccCollapse
        (fun q : GenF α => collapseWitness c q + W g)) := by
  have hEq : E = zUnifier := funext (ambientExchange_is_zUnifier h)
  subst hEq
  refine ⟨zUnifier_meets_the_conditions.1, fun t => (zUnifier_fixed_locus _).mpr rfl,
    zUnifier_meets_the_conditions.2.2,
    RET.Convergence.ReturnFaceIsTheSymmetrization.gccCollapse_is_the_returnFace, ?_⟩
  intro α c W hW g
  exact gccCollapse_realized_with_every_admitted_leg c W hW g

/-- **F (capstone of §13) — the reflection is the ambient's exchange.**

(i) An exchange of the arrow's ends that is the same at every winding height and whose prior and
posterior coincide somewhere is `zUnifier`; and `zUnifier` is one.
(ii) Each clause carries weight: without prior=posterior the glides at nonzero winding remain, fixing
nothing; without the same at every height the point exchange remains, which is not the reflection.
(iii) `RestrictsToTheEndsExchange`, the weld line, the absence of a privileged point, and the collapse
as its return face, realized along every admitted leg, all follow. -/
theorem the_reflection_is_the_ambients_exchange :
    (∀ E : ℂ → ℂ, AmbientExchange E → ∀ s, E s = zUnifier s) ∧
    AmbientExchange zUnifier ∧
    (∀ n : ℤ, n ≠ 0 → EndsExchangeOnC (glide n) ∧
      (∀ (z : ℂ) (t : ℝ), glide n (z + (t : ℂ) * Complex.I) = glide n z + (t : ℂ) * Complex.I) ∧
      ¬ ∃ p : ℂ, glide n p = p) ∧
    (EndsExchangeOnC feFull ∧ (∃ p : ℂ, feFull p = p) ∧
      ¬ (∀ (z : ℂ) (t : ℝ), feFull (z + (t : ℂ) * Complex.I) = feFull z + (t : ℂ) * Complex.I) ∧
      feFull ≠ zUnifier) ∧
    (∀ E : ℂ → ℂ, AmbientExchange E →
      RestrictsToTheEndsExchange E ∧ (∀ t : ℝ, E ⟨1 / 2, t⟩ = ⟨1 / 2, t⟩) ∧
      NoPrivilegedPoint E ∧ IsReturnFace E RET.Convergence.GCCSpectralCollapse.gccCollapse) :=
  ⟨fun E h s => ambientExchange_is_zUnifier h s,
   zUnifier_is_an_ambient_exchange,
   the_prior_is_posterior_clause_is_load_bearing,
   the_same_at_every_height_clause_is_load_bearing,
   fun E h => ⟨(ambientExchange_consequences h).1, (ambientExchange_consequences h).2.1,
     (ambientExchange_consequences h).2.2.1, (ambientExchange_consequences h).2.2.2.1⟩⟩

/-! ## §14 — the ambient's collapse: a return face that keeps the height, forced to be `gccCollapse`

The ambient at height `t` has its prior and its posterior both at height `t`, so identifying them
lands at height `t`. `AmbientCollapse E C` states the collapse this way: a return face of the
exchange that keeps each point's height. Then:

* with the ambient's exchange, it is `gccCollapse` (`ambientCollapse_is_gccCollapse`), and
  `gccCollapse` is one (`gccCollapse_is_an_ambient_collapse`);
* the height clause carries weight: `otherReturnFace` is a return face of the reflection, the same at
  every height, does not keep the height, and is not the collapse
  (`the_keeps_the_height_clause_is_load_bearing`);
* so for an ambient exchange and an ambient collapse of it, the exchange is the reflection, the
  collapse is `gccCollapse`, and the collapse is realized along every admitted leg
  (`the_ambients_exchange_and_collapse_are_forced`). -/

open RET.Convergence.TheSinkReadingIsTheSourceReading (otherReturnFace otherReturnFace_is_a_returnFace)

/-- The **ambient's collapse** for an exchange `E`: a return face of `E` that keeps each point's
height. -/
structure AmbientCollapse (E C : ℂ → ℂ) : Prop where
  face : IsReturnFace E C
  keeps_the_height : ∀ s : ℂ, (C s).im = s.im

/-- **F — THE AMBIENT'S COLLAPSE IS `gccCollapse`.** A return face lands in its weld, which for the
ambient's exchange is the line `Re = ½`; keeping the height fixes the rest. -/
theorem ambientCollapse_is_gccCollapse {E C : ℂ → ℂ} (hE : AmbientExchange E)
    (hC : AmbientCollapse E C) (s : ℂ) : C s = RET.Convergence.GCCSpectralCollapse.gccCollapse s := by
  have hEq : E = zUnifier := funext (ambientExchange_is_zUnifier hE)
  have hw : E (C s) = C s := returnFace_maps_into_weld hC.face s
  rw [hEq, zUnifier_fixed_locus] at hw
  apply Complex.ext
  · rw [hw]; rfl
  · rw [hC.keeps_the_height]; rfl

/-- **F — and `gccCollapse` is the ambient's collapse** for every ambient exchange. -/
theorem gccCollapse_is_an_ambient_collapse {E : ℂ → ℂ} (hE : AmbientExchange E) :
    AmbientCollapse E RET.Convergence.GCCSpectralCollapse.gccCollapse := by
  have hEq : E = zUnifier := funext (ambientExchange_is_zUnifier hE)
  subst hEq
  exact ⟨RET.Convergence.ReturnFaceIsTheSymmetrization.gccCollapse_is_the_returnFace,
    fun s => rfl⟩

/-- **F — `otherReturnFace` is the same at every height.** So §13's height clause on the exchange does
not by itself exclude it. -/
theorem otherReturnFace_is_same_at_every_height (s : ℂ) (t : ℝ) :
    otherReturnFace (s + (t : ℂ) * Complex.I) = otherReturnFace s + (t : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [otherReturnFace]
  · simp [otherReturnFace]
    ring

/-- **F — WITHOUT KEEPING THE HEIGHT, `otherReturnFace` remains.** It is a return face of the
reflection and the same at every height, but it writes the square of the depth offset into the
winding, and it is not the collapse. -/
theorem the_keeps_the_height_clause_is_load_bearing :
    IsReturnFace zUnifier otherReturnFace ∧
    (∀ (s : ℂ) (t : ℝ),
      otherReturnFace (s + (t : ℂ) * Complex.I) = otherReturnFace s + (t : ℂ) * Complex.I) ∧
    ¬ (∀ s : ℂ, (otherReturnFace s).im = s.im) ∧
    otherReturnFace ≠ RET.Convergence.GCCSpectralCollapse.gccCollapse := by
  refine ⟨otherReturnFace_is_a_returnFace, otherReturnFace_is_same_at_every_height, ?_, ?_⟩
  · intro h
    have h1 := h 1
    simp [otherReturnFace] at h1
    norm_num at h1
  · intro h
    have h1 := congrArg Complex.im (congrFun h 1)
    simp [otherReturnFace, RET.Convergence.GCCSpectralCollapse.gccCollapse] at h1
    norm_num at h1

/-- **F (capstone of §14) — the ambient's exchange is the reflection and its collapse is `gccCollapse`.** For any
ambient exchange `E` and ambient collapse `C` of it: `E` is the reflection, `C` is `gccCollapse`, and
`C` realizes the coupling quotient's collapse along every admitted leg at every bedrock scale — so the
return-face and realization hypotheses of the forcing are consequences. -/
theorem the_ambients_exchange_and_collapse_are_forced {E C : ℂ → ℂ} (hE : AmbientExchange E)
    (hC : AmbientCollapse E C) :
    (∀ s, E s = zUnifier s) ∧
    (∀ s, C s = RET.Convergence.GCCSpectralCollapse.gccCollapse s) ∧
    IsReturnFace E C ∧
    (∀ {α : Type} (c : ℝ) (W : GenC α → ℂ), AdmittedLeg W → ∀ g : GenC α,
      Realizes gccF C (fun q : GenF α => collapseWitness c q + W g)) := by
  have hCeq : C = RET.Convergence.GCCSpectralCollapse.gccCollapse :=
    funext (ambientCollapse_is_gccCollapse hE hC)
  refine ⟨ambientExchange_is_zUnifier hE, ambientCollapse_is_gccCollapse hE hC, hC.face, ?_⟩
  intro α c W hW g
  rw [hCeq]
  exact gccCollapse_realized_with_every_admitted_leg c W hW g

/-- **F — the characterization is inhabited**: the reflection and the collapse are an ambient
exchange and its ambient collapse. -/
theorem the_reflection_and_the_collapse_are_the_ambients :
    AmbientExchange zUnifier ∧
    AmbientCollapse zUnifier RET.Convergence.GCCSpectralCollapse.gccCollapse :=
  ⟨zUnifier_is_an_ambient_exchange, gccCollapse_is_an_ambient_collapse zUnifier_is_an_ambient_exchange⟩

/-! ## §15 — the generator's face is the ambient's return: generated content is on the weld

Generation is the return (`OnlyTheCascadeGenerates`), the return lands in the ambient, and the ambient
is where prior is posterior. `AmbientReturn E I` states the generator's face this way: it lands in the
ambient exchange's weld and keeps the height. Then:

* the ambient's return is `gccCollapse`, which is the sink reading (`ambientReturn_is_gccCollapse`,
  `ambientReturn_is_sinkReading`), and the sink reading is one (`sinkReading_is_an_ambient_return`);
* each clause carries weight: the section `transmit` keeps the height and does not land in the weld;
  `otherReturnFace` lands in the weld and does not keep the height
  (`the_ambient_return_clauses_are_load_bearing`);
* **the discharge needs only the landing**: any realization of the generator by a map landing in the
  ambient's weld puts every generated term at real part `½`, self-relating, with no external referent
  (`generated_content_is_on_the_weld`) — no height clause;
* a realization of the collapse by `gccCollapse`, the section by `transmit` and the generator by the
  ambient's return sends `integrationF q` and `gccF (granularF q)` to one point
  (`the_law_is_the_convergence_of_the_two_readings`);
* such a realization exists, at every winding and bedrock scale (`the_spiral_realizes_the_ambient_return`),
  so the statement is inhabited (`generated_content_is_on_the_ambient_exchanges_weld`). -/

open RET.Convergence.GPNStrongFullCouplingLaws (integrationF granularF)
open RET.Convergence.GeneratedTermsAreRealizedOnTheWeld (GeneratedTerm)
open RET.Convergence.TheSinkReadingIsTheSourceReading
  (sinkReading sinkReading_eq sinkReading_preserves_frequency gccCollapse_is_the_ends_mediator
   forced_realizations_identify_the_law spiral_realizes_integration_by_the_sink_reading)
open RET.Convergence.RETRiemannClosureNative (SelfRelates selfRelates_iff_onWeld)
open RET.Convergence.SpectralGPNStrongInstantiation (NoExternalReferent spectral_instantiation)

/-- The **ambient's return** for an exchange `E`: a map landing in `E`'s weld — where the ambient's
prior and posterior coincide — that keeps each point's height. -/
structure AmbientReturn (E I : ℂ → ℂ) : Prop where
  lands_in_the_ambient : ∀ s : ℂ, E (I s) = I s
  keeps_the_height : ∀ s : ℂ, (I s).im = s.im

/-- **F — THE AMBIENT'S RETURN IS `gccCollapse`.** It lands on the line `Re = ½` and keeps the
height. -/
theorem ambientReturn_is_gccCollapse {E I : ℂ → ℂ} (hE : AmbientExchange E) (h : AmbientReturn E I)
    (s : ℂ) : I s = RET.Convergence.GCCSpectralCollapse.gccCollapse s := by
  have hEq : E = zUnifier := funext (ambientExchange_is_zUnifier hE)
  have hw := h.lands_in_the_ambient s
  rw [hEq, zUnifier_fixed_locus] at hw
  apply Complex.ext
  · rw [hw]; rfl
  · rw [h.keeps_the_height]; rfl

/-- **F — so it is the sink reading**: the unique mediator of each pair `{s, zUnifier s}`. -/
theorem ambientReturn_is_sinkReading {E I : ℂ → ℂ} (hE : AmbientExchange E) (h : AmbientReturn E I)
    (s : ℂ) : I s = sinkReading s := by
  rw [ambientReturn_is_gccCollapse hE h, gccCollapse_is_the_ends_mediator]

/-- **F — and the sink reading is the ambient's return** for every ambient exchange. -/
theorem sinkReading_is_an_ambient_return {E : ℂ → ℂ} (hE : AmbientExchange E) :
    AmbientReturn E sinkReading := by
  have hEq : E = zUnifier := funext (ambientExchange_is_zUnifier hE)
  subst hEq
  refine ⟨fun s => ?_, sinkReading_preserves_frequency⟩
  rw [zUnifier_fixed_locus, sinkReading_eq]

/-- **F — EACH CLAUSE CARRIES WEIGHT.** The section `transmit` (the identity) keeps the height but does
not land in the weld; `otherReturnFace` lands in the weld but does not keep the height. -/
theorem the_ambient_return_clauses_are_load_bearing :
    (∀ s : ℂ, (RET.Convergence.GranularAmbientViewAsPointing.transmit s).im = s.im) ∧
    ¬ (∀ s : ℂ, zUnifier (RET.Convergence.GranularAmbientViewAsPointing.transmit s)
        = RET.Convergence.GranularAmbientViewAsPointing.transmit s) ∧
    (∀ s : ℂ, zUnifier (otherReturnFace s) = otherReturnFace s) ∧
    ¬ (∀ s : ℂ, (otherReturnFace s).im = s.im) := by
  refine ⟨fun s => by rw [RET.Convergence.GranularAmbientViewAsPointing.transmit_faithful], ?_,
    fun s => returnFace_maps_into_weld otherReturnFace_is_a_returnFace s,
    the_keeps_the_height_clause_is_load_bearing.2.2.1⟩
  intro h
  have h0 := h 0
  rw [RET.Convergence.GranularAmbientViewAsPointing.transmit_faithful, zUnifier_fixed_locus] at h0
  norm_num at h0

/-- **F — GENERATED CONTENT IS ON THE WELD.** For the ambient's exchange `E`, any map `I` landing in
its weld, and any realization `R` of the generator by `I`: every generated term is realized at real
part `½`, self-relates, and has no external referent. Only the landing is used — no height clause. -/
theorem generated_content_is_on_the_weld {α : Type} {E I : ℂ → ℂ} (hE : AmbientExchange E)
    (hland : ∀ s : ℂ, E (I s) = I s) {R : GenF α → ℂ} (hR : Realizes integrationF I R)
    {q : GenF α} (hq : GeneratedTerm q) :
    (R q).re = 1 / 2 ∧ SelfRelates (R q) ∧ NoExternalReferent (R q) := by
  obtain ⟨p, rfl⟩ := hq
  have hEq : E = zUnifier := funext (ambientExchange_is_zUnifier hE)
  have hw : E (I (R p)) = I (R p) := hland (R p)
  rw [hEq, zUnifier_fixed_locus] at hw
  have hre : (R (integrationF p)).re = 1 / 2 := by rw [hR p]; exact hw
  exact ⟨hre, (selfRelates_iff_onWeld _).mpr hre, (spectral_instantiation _).2.mpr hre⟩

/-- **F — THE LAW IS THE CONVERGENCE OF THE TWO READINGS.** A realization by the collapse, the
section, and the ambient's return sends `integrationF q` and `gccF (granularF q)` to one point: the
return read from the sink and read from the source agree. -/
theorem the_law_is_the_convergence_of_the_two_readings {α : Type} {E I : ℂ → ℂ}
    (hE : AmbientExchange E) (hI : AmbientReturn E I) {R : GenF α → ℂ}
    (hgcc : Realizes gccF RET.Convergence.GCCSpectralCollapse.gccCollapse R)
    (hsec : Realizes granularF RET.Convergence.GranularAmbientViewAsPointing.transmit R)
    (hint : Realizes integrationF I R) (q : GenF α) :
    R (integrationF q) = R (gccF (granularF q)) := by
  have hIeq : I = sinkReading := funext (ambientReturn_is_sinkReading hE hI)
  rw [hIeq] at hint
  exact forced_realizations_identify_the_law hgcc hsec hint q

/-- **F (re-exported) — the spiral realizes the generator by the ambient's return**, at every winding
and every bedrock scale. -/
theorem the_spiral_realizes_the_ambient_return {α : Type} (c : ℝ) (g : GenC α) :
    Realizes integrationF sinkReading
      (fun q : GenF α => RET.Convergence.TheRealizationIsTheSpiral.spiral c q g) :=
  spiral_realizes_integration_by_the_sink_reading c g

/-- **F (re-exported) — THE GENERATOR IS THE RETURN, AND THE RETURN LANDS IN THE AMBIENT.** Exactly
one of the seven couplings generates, decided by where its output lands, and it is the integration
cascade; its only outbound leg is the return into the ambient, which is not a coupling. So
`GeneratedTerm` — an output of `integrationF` — is an output of the return. -/
theorem the_generator_is_the_return :
    (∀ c : RET.Convergence.CanonicalCouplingOrder.Coupling,
      RET.Convergence.OnlyTheCascadeGenerates.Generative c ↔
        c = RET.Convergence.CanonicalCouplingOrder.Coupling.integration) ∧
    (RET.Convergence.CanonicalCouplingOrder.ReturnLeg
        RET.Convergence.CanonicalCouplingOrder.Position.integration
        RET.Convergence.CanonicalCouplingOrder.Position.ambient ∧
      ∀ c : RET.Convergence.CanonicalCouplingOrder.Coupling,
        RET.Convergence.CanonicalCouplingOrder.site c ≠
          RET.Convergence.CanonicalCouplingOrder.Position.ambient) :=
  ⟨RET.Convergence.OnlyTheCascadeGenerates.generative_iff_integration,
   RET.Convergence.OnlyTheCascadeGenerates.the_return_leaves_the_passage⟩

/-- **F (capstone of §15) — under every realization of the generator by a map landing in the ambient
exchange's weld, generated content is at real part `½`.**

(i) For every ambient exchange `E`, every map `I` landing in its weld, and every realization of the
generator by `I`, every generated term is realized at real part `½`.
(ii) The reflection is an ambient exchange and the sink reading is its ambient return, which is the
collapse.
(iii) The spiral realizes the generator by it at every winding and bedrock scale, so (i) is not
vacuous.
(iv) The generator is the integration cascade, uniquely, and its only outbound leg is the return into
the ambient. -/
theorem generated_content_is_on_the_ambient_exchanges_weld :
    (∀ {α : Type} (E I : ℂ → ℂ) (R : GenF α → ℂ), AmbientExchange E →
      (∀ s : ℂ, E (I s) = I s) → Realizes integrationF I R →
      ∀ q : GenF α, GeneratedTerm q → (R q).re = 1 / 2) ∧
    AmbientExchange zUnifier ∧
    AmbientReturn zUnifier sinkReading ∧
    (∀ s : ℂ, sinkReading s = RET.Convergence.GCCSpectralCollapse.gccCollapse s) ∧
    (∀ {α : Type} (c : ℝ) (g : GenC α),
      Realizes integrationF sinkReading
        (fun q : GenF α => RET.Convergence.TheRealizationIsTheSpiral.spiral c q g)) ∧
    (∀ c : RET.Convergence.CanonicalCouplingOrder.Coupling,
      RET.Convergence.OnlyTheCascadeGenerates.Generative c ↔
        c = RET.Convergence.CanonicalCouplingOrder.Coupling.integration) :=
  ⟨fun E I R hE hland hR q hq => (generated_content_is_on_the_weld hE hland hR hq).1,
   zUnifier_is_an_ambient_exchange,
   sinkReading_is_an_ambient_return zUnifier_is_an_ambient_exchange,
   fun s => (gccCollapse_is_the_ends_mediator s).symm,
   fun c g => the_spiral_realizes_the_ambient_return c g,
   the_generator_is_the_return.1⟩

/-! ## Axiom footprint -/

#print axioms out_automatic_iff_degree_zero
#print axioms in_automatic_iff_degree_pos
#print axioms out_automatic_iff_exchanged_degree_one
#print axioms at_an_end_degree_is_the_automatic_direction
#print axioms the_ends_in_both_readings
#print axioms reverses_is_forward_to_return
#print axioms return_undoes_forward
#print axioms reverses_iff_reflection
#print axioms endsExchange_iff
#print axioms endsExchange_of_the_ends
#print axioms endsExchange_swaps_back
#print axioms endsExchange_involutive
#print axioms endsExchange_fixed_iff
#print axioms symmetrization_lands_at_the_midpoint
#print axioms endsExchange_noPrivilegedPoint
#print axioms endsExchange_symm
#print axioms endsExchange_covariant
#print axioms place_midpoint
#print axioms every_placement_carries_the_weld
#print axioms the_real_axis_is_the_depth_ruler
#print axioms the_exchange_read_multiplicatively
#print axioms at_the_arrows_ends
#print axioms the_arrows_weld
#print axioms restrictsToTheEndsExchange_from_the_arrow
#print axioms the_exchange_is_forced_by_the_arrow
#print axioms the_arrows_ends_force_the_reflection

#print axioms legStep_re
#print axioms legStep_im
#print axioms spiralRead_legStep
#print axioms spiralRead_return_leg
#print axioms spiralRead_return_leg_is_psi
#print axioms two_legs_are_one_closure
#print axioms spiralRead_two_legs
#print axioms the_exchange_carries_each_leg_to_its_return
#print axioms coverLift_fwd
#print axioms coverLift_ret
#print axioms coverLift_respects
#print axioms coverLift_re
#print axioms coverLift_im
#print axioms coverLift_reads_the_rung
#print axioms coverLift_and_winding_differ_by_whole_rungs
#print axioms full_closure_factor_is_one_rung
#print axioms full_closure_fixes_the_winding_up_to_whole_turns
#print axioms the_isometric_part_is_the_winding
#print axioms the_lift_by_the_loops_steps_is_coverLift
#print axioms coverLift_lifts_by_the_loops_steps
#print axioms legs_alone_do_not_force
#print axioms the_mediator_is_an_advance_off_the_leg_lattice
#print axioms reversesEveryScaleAdvance_iff
#print axioms endsExchangeOfTheRuler_iff
#print axioms the_exchange_is_forced_by_the_arrows_ruler
#print axioms the_advance_is_the_return_cascades_step

#print axioms the_sink_reads_phi_sq
#print axioms reads_as_the_sink_iff
#print axioms endsExchangeOnC_on_the_real_axis
#print axioms source_goes_to_a_sink_lift
#print axioms every_glide_is_an_ends_exchange
#print axioms glide_zero_is_zUnifier
#print axioms glide_fixes_nothing
#print axioms glide_has_no_return_face
#print axioms a_weld_at_winding_zero_forces_the_sink
#print axioms restricts_from_the_ends_and_the_weld
#print axioms the_realized_collapse_is_a_weld_at_winding_zero
#print axioms the_exchange_is_forced_on_the_closure_coordinate
#print axioms the_exchange_keeps_the_real_axis_in_place

#print axioms fixing_the_weld_line_forces_zUnifier
#print axioms the_realized_collapse_fixes_the_weld_line
#print axioms the_exchange_is_forced_from_the_ends_and_the_realized_collapse
#print axioms no_privileged_point_is_a_consequence
#print axioms the_exchange_treats_every_winding_alike

#print axioms ambientExchange_real_fixed_point
#print axioms ambientExchange_source_to_sink
#print axioms ambientExchange_is_zUnifier
#print axioms zUnifier_is_an_ambient_exchange
#print axioms glide_is_same_at_every_height
#print axioms the_prior_is_posterior_clause_is_load_bearing
#print axioms the_same_at_every_height_clause_is_load_bearing
#print axioms ambientExchange_consequences
#print axioms the_reflection_is_the_ambients_exchange

#print axioms ambientCollapse_is_gccCollapse
#print axioms gccCollapse_is_an_ambient_collapse
#print axioms otherReturnFace_is_same_at_every_height
#print axioms the_keeps_the_height_clause_is_load_bearing
#print axioms the_ambients_exchange_and_collapse_are_forced
#print axioms the_reflection_and_the_collapse_are_the_ambients

#print axioms ambientReturn_is_gccCollapse
#print axioms ambientReturn_is_sinkReading
#print axioms sinkReading_is_an_ambient_return
#print axioms the_ambient_return_clauses_are_load_bearing
#print axioms generated_content_is_on_the_weld
#print axioms the_law_is_the_convergence_of_the_two_readings
#print axioms the_spiral_realizes_the_ambient_return
#print axioms the_generator_is_the_return
#print axioms generated_content_is_on_the_ambient_exchanges_weld

end RET.Convergence.TheArrowsEndsForceTheReflection
