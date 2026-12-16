/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheAmbientExchangeIsForcedOnTheCover — an exchange of the arrow's ends on the closure coordinate
  that is carried by the ambient's flow, privileges no orientation of the winding, and on the depth
  ruler is an exchange of the ruler's ends, is `zUnifier`; keeping the height and the ruler exchange
  at every height are consequences; no reversal of real translations is used

## The three clauses

An exchange `E : ℂ → ℂ` is an `AmbientEndsExchange` when

  * **the ambient's flow carries it** (no privileged height): `E (z + s·i) = E z + s·i`. The heights
    are the return loop's own: the legs it admits are exactly the winding translated by a real base,
    and the translate is the flow (`the_heights_are_the_return_loops_legs`);
  * **it privileges no orientation of the winding**: `E (z̄) = (E z)‾`. Height reflection is the
    exchange of the arena's two mediators `±i`, the arena's one non-identity symmetry, and it carries
    one forward step's advance to one return step's (`height_reflection_is_the_mediator_exchange`,
    `height_reflection_reverses_the_winding`);
  * **on the depth ruler it is an exchange of the ruler's ends**: `x ↦ (E x).re` is a
    `TheEndsExchangeIsForcedOnTheRuler.RulerEndsExchange` — it swaps the arrow's ends, privileges no
    depth, and reverses the passage's direction.

Each clause is a symmetry; none states an amount. The coordinates are the arena's own
(`TheArenaIsTheRadialRegisterWithItsMediator`): the carrier is initial among registers hosting the
radial pair's mediator, `re` is the radial coordinate, `im` the mediator's coefficient, and `i` the
mediator.

## The forcing

On the real axis the ruler clause gives `(E x).re = 1 − x`, and the orientation clause, at a real
`x`, gives `(E x).im = 0` (`on_the_ruler`). The flow carries this to every height:

  > **`the_ambient_exchange_is_forced`** — `E = zUnifier`.

`zUnifier` is one (`zUnifier_is_an_ambient_ends_exchange`). Keeping the height and the ruler exchange
at every height follow (`keeps_the_height_is_a_consequence`,
`ruler_exchange_at_every_height_is_a_consequence`).

## Each clause is load-bearing

  * **without the orientation clause**: for each integer `n`, the shear
    `shear n ⟨x, t⟩ = ⟨1 − x, t + n·pitch·(1 − 2x)⟩` is carried by the flow, is the ruler exchange on
    the depth ruler, sends the source to a lift of the sink and the sink to a lift of the source, and
    fixes the whole line `Re = ½`. Height reflection carries `shear n` to `shear (−n)`, so it is
    orientation-symmetric exactly when `n = 0`, and for `n ≠ 0` it is not `zUnifier`
    (`the_shears_remain`, `shear_reflects_to_the_opposite_shear`, `shear_is_symmetric_iff_zero`);
  * **without the flow clause**: the point exchange `feFull s = 1 − s` privileges no orientation, is
    the ruler exchange on the depth ruler, and is not `zUnifier` (`the_point_exchange_remains`);
  * **without the ruler clause**: the identity is carried by the flow and privileges no orientation
    (`the_identity_remains`).

## The shipped premises are consequences

An ambient ends exchange is the shipped `TheArrowsEndsForceTheReflection.AmbientExchange`, whose
`EndsExchangeOnC.reverses` field reverses every real translation of depth
(`the_shipped_ambient_exchange_is_a_consequence`); with it, every ambient collapse is `gccCollapse`
and generated content is realized at real part `½` (`the_collapse_and_the_weld_follow`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheEndsExchangeIsForcedOnTheRuler
import RET.Convergence.TheArrowsEndsForceTheReflection
import RET.Convergence.TheArenaIsTheRadialRegisterWithItsMediator
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheAmbientExchangeIsForcedOnTheCover

open RET.Convergence.RHConverterFixedPointAssembly (feScale zUnifier feFull)
open RET.Convergence.TheEndsExchangeIsForcedOnTheRuler
  (RulerEndsExchange the_exchange_is_forced feScale_is_a_ruler_ends_exchange)
open RET.Convergence.TheArrowsEndsForceTheReflection
  (AmbientExchange AmbientCollapse zUnifier_is_an_ambient_exchange reads_as_the_sink_iff
   the_ambients_exchange_and_collapse_are_forced generated_content_is_on_the_weld)
open RET.Convergence.TheSinkReadingIsTheSourceReading
  (AdmittedLeg flowedLeg every_flow_translate_is_admitted every_admitted_leg_is_a_flow_translate
   the_translate_is_the_flow)
open RET.Convergence.GPNStrongReturnFlow (GenC)
open RET.Convergence.GPNStrongFullCouplingLaws (GenF integrationF)
open RET.Convergence.IdempotentLawForcesTheFaceMultiplier (Realizes)
open RET.Convergence.GeneratedTermsAreRealizedOnTheWeld (GeneratedTerm)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (pitch pitch_pos spiralRead)

/-! ## §1 — the heights, and the winding's two orientations -/

/-- **F (re-exported) — the heights are the return loop's legs.** Every leg the return loop admits is
the winding translated by a real base, every such translate is admitted, and distinct bases give
distinct legs. -/
theorem the_heights_are_the_return_loops_legs {α : Type} :
    (∀ t : ℝ, AdmittedLeg (flowedLeg (α := α) t)) ∧
    (∀ W : GenC α → ℂ, AdmittedLeg W → ∀ g, W g = flowedLeg (W GenC.irc).im g) ∧
    (∀ t t' : ℝ, t ≠ t' → flowedLeg (α := α) t GenC.irc ≠ flowedLeg (α := α) t' GenC.irc) :=
  ⟨every_flow_translate_is_admitted, fun W h g => every_admitted_leg_is_a_flow_translate h g,
   fun t t' h => (RET.Convergence.TheSinkReadingIsTheSourceReading.the_step_counts_do_not_fix_the_base
     h).2.2⟩

/-- **F — height reflection reverses the winding.** It carries one forward step's advance `pitch·i`
to one return step's `−pitch·i`, and fixes every depth. -/
theorem height_reflection_reverses_the_winding :
    (starRingEnd ℂ) ((pitch : ℂ) * Complex.I) = -((pitch : ℂ) * Complex.I) ∧
    (∀ x : ℝ, (starRingEnd ℂ) (x : ℂ) = (x : ℂ)) :=
  ⟨by simp [map_mul], fun x => Complex.conj_ofReal x⟩

/-- **F (re-exported) — height reflection is the exchange of the arena's two mediators.** The
elements squaring to the radial pair's product are exactly `±i`; the arena's symmetries over the
radial register are the identity and their exchange; and that exchange is `conj`, fixing exactly the
radial register. -/
theorem height_reflection_is_the_mediator_exchange :
    (∀ z : ℂ, z * z = ((RET.Convergence.GL2ZMobiusOrbits.phi * RET.Convergence.GL2ZMobiusOrbits.psi
      : ℝ) : ℂ) ↔ z = Complex.I ∨ z = -Complex.I) ∧
    (∀ f : ℂ →ₐ[ℝ] ℂ, f = AlgHom.id ℝ ℂ ∨ f = Complex.conjAe.toAlgHom) ∧
    (∀ z : ℂ, Complex.conjAe z = (starRingEnd ℂ) z) ∧
    (∀ z : ℂ, (starRingEnd ℂ) z = z ↔ z.im = 0) :=
  ⟨RET.Convergence.TheArenaIsTheRadialRegisterWithItsMediator.exactly_two_mediators,
   RET.Convergence.TheArenaIsTheRadialRegisterWithItsMediator.the_symmetries_are_the_mediator_exchange.1,
   RET.Convergence.TheArenaIsTheRadialRegisterWithItsMediator.the_symmetries_are_the_mediator_exchange.2.2.2,
   RET.Convergence.TheArenaIsTheRadialRegisterWithItsMediator.the_exchange_fixes_exactly_the_radial_register⟩

/-! ## §2 — the ambient's exchange of the ends -/

/-- **The ambient's exchange of the arrow's ends on the closure coordinate**: carried by the
ambient's flow, privileging no orientation of the winding, and on the depth ruler an exchange of the
ruler's ends. -/
structure AmbientEndsExchange (E : ℂ → ℂ) : Prop where
  carried_by_the_flow : ∀ (z : ℂ) (s : ℝ), E (z + (s : ℂ) * Complex.I) = E z + (s : ℂ) * Complex.I
  no_privileged_orientation : ∀ z : ℂ, E ((starRingEnd ℂ) z) = (starRingEnd ℂ) (E z)
  ruler_exchange : RulerEndsExchange (fun x : ℝ => (E (x : ℂ)).re)

/-- **F — on the depth ruler the exchange is `x ↦ 1 − x`, at height `0`.** -/
theorem on_the_ruler {E : ℂ → ℂ} (h : AmbientEndsExchange E) (x : ℝ) :
    E (x : ℂ) = ((1 - x : ℝ) : ℂ) := by
  have hre : (E (x : ℂ)).re = 1 - x := the_exchange_is_forced h.ruler_exchange x
  have him : (E (x : ℂ)).im = 0 := by
    have hc := h.no_privileged_orientation (x : ℂ)
    rw [Complex.conj_ofReal] at hc
    have := congrArg Complex.im hc
    simp at this
    linarith
  apply Complex.ext
  · rw [hre]; simp
  · rw [him]; simp

/-- **F — THE AMBIENT'S EXCHANGE IS FORCED: it is `zUnifier`.** -/
theorem the_ambient_exchange_is_forced {E : ℂ → ℂ} (h : AmbientEndsExchange E) (z : ℂ) :
    E z = zUnifier z := by
  have hz : z = ((z.re : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * Complex.I := (Complex.re_add_im z).symm
  rw [hz, h.carried_by_the_flow, on_the_ruler h]
  apply Complex.ext <;> simp [zUnifier]

/-- **F — and `zUnifier` is one.** -/
theorem zUnifier_is_an_ambient_ends_exchange : AmbientEndsExchange zUnifier where
  carried_by_the_flow := fun z s => by
    unfold zUnifier
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  no_privileged_orientation := fun z => by
    unfold zUnifier
    simp [map_sub]
  ruler_exchange := by
    have hfun : (fun x : ℝ => (zUnifier (x : ℂ)).re) = feScale := by
      funext x; simp [zUnifier, feScale]
    rw [hfun]
    exact feScale_is_a_ruler_ends_exchange

/-! ## §3 — keeping the height, and the ruler exchange at every height, are consequences -/

/-- **F — it keeps the height.** -/
theorem keeps_the_height_is_a_consequence {E : ℂ → ℂ} (h : AmbientEndsExchange E) (z : ℂ) :
    (E z).im = z.im := by
  rw [the_ambient_exchange_is_forced h]; simp [zUnifier]

/-- **F — and at every height its depth reading is an exchange of the ruler's ends.** -/
theorem ruler_exchange_at_every_height_is_a_consequence {E : ℂ → ℂ} (h : AmbientEndsExchange E)
    (t : ℝ) : RulerEndsExchange (fun x : ℝ => (E ⟨x, t⟩).re) := by
  have hfun : (fun x : ℝ => (E ⟨x, t⟩).re) = feScale := by
    funext x; rw [the_ambient_exchange_is_forced h]; simp [zUnifier, feScale]
  rw [hfun]
  exact feScale_is_a_ruler_ends_exchange

/-! ## §4 — each clause is load-bearing -/

/-- The **shear** at winding `n`: the ruler exchange on depth, with the depth written into the
winding through the deck element `n`. -/
noncomputable def shear (n : ℤ) (z : ℂ) : ℂ := ⟨1 - z.re, z.im + n * pitch * (1 - 2 * z.re)⟩

/-- **F — every shear is carried by the flow, is the ruler exchange on the depth ruler, sends the
source to a lift of the sink and the sink to a lift of the source, and fixes the line `Re = ½`.** -/
theorem the_shears_remain (n : ℤ) :
    (∀ (z : ℂ) (s : ℝ), shear n (z + (s : ℂ) * Complex.I) = shear n z + (s : ℂ) * Complex.I) ∧
    RulerEndsExchange (fun x : ℝ => (shear n (x : ℂ)).re) ∧
    spiralRead (shear n 0) = spiralRead 1 ∧
    spiralRead (shear n 1) = spiralRead 0 ∧
    (∀ t : ℝ, shear n ⟨1 / 2, t⟩ = ⟨1 / 2, t⟩) := by
  refine ⟨fun z s => ?_, ?_, ?_, ?_, fun t => ?_⟩
  · apply Complex.ext <;> simp [shear] ; ring
  · have hfun : (fun x : ℝ => (shear n (x : ℂ)).re) = feScale := by
      funext x; simp [shear, feScale]
    rw [hfun]; exact feScale_is_a_ruler_ends_exchange
  · rw [reads_as_the_sink_iff]
    exact ⟨n, by apply Complex.ext <;> simp [shear]⟩
  · have h0 : shear n 1 = 0 + ((-n : ℤ) : ℂ) * ((pitch : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp [shear] <;> ring
    rw [h0, RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct.spiralRead_add,
      (RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct.spiralRead_eq_one_iff
        _).mpr ⟨-n, rfl⟩, mul_one]
  · apply Complex.ext <;> simp [shear] <;> norm_num

/-- **F — height reflection carries `shear n` to `shear (−n)`.** -/
theorem shear_reflects_to_the_opposite_shear (n : ℤ) (z : ℂ) :
    (starRingEnd ℂ) (shear n ((starRingEnd ℂ) z)) = shear (-n) z := by
  apply Complex.ext <;> simp [shear]; ring

/-- **F — so a shear privileges no orientation exactly at the identity deck element.** -/
theorem shear_is_symmetric_iff_zero (n : ℤ) :
    (∀ z : ℂ, shear n ((starRingEnd ℂ) z) = (starRingEnd ℂ) (shear n z)) ↔ n = 0 := by
  constructor
  · intro h
    have h0 := congrArg Complex.im (h 0)
    simp [shear] at h0
    have hp : (n : ℝ) * pitch = 0 := by linarith
    rcases mul_eq_zero.mp hp with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 pitch_pos.ne'
  · rintro rfl z
    apply Complex.ext <;> simp [shear]

/-- **F — and a shear at a nonzero deck element is not `zUnifier`.** -/
theorem shear_ne_zUnifier {n : ℤ} (hn : n ≠ 0) : shear n ≠ zUnifier := by
  intro h
  have := congrArg Complex.im (congrFun h 0)
  simp [shear, zUnifier] at this
  rcases this with h1 | h1
  · exact hn h1
  · exact pitch_pos.ne' h1

/-- **F — WITHOUT THE FLOW CLAUSE, the point exchange remains.** -/
theorem the_point_exchange_remains :
    (∀ z : ℂ, feFull ((starRingEnd ℂ) z) = (starRingEnd ℂ) (feFull z)) ∧
    RulerEndsExchange (fun x : ℝ => (feFull (x : ℂ)).re) ∧
    ¬ (∀ (z : ℂ) (s : ℝ), feFull (z + (s : ℂ) * Complex.I) = feFull z + (s : ℂ) * Complex.I) ∧
    feFull ≠ zUnifier := by
  refine ⟨fun z => by simp [feFull, map_sub], ?_, ?_,
    RET.Convergence.TheSinkReadingIsTheSourceReading.feFull_ne_zUnifier⟩
  · have hfun : (fun x : ℝ => (feFull (x : ℂ)).re) = feScale := by
      funext x; simp [feFull, feScale]
    rw [hfun]; exact feScale_is_a_ruler_ends_exchange
  · intro h
    have := congrArg Complex.im (h 0 1)
    simp [feFull] at this
    norm_num at this

/-- **F — WITHOUT THE RULER CLAUSE, the identity remains.** -/
theorem the_identity_remains :
    (∀ (z : ℂ) (s : ℝ), id (z + (s : ℂ) * Complex.I) = id z + (s : ℂ) * Complex.I) ∧
    (∀ z : ℂ, id ((starRingEnd ℂ) z) = (starRingEnd ℂ) (id z)) ∧
    ¬ RulerEndsExchange (fun x : ℝ => (id (x : ℂ)).re) := by
  refine ⟨fun z s => rfl, fun z => rfl, fun h => ?_⟩
  have := (RET.Convergence.TheEndsExchangeIsForcedOnTheRuler.end_values h).1
  simp at this

/-! ## §5 — the shipped premises and their consequences -/

/-- **F — THE SHIPPED AMBIENT EXCHANGE IS A CONSEQUENCE**, its reversal of every real translation
included. -/
theorem the_shipped_ambient_exchange_is_a_consequence {E : ℂ → ℂ} (h : AmbientEndsExchange E) :
    AmbientExchange E := by
  have hE : E = zUnifier := funext (the_ambient_exchange_is_forced h)
  rw [hE]
  exact zUnifier_is_an_ambient_exchange

/-- **F — the collapse and the weld follow.** For an ambient ends exchange `E`: every ambient collapse
of it is `gccCollapse`; and for every map landing in its weld and every realization of the generator
by that map, every generated term is realized at real part `½`. -/
theorem the_collapse_and_the_weld_follow {E C : ℂ → ℂ} (h : AmbientEndsExchange E) :
    (AmbientCollapse E C → ∀ s, C s = RET.Convergence.GCCSpectralCollapse.gccCollapse s) ∧
    (∀ {α : Type} (I : ℂ → ℂ) (R : GenF α → ℂ), (∀ s : ℂ, E (I s) = I s) →
      Realizes integrationF I R → ∀ q : GenF α, GeneratedTerm q → (R q).re = 1 / 2) := by
  have hA := the_shipped_ambient_exchange_is_a_consequence h
  refine ⟨fun hC => (the_ambients_exchange_and_collapse_are_forced hA hC).2.1, ?_⟩
  intro α I R hland hR q hq
  exact (generated_content_is_on_the_weld hA hland hR hq).1

/-! ## §6 — capstone -/

/-- **F (capstone) — the ambient's exchange is forced on the cover.**

(i) The heights are the return loop's legs, and height reflection reverses the winding.
(ii) An exchange carried by the ambient's flow, privileging no orientation of the winding, and on the
depth ruler an exchange of the ruler's ends, is `zUnifier`; `zUnifier` is one.
(iii) It keeps the height, and at every height its depth reading is the ruler exchange.
(iv) Without the orientation clause the shears remain, symmetric only at the identity deck element;
without the flow clause the point exchange remains; without the ruler clause the identity remains.
(v) The shipped `AmbientExchange`, its reversal of every real translation included, is a consequence. -/
theorem the_ambient_exchange_is_forced_on_the_cover :
    ((starRingEnd ℂ) ((pitch : ℂ) * Complex.I) = -((pitch : ℂ) * Complex.I)) ∧
    (∀ E : ℂ → ℂ, AmbientEndsExchange E → ∀ z, E z = zUnifier z) ∧
    AmbientEndsExchange zUnifier ∧
    (∀ E : ℂ → ℂ, AmbientEndsExchange E →
      (∀ z, (E z).im = z.im) ∧ ∀ t : ℝ, RulerEndsExchange (fun x : ℝ => (E ⟨x, t⟩).re)) ∧
    (∀ n : ℤ, ((∀ z : ℂ, shear n ((starRingEnd ℂ) z) = (starRingEnd ℂ) (shear n z)) ↔ n = 0) ∧
      (n ≠ 0 → shear n ≠ zUnifier)) ∧
    (¬ (∀ (z : ℂ) (s : ℝ), feFull (z + (s : ℂ) * Complex.I) = feFull z + (s : ℂ) * Complex.I) ∧
      feFull ≠ zUnifier) ∧
    (¬ RulerEndsExchange (fun x : ℝ => (id (x : ℂ)).re)) ∧
    (∀ E : ℂ → ℂ, AmbientEndsExchange E → AmbientExchange E) :=
  ⟨height_reflection_reverses_the_winding.1,
   fun _ h z => the_ambient_exchange_is_forced h z,
   zUnifier_is_an_ambient_ends_exchange,
   fun _ h => ⟨keeps_the_height_is_a_consequence h, ruler_exchange_at_every_height_is_a_consequence h⟩,
   fun n => ⟨shear_is_symmetric_iff_zero n, shear_ne_zUnifier⟩,
   ⟨the_point_exchange_remains.2.2.1, the_point_exchange_remains.2.2.2⟩,
   the_identity_remains.2.2,
   fun _ h => the_shipped_ambient_exchange_is_a_consequence h⟩

/-! ## Axiom footprint -/

#print axioms the_heights_are_the_return_loops_legs
#print axioms height_reflection_reverses_the_winding
#print axioms height_reflection_is_the_mediator_exchange
#print axioms on_the_ruler
#print axioms the_ambient_exchange_is_forced
#print axioms zUnifier_is_an_ambient_ends_exchange
#print axioms keeps_the_height_is_a_consequence
#print axioms ruler_exchange_at_every_height_is_a_consequence
#print axioms the_shears_remain
#print axioms shear_reflects_to_the_opposite_shear
#print axioms shear_is_symmetric_iff_zero
#print axioms shear_ne_zUnifier
#print axioms the_point_exchange_remains
#print axioms the_identity_remains
#print axioms the_shipped_ambient_exchange_is_a_consequence
#print axioms the_collapse_and_the_weld_follow
#print axioms the_ambient_exchange_is_forced_on_the_cover

end RET.Convergence.TheAmbientExchangeIsForcedOnTheCover
