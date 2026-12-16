/-
Copyright (c) 2026 RET program. GPL-3.0.

# BridgeCompositionIsProduct — the bridge's product law derived from its composition law, on the
  two-register spiral

The bridge trinary is (identity / composition / higher coherence). Its composition is **additive
translation along the closure coordinate**: a scale is a position on the self-relation's own
cascade, and composing two advances adds their coordinates (`NullBridgeProjection.bridgeFlow`).

Multiplication is not the composition law. It is the image of that law under the reading, so the
finite product is a theorem about a homomorphism rather than a definition (`read_sum`) — stated
here for an arbitrary additive source and multiplicative target, since nothing in the derivation
depends on either register.

**The closure coordinate is two-parameter.** Self-relation splits into a radial (measured,
magnitude) and an isometric (counted, phase) register, and neither mediates its own binary
(`MutualForcingNoSelfMediation`: the radial pair's mediator is `i`, absent from `ℝ`), so the
closure is irreducibly a spiral — line × circle. The reading is therefore `spiralRead : ℂ → ℂ`,
`z ↦ exp (systole · z)`, whose two legs are the two registers:

  * **radial** — on the real axis it is the scale ruler, `spiralRead s = scaleAddress s`
    (`spiralRead_ofReal`), scaling by `φ²` per rung;
  * **isometric** — on the imaginary axis it is a pure winding, `‖spiralRead (θi)‖ = 1`
    (`spiralRead_imag_norm`), preserving magnitude.

**The pitch is an output, and it is the deck generator.** The reading returns to `1` exactly on the
lattice `ℤ · (pitch · i)` with `pitch = π / log φ` (`spiralRead_eq_one_iff`), so the deck group is
`ℤ` (`spiralDeckEquivInt`, mirroring `PhaseCircleUniversalCover.deckEquivInt`). That one winding
closes is the radial↔isometric conjugacy `pitch · systole = 2π` (`pitch_weld`) — recovered as the
kernel's period rather than imposed.

This is why the one-parameter reading cannot be the whole bridge: restricted to `ℝ₊` the reading is
injective (each scale has a unique address) and its exponential form is rigid
(`regular_reading_is_exp`). On the spiral both fail, and the failure *is* the content — the address
is unique only up to winding number, and that ambiguity is the deck.

`SpiralBridgeTrinary` carries the three roles the role-trinary matrix assigns to the bridge column
(`Architecture.Trinaries.cell`: Object ↦ the unit, Endomorphism ↦ composition, FixedPoint ↦ higher
coherence) together with both register legs. The coherence field is derived from identity and
composition (`coherence_of_identity_compose`) rather than carried as data.
-/

import RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
import RET.Convergence.ScaleBridgeFormForced
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
open RET.Convergence.ScaleBridgeFormForced (oneParamGroup_continuous_pos_is_exp)

/-! ## §1 — the bridge's composition law, register-neutral -/

/-- A **reading**: a map from closure coordinates to scales carrying the bridge's additive
composition to multiplication. The two fields are the bridge trinary's identity and composition
roles. Neither the source nor the target register is fixed here, and nothing posits what `read`
is. -/
structure Reading (A : Type*) [AddCommMonoid A] (M : Type*) [CommMonoid M] where
  /-- The coordinate-to-scale map. -/
  read : A → M
  /-- Identity role: the zero coordinate reads as the unit scale. -/
  identity : read 0 = 1
  /-- Composition role: composing advances adds coordinates, which the reading carries to a
  product. -/
  compose : ∀ s t, read (s + t) = read s * read t

variable {A : Type*} [AddCommMonoid A] {M : Type*} [CommMonoid M]

/-- The **bridge composite** of a finite family of advances: the reading of the composed advance.
A composition, not a product; the product is derived in §2. -/
def bridgeComposite (R : Reading A M) {n : ℕ} (d : Fin n → A) : M :=
  R.read (∑ k, d k)

/-! ## §2 — the product law, derived -/

/-- **The reading of a finite composite is the finite product of the readings.** Induction on the
index set, using exactly the identity role (the empty composite) and the composition role (one
further step). This is what a posited `∏` stands in for; here it is a consequence of the bridge's
own composition law rather than its definition — and it is independent of which register either
side lives in. -/
theorem read_sum {ι : Type*} (R : Reading A M) (s : Finset ι) (d : ι → A) :
    R.read (∑ k ∈ s, d k) = ∏ k ∈ s, R.read (d k) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using R.identity
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, R.compose, ih]

/-- **An `n`-step bridge composite is an `n`-factor product.** -/
theorem bridgeComposite_eq_prod (R : Reading A M) {n : ℕ} (d : Fin n → A) :
    bridgeComposite R d = ∏ k, R.read (d k) :=
  read_sum R Finset.univ d

/-- The product law genuinely needs the composition role: a map with the right unit but the wrong
composition fails it. -/
theorem product_law_needs_compose :
    ∃ f : ℝ → ℝ, f 0 = 1 ∧ f (1 + 1) ≠ f 1 * f 1 :=
  ⟨fun x => x + 1, by norm_num, by norm_num⟩

/-! ## §3 — finite-exactness with content -/

/-- The partial bridge composite over the first `m` advances of a sequence. -/
def partialComposite (R : Reading A M) (d : ℕ → A) (m : ℕ) : M :=
  R.read (∑ k ∈ Finset.range m, d k)

/-- The partial composite is the running product of the readings — §2 at each finite stage. -/
theorem partialComposite_eq_prod (R : Reading A M) (d : ℕ → A) (m : ℕ) :
    partialComposite R d m = ∏ k ∈ Finset.range m, R.read (d k) :=
  read_sum R (Finset.range m) d

/-- **The bridge scope: a finitely-supported composite is attained exactly at a finite stage and
stays there.** Once the advances stop, every later partial reading equals the one at stage `n` —
the value is reached by a finite computation, with no limit and no residual. This is the property
the spectral scope lacks (`TrinaryScopeFormalization.spectral_no_finite_exact`: no finite
truncation is ever exact), and both are statements about a sequence of partial readings. -/
theorem bridge_attained_at_finite_stage (R : Reading A M) (d : ℕ → A) (n : ℕ)
    (hd : ∀ k, n ≤ k → d k = 0) :
    ∀ m, n ≤ m → partialComposite R d m = partialComposite R d n := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ p hp ih =>
      unfold partialComposite at ih ⊢
      rw [Finset.sum_range_succ, hd p hp, add_zero]
      exact ih

/-! ## §4 — the radial leg alone: rigid and injective -/

/-- A **regular radial reading**: real coordinates, positive scales, continuous. -/
structure RegularReading extends Reading ℝ ℝ where
  /-- Scales are positive. -/
  pos : ∀ s, 0 < read s
  /-- The reading is continuous in the coordinate. -/
  cont : Continuous read

/-- **On the radial register the exponential form is forced by the composition law.** A positive
continuous reading satisfying `read (s+t) = read s * read t` must be `s ↦ exp (log (read 1) · s)`,
so writing a scale address as an exponential is the unique regular solution rather than an import.
This rigidity is what the spiral gives up (§6): over `ℂ` the same law leaves the deck lattice free. -/
theorem regular_reading_is_exp (R : RegularReading) :
    ∀ s, R.read s = Real.exp (Real.log (R.read 1) * s) :=
  oneParamGroup_continuous_pos_is_exp R.read R.pos R.compose R.cont

theorem scaleAddress_zero : scaleAddress 0 = 1 := by
  unfold scaleAddress; simp

theorem scaleAddress_continuous : Continuous scaleAddress := by
  unfold scaleAddress; fun_prop

/-- The universal scale address is a bridge reading on the radial register. -/
noncomputable def scaleReading : Reading ℝ ℝ where
  read := scaleAddress
  identity := scaleAddress_zero
  compose := group_law

noncomputable def scaleRegularReading : RegularReading where
  toReading := scaleReading
  pos := scaleAddress_pos
  cont := scaleAddress_continuous

/-- **Composing `n` radial advances multiplies their `n` scale factors.** -/
theorem scale_composite_is_product {n : ℕ} (d : Fin n → ℝ) :
    scaleAddress (∑ k, d k) = ∏ k, scaleAddress (d k) :=
  bridgeComposite_eq_prod scaleReading d

/-- **The forced rate of the radial ruler is the systole.** -/
theorem scaleReading_rate : Real.log (scaleAddress 1) = systole := by
  unfold scaleAddress; rw [mul_one, Real.log_exp]

/-! ## §5 — the spiral: the two-register closure coordinate -/

/-- The **spiral reading**: the closure coordinate is complex — a radial part and an isometric
part — and the reading is `z ↦ exp (systole · z)`. Its restriction to each axis is the
corresponding register's leg (below). -/
noncomputable def spiralRead (z : ℂ) : ℂ := Complex.exp ((systole : ℂ) * z)

theorem spiralRead_zero : spiralRead 0 = 1 := by
  unfold spiralRead; simp

theorem spiralRead_add (z w : ℂ) : spiralRead (z + w) = spiralRead z * spiralRead w := by
  unfold spiralRead; rw [mul_add, Complex.exp_add]

/-- **The spiral reading is a bridge reading**, so all of §§1–3 apply to it unchanged. -/
noncomputable def spiralReading : Reading ℂ ℂ where
  read := spiralRead
  identity := spiralRead_zero
  compose := spiralRead_add

/-- **The finite composite law on the spiral** — the product law of §2, now carrying both
registers at once. -/
theorem spiral_composite_is_product {n : ℕ} (d : Fin n → ℂ) :
    spiralRead (∑ k, d k) = ∏ k, spiralRead (d k) :=
  bridgeComposite_eq_prod spiralReading d

/-- **The radial leg: on the real axis the spiral reading IS the scale ruler.** -/
theorem spiralRead_ofReal (s : ℝ) : spiralRead (s : ℂ) = ((scaleAddress s : ℝ) : ℂ) := by
  unfold spiralRead scaleAddress
  rw [← Complex.ofReal_mul, Complex.ofReal_exp]

/-- **The isometric leg: on the imaginary axis the spiral reading is a pure winding.** Its modulus
is `1`, so the isometric register is preserved exactly where the radial register is scaled. -/
theorem spiralRead_imag_norm (θ : ℝ) : ‖spiralRead ((θ : ℂ) * Complex.I)‖ = 1 := by
  unfold spiralRead
  rw [Complex.norm_exp]
  have : ((systole : ℂ) * ((θ : ℂ) * Complex.I)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [this, Real.exp_zero]

/-! ## §6 — the pitch and the deck -/

/-- The **pitch**: the isometric extent of one closure winding, `π / log φ` — the shipped
`gapScale`. It is not posited here; §6 shows it is the generator of the reading's kernel.

**The primary source of its native content is
`TheHalvingTowersReadTheHalfTurnAndTheRung.nativePitch`** (cited by name, since that module imports
this one): `2 · turnDepth / rungDepth`, built from the trace-halving `a ↦ √(2 + a)` seeded at the
half-turn's trace `−2` and the full return's trace `3`, with no `Real.pi` and no `Real.log`. That module
proves it equal to this definition (`nativePitch_eq_pitch`), so the two are interchangeable; this form,
written through Mathlib's `π` and `log`, is the convergent shadow, and native content should be cited
from the towers. -/
noncomputable def pitch : ℝ := Real.pi / Real.log phi

theorem log_phi_ne_zero : Real.log phi ≠ 0 := (Real.log_pos one_lt_phi).ne'

/-- **The radial↔isometric conjugacy: `pitch · systole = 2π`.** The weld between the two
registers, as a computation on the one generator. -/
theorem pitch_weld : pitch * systole = 2 * Real.pi := by
  have h : Real.log phi ≠ 0 := log_phi_ne_zero
  unfold pitch systole
  field_simp

theorem pitch_pos : 0 < pitch := by
  unfold pitch
  exact div_pos Real.pi_pos (Real.log_pos one_lt_phi)

/-- The deck generator — one winding of the isometric register — is nonzero. -/
theorem deckGen_ne_zero : ((pitch : ℂ) * Complex.I) ≠ 0 :=
  mul_ne_zero (by exact_mod_cast pitch_pos.ne') Complex.I_ne_zero

/-- **The deck: the spiral reading returns to the unit exactly on the lattice `ℤ · (pitch · i)`.**
The kernel is purely isometric — the radial part of a closure point is zero — and its period is the
pitch, so the conjugacy `pitch · systole = 2π` is recovered as the statement that one winding
closes. -/
theorem spiralRead_eq_one_iff (z : ℂ) :
    spiralRead z = 1 ↔ ∃ n : ℤ, z = (n : ℂ) * ((pitch : ℂ) * Complex.I) := by
  have hs : (systole : ℂ) ≠ 0 := by exact_mod_cast systole_pos.ne'
  have hw : (2 * Real.pi : ℂ) = (pitch : ℂ) * (systole : ℂ) := by
    exact_mod_cast pitch_weld.symm
  unfold spiralRead
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    apply mul_left_cancel₀ hs
    rw [hn, hw]; ring
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hn, hw]; ring

/-- The deck points are faithfully indexed by `ℤ`. -/
theorem deck_injective :
    Function.Injective (fun n : ℤ => (n : ℂ) * ((pitch : ℂ) * Complex.I)) := by
  intro a b h
  simp only at h
  exact_mod_cast mul_right_cancel₀ deckGen_ne_zero h

/-- The winding-count homomorphism: `n` windings advance the closure coordinate by `n · pitch · i`. -/
noncomputable def deckHom : ℤ →+ ℂ where
  toFun n := (n : ℂ) * ((pitch : ℂ) * Complex.I)
  map_zero' := by simp
  map_add' := by intro a b; push_cast; ring

theorem deckHom_injective : Function.Injective deckHom := deck_injective

theorem deckHom_range : deckHom.range = AddSubgroup.zmultiples ((pitch : ℂ) * Complex.I) := by
  ext z
  simp [deckHom, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, eq_comm]

/-- **The deck group of the spiral is `ℤ`** — the winding lattice generated by the pitch, the
spiral's counterpart of `PhaseCircleUniversalCover.deckEquivInt` on the phase circle. This `ℤ` is
the winding count the radial reading cannot see. -/
noncomputable def spiralDeckEquivInt :
    ℤ ≃+ AddSubgroup.zmultiples ((pitch : ℂ) * Complex.I) :=
  deckHom_range ▸ AddMonoidHom.ofInjective deckHom_injective

/-- **The spiral reading is not injective** — and the failure is exactly the deck. One full winding
returns to the same scale, so a scale determines its coordinate only up to winding number. The
radial reading's injectivity (`scaleAddress_injective`) is the shadow of this, not the general
case. -/
theorem spiralRead_not_injective : ¬ Function.Injective spiralRead := by
  intro h
  have h1 : spiralRead ((pitch : ℂ) * Complex.I) = spiralRead 0 := by
    rw [spiralRead_zero, spiralRead_eq_one_iff]
    exact ⟨1, by push_cast; ring⟩
  exact deckGen_ne_zero (h h1)

/-! ## §7 — the bridge trinary on the spiral -/

/-- **The bridge trinary's three roles, on the two-register closure coordinate.** Object ↦ the
unit, Endomorphism ↦ composition, FixedPoint ↦ higher coherence
(`Architecture.Trinaries.cell`), together with the two register legs: the radial leg is the scale
ruler, the isometric leg is a pure winding. The coherence field is derived from identity and
composition (`coherence_of_identity_compose`), which is what makes it a coherence rather than an
independent assumption. -/
structure SpiralBridgeTrinary where
  /-- The reading carrying the bridge's content. -/
  read : ℂ → ℂ
  /-- Object × Bridge — the unit. -/
  identity : read 0 = 1
  /-- Endomorphism × Bridge — composition. -/
  compose : ∀ z w, read (z + w) = read z * read w
  /-- FixedPoint × Bridge — higher coherence: the finite composite is the finite product, however
  the steps are grouped. -/
  coherence : ∀ {ι : Type} (s : Finset ι) (d : ι → ℂ),
    read (∑ k ∈ s, d k) = ∏ k ∈ s, read (d k)
  /-- The radial leg: on the real axis the reading is the scale ruler (scaled by the closure). -/
  radial : ∀ s : ℝ, read (s : ℂ) = ((scaleAddress s : ℝ) : ℂ)
  /-- The isometric leg: on the imaginary axis the reading is a pure winding (preserved by the
  closure). -/
  isometric : ∀ θ : ℝ, ‖read ((θ : ℂ) * Complex.I)‖ = 1

/-- **The coherence role follows from the identity and composition roles.** -/
theorem coherence_of_identity_compose (f : ℂ → ℂ) (h0 : f 0 = 1)
    (hc : ∀ z w, f (z + w) = f z * f w) {ι : Type} (s : Finset ι) (d : ι → ℂ) :
    f (∑ k ∈ s, d k) = ∏ k ∈ s, f (d k) :=
  read_sum ⟨f, h0, hc⟩ s d

/-- **The spiral realizes the bridge trinary, both registers carried.** -/
noncomputable def theSpiralBridge : SpiralBridgeTrinary where
  read := spiralRead
  identity := spiralRead_zero
  compose := spiralRead_add
  coherence := fun s d => coherence_of_identity_compose spiralRead spiralRead_zero spiralRead_add s d
  radial := spiralRead_ofReal
  isometric := spiralRead_imag_norm

/-- **The structure constrains its carrier.** The identity map is not a bridge reading, so
`SpiralBridgeTrinary` is not inhabited by everything — unlike a field valued in `True`. -/
theorem not_every_reading_is_a_bridge : ¬ ∃ B : SpiralBridgeTrinary, B.read = id := by
  rintro ⟨B, hB⟩
  have h := B.identity
  rw [hB] at h
  simp at h

/-! ## §8 — capstone -/

/-- **The bridge's product law is derived from its composition law, on the two-register spiral.**
(i) The finite composite of any reading is the finite product of its readings, from the identity
and composition roles alone, in any registers (`read_sum`).
(ii) A finitely-supported composite is attained exactly at a finite stage and stays there
(`bridge_attained_at_finite_stage`) — the bridge scope.
(iii) The spiral reading carries both registers: radial on the real axis (the scale ruler),
isometric on the imaginary axis (a pure winding of modulus one).
(iv) Its kernel is the deck lattice generated by the pitch, so the deck group is `ℤ`
(`spiralDeckEquivInt`) and the reading is not injective — the radial register's rigidity and
injectivity are the shadow, not the general case. The conjugacy `pitch · systole = 2π` is the
kernel's period. -/
theorem bridge_composition_is_product :
    (∀ (n : ℕ) (d : Fin n → ℂ), spiralRead (∑ k, d k) = ∏ k, spiralRead (d k)) ∧
    (∀ (n : ℕ) (d : Fin n → ℝ), scaleAddress (∑ k, d k) = ∏ k, scaleAddress (d k)) ∧
    (∀ s : ℝ, spiralRead (s : ℂ) = ((scaleAddress s : ℝ) : ℂ)) ∧
    (∀ θ : ℝ, ‖spiralRead ((θ : ℂ) * Complex.I)‖ = 1) ∧
    (∀ z : ℂ, spiralRead z = 1 ↔ ∃ n : ℤ, z = (n : ℂ) * ((pitch : ℂ) * Complex.I)) ∧
    pitch * systole = 2 * Real.pi ∧
    (¬ Function.Injective spiralRead) ∧
    (¬ ∃ B : SpiralBridgeTrinary, B.read = id) :=
  ⟨fun n d => spiral_composite_is_product d,
   fun n d => scale_composite_is_product d,
   spiralRead_ofReal,
   spiralRead_imag_norm,
   spiralRead_eq_one_iff,
   pitch_weld,
   spiralRead_not_injective,
   not_every_reading_is_a_bridge⟩

/-! ## Axiom footprint -/

#print axioms read_sum
#print axioms bridgeComposite_eq_prod
#print axioms bridge_attained_at_finite_stage
#print axioms regular_reading_is_exp
#print axioms scale_composite_is_product
#print axioms spiral_composite_is_product
#print axioms spiralRead_ofReal
#print axioms spiralRead_imag_norm
#print axioms pitch_weld
#print axioms spiralRead_eq_one_iff
#print axioms spiralDeckEquivInt
#print axioms spiralRead_not_injective
#print axioms coherence_of_identity_compose
#print axioms not_every_reading_is_a_bridge
#print axioms bridge_composition_is_product

end RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
