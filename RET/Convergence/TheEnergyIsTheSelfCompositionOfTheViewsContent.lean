/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheEnergyIsTheSelfCompositionOfTheViewsContent — a content followed by its reversal lands on the
  ambient line at its closure, begun at either leg, so a content and its reversal have one closure;
  closures of pure contents add exactly up to twice their pairing; a reading of a content is defined as a
  bridge reading of its closure, the two legs composed, which is where the degree two enters; so every
  reading of the closure by the bridge's identity and composition roles turns a sum of
  contents whose pairing vanishes into a product and reads a content as its reversal; such a reading is
  unchanged by every turn of a unit passage; composing along the ruler and carried to itself at unit scale
  by the exchange, its unit-scale log is `π` times the content's self-composition, its forward line is a
  winding reading, and every winding reading is such a forward line; and, given positive unit energy, the
  ends' exchange of the deck sum pins the unit energy and the deck readings with no continuity

Depth count: code-depth `ι = 0`, `η = 1`, `ν = 2`, `σ = 3`; the contents live at code-depth 2,
`CD (CD ℝ)`, as the pure elements `pureQ a b c` (`a` on the forward view's position `iH`, `b` on the
return view's `jH`, `c` on the bridge's `kH`; `carry d b s = pureQ d s b`).

## §1 — the views properties

`ViewsProperties R` collects, for a function `R x v`: positive, composing along the ruler, directed in
scale, turning a sum of two pure contents whose pairing
(`TheSymmetricPartIsThePairingAndTheAntisymmetricPartIsTheBridge.pairing`) vanishes into a product, and
reading a pure content as its reversal; `WindingViewsProperties` adds the exchange on the forward view's
line. Both are proved below for every (winding) views reading; §2–§4 are stated for any function having them.

## §1b — the bridge's composition of contents

The **closure** of a content is the point of the ambient line at which the content followed by its
reversal lands (`closure_is_the_content_followed_by_its_return`, from `conj_mul_self`); begun at either
leg the traversal lands there (`the_closure_is_the_same_from_either_leg`), so a content and its reversal
have one closure: the reversal's traversal begun at the forward leg is the content's begun at the return
leg (`closure_of_the_reversal`, proved from the return-leg traversal). The closure of a composite of pure
contents is the sum of their closures plus twice their pairing (`closure_of_a_composite`): contents whose
pairing vanishes — distinct positions, which anticommute — compose without cross term. A **reading** of a
content is a family `ρ x` of
bridge readings (`BridgeCompositionIsProduct.Reading`: the identity and composition roles) of its closure,
`readingOf ρ x v`. **This is a definition, and it is where the energy's degree two enters**: the closure
`v · conj v` is the two legs composed, a product of two factors, so a reading is by definition a function of
the self-composition. Such a reading is positive (`reading_pos`), and, as theorems about **every** reading:

* a sum of pure contents whose pairing vanishes reads as the product (`composes_where_the_pairing_vanishes`);
* a content reads as its reversal (`reads_a_content_as_its_reversal`).

`ContentReading ρ`: `ρ` composes along the ruler and is directed in scale. `WindingViewsReading ρ` adds
that the exchange carries the unit-scale reading on the forward view's line to itself. Every content reading
has the views properties (`the_content_reading_has_the_views_properties`), every winding views reading the
winding ones (`the_winding_views_reading_has_its_properties`).

## §2 — the turns and the views, as theorems

Two pure contents of the same size read alike (`same_size_reads_alike`): their half-sum and
half-difference have vanishing pairing, and the half-difference is read as its reversal. So:

* every turn `q · v · conj q` by a unit passage (`normSq q = 1`) leaves the reading unchanged
  (`every_turn_leaves_it_unchanged`, from `rotBy_keeps_pure` and `lifts_preserve_pairing`);
* a content reads as the content of the same size on the forward view (`to_the_forward_view`);
* contents on distinct views compose to the product of their readings (`across_the_views`), the views'
  positions pairing to `0` (`pairing_pure`).

## §3 — the energy is quadratic

The energy `E t = −log R 1 (pureQ t 0 0)` of any function with the views properties satisfies
`E (√(a² + b²)) = E a + E b` (`energy_across`) and so the parallelogram law (`energy_parallelogram`), with
no regularity. For a content reading this dependence on the size squared is definitional
(`E t = −log (ρ 1).read (t²)`, the closure being `normSq`); what §3–§4 add there is the linearity of the
character and its rate. Under the exchange clause the
unit-scale reading is integrable and continuous (`integrable_of_self_dual`, `continuous_of_self_dual`), so
`E y = E 1 · y²` (`energy_is_quadratic`) and `E 1 = π` (`energy_one_is_pi`).

## §4 — the reading is the self-composition

`R x v = exp (π x · (v·v))` on pure contents (`the_reading_is_forced`), the unit-scale log is `π` times
the self-composition (`the_energy_is_the_self_composition`), and the forward line is a `WindingReading`
with first-order reading `firstOrder π` (`the_forward_line_is_a_winding_reading`). For every winding views
reading: `the_winding_views_reading_is_forced`,
`the_energy_of_a_winding_views_reading_is_the_self_composition`,
`the_forward_line_of_a_winding_views_reading_is_a_winding_reading`, and invariance under every unit turn
(`a_content_reading_is_unchanged_by_every_turn`). The reading at rate `π`, `scaleReadingAt π`, is a winding
views reading (`a_winding_views_reading_exists`), and every winding reading is its forward line
(`every_winding_reading_is_a_forward_line`).

## §5 — the exchange at every scale, and the ends' exchange on the deck

The unit scale is the fixed point of the ruler's exchange `x ↦ 1/x` (`the_unit_scale_is_the_rulers_weld`);
on a winding views reading the exchange carries the reading at scale `x` to `x^{−½}` times the reading at
the exchanged scale (`the_exchange_at_every_scale`), and the deck sum obeys the ends' exchange
`Θ (1/x) = x^{½} Θ x` (`the_deck_sum_obeys_the_ends_exchange`). Conversely, for a content reading with
positive unit energy, that law of the deck sum alone forces the unit energy `π` and the deck readings
`exp (−π n² x)`, with no exchange clause and no continuity (`the_ends_exchange_pins_the_deck`).

## §6 — the exchange clause and the bridge-squared clause are load-bearing

`twoRate`, the readings at rates `2` and `1/2` (the second weighted by `2^{−½}`), is positive and carried
to itself by the exchange (`twoRate_self_dual`); its scale powers meet every clause of `RulerReading` but
the bridge-squared clause (`the_bridge_squared_clause_is_load_bearing`). The content reading at rate `2π`
is a content reading whose forward line the exchange does not carry to itself
(`the_exchange_clause_is_load_bearing`). The exchange clause is the only source of the forward line's
regularity and of the sign of the unit energy; on the deck, `the_ends_exchange_pins_the_deck` needs neither
the clause nor continuity, given that sign.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheCircleForcesTheWindingReading
import RET.Convergence.TheWindingReadingIsGaussianByItsCrossCancellation
import RET.Convergence.TheSymmetricPartIsThePairingAndTheAntisymmetricPartIsTheBridge
import RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
import RET.Philosophy.TheTwoLegsAreTheMinimalBinary
import Mathlib

namespace RET.Convergence.TheEnergyIsTheSelfCompositionOfTheViewsContent

open Real MeasureTheory FourierTransform
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
open RET.Convergence.ThePositionsAreTheAnticommutingUnits
  (pureQ conj_CD conj_CDCD conjR square_is_minus_the_norm)
open RET.Convergence.TheGranularCouplingCarriesTheLegsOnTheirPositions (carry)
open RET.Convergence.TheSymmetricPartIsThePairingAndTheAntisymmetricPartIsTheBridge
  (pairing pairing_pure rotBy normSq purePart decompose rotBy_keeps_pure lifts_preserve_pairing
   conj_mul_self)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (Reading)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)
open RET.Convergence.TheCircleForcesTheWindingReading
  (gauss the_weld_of_the_exchange directed_additive_is_linear WindingReading RulerReading firstOrder
   readingAt_is_a_ruler_reading the_exchange_inverts_the_rate fourier_const_mul
   the_winding_reading_is_forced the_exchange_law_follows)
open RET.Convergence.TheWindingEnergyIsTheBridgeSquared (deckSum the_exchange_forces_pi)
open RET.Convergence.MutualForcingNoSelfMediation (pairExchange pairExchange_fixed_iff)
open RET.Convergence.TheWindingReadingIsGaussianByItsCrossCancellation
  (Parallelogram pl_rat pl_even pl_nat_mul)

/-! ## §0 — pure contents -/

theorem pureQ_add (a b c a' b' c' : ℝ) :
    pureQ a b c + pureQ a' b' c' = pureQ (a + a') (b + b') (c + c') := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;> simp [pureQ]

/-- **F — the reversal of a pure content is its negative.** -/
theorem conj_pureQ (a b c : ℝ) : StarConj.conj (pureQ a b c) = pureQ (-a) (-b) (-c) := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;> simp [pureQ, conj_CDCD, conj_CD, conjR]

/-- **F — the self-composition of a pure content is minus the sum of its squares.** -/
theorem pure_self_composition (a b c : ℝ) :
    (pureQ a b c * pureQ a b c).re.re = -(a ^ 2 + b ^ 2 + c ^ 2) := by
  rw [square_is_minus_the_norm conjR]
  show -(a * a + b * b + c * c) = _
  ring

theorem pureQ_congr' {a b c a' b' c' : ℝ} (ha : a = a') (hb : b = b') (hc : c = c') :
    pureQ a b c = pureQ a' b' c' := by rw [ha, hb, hc]

/-! ## §1 — the properties every reading of the views' content has -/

/-- **The views properties** of a function `R x v` of a content `v` at scale `x`: positive, composing along
the ruler and directed in scale; turning a sum of two pure contents whose pairing vanishes into the product
of their readings; reading a pure content as its reversal. Every content reading has them
(`the_content_reading_has_the_views_properties`, §1b); §2–§4 are stated for any function that has them. -/
structure ViewsProperties (R : ℝ → CD (CD ℝ) → ℝ) : Prop where
  positive : ∀ x v, 0 < R x v
  along_the_ruler : ∀ x x' v, R (x + x') v = R x v * R x' v
  ruler_direction : ∀ v, Monotone (fun x => R x v) ∨ Antitone (fun x => R x v)
  composes_where_the_pairing_vanishes : ∀ x a b c a' b' c',
    pairing (pureQ a b c) (pureQ a' b' c') = 0 →
      R x (pureQ a b c + pureQ a' b' c') = R x (pureQ a b c) * R x (pureQ a' b' c')
  reads_a_content_as_its_reversal : ∀ x a b c,
    R x (StarConj.conj (pureQ a b c)) = R x (pureQ a b c)

/-- The views properties together with the exchange carrying the unit-scale reading on the forward view's
line to itself. -/
structure WindingViewsProperties (R : ℝ → CD (CD ℝ) → ℝ) : Prop extends ViewsProperties R where
  the_exchange_carries_it_to_itself :
    𝓕 (fun y : ℝ => ((R 1 (carry y 0 0) : ℝ) : ℂ)) = fun y => ((R 1 (carry y 0 0) : ℝ) : ℂ)

/-! ## §1b — the bridge's composition of contents, and the readings of it -/

/-- **The closure of a content**: the coordinate on the ambient line at which the content followed by its
reversal lands (`closure_is_the_content_followed_by_its_return`) — the two legs composed, `v · conj v`. A
reading of a content is defined to read its closure (`readingOf`); this definition is where the energy's
degree two enters. -/
def closure (v : CD (CD ℝ)) : ℝ := normSq v

/-- **F — A CONTENT FOLLOWED BY ITS RETURN LANDS ON THE AMBIENT LINE, AT ITS CLOSURE**, and so does its
return followed by it. -/
theorem closure_is_the_content_followed_by_its_return (v : CD (CD ℝ)) :
    v * StarConj.conj v =
        RET.Convergence.TheSymmetricPartIsThePairingAndTheAntisymmetricPartIsTheBridge.sc (closure v) ∧
      StarConj.conj v * v =
        RET.Convergence.TheSymmetricPartIsThePairingAndTheAntisymmetricPartIsTheBridge.sc (closure v) :=
  ⟨(conj_mul_self v).2, (conj_mul_self v).1⟩

/-- The traversal of a content and its reversal begun at a leg: at the forward leg the content then its
return, at the return leg the return then the content. -/
def closureFrom (v : CD (CD ℝ)) (l : Leg) : CD (CD ℝ) :=
  Leg.recOnTwo l (v * StarConj.conj v) (StarConj.conj v * v)

/-- **F — NO LEG IS PRIVILEGED IN A CONTENT'S CLOSURE**: begun at either leg, the traversal lands at the
same point of the ambient line. -/
theorem the_closure_is_the_same_from_either_leg (v : CD (CD ℝ)) (l : Leg) :
    closureFrom v l =
      RET.Convergence.TheSymmetricPartIsThePairingAndTheAntisymmetricPartIsTheBridge.sc (closure v) := by
  cases l
  · exact (closure_is_the_content_followed_by_its_return v).1
  · exact (closure_is_the_content_followed_by_its_return v).2

/-- **F — the reversal of the reversal is the content.** -/
theorem conj_conj_content (v : CD (CD ℝ)) : StarConj.conj (StarConj.conj v) = v := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := v
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;> simp [conj_CDCD, conj_CD, conjR]

/-- **F — A CONTENT AND ITS REVERSAL HAVE ONE CLOSURE**: the reversal's traversal begun at the forward leg is
the content's traversal begun at the return leg, and both land at their closures
(`the_closure_is_the_same_from_either_leg`). -/
theorem closure_of_the_reversal (v : CD (CD ℝ)) : closure (StarConj.conj v) = closure v := by
  have h1 := the_closure_is_the_same_from_either_leg (StarConj.conj v) Leg.forward
  have h2 := the_closure_is_the_same_from_either_leg v Leg.back
  have e : closureFrom (StarConj.conj v) Leg.forward = closureFrom v Leg.back := by
    show StarConj.conj v * StarConj.conj (StarConj.conj v) = StarConj.conj v * v
    rw [conj_conj_content]
  rw [e, h2] at h1
  have := congrArg (fun z : CD (CD ℝ) => z.re.re) h1
  simpa [RET.Convergence.TheSymmetricPartIsThePairingAndTheAntisymmetricPartIsTheBridge.sc] using
    this.symm

theorem closure_pure (a b c : ℝ) : closure (pureQ a b c) = a ^ 2 + b ^ 2 + c ^ 2 := by
  simp only [closure, normSq, pureQ]; ring

/-- **F — THE CLOSURE OF A COMPOSITE OF PURE CONTENTS IS THE SUM OF THEIR CLOSURES PLUS TWICE THEIR
PAIRING**: contents whose pairing vanishes compose without cross term. -/
theorem closure_of_a_composite (a b c a' b' c' : ℝ) :
    closure (pureQ a b c + pureQ a' b' c') =
      closure (pureQ a b c) + closure (pureQ a' b' c') + 2 * pairing (pureQ a b c) (pureQ a' b' c') := by
  rw [pureQ_add, closure_pure, closure_pure, closure_pure, pairing_pure]; ring

/-- **F — a bridge reading of the line is positive**: by its identity and composition roles,
`read s · read (−s) = 1` and `read s = read (s/2)²`. -/
theorem reading_pos (r : Reading ℝ ℝ) (s : ℝ) : 0 < r.read s := by
  have h1 : r.read s * r.read (-s) = 1 := by rw [← r.compose, add_neg_cancel, r.identity]
  have h2 : r.read s = r.read (s / 2) * r.read (s / 2) := by rw [← r.compose]; ring_nf
  have hne : r.read s ≠ 0 := fun h => by rw [h, zero_mul] at h1; exact zero_ne_one h1
  rcases (mul_self_nonneg (r.read (s / 2))).lt_or_eq with h | h
  · rw [h2]; exact h
  · exact absurd (h2.trans h.symm) hne

/-- **The reading of a content at scale `x`** by a family `ρ` of bridge readings (`Reading ℝ ℝ`, with the
bridge's identity and composition roles): the reading of the content's closure. -/
def readingOf (ρ : ℝ → Reading ℝ ℝ) (x : ℝ) (v : CD (CD ℝ)) : ℝ := (ρ x).read (closure v)

/-- **F — EVERY READING TURNS A SUM OF CONTENTS WHOSE PAIRING VANISHES INTO THE PRODUCT OF THEIR
READINGS**: their closures add, and the bridge's composition role turns the sum into a product. -/
theorem composes_where_the_pairing_vanishes (ρ : ℝ → Reading ℝ ℝ) (x a b c a' b' c' : ℝ)
    (hp : pairing (pureQ a b c) (pureQ a' b' c') = 0) :
    readingOf ρ x (pureQ a b c + pureQ a' b' c') =
      readingOf ρ x (pureQ a b c) * readingOf ρ x (pureQ a' b' c') := by
  unfold readingOf
  rw [closure_of_a_composite, hp, mul_zero, add_zero, (ρ x).compose]

/-- **F — EVERY READING READS A CONTENT AS ITS REVERSAL**: the two have one closure. -/
theorem reads_a_content_as_its_reversal (ρ : ℝ → Reading ℝ ℝ) (x : ℝ) (v : CD (CD ℝ)) :
    readingOf ρ x (StarConj.conj v) = readingOf ρ x v := by
  unfold readingOf; rw [closure_of_the_reversal]

/-- **A content reading**: a family of bridge readings `ρ x` of the closure, composing along the ruler and
directed in scale. -/
structure ContentReading (ρ : ℝ → Reading ℝ ℝ) : Prop where
  along_the_ruler : ∀ x x' s, (ρ (x + x')).read s = (ρ x).read s * (ρ x').read s
  ruler_direction : ∀ s, Monotone (fun x => (ρ x).read s) ∨ Antitone (fun x => (ρ x).read s)

/-- **A winding views reading**: a content reading whose unit-scale reading on the forward view's line the
exchange carries to itself. -/
structure WindingViewsReading (ρ : ℝ → Reading ℝ ℝ) : Prop extends ContentReading ρ where
  the_exchange_carries_it_to_itself :
    𝓕 (fun y : ℝ => ((readingOf ρ 1 (carry y 0 0) : ℝ) : ℂ)) =
      fun y => ((readingOf ρ 1 (carry y 0 0) : ℝ) : ℂ)

/-- **F — EVERY CONTENT READING HAS THE VIEWS PROPERTIES.** -/
theorem the_content_reading_has_the_views_properties {ρ : ℝ → Reading ℝ ℝ} (h : ContentReading ρ) :
    ViewsProperties (readingOf ρ) where
  positive := fun x _ => reading_pos (ρ x) _
  along_the_ruler := fun x x' _ => h.along_the_ruler x x' _
  ruler_direction := fun _ => h.ruler_direction _
  composes_where_the_pairing_vanishes := composes_where_the_pairing_vanishes ρ
  reads_a_content_as_its_reversal := fun x _ _ _ => reads_a_content_as_its_reversal ρ x _

/-- **F — and every winding views reading has the winding views properties.** -/
theorem the_winding_views_reading_has_its_properties {ρ : ℝ → Reading ℝ ℝ}
    (h : WindingViewsReading ρ) : WindingViewsProperties (readingOf ρ) where
  toViewsProperties := the_content_reading_has_the_views_properties h.toContentReading
  the_exchange_carries_it_to_itself := h.the_exchange_carries_it_to_itself

/-! ## §2 — the turns and the views, as theorems -/

section
variable {R : ℝ → CD (CD ℝ) → ℝ}

/-- **F — a pure content and its negative read alike.** -/
theorem reads_the_negative (h : ViewsProperties R) (x a b c : ℝ) :
    R x (pureQ (-a) (-b) (-c)) = R x (pureQ a b c) := by
  rw [← conj_pureQ, h.reads_a_content_as_its_reversal]

/-- **F — TWO PURE CONTENTS OF THE SAME SIZE READ ALIKE.** Their half-sum and half-difference have
vanishing pairing, and the half-difference is read as its reversal. -/
theorem same_size_reads_alike (h : ViewsProperties R) (x : ℝ) {a b c a' b' c' : ℝ}
    (hs : a ^ 2 + b ^ 2 + c ^ 2 = a' ^ 2 + b' ^ 2 + c' ^ 2) :
    R x (pureQ a b c) = R x (pureQ a' b' c') := by
  have hp : pairing (pureQ ((a + a') / 2) ((b + b') / 2) ((c + c') / 2))
      (pureQ ((a - a') / 2) ((b - b') / 2) ((c - c') / 2)) = 0 := by
    rw [pairing_pure]; nlinarith
  have hp' : pairing (pureQ ((a + a') / 2) ((b + b') / 2) ((c + c') / 2))
      (pureQ (-((a - a') / 2)) (-((b - b') / 2)) (-((c - c') / 2))) = 0 := by
    rw [pairing_pure]; nlinarith
  have e1 := h.composes_where_the_pairing_vanishes x _ _ _ _ _ _ hp
  have e2 := h.composes_where_the_pairing_vanishes x _ _ _ _ _ _ hp'
  rw [pureQ_add] at e1 e2
  have t1 : pureQ ((a + a') / 2 + (a - a') / 2) ((b + b') / 2 + (b - b') / 2)
      ((c + c') / 2 + (c - c') / 2) = pureQ a b c := pureQ_congr' (by ring) (by ring) (by ring)
  have t2 : pureQ ((a + a') / 2 + -((a - a') / 2)) ((b + b') / 2 + -((b - b') / 2))
      ((c + c') / 2 + -((c - c') / 2)) = pureQ a' b' c' := pureQ_congr' (by ring) (by ring) (by ring)
  rw [t1] at e1
  rw [t2] at e2
  rw [e1, e2, reads_the_negative h]

/-- **F — EVERY TURN BY A UNIT PASSAGE LEAVES THE READING UNCHANGED.** -/
theorem every_turn_leaves_it_unchanged (h : ViewsProperties R) (x : ℝ) {q : CD (CD ℝ)}
    (hq : normSq q = 1) (a b c : ℝ) :
    R x (rotBy q (pureQ a b c)) = R x (pureQ a b c) := by
  set r := rotBy q (pureQ a b c) with hr
  have hpure : r = pureQ r.re.im r.im.re r.im.im := by
    have hd := decompose r
    rw [show r.re.re = 0 from rotBy_keeps_pure q a b c] at hd
    rw [hd]
    refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
      simp [RET.Convergence.TheSymmetricPartIsThePairingAndTheAntisymmetricPartIsTheBridge.sc,
        purePart, pureQ]
  have hn := lifts_preserve_pairing q hq a b c a b c
  rw [← hr, hpure, pairing_pure, pairing_pure] at hn
  rw [hpure]
  exact same_size_reads_alike h x (by nlinarith)

/-- **F — a content reads as the content of the same size on the forward view.** -/
theorem to_the_forward_view (h : ViewsProperties R) (x a b c : ℝ) :
    R x (pureQ a b c) = R x (pureQ (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) 0 0) :=
  same_size_reads_alike h x (by rw [Real.sq_sqrt (by positivity)]; ring)

/-- **F — CONTENTS ON DISTINCT VIEWS COMPOSE TO THE PRODUCT OF THEIR READINGS**: the views' positions
pair to `0`. -/
theorem across_the_views (h : ViewsProperties R) (x a b c : ℝ) :
    R x (pureQ a b c) = R x (pureQ a 0 0) * R x (pureQ 0 b 0) * R x (pureQ 0 0 c) := by
  have h1 := h.composes_where_the_pairing_vanishes x a 0 0 0 b 0 (by rw [pairing_pure]; ring)
  have h2 := h.composes_where_the_pairing_vanishes x a b 0 0 0 c (by rw [pairing_pure]; ring)
  rw [pureQ_add] at h1 h2
  simp only [add_zero, zero_add] at h1 h2
  rw [h2, h1]

/-! ## §3 — the energy is quadratic -/

/-- The **energy** of a content of size `t`: minus the unit-scale log-reading on the forward view. -/
noncomputable def energyOf (R : ℝ → CD (CD ℝ) → ℝ) (t : ℝ) : ℝ := -Real.log (R 1 (pureQ t 0 0))

/-- **F — the energy of a content is the sum of its energies on two views.** -/
theorem energy_across (h : ViewsProperties R) (a b : ℝ) :
    energyOf R (Real.sqrt (a ^ 2 + b ^ 2)) = energyOf R a + energyOf R b := by
  unfold energyOf
  have e1 : R 1 (pureQ (Real.sqrt (a ^ 2 + b ^ 2)) 0 0) = R 1 (pureQ a b 0) :=
    same_size_reads_alike h 1 (by rw [Real.sq_sqrt (by positivity)]; ring)
  have e2 : R 1 (pureQ 0 b 0) = R 1 (pureQ b 0 0) := same_size_reads_alike h 1 (by ring)
  have e3 := across_the_views h 1 a b 0
  have e4 : R 1 (pureQ 0 0 0) = 1 := by
    have := across_the_views h 1 0 0 0
    have hp := h.positive 1 (pureQ 0 0 0)
    have : R 1 (pureQ 0 0 0) * (R 1 (pureQ 0 0 0) * R 1 (pureQ 0 0 0)) =
        R 1 (pureQ 0 0 0) * 1 := by rw [mul_one]; linarith [this]
    have h2 := mul_left_cancel₀ hp.ne' this
    nlinarith [h2, hp]
  rw [e1, e3, e4, mul_one, e2, Real.log_mul (h.positive _ _).ne' (h.positive _ _).ne']
  ring

/-- **F — the energy satisfies the parallelogram law**, with no regularity. -/
theorem energy_parallelogram (h : ViewsProperties R) : Parallelogram (energyOf R) := by
  intro a b
  have e1 := energy_across h (a + b) (a - b)
  have e2 := energy_across h (Real.sqrt (a ^ 2 + a ^ 2)) (Real.sqrt (b ^ 2 + b ^ 2))
  have e3 := energy_across h a a
  have e4 := energy_across h b b
  have hs : Real.sqrt ((a + b) ^ 2 + (a - b) ^ 2) =
      Real.sqrt (Real.sqrt (a ^ 2 + a ^ 2) ^ 2 + Real.sqrt (b ^ 2 + b ^ 2) ^ 2) := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    congr 1; ring
  rw [hs, e2, e3, e4] at e1
  linarith

/-- **F — the reading is exponential in scale.** -/
theorem reading_in_scale (h : ViewsProperties R) (x : ℝ) (v : CD (CD ℝ)) :
    R x v = Real.exp (x * Real.log (R 1 v)) := by
  let L : ℝ →+ ℝ :=
    { toFun := fun x => Real.log (R x v)
      map_zero' := by
        have h0 : R 0 v = R 0 v * R 0 v := by rw [← h.along_the_ruler, add_zero]
        have hp := h.positive 0 v
        have : R 0 v = 1 := by field_simp at h0; linarith
        simp [this]
      map_add' := fun x x' => by
        show Real.log (R (x + x') v) = Real.log (R x v) + Real.log (R x' v)
        rw [h.along_the_ruler, Real.log_mul (h.positive x v).ne' (h.positive x' v).ne'] }
  have hdir : Monotone L ∨ Antitone L := by
    rcases h.ruler_direction v with hm | hm
    · exact Or.inl fun a b hab => Real.log_le_log (h.positive a v) (hm hab)
    · exact Or.inr fun a b hab => Real.log_le_log (h.positive b v) (hm hab)
  have hl := directed_additive_is_linear L hdir x
  rw [← Real.exp_log (h.positive x v)]
  exact congrArg Real.exp hl

/-- **F — on the deck the energy is the winding's square times the unit energy**, with no regularity. -/
theorem energy_on_the_deck (h : ViewsProperties R) (n : ℤ) :
    energyOf R n = energyOf R 1 * (n : ℝ) ^ 2 := by
  have hpl := energy_parallelogram h
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · have := pl_nat_mul hpl m 1
    rw [mul_one] at this
    push_cast; rw [this]; ring
  · have := pl_nat_mul hpl m 1
    rw [mul_one] at this
    push_cast; rw [pl_even hpl, this]; ring

end

/-! ## §3b — the exchange gives continuity -/

/-- **F — the exchange of a non-integrable reading vanishes.** -/
theorem fourier_of_not_integrable {f : ℝ → ℂ} (hf : ¬ Integrable f) (w : ℝ) : 𝓕 f w = 0 := by
  rw [Real.fourier_eq]
  apply integral_undef
  rwa [Real.fourierIntegral_convergent_iff]

/-- **F — a positive reading the exchange carries to itself is integrable.** -/
theorem integrable_of_self_dual {g : ℝ → ℝ} (hpos : ∀ y, 0 < g y)
    (hex : 𝓕 (fun y => ((g y : ℝ) : ℂ)) = fun y => ((g y : ℝ) : ℂ)) :
    Integrable (fun y => ((g y : ℝ) : ℂ)) := by
  by_contra hni
  have h0 := congrFun hex 0
  rw [fourier_of_not_integrable hni] at h0
  have h1 : ((g 0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hpos 0).ne'
  exact h1 h0.symm

/-- **F — and continuous**: the exchange of an integrable reading is continuous. -/
theorem continuous_of_self_dual {g : ℝ → ℝ} (hpos : ∀ y, 0 < g y)
    (hex : 𝓕 (fun y => ((g y : ℝ) : ℂ)) = fun y => ((g y : ℝ) : ℂ)) : Continuous g := by
  have hi := integrable_of_self_dual hpos hex
  have hc : Continuous (𝓕 (fun y => ((g y : ℝ) : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) hi
  rw [hex] at hc
  simpa using Complex.continuous_re.comp hc

theorem not_integrable_of_one_le {g : ℝ → ℝ} (hg : ∀ y, 1 ≤ g y) :
    ¬ Integrable (fun y => ((g y : ℝ) : ℂ)) := by
  intro hi
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) := by
    refine hi.norm.mono' aestronglyMeasurable_const (ae_of_all _ fun y => ?_)
    simp only [norm_one, Complex.norm_real, Real.norm_eq_abs]
    exact le_trans (hg y) (le_abs_self _)
  rcases integrable_const_iff.mp h1 with h | h
  · exact one_ne_zero h
  · have := h.measure_univ_lt_top
    rw [Real.volume_univ] at this
    exact lt_irrefl _ this

/-! ## §4 — the reading is the self-composition -/

section
variable {R : ℝ → CD (CD ℝ) → ℝ}

theorem forward_line_eq (h : ViewsProperties R) :
    (fun y => R 1 (carry y 0 0)) = fun y => Real.exp (-energyOf R y) := by
  funext y
  unfold energyOf
  rw [neg_neg, Real.exp_log (h.positive _ _)]
  rfl

theorem energy_continuous (h : WindingViewsProperties R) : Continuous (energyOf R) := by
  have hc := continuous_of_self_dual (fun y => h.positive 1 (carry y 0 0))
    h.the_exchange_carries_it_to_itself
  have hc' : Continuous fun y => Real.log (R 1 (carry y 0 0)) :=
    hc.log fun y => (h.positive _ _).ne'
  exact hc'.neg

/-- **F — THE ENERGY IS QUADRATIC.** -/
theorem energy_is_quadratic (h : WindingViewsProperties R) (y : ℝ) :
    energyOf R y = energyOf R 1 * y ^ 2 := by
  have hpl := energy_parallelogram h.toViewsProperties
  have heq : energyOf R = fun y => energyOf R 1 * y ^ 2 := by
    refine Continuous.ext_on (Rat.denseRange_cast (𝕜 := ℝ)) (energy_continuous h) (by fun_prop) ?_
    rintro _ ⟨r, rfl⟩
    rcases le_total 0 r with hr | hr
    · rw [pl_rat hpl r hr]; ring
    · have hneg := pl_rat hpl (-r) (by linarith)
      have hr' : ((r : ℚ) : ℝ) = -((-r : ℚ) : ℝ) := by push_cast; ring
      show energyOf R (r : ℝ) = energyOf R 1 * (r : ℝ) ^ 2
      rw [hr', pl_even hpl, hneg]; ring
  exact congrFun heq y

/-- **F — THE ENERGY OF THE UNIT CONTENT IS `π`.** -/
theorem energy_one_is_pi (h : WindingViewsProperties R) : energyOf R 1 = π := by
  have hline := forward_line_eq h.toViewsProperties
  have hquad := energy_is_quadratic h
  have hform : (fun y => R 1 (carry y 0 0)) = fun y => Real.exp (-(energyOf R 1) * y ^ 2) := by
    rw [hline]; funext y; rw [hquad]; ring_nf
  have hpos1 : 0 < energyOf R 1 := by
    by_contra hle
    push Not at hle
    apply not_integrable_of_one_le (g := fun y => R 1 (carry y 0 0))
    · intro y
      have := congrFun hform y
      simp only at this
      rw [this]
      exact Real.one_le_exp (by nlinarith [sq_nonneg y])
    · exact integrable_of_self_dual (fun y => h.positive 1 (carry y 0 0))
        h.the_exchange_carries_it_to_itself
  have hgauss : (fun y => ((R 1 (carry y 0 0) : ℝ) : ℂ)) = gauss (energyOf R 1 / π) := by
    funext y
    have := congrFun hform y
    simp only at this
    rw [this]
    unfold gauss
    congr 2
    field_simp
  have hE := h.the_exchange_carries_it_to_itself
  rw [hgauss] at hE
  have hb : 0 < energyOf R 1 / π := div_pos hpos1 Real.pi_pos
  have h1 := (the_weld_of_the_exchange hb).mp hE
  field_simp at h1
  linarith

/-- **F — THE READING IS FORCED ON PURE CONTENTS: at scale `x` it is `exp (π x · (v·v))`.** -/
theorem the_reading_is_forced (h : WindingViewsProperties R) (x a b c : ℝ) :
    R x (pureQ a b c) = Real.exp (π * x * (pureQ a b c * pureQ a b c).re.re) := by
  rw [reading_in_scale h.toViewsProperties x, to_the_forward_view h.toViewsProperties 1 a b c,
    pure_self_composition]
  have : Real.log (R 1 (pureQ (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) 0 0)) =
      -energyOf R (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) := by unfold energyOf; ring
  rw [this, energy_is_quadratic h, energy_one_is_pi h, Real.sq_sqrt (by positivity)]
  congr 1; ring

/-- **F — the unit-scale log-reading of a pure content is `π` times its self-composition** (the form of
`RulerReading`'s bridge-squared clause). -/
theorem the_energy_is_the_self_composition (h : WindingViewsProperties R) (a b c : ℝ) :
    Real.log (R 1 (pureQ a b c)) = π * (pureQ a b c * pureQ a b c).re.re := by
  rw [the_reading_is_forced h 1 a b c, Real.log_exp]; ring

/-- **F — the forward line of a winding views reading is a winding reading**, with first-order reading
`firstOrder π`: the bridge-squared clause of `RulerReading` is a theorem about it. -/
theorem the_forward_line_is_a_winding_reading (h : WindingViewsProperties R) :
    WindingReading (firstOrder π) (fun x y => R x (carry y 0 0)) where
  first_order_direction := (readingAt_is_a_ruler_reading Real.pi_pos).first_order_direction
  a_winding_is_read := (readingAt_is_a_ruler_reading Real.pi_pos).a_winding_is_read
  positive := fun x y => h.positive x _
  along_the_ruler := fun x x' y => h.along_the_ruler x x' _
  ruler_direction := fun y => h.ruler_direction _
  energy_is_the_bridge_squared := fun y => by
    show Real.log (R 1 (pureQ y 0 0)) = -(Real.sqrt π * y) ^ 2
    rw [the_energy_is_the_self_composition h, pure_self_composition, mul_pow,
      Real.sq_sqrt Real.pi_pos.le]
    ring
  the_exchange_carries_it_to_itself := h.the_exchange_carries_it_to_itself

end

/-- The bridge reading of the line at rate `e` and scale `x`: `s ↦ exp (−e x s)`. -/
noncomputable def scaleReadingAt (e x : ℝ) : Reading ℝ ℝ where
  read s := Real.exp (-e * x * s)
  identity := by simp
  compose s t := by rw [← Real.exp_add]; congr 1; ring

theorem readingOf_scaleReadingAt_pure (e x a b c : ℝ) :
    readingOf (scaleReadingAt e) x (pureQ a b c) = Real.exp (-e * x * (a ^ 2 + b ^ 2 + c ^ 2)) := by
  show Real.exp (-e * x * closure (pureQ a b c)) = _
  rw [closure_pure]

/-- **F — the readings at every rate form a content reading.** -/
theorem scaleReadingAt_is_a_content_reading (e : ℝ) : ContentReading (scaleReadingAt e) where
  along_the_ruler := fun x x' s => by
    show Real.exp (-e * (x + x') * s) = Real.exp (-e * x * s) * Real.exp (-e * x' * s)
    rw [← Real.exp_add]; congr 1; ring
  ruler_direction := fun s => by
    show Monotone (fun x => Real.exp (-e * x * s)) ∨ Antitone (fun x => Real.exp (-e * x * s))
    rcases le_total 0 (-e * s) with hk | hk
    · exact Or.inl fun a b hab => Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_left hab hk; nlinarith)
    · exact Or.inr fun a b hab => Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonpos_left hab hk; nlinarith)

/-- **F — A WINDING VIEWS READING EXISTS**: the content reading at rate `π`. -/
theorem a_winding_views_reading_exists : WindingViewsReading (scaleReadingAt π) where
  toContentReading := scaleReadingAt_is_a_content_reading π
  the_exchange_carries_it_to_itself := by
    have : (fun y : ℝ => ((readingOf (scaleReadingAt π) 1 (carry y 0 0) : ℝ) : ℂ)) = gauss 1 := by
      funext y
      show ((readingOf (scaleReadingAt π) 1 (pureQ y 0 0) : ℝ) : ℂ) = _
      rw [readingOf_scaleReadingAt_pure]
      unfold gauss; congr 2; ring
    rw [this]
    exact (the_weld_of_the_exchange one_pos).mpr rfl

/-! ## §4b — the capstones, for every winding views reading -/

section
variable {ρ : ℝ → Reading ℝ ℝ}

/-- **F — THE WINDING VIEWS READING IS FORCED ON PURE CONTENTS**: at scale `x` it is `exp (π x · (v·v))`. -/
theorem the_winding_views_reading_is_forced (h : WindingViewsReading ρ) (x a b c : ℝ) :
    readingOf ρ x (pureQ a b c) = Real.exp (π * x * (pureQ a b c * pureQ a b c).re.re) :=
  the_reading_is_forced (the_winding_views_reading_has_its_properties h) x a b c

/-- **F — its unit-scale log on a pure content is `π` times the self-composition** (the form of
`RulerReading`'s bridge-squared clause). -/
theorem the_energy_of_a_winding_views_reading_is_the_self_composition (h : WindingViewsReading ρ)
    (a b c : ℝ) :
    Real.log (readingOf ρ 1 (pureQ a b c)) = π * (pureQ a b c * pureQ a b c).re.re :=
  the_energy_is_the_self_composition (the_winding_views_reading_has_its_properties h) a b c

/-- **F — THE FORWARD LINE OF A WINDING VIEWS READING IS A WINDING READING**, with first-order reading
`firstOrder π`: the bridge-squared clause of `RulerReading` is a theorem about it. -/
theorem the_forward_line_of_a_winding_views_reading_is_a_winding_reading (h : WindingViewsReading ρ) :
    WindingReading (firstOrder π) (fun x y => readingOf ρ x (carry y 0 0)) :=
  the_forward_line_is_a_winding_reading (the_winding_views_reading_has_its_properties h)

/-- **F — every turn by a unit passage leaves a content reading unchanged.** -/
theorem a_content_reading_is_unchanged_by_every_turn (h : ContentReading ρ) (x : ℝ) {q : CD (CD ℝ)}
    (hq : normSq q = 1) (a b c : ℝ) :
    readingOf ρ x (rotBy q (pureQ a b c)) = readingOf ρ x (pureQ a b c) :=
  every_turn_leaves_it_unchanged (the_content_reading_has_the_views_properties h) x hq a b c

end

/-- **F — EVERY WINDING READING IS THE FORWARD LINE OF THE CONTENT READING AT RATE `π`**: the readings the
bridge-squared clause admits are exactly the forward lines of the winding views readings. -/
theorem every_winding_reading_is_a_forward_line {μ : ℝ →+ ℝ} {R : ℝ → ℝ → ℝ} (h : WindingReading μ R) :
    ∀ x y, R x y = readingOf (scaleReadingAt π) x (carry y 0 0) := by
  intro x y
  rw [(the_winding_reading_is_forced h).2]
  show _ = readingOf (scaleReadingAt π) x (pureQ y 0 0)
  rw [readingOf_scaleReadingAt_pure]
  congr 1; ring

/-! ## §5 — the exchange at every scale, and the ends' exchange on the deck -/

/-- **F — the unit scale is the weld of the ruler's exchange** `x ↦ 1/x` on the positive scales. -/
theorem the_unit_scale_is_the_rulers_weld {x : ℝ} (hx : 0 < x) : pairExchange 1 x = x ↔ x = 1 := by
  rw [pairExchange_fixed_iff hx.ne']
  constructor
  · intro h; nlinarith
  · rintro rfl; norm_num

/-- **F — THE EXCHANGE CARRIES THE READING AT EVERY SCALE TO THE READING AT THE EXCHANGED SCALE**,
weighted by the geometric mean: `𝓕 (R x) = x^{−½} · R (1/x)` on the forward line. -/
theorem the_exchange_at_every_scale {ρ : ℝ → Reading ℝ ℝ} (h : WindingViewsReading ρ) {x : ℝ}
    (hx : 0 < x) :
    𝓕 (fun y : ℝ => ((readingOf ρ x (carry y 0 0) : ℝ) : ℂ)) =
      fun t => ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((readingOf ρ (pairExchange 1 x) (carry t 0 0) : ℝ) : ℂ) := by
  have hR : ∀ s y, ((readingOf ρ s (carry y 0 0) : ℝ) : ℂ) = gauss s y := by
    intro s y
    show ((readingOf ρ s (pureQ y 0 0) : ℝ) : ℂ) = _
    rw [the_winding_views_reading_is_forced h, pure_self_composition]
    unfold gauss; congr 2; ring
  have e1 : (fun y : ℝ => ((readingOf ρ x (carry y 0 0) : ℝ) : ℂ)) = gauss x := funext (hR x)
  rw [e1, the_exchange_inverts_the_rate hx]
  funext t
  rw [hR, show pairExchange 1 x = x⁻¹ by unfold pairExchange; rw [one_div]]

/-- **F — THE DECK SUM OBEYS THE ENDS' EXCHANGE**: `Θ (1/x) = x^{½} Θ x`, the discrete↔spectral duality
of the deck sum under swapping the ruler's ends (through
`TheCircleForcesTheWindingReading.the_exchange_law_follows`, whose route is Mathlib's theta functional
equation `Real.tsum_exp_neg_mul_int_sq`, Poisson summation, as the convergent shadow). -/
theorem the_deck_sum_obeys_the_ends_exchange {ρ : ℝ → Reading ℝ ℝ} (h : WindingViewsReading ρ)
    {x : ℝ} (hx : 0 < x) :
    ∑' n : ℤ, readingOf ρ (1 / x) (carry n 0 0) =
      x ^ (1 / 2 : ℝ) * ∑' n : ℤ, readingOf ρ x (carry n 0 0) :=
  the_exchange_law_follows (the_forward_line_of_a_winding_views_reading_is_a_winding_reading h) hx

/-- **F — THE ENDS' EXCHANGE PINS THE DECK.** For a content reading with positive unit energy whose deck
sum obeys `Θ (1/x) = x^{½} Θ x`, the unit energy is `π` and the deck readings are `exp (−π n² x)`; no
exchange clause and no continuity are used. -/
theorem the_ends_exchange_pins_the_deck {ρ : ℝ → Reading ℝ ℝ} (hρ : ContentReading ρ)
    (hE : 0 < energyOf (readingOf ρ) 1)
    (hθ : ∀ x : ℝ, 0 < x →
      ∑' n : ℤ, readingOf ρ (1 / x) (carry n 0 0) =
        x ^ (1 / 2 : ℝ) * ∑' n : ℤ, readingOf ρ x (carry n 0 0)) :
    energyOf (readingOf ρ) 1 = π ∧
      ∀ (x : ℝ) (n : ℤ), readingOf ρ x (carry n 0 0) = Real.exp (-π * (n : ℝ) ^ 2 * x) := by
  have h := the_content_reading_has_the_views_properties hρ
  set R := readingOf ρ with hRdef
  have hdeck : ∀ (x : ℝ) (n : ℤ),
      R x (carry n 0 0) = Real.exp (-(energyOf R 1) * (n : ℝ) ^ 2 * x) := by
    intro x n
    show R x (pureQ n 0 0) = _
    rw [reading_in_scale h x]
    have : Real.log (R 1 (pureQ n 0 0)) = -energyOf R n := by unfold energyOf; ring
    rw [this, energy_on_the_deck h n]
    congr 1; ring
  have hsum : ∀ x : ℝ, ∑' n : ℤ, R x (carry n 0 0) = deckSum (energyOf R 1) x := by
    intro x
    unfold deckSum
    exact tsum_congr fun n => hdeck x n
  have hpi : energyOf R 1 = π := by
    refine (the_exchange_forces_pi hE).mp fun x hx => ?_
    rw [← hsum, ← hsum]
    exact hθ x hx
  exact ⟨hpi, fun x n => by rw [hdeck, hpi]⟩

/-! ## §6 — the exchange clause and the bridge-squared clause are load-bearing -/

/-- A positive reading carried to itself by the exchange that is not of the winding form: the readings
at rates `2` and `1/2`, the second weighted by `2^{−½}`. -/
noncomputable def twoRate (y : ℝ) : ℝ :=
  Real.exp (-π * 2 * y ^ 2) + (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (-π * 2⁻¹ * y ^ 2)

theorem twoRate_pos (y : ℝ) : 0 < twoRate y := by
  unfold twoRate; positivity

theorem twoRate_even (y : ℝ) : twoRate (-y) = twoRate y := by
  unfold twoRate; ring_nf

theorem twoRate_zero : twoRate 0 = 1 + (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  unfold twoRate; simp

theorem twoRate_cast :
    (fun y => ((twoRate y : ℝ) : ℂ)) =
      fun y => gauss 2 y + (((2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * gauss 2⁻¹ y := by
  funext y; unfold twoRate gauss; push_cast; ring_nf

theorem gauss_integrable {b : ℝ} (hb : 0 < b) : Integrable (gauss b) := by
  have e : gauss b = fun y => ((Real.exp (-(π * b) * y ^ 2) : ℝ) : ℂ) := by
    funext y; unfold gauss; congr 2; ring
  rw [e]
  exact (integrable_exp_neg_mul_sq (b := π * b) (by positivity)).ofReal

/-- **F — the exchange carries `twoRate` to itself.** -/
theorem twoRate_self_dual :
    𝓕 (fun y => ((twoRate y : ℝ) : ℂ)) = fun y => ((twoRate y : ℝ) : ℂ) := by
  rw [twoRate_cast]
  have hadd : 𝓕 (fun y => gauss 2 y + (((2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * gauss 2⁻¹ y) =
      𝓕 (gauss 2) + 𝓕 (fun y => (((2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * gauss 2⁻¹ y) :=
    VectorFourier.fourierIntegral_add Real.continuous_fourierChar (by fun_prop)
      (gauss_integrable (by norm_num)) ((gauss_integrable (by norm_num)).const_mul _)
  rw [hadd]
  funext t
  rw [Pi.add_apply, fourier_const_mul, the_exchange_inverts_the_rate (by norm_num : (0 : ℝ) < 2),
    the_exchange_inverts_the_rate (by norm_num : (0 : ℝ) < 2⁻¹), inv_inv]
  have hc : (((2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((2⁻¹ : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
      ← Real.rpow_add (by norm_num)]
    norm_num
  simp only
  rw [← mul_assoc, hc, one_mul, add_comm]

/-- The reading at scale `x` whose unit-scale reading is `g`. -/
noncomputable def powReading (g : ℝ → ℝ) (x y : ℝ) : ℝ := Real.exp (x * Real.log (g y))

theorem powReading_ruler (g : ℝ → ℝ) (y : ℝ) :
    (∀ x x', powReading g (x + x') y = powReading g x y * powReading g x' y) ∧
    (Monotone (fun x => powReading g x y) ∨ Antitone (fun x => powReading g x y)) := by
  refine ⟨fun x x' => by unfold powReading; rw [← Real.exp_add]; congr 1; ring, ?_⟩
  rcases le_total 0 (Real.log (g y)) with hk | hk
  · exact Or.inl fun a b hab => Real.exp_le_exp.mpr (by nlinarith)
  · exact Or.inr fun a b hab => Real.exp_le_exp.mpr (by nlinarith)

theorem powReading_one {g : ℝ → ℝ} (hg : ∀ y, 0 < g y) (y : ℝ) : powReading g 1 y = g y := by
  unfold powReading; rw [one_mul, Real.exp_log (hg y)]

/-- **F — THE BRIDGE-SQUARED CLAUSE OF `RulerReading` IS LOAD-BEARING**: the reading whose unit-scale
reading is `twoRate` is positive, composes along the ruler, is directed in scale and is carried to itself
by the exchange, and no first-order reading makes its unit-scale log minus a square. -/
theorem the_bridge_squared_clause_is_load_bearing :
    (∀ x y, 0 < powReading twoRate x y) ∧
    (∀ x x' y, powReading twoRate (x + x') y = powReading twoRate x y * powReading twoRate x' y) ∧
    (∀ y, Monotone (fun x => powReading twoRate x y) ∨ Antitone (fun x => powReading twoRate x y)) ∧
    𝓕 (fun y => ((powReading twoRate 1 y : ℝ) : ℂ)) = (fun y => ((powReading twoRate 1 y : ℝ) : ℂ)) ∧
    ¬ ∃ μ : ℝ →+ ℝ, ∀ y, Real.log (powReading twoRate 1 y) = -(μ y) ^ 2 := by
  refine ⟨fun x y => Real.exp_pos _, fun x x' y => (powReading_ruler twoRate y).1 x x',
    fun y => (powReading_ruler twoRate y).2, ?_, ?_⟩
  · simp only [powReading_one twoRate_pos]; exact twoRate_self_dual
  · rintro ⟨μ, hμ⟩
    have h0 := hμ 0
    rw [map_zero, powReading_one twoRate_pos, twoRate_zero] at h0
    have : (1 : ℝ) < 1 + (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(1 / 2 : ℝ)); linarith
    have := Real.log_pos this
    nlinarith

/-- **F — THE EXCHANGE CLAUSE IS LOAD-BEARING**: the content reading at rate `2π` is a content reading,
and the exchange does not carry its unit-scale forward line to itself. -/
theorem the_exchange_clause_is_load_bearing :
    ContentReading (scaleReadingAt (2 * π)) ∧
    𝓕 (fun y : ℝ => ((readingOf (scaleReadingAt (2 * π)) 1 (carry y 0 0) : ℝ) : ℂ)) ≠
      fun y => ((readingOf (scaleReadingAt (2 * π)) 1 (carry y 0 0) : ℝ) : ℂ) := by
  refine ⟨scaleReadingAt_is_a_content_reading _, ?_⟩
  have : (fun y : ℝ => ((readingOf (scaleReadingAt (2 * π)) 1 (carry y 0 0) : ℝ) : ℂ)) = gauss 2 := by
    funext y
    show ((readingOf (scaleReadingAt (2 * π)) 1 (pureQ y 0 0) : ℝ) : ℂ) = _
    rw [readingOf_scaleReadingAt_pure]
    unfold gauss; congr 2; ring
  rw [this]
  exact RET.Convergence.TheCircleForcesTheWindingReading.the_exchange_is_not_the_identity

/-! ## Axiom footprint -/

#print axioms closure_is_the_content_followed_by_its_return
#print axioms the_closure_is_the_same_from_either_leg
#print axioms conj_conj_content
#print axioms closure_of_the_reversal
#print axioms closure_of_a_composite
#print axioms reading_pos
#print axioms composes_where_the_pairing_vanishes
#print axioms reads_a_content_as_its_reversal
#print axioms the_content_reading_has_the_views_properties
#print axioms the_winding_views_reading_has_its_properties
#print axioms same_size_reads_alike
#print axioms every_turn_leaves_it_unchanged
#print axioms to_the_forward_view
#print axioms across_the_views
#print axioms energy_across
#print axioms energy_parallelogram
#print axioms energy_on_the_deck
#print axioms energy_continuous
#print axioms energy_is_quadratic
#print axioms energy_one_is_pi
#print axioms the_reading_is_forced
#print axioms the_energy_is_the_self_composition
#print axioms the_forward_line_is_a_winding_reading
#print axioms scaleReadingAt_is_a_content_reading
#print axioms a_winding_views_reading_exists
#print axioms the_winding_views_reading_is_forced
#print axioms the_energy_of_a_winding_views_reading_is_the_self_composition
#print axioms the_forward_line_of_a_winding_views_reading_is_a_winding_reading
#print axioms a_content_reading_is_unchanged_by_every_turn
#print axioms every_winding_reading_is_a_forward_line
#print axioms the_unit_scale_is_the_rulers_weld
#print axioms the_exchange_at_every_scale
#print axioms the_deck_sum_obeys_the_ends_exchange
#print axioms the_ends_exchange_pins_the_deck
#print axioms twoRate_self_dual
#print axioms the_bridge_squared_clause_is_load_bearing
#print axioms the_exchange_clause_is_load_bearing

end RET.Convergence.TheEnergyIsTheSelfCompositionOfTheViewsContent
