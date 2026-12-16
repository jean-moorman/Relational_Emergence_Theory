/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheFlowKeepsOnlyTheVacuumAndTheTurnsLiftToTheSign — `rotateR t` is the identity exactly at integer
  `t`, and the rotation of `IsometricRegister` by `t` exactly when `t` is in the range of `isoCoord`;
  a Fourier mode is kept by every `rotateR t` exactly when it is the constant mode; `flowU2` fixes only
  the multiples of `vacuum`; at depth 2 the norm `normSq` is minus the `pairing` of the conjugate with
  the element; `deckτ` negates `fourier 1`; the lifted holonomy of a closed turn is `+1` or the square
  of the lifted half-turn, and a vertex closes once exactly when its lone singular edge's lift is `+1`;
  every element of `HH` implementing the mirror `x ↦ p x p` through a position squares to `−1`, and an
  element squaring to `1` implements the identity; eight units have shift zero; the
  `ℝ`-algebra maps `ℂ → ℂ` are the identity and conjugation

Depth count used throughout: code-depth `ι = 0`, `η = 1`, `ν = 2`, `σ = 3`. "Depth 2" is
`CD (CD ℝ)` (resp. the integral `HH`).

## §1 — the rotation of the return's register

`TheReturnClosesTheIsometricRegister` makes the isometric register the quotient `ℝ ⧸ pitch·ℤ` of the
return's reach. Here: the rotation by `t` is the identity exactly when `t` is in the range of
`isoCoord` (`the_rotation_is_the_identity_exactly_on_the_returns_reach`); on `PhaseCircle` (the register
in pitch units) `rotateR t = id` exactly at integer `t` (`rotateR_eq_id_iff`); at time `1/(2n)` the
`n`-th mode is negated (`a_nonconstant_mode_is_negated`); so a mode is kept by every rotation exactly
when it is the constant mode (`a_mode_is_kept_by_every_rotation_iff_constant`), and every mode is the
constant one or is moved at every point by some rotation (`every_mode_is_constant_or_moved`).

## §2 — `flowU2` fixes only the multiples of `vacuum`

The `n`-th Fourier coefficient of `flowU2 θ g` is `fourier n θ` times that of `g`
(`fourierCoeff_flowU2`, by the translation invariance of Haar measure). A vector fixed by every
`flowU2 θ` therefore has every non-constant coefficient zero (`fixed_coeff_vanishes`), and by the
Fourier basis expansion (`HilbertBasis.hasSum_repr`, `fourierBasis_repr`) it is its constant coefficient
times `vacuum` (`the_vacuum_is_the_only_flow_fixed_vector`).

## §3 — the pairing and the norm at depth 2

`pairing x x = −a² + pairing v v` and `normSq x = a² + pairing v v` for central coordinate `a` and pure
part `v`, and `normSq x = −pairing (conj x) x` (`the_reversal_reads_the_pairing_as_the_norm`); `normSq`
is non-negative while `pairing` is `−1` on the real unit and `1` on each position
(`the_norm_is_definite_and_the_pairing_is_not`, from
`TheTraceReversalIsTheInvolutionOfTheTraceSplit.the_pairing_is_indefinite`).

## §4 — the lifts of the turns

`the_lifts_of_the_turns_carry_the_minimal_binary` composes shipped theorems: on the double cover one
base turn negates the fundamental character and two return it (`PhaseCircleDoubleCoverSqrt`); every lift
of an involutive non-identity rotation of the signed steps has zero real coordinate and squares to minus
its norm (`TheHopfLiftCarriesTheMinimalBinary.half_turn_lift`); each position squares to `−1`
(`ThePositionsAreTheAnticommutingUnits`); `ℤˣ` has two elements and is `Multiplicative (ZMod 2)`, and
`orientU k = 1` exactly when `phaseAction k = id` (`MinimalBinaryIsTheOrientationCharacter`).

## §5 — the lifted holonomy of a closed turn, at an edge and at a vertex

With `q = 1 + i` the lifted quarter-turn of `TheLiftedHolonomiesAtAVertexCloseOnce`: `cpow q 2` is
`i`, whose turn is not the identity; its square under `comp` is `−1`, whose turn is the identity; and
for every valence `d ≡ 0 (mod 4)` (turn the identity) `holLift d` is `+1` exactly when `d ≡ 4 (mod 8)`
and is that square exactly when `d ≡ 0 (mod 8)` (`the_closed_turns_lift_to_one_or_the_half_turns_square`).
At a vertex (`Star`) whose edges all have identity turn and all but one edge `e` lifted holonomy `+1`,
`ClosesOnce` holds exactly when `e.valence ≡ 4 (mod 8)`, and at `e.valence ≡ 0 (mod 8)` the lifted
holonomies compose to that square, `−1` (`the_vertex_fails_to_close_by_the_half_turns_square`).

## §6 — the mirror through a position, on `HH`

`mirror u x := u · x · u` is minus `halfTurn u x` by unfolding. Through each position it negates `oneH`
and that position and fixes the other two positions (`the_mirror_through_each_position`), and applied
twice it returns each of the four directions (`the_mirror_is_an_involution_on_the_directions`). Every
`u : HH` with `mirror u = mirror p` for a position `p` squares to `−1`
(`every_implementer_of_a_positions_mirror_squares_to_minus_one`), and every `v : HH` with
`v · v = oneH` has `mirror v = id` (`a_square_root_of_one_mirrors_nothing`); both are packaged in
`every_element_implementing_a_positions_mirror_squares_to_minus_one`.

## §7 — the shift-zero units

Among the twenty-four units the shift-zero ones are exactly the Lipschitz units, eight of them, and each
shift value is carried by eight (`the_lipschitz_units_are_the_shift_zero_units`).

## §8 — the arena's maps

Every `ℝ`-algebra map `ℂ → ℂ` is the identity or conjugation, conjugation is not the identity, and it
fixes exactly the elements of zero imaginary part
(`the_arenas_exchange_is_the_one_symmetry_past_the_identity`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheReturnClosesTheIsometricRegister
import RET.Convergence.GNSModularData
import RET.Convergence.TheTraceReversalIsTheInvolutionOfTheTraceSplit
import RET.Convergence.MinimalBinaryIsTheOrientationCharacter
import RET.Convergence.ThePositionsTheAspectsAndTheCosetsAreOneThree
import RET.Convergence.TheArenaIsTheRadialRegisterWithItsMediator
import RET.Convergence.TheHopfLiftCarriesTheMinimalBinary
import RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce

set_option linter.unusedVariables false

namespace RET.Convergence.TheFlowKeepsOnlyTheVacuumAndTheTurnsLiftToTheSign

open MeasureTheory AddCircle
open RET.Convergence.RotationFlowEigenvalue
  (PhaseCircle rotateR fourier_rotateR_eigenvalue fourier_arg_add fourier_coe_one)
open RET.Convergence.TheReturnClosesTheIsometricRegister
  (IsometricRegister isoCoord range_isoCoord_eq_lattice)
open RET.Convergence.GPNStrongReturnFlow (GenC)
open RET.Convergence.GNSModularData (PhaseL2 flowU2 flowU2_coeFn vacuum)

/-! ## §1 — the rotation of the return's register -/

/-- **F — THE ROTATION OF THE REGISTER BY `t` IS THE IDENTITY EXACTLY WHEN `t` IS IN THE RANGE OF
`isoCoord`.** -/
theorem the_rotation_is_the_identity_exactly_on_the_returns_reach (t : ℝ) :
    (∀ x : IsometricRegister, x + (t : IsometricRegister) = x) ↔
      t ∈ Set.range (isoCoord : GenC Empty → ℝ) := by
  rw [range_isoCoord_eq_lattice]
  show _ ↔ t ∈ AddSubgroup.zmultiples _
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · intro h
    have h0 := h 0
    rw [zero_add, AddCircle.coe_eq_zero_iff] at h0
    exact h0
  · intro h x
    have h0 : (t : IsometricRegister) = 0 := (AddCircle.coe_eq_zero_iff _).2 h
    rw [h0, add_zero]

/-- **F — `rotateR t` IS THE IDENTITY EXACTLY AT INTEGER `t`.** -/
theorem rotateR_eq_id_iff (t : ℝ) : rotateR t = id ↔ ∃ n : ℤ, (n : ℝ) = t := by
  constructor
  · intro h
    have h0 := congrFun h 0
    simp only [rotateR, zero_add, id] at h0
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).1 h0
    exact ⟨n, by simpa using hn⟩
  · rintro ⟨n, rfl⟩
    funext x
    simp only [rotateR, id]
    have : ((n : ℝ) : PhaseCircle) = 0 := (AddCircle.coe_eq_zero_iff _).2 ⟨n, by simp⟩
    rw [this, add_zero]

/-- **F — the eigenvalue of the `n`-th mode at time `1/(2n)` is `−1`.** -/
theorem half_time_eigenvalue (n : ℤ) (hn : n ≠ 0) :
    Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑(1 / (2 * (n : ℝ)))) = -1 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have : (2 * ↑Real.pi * Complex.I * ↑n * ((1 / (2 * (n : ℝ)) : ℝ) : ℂ)) =
      Real.pi * Complex.I := by
    push_cast
    field_simp
  rw [this, Complex.exp_pi_mul_I]

/-- **F — A NON-CONSTANT MODE IS NEGATED AT EVERY POINT BY THE ROTATION THROUGH `1/(2n)`.** -/
theorem a_nonconstant_mode_is_negated (n : ℤ) (hn : n ≠ 0) (x : PhaseCircle) :
    fourier n (rotateR (1 / (2 * (n : ℝ))) x) = - fourier n x := by
  rw [fourier_rotateR_eigenvalue, half_time_eigenvalue n hn, neg_one_mul]

theorem fourier_ne_zero (n : ℤ) (x : PhaseCircle) : fourier n x ≠ 0 := by
  intro hz
  have := RET.Convergence.RotationFlowEigenvalue.fourier_eigenvalue_norm (n := n) x
  rw [hz, norm_zero] at this
  exact zero_ne_one this

/-- **F — A MODE IS KEPT BY EVERY ROTATION EXACTLY WHEN IT IS THE CONSTANT MODE.** -/
theorem a_mode_is_kept_by_every_rotation_iff_constant (n : ℤ) :
    (∀ (t : ℝ) (x : PhaseCircle), fourier n (rotateR t x) = fourier n x) ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    have h1 := h (1 / (2 * (n : ℝ))) 0
    rw [a_nonconstant_mode_is_negated n hn] at h1
    exact fourier_ne_zero n 0 (by linear_combination -h1 / 2)
  · rintro rfl t x
    simp

/-- **F — EVERY MODE IS THE CONSTANT ONE OR IS MOVED AT EVERY POINT BY SOME ROTATION.** -/
theorem every_mode_is_constant_or_moved (n : ℤ) :
    n = 0 ∨ ∃ t : ℝ, ∀ x : PhaseCircle, fourier n (rotateR t x) ≠ fourier n x := by
  by_cases hn : n = 0
  · exact Or.inl hn
  · refine Or.inr ⟨1 / (2 * (n : ℝ)), fun x hx => ?_⟩
    rw [a_nonconstant_mode_is_negated n hn] at hx
    exact fourier_ne_zero n x (by linear_combination -hx / 2)

/-! ## §2 — `flowU2` fixes only the multiples of `vacuum` -/

/-- **F — THE FLOW MULTIPLIES THE `n`-TH FOURIER COEFFICIENT BY `fourier n θ`.** -/
theorem fourierCoeff_flowU2 (θ : ℝ) (g : PhaseL2) (n : ℤ) :
    fourierCoeff (⇑(flowU2 θ g)) n = fourier n (θ : PhaseCircle) * fourierCoeff (⇑g) n := by
  rw [fourierCoeff_congr_ae (flowU2_coeFn θ g)]
  unfold fourierCoeff
  have key : ∀ t : PhaseCircle,
      fourier (-n) t • ((⇑g) ∘ (fun x => (↑θ : PhaseCircle) + x)) t
        = fourier n (θ : PhaseCircle) • (fun s => fourier (-n) s • g s) ((θ : PhaseCircle) + t) := by
    intro t
    simp only [Function.comp_apply, smul_eq_mul]
    have h1 : fourier (-n) ((θ : PhaseCircle) + t)
        = fourier (-n) (θ : PhaseCircle) * fourier (-n) t := fourier_arg_add
    have h2 : fourier n (θ : PhaseCircle) * fourier (-n) (θ : PhaseCircle) = 1 := by
      rw [← fourier_add, add_neg_cancel, fourier_zero]
    rw [h1]
    linear_combination (fourier (-n) t * g ((θ : PhaseCircle) + t)) * h2.symm
  simp_rw [key]
  rw [integral_smul, integral_add_left_eq_self (fun s => fourier (-n) s • g s) (θ : PhaseCircle)]
  rfl

/-- **F — A VECTOR FIXED BY THE WHOLE FLOW HAS EVERY NON-CONSTANT COEFFICIENT ZERO.** -/
theorem fixed_coeff_vanishes (g : PhaseL2) (hg : ∀ θ : ℝ, flowU2 θ g = g) (n : ℤ) (hn : n ≠ 0) :
    fourierCoeff (⇑g) n = 0 := by
  have h := fourierCoeff_flowU2 (1 / (2 * (n : ℝ))) g n
  rw [hg, fourier_coe_one, half_time_eigenvalue n hn] at h
  linear_combination h / 2

/-- **F — THE VACUUM IS THE ONLY FLOW-FIXED VECTOR, UP TO SCALE.** Every vector of `PhaseL2` fixed by
`flowU2 θ` for every `θ` is a scalar multiple of `vacuum`. -/
theorem the_vacuum_is_the_only_flow_fixed_vector (g : PhaseL2) (hg : ∀ θ : ℝ, flowU2 θ g = g) :
    ∃ c : ℂ, g = c • vacuum := by
  refine ⟨fourierBasis.repr g 0, ?_⟩
  have hs := (fourierBasis (T := (1 : ℝ))).hasSum_repr g
  have hzero : ∀ n ≠ (0 : ℤ), fourierBasis.repr g n • fourierBasis (T := (1 : ℝ)) n = 0 := by
    intro n hn
    rw [fourierBasis_repr, fixed_coeff_vanishes g hg n hn, zero_smul]
  exact hs.unique (hasSum_single 0 hzero)

/-! ## §3 — the pairing and the norm at depth 2 -/

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
open RET.Convergence.TheSymmetricPartIsThePairingAndTheAntisymmetricPartIsTheBridge
  (pairing pairing_pure purePart normSq conj_mul_self sc square_splits)
open RET.Convergence.TheTraceReversalIsTheInvolutionOfTheTraceSplit
  (pairing_self_is_minus_the_central_square the_pairing_is_indefinite dir)

/-- **F — THE PAIRING OF AN ELEMENT WITH ITSELF IS `−a² + pairing v v`, ITS NORM IS `a² + pairing v v`,
AND ITS NORM IS MINUS THE PAIRING OF ITS CONJUGATE WITH IT.** -/
theorem the_reversal_reads_the_pairing_as_the_norm (x : CD (CD ℝ)) :
    pairing x x = -(x.re.re ^ 2) + pairing (purePart x) (purePart x) ∧
    normSq x = x.re.re ^ 2 + pairing (purePart x) (purePart x) ∧
    normSq x = -pairing (StarConj.conj x) x := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pairing_self_is_minus_the_central_square, square_splits]
    ring
  · simp only [normSq, purePart]
    rw [pairing_pure]; ring
  · unfold pairing
    rw [(conj_mul_self x).1, (conj_mul_self x).2]
    simp only [sc]
    simp [re_add]
    ring

/-- **F — `normSq` IS NON-NEGATIVE, WHILE `pairing` IS `−1` ON THE REAL UNIT AND `1` ON EACH
POSITION.** -/
theorem the_norm_is_definite_and_the_pairing_is_not (x : CD (CD ℝ)) :
    0 ≤ normSq x ∧
    (pairing (dir (false, false)) (dir (false, false)) = -1 ∧
      pairing (dir (false, true)) (dir (false, true)) = 1 ∧
      pairing (dir (true, false)) (dir (true, false)) = 1 ∧
      pairing (dir (true, true)) (dir (true, true)) = 1) := by
  refine ⟨?_, the_pairing_is_indefinite⟩
  simp only [normSq]; positivity

/-! ## §4 — the lifts of the turns -/

open RET.Convergence.PhaseCircleDoubleCoverSqrt (deckτ deckτ_character_sign deckτ_involutive)
open RET.Convergence.ThePositionsAreTheAnticommutingUnits
  (kH oneH negOneH halfTurn each_position_squares_to_minus_one halfTurn_is_conjugation conj_CD conjR conjZ)
open RET.Convergence.MinimalBinaryIsTheOrientationCharacter
  (orientU phaseAction move5_forces_the_orientation_group the_identity_unit_acts_reinforcingly)
open RET.Convergence.TheHopfLiftCarriesTheMinimalBinary (E Lifts half_turn_lift)
open RET.Convergence.TheEvenPartIsAQuaternionAlgebra (mulC normC scal)
open RET.Convergence.TheAmbientIsForcedByItsEquilibriumAndItsWeld (SignedStep)

/-- **F — `deckτ` NEGATES `fourier 1`; A LIFT OF AN INVOLUTIVE ROTATION SQUARES TO MINUS ITS NORM; THE
POSITIONS SQUARE TO `−1`; `ℤˣ ≃* Multiplicative (ZMod 2)`.**
(i) On the double cover one base turn negates the fundamental character, and two return the point.
(ii) Every lift of an involutive non-identity rotation of the signed steps has zero real coordinate and
squares to minus its norm.
(iii) Each position squares to `−1`, and the half-turn about a position is conjugation by it.
(iv) `ℤˣ` has two elements and is `Multiplicative (ZMod 2)`; `orientU k = 1` exactly when
`phaseAction k = id`. -/
theorem the_lifts_of_the_turns_carry_the_minimal_binary :
    (∀ x : PhaseCircle, fourier 1 (deckτ x) = - fourier 1 x ∧ deckτ (deckτ x) = x) ∧
    (∀ (L : E) (R : SignedStep → SignedStep), Lifts L R → normC L ≠ 0 →
      (∀ x, R (R x) = x) → (∃ x, R x ≠ x) → L 0 = 0 ∧ mulC L L = scal (-normC L)) ∧
    (iH * iH = negOneH ∧ jH * jH = negOneH ∧ kH * kH = negOneH) ∧
    (∀ u x : HH, halfTurn u x = u * x * (-u)) ∧
    (Fintype.card ℤˣ = 2 ∧ Nonempty (ℤˣ ≃* Multiplicative (ZMod 2))) ∧
    (∀ k : ℕ, orientU k = 1 ↔ phaseAction k = id) :=
  ⟨fun x => ⟨deckτ_character_sign x, deckτ_involutive x⟩,
   fun L R hL hN h2 hne => half_turn_lift hL hN h2 hne,
   each_position_squares_to_minus_one,
   halfTurn_is_conjugation,
   move5_forces_the_orientation_group,
   the_identity_unit_acts_reinforcingly⟩

/-! ## §5 — the lifted holonomy of a closed turn -/

open RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce
  (q holLift holLift_period holLift_eq_one_iff holLift_turn_identity_iff conjBy conjBy_one Edge Star
   ClosesOnce composite composite_of_a_lone_edge the_lone_edge_valence)
open RET.Convergence.TheWholeLevelsDoubleCoverTheTurns (comp cpow)
open RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels
  (mk axis vD vS vB turnTriple levelElements)

/-- **F — AT AN EDGE WHOSE TURN IS THE IDENTITY, `holLift` IS `+1` OR `comp (cpow q 2) (cpow q 2)`.**
`cpow q 2 = i`, whose turn is not the identity; `comp i i = −1`, whose turn is the identity; `holLift 8`
is that square; and for every valence `d ≡ 0 (mod 4)` the lifted holonomy is `+1` exactly when
`d ≡ 4 (mod 8)` and is the square exactly when `d ≡ 0 (mod 8)`. -/
theorem the_closed_turns_lift_to_one_or_the_half_turns_square :
    cpow q 2 = mk 0 1 0 0 ∧
    turnTriple (cpow q 2) ≠ (axis vD, axis vS, axis vB) ∧
    comp (cpow q 2) (cpow q 2) = mk (-1) 0 0 0 ∧
    turnTriple (comp (cpow q 2) (cpow q 2)) = (axis vD, axis vS, axis vB) ∧
    holLift 8 = comp (cpow q 2) (cpow q 2) ∧
    (∀ d : ℕ, d % 4 = 0 →
      (holLift d = mk 1 0 0 0 ↔ d % 8 = 4) ∧
      (holLift d = comp (cpow q 2) (cpow q 2) ↔ d % 8 = 0)) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun d hd => ?_⟩
  rw [holLift_period]
  have h8 : d % 8 = 0 ∨ d % 8 = 4 := by omega
  rcases h8 with h | h <;> rw [h] <;> decide

/-- **F — conjugation by a whole-level element keeps `−1`.** -/
theorem conjBy_minus_one : ∀ s ∈ levelElements, conjBy s (mk (-1) 0 0 0) = mk (-1) 0 0 0 := by
  decide +kernel

/-- **F — AT A VERTEX ALL OF WHOSE EDGES' TURNS ARE THE IDENTITY, WITH EVERY EDGE BUT `e` AT LIFTED
HOLONOMY `+1`, THE LIFTED HOLONOMIES COMPOSE TO `+1` EXACTLY WHEN `e`'S VALENCE IS `4` MODULO `8`, AND AT
VALENCE `0` MODULO `8` THEY COMPOSE TO `comp (cpow q 2) (cpow q 2) = −1`.** (i) Every edge's turn
`turnTriple (holLift f.valence)` is the identity. (ii) `ClosesOnce` holds exactly when
`e.valence % 8 = 4`. (iii) When `e.valence % 8 = 0` the composite of the lifted holonomies is the square of
the lifted half-turn. -/
theorem the_vertex_fails_to_close_by_the_half_turns_square (pre post : Star) (e : Edge)
    (hpre : ∀ f ∈ pre, f.valence % 8 = 4) (hpost : ∀ f ∈ post, f.valence % 8 = 4)
    (he : e.valence % 4 = 0) :
    (∀ f ∈ pre ++ e :: post, turnTriple (holLift f.valence) = (axis vD, axis vS, axis vB)) ∧
    (ClosesOnce (pre ++ e :: post) ↔ e.valence % 8 = 4) ∧
    (e.valence % 8 = 0 →
      composite ((pre ++ e :: post).map Edge.lift) = comp (cpow q 2) (cpow q 2)) := by
  have hone : ∀ f : Edge, f.valence % 8 = 4 → f.lift = mk 1 0 0 0 := fun f hf => by
    unfold Edge.lift
    rw [(holLift_eq_one_iff _).mpr hf]
    exact conjBy_one f.frame f.frame_mem
  have hcomp := composite_of_a_lone_edge pre post e (fun f hf => hone f (hpre f hf))
    (fun f hf => hone f (hpost f hf))
  have hzero : e.valence % 8 = 0 → e.lift = comp (cpow q 2) (cpow q 2) := fun h0 => by
    unfold Edge.lift
    rw [holLift_period, h0]
    rw [show holLift 0 = mk (-1) 0 0 0 by decide, conjBy_minus_one e.frame e.frame_mem]
    decide
  refine ⟨fun f hf => ?_, ⟨fun hc => the_lone_edge_valence pre post e hc hpre hpost, fun h4 => ?_⟩,
    fun h0 => hcomp.trans (hzero h0)⟩
  · rw [holLift_turn_identity_iff]
    simp only [List.mem_append, List.mem_cons] at hf
    rcases hf with hf | rfl | hf
    · have := hpre f hf; omega
    · exact he
    · have := hpost f hf; omega
  · unfold ClosesOnce; rw [hcomp, hone e h4]

/-! ## §6 — the mirror through a position -/

/-- The **mirror** through a depth-2 element: `x ↦ u · x · u`. -/
def mirror (u x : HH) : HH := u * x * u

/-- The mirror is minus `halfTurn` (by unfolding: `halfTurn u x := −(u · x · u)`). -/
theorem the_mirror_is_minus_the_half_turn (u x : HH) : mirror u x = -halfTurn u x := by
  simp [mirror, halfTurn]

/-- **F — THROUGH EACH POSITION THE MIRROR NEGATES THE REAL UNIT AND THAT POSITION AND FIXES THE OTHER
TWO.** -/
theorem the_mirror_through_each_position :
    (mirror iH oneH = negOneH ∧ mirror iH iH = -iH ∧ mirror iH jH = jH ∧ mirror iH kH = kH) ∧
    (mirror jH oneH = negOneH ∧ mirror jH jH = -jH ∧ mirror jH iH = iH ∧ mirror jH kH = kH) ∧
    (mirror kH oneH = negOneH ∧ mirror kH kH = -kH ∧ mirror kH iH = iH ∧ mirror kH jH = jH) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> decide

/-- **F — applied twice, the mirror through a position returns each of the four directions.** -/
theorem the_mirror_is_an_involution_on_the_directions :
    ∀ u ∈ [iH, jH, kH], ∀ x ∈ [oneH, iH, jH, kH], mirror u (mirror u x) = x := by decide

/-- `oneH` is a right unit. -/
theorem mul_oneH (x : HH) : x * oneH = x := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [oneH, re_mul, im_mul, conj_CD, conjZ, sub_eq_add_neg, re_neg, im_neg, re_add,
      im_add, re_zero, im_zero] <;> ring

/-- **F — EVERY ELEMENT `u` OF `HH` WITH `u · x · u = p · x · p` FOR ALL `x`, FOR A POSITION `p`, SQUARES
TO `−1`.** -/
theorem every_implementer_of_a_positions_mirror_squares_to_minus_one (u p : HH)
    (hp : p ∈ [iH, jH, kH]) (h : ∀ x, mirror u x = mirror p x) : u * u = negOneH := by
  have h1 := h oneH
  simp only [mirror, mul_oneH] at h1
  rw [h1]
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> decide

/-- **F — AN ELEMENT OF `HH` SQUARING TO `oneH` HAS `mirror v x = x` FOR EVERY `x`.** -/
theorem a_square_root_of_one_mirrors_nothing (v : HH) (h : v * v = oneH) (x : HH) :
    mirror v x = x := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := v
  have h0 := congrArg (fun z : HH => z.re.re) h
  have h1 := congrArg (fun z : HH => z.re.im) h
  have h2 := congrArg (fun z : HH => z.im.re) h
  have h3 := congrArg (fun z : HH => z.im.im) h
  simp only [oneH, re_mul, im_mul, conj_CD, conjZ, sub_eq_add_neg, re_neg, im_neg, re_add, im_add,
    re_zero, im_zero] at h0 h1 h2 h3
  have ha : a ≠ 0 := by
    rintro rfl; nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have hb : b = 0 := by
    have : a * b = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h ha
    · exact h
  have hc : c = 0 := by
    have : a * c = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h ha
    · exact h
  have hd : d = 0 := by
    have : a * d = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h ha
    · exact h
  subst hb hc hd
  have ha2 : a * a = 1 := by nlinarith
  obtain ⟨⟨e, f⟩, ⟨g, k⟩⟩ := x
  simp only [mirror]
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [re_mul, im_mul, conj_CD, conjZ, sub_eq_add_neg, re_neg, im_neg, re_add, im_add] <;>
    first
    | linear_combination e * ha2 | linear_combination f * ha2
    | linear_combination g * ha2 | linear_combination k * ha2

/-- **F — ON `HH`: THE MIRROR THROUGH `iH` NEGATES `oneH` AND `iH` AND FIXES `jH`, `kH`; EVERY ELEMENT
IMPLEMENTING THE MIRROR THROUGH A POSITION SQUARES TO `−1`; AND AN ELEMENT SQUARING TO `oneH` IMPLEMENTS
THE IDENTITY.** -/
theorem every_element_implementing_a_positions_mirror_squares_to_minus_one :
    (mirror iH oneH = negOneH ∧ mirror iH iH = -iH ∧ mirror iH jH = jH ∧ mirror iH kH = kH) ∧
    (∀ u p : HH, p ∈ [iH, jH, kH] → (∀ x, mirror u x = mirror p x) → u * u = negOneH) ∧
    (∀ v : HH, v * v = oneH → ∀ x, mirror v x = x) :=
  ⟨the_mirror_through_each_position.1,
   fun u p hp h => every_implementer_of_a_positions_mirror_squares_to_minus_one u p hp h,
   a_square_root_of_one_mirrors_nothing⟩

/-! ## §7 — the shift-zero units -/

open RET.Neuro.BinaryTetrahedralUnits
open RET.Convergence.TheAspectRotatesTheThreePositions (shift)
open RET.Convergence.ThePositionsTheAspectsAndTheCosetsAreOneThree
  (shift_zero_iff_lipschitz the_complement_meets_each_coset_once)

/-- **F — THE SHIFT-ZERO UNITS ARE EXACTLY THE LIPSCHITZ UNITS, THERE ARE EIGHT, AND EACH SHIFT VALUE
IS CARRIED BY EIGHT UNITS.** -/
theorem the_lipschitz_units_are_the_shift_zero_units :
    (∀ q ∈ units, shift q = 0 ↔ q ∈ lipschitz) ∧
    (units.filter (fun q => decide (shift q = 0))).length = 8 ∧
    (∀ s : Fin 3, (units.filter (fun q => decide (shift q = s))).length = 8) :=
  ⟨shift_zero_iff_lipschitz, the_complement_meets_each_coset_once.1 0,
   the_complement_meets_each_coset_once.1⟩

/-! ## §8 — the arena's maps -/

open RET.Convergence.TheArenaIsTheRadialRegisterWithItsMediator
  (the_symmetries_are_the_mediator_exchange the_exchange_fixes_exactly_the_radial_register)

/-- **F — EVERY `ℝ`-ALGEBRA MAP `ℂ → ℂ` IS THE IDENTITY OR CONJUGATION; CONJUGATION IS NOT THE
IDENTITY AND FIXES EXACTLY THE ELEMENTS OF ZERO IMAGINARY PART.** -/
theorem the_arenas_exchange_is_the_one_symmetry_past_the_identity :
    (∀ f : ℂ →ₐ[ℝ] ℂ, f = AlgHom.id ℝ ℂ ∨ f = Complex.conjAe.toAlgHom) ∧
    Complex.conjAe.toAlgHom ≠ AlgHom.id ℝ ℂ ∧
    (∀ z : ℂ, (starRingEnd ℂ) z = z ↔ z.im = 0) :=
  ⟨the_symmetries_are_the_mediator_exchange.1, the_symmetries_are_the_mediator_exchange.2.2.1,
   the_exchange_fixes_exactly_the_radial_register⟩

/-! ## Axiom footprint -/

#print axioms the_rotation_is_the_identity_exactly_on_the_returns_reach
#print axioms rotateR_eq_id_iff
#print axioms half_time_eigenvalue
#print axioms a_nonconstant_mode_is_negated
#print axioms fourier_ne_zero
#print axioms a_mode_is_kept_by_every_rotation_iff_constant
#print axioms every_mode_is_constant_or_moved
#print axioms fourierCoeff_flowU2
#print axioms fixed_coeff_vanishes
#print axioms the_vacuum_is_the_only_flow_fixed_vector
#print axioms the_reversal_reads_the_pairing_as_the_norm
#print axioms the_norm_is_definite_and_the_pairing_is_not
#print axioms the_lifts_of_the_turns_carry_the_minimal_binary
#print axioms the_closed_turns_lift_to_one_or_the_half_turns_square
#print axioms the_mirror_is_minus_the_half_turn
#print axioms the_mirror_through_each_position
#print axioms the_mirror_is_an_involution_on_the_directions
#print axioms a_square_root_of_one_mirrors_nothing
#print axioms mul_oneH
#print axioms every_implementer_of_a_positions_mirror_squares_to_minus_one
#print axioms every_element_implementing_a_positions_mirror_squares_to_minus_one
#print axioms conjBy_minus_one
#print axioms the_vertex_fails_to_close_by_the_half_turns_square
#print axioms the_lipschitz_units_are_the_shift_zero_units
#print axioms the_arenas_exchange_is_the_one_symmetry_past_the_identity

end RET.Convergence.TheFlowKeepsOnlyTheVacuumAndTheTurnsLiftToTheSign
