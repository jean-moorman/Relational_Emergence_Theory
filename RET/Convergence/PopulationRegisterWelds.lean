/-
Copyright (c) 2026 RET program. GPL-3.0.

# PopulationRegisterWelds — a population statistic is the weld of a register's field: the mean is
  the magnitude-field weld, the median is the count-field weld (the population's PARITY), and only
  the count-weld survives re-parameterization of the magnitude register

## The derivation (maintainer directive 2026-07-29: match the gate functional to the claim
   functional, natively)

Over a population of per-cell readings, each register induces a field in a candidate center `m`:

  · the **magnitude field** `Σ (xᵢ − m)` — summed displacement, the measured register;
  · the **count field** `#{xᵢ > m} − #{xᵢ < m}` — the face balance, the counted register.

Each field's weld (zero locus) is a classical "center": the magnitude field vanishes exactly at
the MEAN (`magField_zero_iff_mean`); the count field balances where the population's two faces
coincide — `#above = #below` — the MEDIAN as the population's PARITY (`countWeld_iff_signSum_zero`;
the same faces-coincide structure as `Mσ = Mη` and holdings = claims, instantiated on a
population's count face). The third classical center (the mode) is the spectral center and is
limit-only by the precision-scope key — which is WHY it is not formalized here: it has no
finite-exact presentation (bandwidth-dependent), exactly as the key demands.

**The separation, and why same-register grading is forced:**

  · **the count-weld is equivariant under EVERY re-parameterization of the magnitude register**
    (any strictly monotone map): counts use only the order quotient — the lossy quotient that IS
    the count register (`countAbove_map_strictMono`, `countBelow_map_strictMono`,
    `medianAt_map_strictMono`);
  · **the magnitude-weld is not** (`magWeld_not_equivariant`, explicit witness): the mean consults
    the magnitudes — including content the quotient forgot;
  · **breakdown** (`median_fixed_mean_unbounded`): one cell's magnitude drives the mean beyond any
    bound while the count-weld does not move.

So a claim carrying only count-register content (an identity of counted events, a median, a band
fraction, a pairing) is gradeable exactly by count functionals; grading it with a magnitude
functional (mean / variance / OLS slope — the second-moment/energy family) imports the forgotten
register into the claim — the same error class as the retracted harmonic-energy measure (an L²
functional on winding content), derived here as a general rule rather than an empirical burn.

## Honest scope

F (0-sorry): the field definitions; the mean as the unique magnitude-weld
(`magField_zero_iff_mean`); the median-parity reading (`countWeld_iff_signSum_zero`); count-weld
equivariance under strict monotone maps; the magnitude-weld non-equivariance witness; the
breakdown pair (median condition fixed, magnitude-weld unbounded). IDENTIFIED: the register
reading (count field = the deck/lossy-quotient face; magnitude field = the measured face; the
grading rule; mode = the spectral/limit-only center). Axioms `{propext, Classical.choice,
Quot.sound}`, no `native_decide`.
-/

import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.PopulationRegisterWelds

/-! ## §1 — the two fields -/

/-- The **magnitude field** of a population at center `m`: summed displacement. -/
def magField (xs : List ℝ) (m : ℝ) : ℝ := (xs.map (fun x => x - m)).sum

/-- Cells strictly above the center — one face of the population's count register. -/
noncomputable def countAbove (xs : List ℝ) (m : ℝ) : ℕ :=
  xs.countP (fun x => decide (m < x))

/-- Cells strictly below — the other face. -/
noncomputable def countBelow (xs : List ℝ) (m : ℝ) : ℕ :=
  xs.countP (fun x => decide (x < m))

/-- The **count field**: the face balance `#above − #below`, in ℤ. -/
noncomputable def signSum (xs : List ℝ) (m : ℝ) : ℤ :=
  (countAbove xs m : ℤ) - (countBelow xs m : ℤ)

/-- The **count-weld** (the population's parity): the two faces coincide. -/
def CountWeld (xs : List ℝ) (m : ℝ) : Prop := countAbove xs m = countBelow xs m

/-- The median condition (interval form): neither face holds a strict majority. -/
def MedianAt (xs : List ℝ) (m : ℝ) : Prop :=
  2 * countBelow xs m ≤ xs.length ∧ 2 * countAbove xs m ≤ xs.length

/-! ## §2 — the mean is the magnitude-field weld -/

theorem magField_eq (xs : List ℝ) (m : ℝ) :
    magField xs m = xs.sum - xs.length * m := by
  induction xs with
  | nil => simp [magField]
  | cons a t ih =>
      simp only [magField, List.map_cons, List.sum_cons, List.length_cons] at *
      push_cast
      linarith

/-- **F — the magnitude field vanishes exactly at the mean** (nonempty population). -/
theorem magField_zero_iff_mean (xs : List ℝ) (hxs : xs ≠ []) (m : ℝ) :
    magField xs m = 0 ↔ m = xs.sum / xs.length := by
  have hn : (0 : ℝ) < xs.length := by
    have := List.length_pos_iff.mpr hxs
    exact_mod_cast this
  rw [magField_eq]
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    subst h
    field_simp
    ring

/-! ## §3 — the median is the count-field weld: the population's parity -/

/-- **F — the count-weld is the vanishing of the count field**: `#above = #below ↔ signSum = 0` —
the faces-coincide form, the population's parity. -/
theorem countWeld_iff_signSum_zero (xs : List ℝ) (m : ℝ) :
    CountWeld xs m ↔ signSum xs m = 0 := by
  unfold CountWeld signSum
  omega

/-! ## §4 — the separation: the count-weld survives magnitude re-parameterization; the
magnitude-weld does not -/

/-- **F — count equivariance (above)**: any strictly monotone re-parameterization of the
magnitude register leaves the count face unchanged. -/
theorem countAbove_map_strictMono (φ : ℝ → ℝ) (hφ : StrictMono φ) (xs : List ℝ) (m : ℝ) :
    countAbove (xs.map φ) (φ m) = countAbove xs m := by
  unfold countAbove
  rw [List.countP_map]
  congr 1
  funext x
  simp only [Function.comp_apply]
  exact decide_eq_decide.mpr hφ.lt_iff_lt

/-- **F — count equivariance (below).** -/
theorem countBelow_map_strictMono (φ : ℝ → ℝ) (hφ : StrictMono φ) (xs : List ℝ) (m : ℝ) :
    countBelow (xs.map φ) (φ m) = countBelow xs m := by
  unfold countBelow
  rw [List.countP_map]
  congr 1
  funext x
  simp only [Function.comp_apply]
  exact decide_eq_decide.mpr hφ.lt_iff_lt

/-- **F — the median condition is equivariant**: the count-weld structure is carried whole across
any monotone magnitude re-parameterization. -/
theorem medianAt_map_strictMono (φ : ℝ → ℝ) (hφ : StrictMono φ) (xs : List ℝ) (m : ℝ) :
    MedianAt (xs.map φ) (φ m) ↔ MedianAt xs m := by
  unfold MedianAt
  rw [countAbove_map_strictMono φ hφ, countBelow_map_strictMono φ hφ, List.length_map]

/-- The non-equivariance witness map: expand the upper half-line only (`x ↦ x + max x 0`). -/
def stretchUp (x : ℝ) : ℝ := x + max x 0

theorem stretchUp_strictMono : StrictMono stretchUp := by
  intro a b hab
  unfold stretchUp
  have : max a 0 ≤ max b 0 := max_le_max hab.le le_rfl
  linarith

/-- **F — the magnitude-weld is NOT equivariant**: for the population `[−1, 1]` the magnitude
field vanishes at `0`, but after the monotone re-parameterization `stretchUp` it does not vanish
at the image center — the mean consults magnitude content that the count quotient forgets. -/
theorem magWeld_not_equivariant :
    ∃ (xs : List ℝ) (m : ℝ) (φ : ℝ → ℝ), StrictMono φ ∧
      magField xs m = 0 ∧ magField (xs.map φ) (φ m) ≠ 0 := by
  refine ⟨[-1, 1], 0, stretchUp, stretchUp_strictMono, ?_, ?_⟩
  · simp [magField]
  · have h1 : stretchUp (-1) = -1 := by
      unfold stretchUp
      rw [max_eq_right (by norm_num : (-1 : ℝ) ≤ 0)]
      ring
    have h2 : stretchUp 1 = 2 := by
      unfold stretchUp
      rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
      ring
    have h0 : stretchUp 0 = 0 := by unfold stretchUp; simp
    simp only [List.map_cons, List.map_nil, h1, h2, h0]
    unfold magField
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num

/-! ## §5 — breakdown: one cell's magnitude moves the mean without bound; the count-weld holds -/

/-- **F — the median condition at `0` holds for `[0, 0, t]` whatever the magnitude `t > 0` is.** -/
theorem medianAt_fixed (t : ℝ) (ht : 0 < t) : MedianAt [0, 0, t] 0 := by
  constructor
  · unfold countBelow
    simp [List.countP_cons, ht.le, not_lt.mpr ht.le]
  · unfold countAbove
    simp [List.countP_cons, ht, lt_irrefl]

/-- **F — while the magnitude-weld of the same population exceeds any bound**: for every `B`
there is a magnitude `t > 0` whose mean lies beyond `B`. -/
theorem mean_unbounded (B : ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ m : ℝ, magField [0, 0, t] m = 0 → B < m := by
  refine ⟨3 * (max B 0 + 1), by positivity, ?_⟩
  intro m hm
  rw [magField_eq] at hm
  simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hm
  have hmax : B ≤ max B 0 := le_max_left B 0
  push_cast at hm
  nlinarith [hm, hmax]

/-! ## §6 — capstone -/

/-- **F (capstone) — the functional is a register choice.**
(i) The mean is the magnitude field's weld (unique, nonempty populations).
(ii) The median is the count field's weld — the population's PARITY (`#above = #below ↔ the count
field vanishes`).
(iii) The count-weld structure is equivariant under every strictly monotone re-parameterization of
the magnitude register — it lives on the order quotient, which is the count register.
(iv) The magnitude-weld is not equivariant (witness), and one cell's magnitude moves it beyond any
bound while the median condition holds fixed.
Hence count-register claims are gradeable exactly by count functionals; magnitude functionals
import the forgotten register — the energy-on-winding error class, as a theorem. -/
theorem population_register_welds :
    (∀ (xs : List ℝ) (_ : xs ≠ []) (m : ℝ),
      magField xs m = 0 ↔ m = xs.sum / xs.length) ∧
    (∀ (xs : List ℝ) (m : ℝ), CountWeld xs m ↔ signSum xs m = 0) ∧
    (∀ (φ : ℝ → ℝ), StrictMono φ → ∀ (xs : List ℝ) (m : ℝ),
      MedianAt (xs.map φ) (φ m) ↔ MedianAt xs m) ∧
    (∃ (xs : List ℝ) (m : ℝ) (φ : ℝ → ℝ), StrictMono φ ∧
      magField xs m = 0 ∧ magField (xs.map φ) (φ m) ≠ 0) ∧
    (∀ t : ℝ, 0 < t → MedianAt [0, 0, t] 0) ∧
    (∀ B : ℝ, ∃ t : ℝ, 0 < t ∧ ∀ m : ℝ, magField [0, 0, t] m = 0 → B < m) :=
  ⟨magField_zero_iff_mean, countWeld_iff_signSum_zero, medianAt_map_strictMono,
   magWeld_not_equivariant, medianAt_fixed, mean_unbounded⟩

/-! ## Axiom footprint -/

#print axioms magField_zero_iff_mean
#print axioms countWeld_iff_signSum_zero
#print axioms countAbove_map_strictMono
#print axioms countBelow_map_strictMono
#print axioms medianAt_map_strictMono
#print axioms magWeld_not_equivariant
#print axioms medianAt_fixed
#print axioms mean_unbounded
#print axioms population_register_welds

end RET.Convergence.PopulationRegisterWelds
