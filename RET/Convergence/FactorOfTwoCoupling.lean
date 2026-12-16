/-
  RET/Convergence/FactorOfTwoCoupling.lean

  The factor-of-2 conjunction-coupling-constant — arithmetic shadow.

  Context (substrate). The non-dualizable content's two shadows — numerical
  (ζ / Bost–Connes / KU / complex) and geometric (Im J / KO / SO / real) — are
  coupled by a factor of 2. WS17 §399 computed the GL₂ conjunction-object's
  invariants and identified this factor-of-2 as the **ℝ²-flow conjunction-coupling-
  constant** (real-σ_t ⇄ complex-ρ_s realification = dim_ℝ ℂ = 2), converging
  across three independent strata: WS17 (operator-algebra), WSG-num §63
  (arithmetic), WSH §OO.4 (K-theoretic KO⇄KU realification).

  This module ships the ARITHMETIC SHADOW of that coupling, 0-sorry:

      ζ-side:   denom(B_{2k} / 2k)  = |denom of ζ(1−2k)|      (numerical / complex)
      Im J-side: denom(B_{2k} / 4k) = |Im J|_{π_{4k−1}}        (geometric / real)
      coupling:  denom(B_{2k}/4k) = 2 · denom(B_{2k}/2k)       at every k

  The "/2k vs /4k" is exactly the real-vs-complex factor (e_ℝ vs e_ℂ Adams
  e-invariant / KO vs KU); the uniform ×2 across k=1…5 is the coupling constant.

  Substrate-of-origin (cited): WS17 §399 (coupling = ℝ²-flow constant, YELLOW),
  WSG-num §63 (arithmetic factor-of-2 across k strata), WSH §OO.4 (KO⇄KU). Im(J)
  side per Adams 1966 J(X) IV; ζ-values per Euler ζ(1−2k) = −B_{2k}/2k.

  Honest-scope (binding): ships the finite arithmetic shadow of the coupling
  (0-sorry, kernel `decide`/`norm_num` — no `native_decide`). The operator-algebra ℝ²-flow
  coupling (WS17 §399) is
  candidate-derivation (YELLOW); UNIQUENESS of the coupling (vs one of several) is
  NOT established (needs WSH FPCI + WS5 extension). k ≥ 6 deferred (B_{12}
  source-disagreement flag per WSG-num §58.3).
-/

import Mathlib.NumberTheory.Bernoulli
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic
import RET.Convergence.ImJBernoulli

namespace RET.Convergence.FactorOfTwoCoupling

/-! ### ζ-side denominators: denom(B_{2k}/2k) = |denom ζ(1−2k)|, k = 1…5.

Denominators read off the kernel-checkable Bernoulli values
(`ImJBernoulli.bernoulli_{two,four,six,eight,ten}`, solved from the recurrence)
via `norm_num` — no `native_decide`. -/

theorem zetaDenom_k1 : (bernoulli 2 / 2).den = 12 := by rw [ImJBernoulli.bernoulli_two]; norm_num
theorem zetaDenom_k2 : (bernoulli 4 / 4).den = 120 := by rw [ImJBernoulli.bernoulli_four]; norm_num
theorem zetaDenom_k3 : (bernoulli 6 / 6).den = 252 := by rw [ImJBernoulli.bernoulli_six]; norm_num
theorem zetaDenom_k4 : (bernoulli 8 / 8).den = 240 := by rw [ImJBernoulli.bernoulli_eight]; norm_num
theorem zetaDenom_k5 : (bernoulli 10 / 10).den = 132 := by rw [ImJBernoulli.bernoulli_ten]; norm_num

/-! ### Im(J)-side denominators: denom(B_{2k}/4k) = |Im J|_{π_{4k−1}}, k = 1…5. -/

theorem imJDenom_k1 : (bernoulli 2 / 4).den = 24 := by rw [ImJBernoulli.bernoulli_two]; norm_num
theorem imJDenom_k2 : (bernoulli 4 / 8).den = 240 := by rw [ImJBernoulli.bernoulli_four]; norm_num
theorem imJDenom_k3 : (bernoulli 6 / 12).den = 504 := by rw [ImJBernoulli.bernoulli_six]; norm_num
theorem imJDenom_k4 : (bernoulli 8 / 16).den = 480 := by rw [ImJBernoulli.bernoulli_eight]; norm_num
theorem imJDenom_k5 : (bernoulli 10 / 20).den = 264 := by rw [ImJBernoulli.bernoulli_ten]; norm_num

/-! ### The coupling: |Im J| = 2 · denom(ζ(1−2k)) at every k (the factor-of-2). -/

theorem factorTwo_k1 : (bernoulli 2 / 4).den = 2 * (bernoulli 2 / 2).den := by
  rw [ImJBernoulli.bernoulli_two]; norm_num
theorem factorTwo_k2 : (bernoulli 4 / 8).den = 2 * (bernoulli 4 / 4).den := by
  rw [ImJBernoulli.bernoulli_four]; norm_num
theorem factorTwo_k3 : (bernoulli 6 / 12).den = 2 * (bernoulli 6 / 6).den := by
  rw [ImJBernoulli.bernoulli_six]; norm_num
theorem factorTwo_k4 : (bernoulli 8 / 16).den = 2 * (bernoulli 8 / 8).den := by
  rw [ImJBernoulli.bernoulli_eight]; norm_num
theorem factorTwo_k5 : (bernoulli 10 / 20).den = 2 * (bernoulli 10 / 10).den := by
  rw [ImJBernoulli.bernoulli_ten]; norm_num

/-- The two denominator quintuples, packaged. ζ-side (complex/numerical) vs
    Im J-side (real/geometric). -/
def zetaDenomQuintuple : ℕ × ℕ × ℕ × ℕ × ℕ :=
  ((bernoulli 2 / 2).den, (bernoulli 4 / 4).den, (bernoulli 6 / 6).den,
   (bernoulli 8 / 8).den, (bernoulli 10 / 10).den)

def imJDenomQuintuple : ℕ × ℕ × ℕ × ℕ × ℕ :=
  ((bernoulli 2 / 4).den, (bernoulli 4 / 8).den, (bernoulli 6 / 12).den,
   (bernoulli 8 / 16).den, (bernoulli 10 / 20).den)

theorem zetaDenomQuintuple_eq : zetaDenomQuintuple = (12, 120, 252, 240, 132) := by
  unfold zetaDenomQuintuple
  rw [zetaDenom_k1, zetaDenom_k2, zetaDenom_k3, zetaDenom_k4, zetaDenom_k5]

theorem imJDenomQuintuple_eq : imJDenomQuintuple = (24, 240, 504, 480, 264) := by
  unfold imJDenomQuintuple
  rw [imJDenom_k1, imJDenom_k2, imJDenom_k3, imJDenom_k4, imJDenom_k5]

end RET.Convergence.FactorOfTwoCoupling
