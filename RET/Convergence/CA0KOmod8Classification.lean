/-
  RET/Convergence/CA0KOmod8Classification.lean

  The CA-0 ↔ KO-mod-8 classification table (Layer A, grounded) + the
  α: dualizability ↔ KO-mod-4-sub-cycle identification, 0-sorry.

  Context (substrate). WS7v2 §28.2 / WS3 §S234 established that the CA-0 stratum
  set {18, 19, 22, 23} maps under mod-8 reduction to {2, 3, 6, 7} ⊂ ℤ/8, and that
  this partitions by dualizability into the KO-mod-4 sub-cycles. The
  classification-data layer (this map) is GROUNDED — finite/computable from
  AZ + Bott + Clifford periodicity — and does NOT route through the LMIL ∞-topos
  lift (that is Layer B). This module ships the Layer-A classification.

  Each stratum is `4k − r` with r ∈ {1,2} tracking dualizability and k ∈ {5,6}
  the reinforcing axis:

      18 = 4·5 − 2  (dual,     non-reinf)   18 ≡ 2 mod 8
      19 = 4·5 − 1  (non-dual, non-reinf)   19 ≡ 3 mod 8
      22 = 4·6 − 2  (dual,     reinf)       22 ≡ 6 mod 8
      23 = 4·6 − 1  (non-dual, reinf)       23 ≡ 7 mod 8

  Bott periodicity (classical, Bott 1959; cited, not re-derived — π_n(O) is not in
  Mathlib4): π_n(O) at n mod 8 = (ℤ/2, ℤ/2, 0, ℤ, 0, 0, 0, ℤ). The two ℤ residues
  are exactly n ≡ 3, 7 mod 8 — the J-image-rich locus. Hence:

      α:  dual strata {18,22} → {2,6} → π_n(O) small (NOT ℤ)
          non-dual strata {19,23} → {3,7} → π_n(O) = ℤ (J-image rich)

  i.e. dualizability ⟺ the KO-mod-4 sub-cycle. `koIsZ` encodes the Bott fact
  "π_n(O) = ℤ ⟺ n ≡ 3 or 7 mod 8".

  Honest-scope: the mod-8 map, the 4k−r decomposition, and the dualizability↔koIsZ
  correspondence are finite/decidable and shipped 0-sorry. The Bott values π_n(O)
  are imported classical content (encoded in `koIsZ`); the Layer-B ∞-functor lift
  (carrying β_{n-d} coherently to the ℤ-content) remains LMIL (not here).
-/

import Mathlib.Data.ZMod.Basic

namespace RET.Convergence.CA0KOmod8Classification

/-- A CA-0 stratum at the non-dualizable-adjacent atlas, as `(k, r)` in the
    `4k − r` form. r tracks dualizability (r = 2 dual, r = 1 non-dual);
    k tracks the reinforcing axis (k = 5 non-reinf, k = 6 reinf). -/
structure Stratum where
  k : ℕ
  r : ℕ
deriving DecidableEq, Repr

/-- The four strata: 18, 19, 22, 23. -/
def strata : List Stratum := [⟨5, 2⟩, ⟨5, 1⟩, ⟨6, 2⟩, ⟨6, 1⟩]

/-- The coupling-cardinality `4k − r`. -/
def count (s : Stratum) : ℕ := 4 * s.k - s.r

/-- Dualizable ⟺ r = 2. -/
def isDual (s : Stratum) : Bool := s.r == 2

/-- Bott: π_n(O) = ℤ ⟺ n ≡ 3 or 7 mod 8 (the J-image-rich residues). -/
def koIsZ (n : ℕ) : Bool := (n % 8 == 3) || (n % 8 == 7)

/-- The four stratum counts are 18, 19, 22, 23. -/
theorem counts_eq : strata.map count = [18, 19, 22, 23] := by decide

/-- Their mod-8 reductions are 2, 3, 6, 7. -/
theorem mod8_eq : strata.map (fun s => count s % 8) = [2, 3, 6, 7] := by decide

/-- **α: dualizability ↔ KO-mod-4 sub-cycle.** For each stratum, it is dualizable
    iff π_n(O) is NOT ℤ — i.e. dual ↔ {2,6} (small), non-dual ↔ {3,7} (ℤ). -/
theorem alpha_dualizability_ko :
    strata.all (fun s => isDual s == !koIsZ (count s)) = true := by decide

/-- The non-dual strata {19, 23} are exactly those with π_n(O) = ℤ. -/
theorem nondual_iff_koZ :
    strata.all (fun s => (!isDual s) == koIsZ (count s)) = true := by decide

end RET.Convergence.CA0KOmod8Classification
