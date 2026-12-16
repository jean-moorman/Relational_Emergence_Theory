/-
Copyright (c) 2026 RET program. GPL-3.0.

# ComplementOfOneIsPreconnected — `ℂ ∖ {1}` is preconnected

Stated in its own module, importing Mathlib alone, so that the `ℝ`-module structure on `ℂ` is
Mathlib's canonical one when `Module.rank ℝ ℂ` is computed.

0-sorry, standard trio, no `native_decide`.
-/

import Mathlib

namespace RET.Convergence.ComplementOfOneIsPreconnected

/-- **F — `ℂ ∖ {1}` is preconnected.** A real vector space of dimension `> 1` minus a point is
connected, and `ℂ` has real dimension `2`. -/
theorem compl_one_isPreconnected : IsPreconnected ({1}ᶜ : Set ℂ) := by
  have h : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  exact (isConnected_compl_singleton_of_one_lt_rank h (1 : ℂ)).isPreconnected

#print axioms compl_one_isPreconnected

end RET.Convergence.ComplementOfOneIsPreconnected
