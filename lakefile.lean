import Lake
open Lake DSL

package «RET» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "25a4a334cf5211f694a9d798ed78d2c696f3661f"

@[default_target]
lean_lib «RET» where
  -- Build the entire RET/ tree (not just RET.lean's import closure) so no module can
  -- silently drift out of `lake build` / CI coverage.
  globs := #[.andSubmodules `RET]
