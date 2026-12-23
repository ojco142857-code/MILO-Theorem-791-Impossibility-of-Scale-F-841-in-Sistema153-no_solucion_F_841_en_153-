import Lake
open Lake DSL

package «Teorema791F841En153» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema791F841En153» where
  roots := #[`Teorema791F841En153, `Teorema791F841En153Verificado]
