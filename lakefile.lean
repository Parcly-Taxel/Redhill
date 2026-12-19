import Lake
open Lake DSL

package "Redhill" where
  version := v!"0.1.0"
  keywords := #["math"]
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩, -- pretty-prints `fun a ↦ b`
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`maxSynthPendingDepth, .ofNat 3⟩,
    ⟨`weak.linter.mathlibStandardSet, true⟩,
    ⟨`doc.verso, true⟩,
    ⟨`doc.verso.suggestions, false⟩,
  ]

require "leanprover-community" / "mathlib"

@[default_target]
lean_lib «Redhill» where
