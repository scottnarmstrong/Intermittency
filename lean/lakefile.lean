import Lake
open Lake DSL

/-! The Lean 4 formalization of *Anomalous scaling of structure functions in self-similar random
incompressible flows* and of its five companion papers. `AZCondensed` is the formalization of the main
paper and of its proof. `AnomalousScaling` is the formalization of the long version of the main paper,
on which four of the companion papers build. Each companion paper has its own library.
`SpontaneousStochasticity` is the part of the formalization of *Spontaneous stochasticity and anomalous
dissipation in self-similar random incompressible flows* on which these four build. Every
dependency is pinned to an exact commit. -/

package «intermittency» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩,
    ⟨`warn.classDefReducibility, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "065356127b1dc0016f66b7283ce0ce2c4055aa55"

require «CoarseGraining» from git
  "https://github.com/scottnarmstrong/CoarseGraining" @ "310d1a6bab3ba2d398cdaffec32f3c9d4b5a24be"

require «MarkovProcess» from git
  "https://github.com/scottnarmstrong/MarkovProcess.git" @ "666cda029098a1106914fc9fa7abd1727573284a"

require «superdiffusion_formalization» from git
  "https://github.com/scottnarmstrong/Superdiffusion.git" @ "880be9a90376a8fcf233b71d2716d55be46e9b5f"

require «elliptic_regularity» from git
  "https://github.com/scottnarmstrong/EllipticRegularityLean.git" @ "1e29da02bcc6e3c2359a5b8e0559e76d02ec4002"

@[default_target]
lean_lib «AZCondensed» where
  globs := #[.andSubmodules `AZCondensed]

@[default_target]
lean_lib «AnomalousScaling» where
  globs := #[.andSubmodules `AnomalousScaling]

@[default_target]
lean_lib «MatrixChaos» where
  globs := #[.andSubmodules `MatrixChaos]

lean_lib «SpontaneousStochasticity» where
  globs := #[.submodules `SpontaneousStochasticity]

@[default_target]
lean_lib «IntermittentField» where
  globs := #[.andSubmodules `IntermittentField]

@[default_target]
lean_lib «LagrangianIntermittency» where
  globs := #[.andSubmodules `LagrangianIntermittency]

@[default_target]
lean_lib «QuenchedIntermittency» where
  globs := #[.andSubmodules `QuenchedIntermittency]

@[default_target]
lean_lib «ScalarMultifractal» where
  globs := #[.andSubmodules `ScalarMultifractal]

lean_lib «MatrixChaosChallenges» where
  globs := #[.submodules `MatrixChaosChallenges]

lean_lib «QuenchedIntermittencyChallenges» where
  globs := #[.submodules `QuenchedIntermittencyChallenges]
