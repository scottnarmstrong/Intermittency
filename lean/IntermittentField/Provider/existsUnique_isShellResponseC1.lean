module

public import IntermittentField.Frozen.Defs.IsShellResponseC1
import IntermittentField.Second.C1.Basic
import IntermittentField.Frozen.IsShellResponseC1_unique

/-! Proof of `IntermittentField.existsUnique_isShellResponseC1`
(`sections/01-statements.tex:412-414, sections/10-second.tex:59-72, 88-89`). Existence is
`srone_spec` (Lemma 13.2(i)); uniqueness is `IsShellResponseC1.unique`. -/

public section

open MeasureTheory Homogenization Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

variable {d : ℕ}

theorem existsUnique_isShellResponseC1 [NeZero d] (J : Vec d → Mat d) (hJ : ContDiff ℝ 2 J)
    (e : Vec d) : ∃! g : Vec d → ℝ, IsShellResponseC1 (fun x ↦ J x *ᵥ e) g :=
  ⟨_, srone_spec hJ e, fun _ h ↦ h.unique (srone_spec hJ e)⟩

end IntermittentField.Provider
