module

public import QuenchedIntermittency.Frozen.Defs.SkewC2

/-! # `IsRealAnalytic`

Source: *Quenched intermittency*, `sections/01-statements.tex:167`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- A map `f : 𝓑 → E` into a Banach space is real-analytic (`01-statements.tex:167`): every `b₀ ∈ 𝓑` has a
neighbourhood on which `f(b) = ∑_{k ≥ 0} P_k(b − b₀)`, where `P_k(y) = p_k(y, …, y)` is a continuous homogeneous
polynomial of degree `k` (`p_k` a continuous `k`-linear map) and the series converges absolutely in `E`. -/
@[expose] def IsRealAnalytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : SkewC2 d → E) : Prop :=
  ∀ b₀ : SkewC2 d, ∃ U ∈ 𝓝 b₀, ∃ P : FormalMultilinearSeries ℝ (SkewC2 d) E, ∀ b ∈ U,
    Summable (fun k ↦ ‖P k (fun _ ↦ b - b₀)‖) ∧ HasSum (fun k ↦ P k (fun _ ↦ b - b₀)) (f b)

end

end QuenchedIntermittency
