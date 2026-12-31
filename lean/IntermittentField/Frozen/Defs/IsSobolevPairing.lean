module

public import Mathlib.Analysis.Distribution.TestFunction
public import SpontaneousStochasticity.Frozen.Defs.HasSobolevNormLE

/-! # `IsSobolevPairing`

Source: *The intermittent field*, `sections/07-inviscid.tex:184, sections/07-inviscid.tex:195`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Matrix
open scoped ENNReal NNReal Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `c` is the `H^{−s}`–`H^s` pairing `⟨L, g⟩` of the distribution `L` with the matrix field `g`
(07:184, 07:195): some sequence of matrix test functions converges to `g` in `H^s`
(componentwise, SS's `HasSobolevNormLE`), and `L φ_n → c` along every such sequence. -/
@[expose] def IsSobolevPairing (s : ℝ)
    (L : (Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → Mat d) (c : ℝ) : Prop :=
  (∃ φ : ℕ → Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i k, SpontaneousStochasticity.HasSobolevNormLE s
      (fun y : Vec d ↦ φ n i k (WithLp.toLp 2 y) - g (WithLp.toLp 2 y) i k) ε) ∧
  ∀ φ : ℕ → Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i k, SpontaneousStochasticity.HasSobolevNormLE s
      (fun y : Vec d ↦ φ n i k (WithLp.toLp 2 y) - g (WithLp.toLp 2 y) i k) ε) →
    Tendsto (fun n ↦ L (φ n)) atTop (𝓝 c)

end

end IntermittentField
