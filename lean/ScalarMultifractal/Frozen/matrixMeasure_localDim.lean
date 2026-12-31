module

import ScalarMultifractal.Provider.matrixMeasure_localDim
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import MatrixChaos.Frozen.Defs.IsExactDimensional
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.traceMeasure

/-! # `matrixMeasure_localDim`

Source: *The multifractal structure*, `sections/05-dimension.tex:23-25`. -/

public section

open MeasureTheory Filter Topology Homogenization
open AnomalousScaling MatrixChaos QuenchedIntermittency
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

/-- Lemma 5.2 (directions of a matrix measure, `05-dimension.tex:23–25`). A Radon measure `𝓜` on `ℝ^d` with
values in the nonnegative symmetric matrices is given by its restrictions `A n` to the balls
`R_n = B(0, n + 1)`: finite matrix measures carried by `R_n`, positive semidefinite, and consistent
(`A m (E ∩ R_n) = A n E` for `n ≤ m`). Then `τ = tr 𝓜 = ⨆ n, tr (A n)` and `𝓜^e = ⨆ n, e·(A n)e` (increasing
suprema). There is a Borel set `G` with `τ(ℝ^d ∖ G) = 0` such that, for every unit `e`, the lower and the
upper local dimensions of `𝓜^e` and of `τ` coincide at `𝓜^e`-almost every point of `G`. Conversely, if for an
orthonormal basis `(e_i)` each `𝓜^{e_i}` is exact dimensional of dimension `D₀`, then so is `τ`, and so is
every `𝓜^e`. -/
theorem matrixMeasure_localDim (d : ℕ) (A : ℕ → VectorMeasure (Vec d) (Mat d))
    (hA : ∀ n E, MeasurableSet E → (A n E).PosSemidef)
    (hsupp : ∀ n E, MeasurableSet E →
      A n E = A n (E ∩ Metric.ball (0 : Vec d) ((n : ℝ) + 1)))
    (hcons : ∀ n m : ℕ, n ≤ m → ∀ E, MeasurableSet E →
      A m (E ∩ Metric.ball (0 : Vec d) ((n : ℝ) + 1)) = A n E) :
    let τ : Measure (Vec d) := ⨆ n, traceMeasure (A n) (hA n)
    let 𝓜 : ∀ e : Vec d, Book.Ch02.vecNorm e = 1 → Measure (Vec d) :=
      fun e _ ↦ ⨆ n, slopeEnergyMeasure e (A n)
    (∃ G : Set (Vec d), MeasurableSet G ∧ τ Gᶜ = 0 ∧
      ∀ (e : Vec d) (he : Book.Ch02.vecNorm e = 1), ∀ᵐ x ∂𝓜 e he, x ∈ G →
        lowerLocalDim (𝓜 e he) x = lowerLocalDim τ x ∧
        upperLocalDim (𝓜 e he) x = upperLocalDim τ x) ∧
    ∀ (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (D₀ : ℝ)
      (hb : ∀ i, Book.Ch02.vecNorm (WithLp.ofLp (b i)) = 1),
      (∀ i, IsExactDimensional (𝓜 (WithLp.ofLp (b i)) (hb i)) D₀) →
      IsExactDimensional τ D₀ ∧
        ∀ (e : Vec d) (he : Book.Ch02.vecNorm e = 1), IsExactDimensional (𝓜 e he) D₀ :=
  by exact ScalarMultifractal.Provider.matrixMeasure_localDim d A hA hsupp hcons

end

end ScalarMultifractal
