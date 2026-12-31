module

public import MatrixChaos.Spectra.TiltAssembly.UniformMass
public import MatrixChaos.Spectra.Addresses.Subdivision
import MatrixChaos.Spectra.TiltAssembly.NearbyMass
import MatrixChaos.Spectra.TiltAssembly.Cells

/-! The limits of the finite-depth cell masses are nonnegative and additive under subdivision
(`12-spectra.tex:157, 163`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

open Addresses

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Ξ₀ : Matrix (Fin d) (Fin d) ℝ}

theorem complexTiltMass_re_nonneg (hd : 2 ≤ d) (hv0 : 0 < energyExponent d σS2 β)
    (hE' : IsSmoothContVersion hX β E') (hΞ₀ : Ξ₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (Q : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) (ω : Ω) {θ : Fin d → ℝ} (hθ : θ ∈ sumZero d) :
    0 ≤ (complexTiltMass hd hE' hΞ₀ Q n ω (fun i => (θ i : ℂ))).re := by
  rw [complexTiltMass_ofReal hd hv0 hE' hΞ₀ Q n ω hθ, Complex.ofReal_re]
  exact integral_nonneg fun x => Real.exp_nonneg _

/-- The limit masses are additive under subdivision. -/
theorem sum_children_eq_of_tendsto_complexTiltMass (hd : 2 ≤ d)
    (hE' : IsSmoothContVersion hX β E') (hΞ₀ : Ξ₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) {ω : Ω} {θ : Fin d → ℝ}
    {m : ∀ n : ℕ, TriadicIndex d n → ℝ}
    (hm : ∀ n k, Tendsto (fun j =>
      (complexTiltMass hd hE' hΞ₀ (triadicCell a hr n k) j ω (fun i => (θ i : ℂ))).re)
        atTop (𝓝 (m n k))) (n : ℕ) (k : TriadicIndex d n) :
    ∑ j, m (n + 1) (triadicChildren d n (k, j)) = m n k := by
  refine tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun j _ =>
    hm (n + 1) (triadicChildren d n (k, j))) ((hm n k).congr fun l => ?_)
  have hi := (differentiable_complexTiltMass hd hE' hΞ₀
    (triadicCell_isClosed a hr n k).measurableSet (triadicCell_isBounded a hr n k) l ω).1
      fun i => (θ i : ℂ)
  rw [← Complex.re_sum]
  exact congrArg Complex.re (setIntegral_triadicCell_eq_sum_children a hr n k hi)

end MatrixChaos.Spectra
