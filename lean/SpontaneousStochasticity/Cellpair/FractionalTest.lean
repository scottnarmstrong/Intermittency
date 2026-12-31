module

public import SpontaneousStochasticity.Cellpair.GradientTest
public import SpontaneousStochasticity.Cellpair.FractionalVectorProjection

/-! # Positive Sobolev tests of the cell gradient -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization Homogenization.Book.Ch02 MeasureTheory TopologicalSpace
open scoped ENNReal

/-- Pairing with a whole-space (H^	heta) field is bounded by the Euclidean
sum of the coordinate Sobolev bounds, for any order above (a/2). -/
theorem exists_abs_integral_cellpair_gradient_fractional_le {d : ℕ} [NeZero d]
    (Q : Homogenization.TriadicCube d) {a θ : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2)
    (hθ : a / 2 < θ) (hθ' : θ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {gamma : ℝ}
      (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (k : OmegaReg d gamma)
      (ν : {v : ℝ // 0 < v}) (reverse : Bool) {K : ℝ} (_ : 1 ≤ K)
      (_ : ∀ n : ℕ, ∀ R ∈ descendantsAtDepth Q n,
        matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain R)
          (anchoredCellCoeff hgamma k (cubeDomain R) ν reverse)) ≤
          K * cubeScaleFactor R ^ (-a))
      (v : H1Function (openCubeSet Q))
      (j : CurrentWithDivergence (⟨openCubeSet Q, isOpen_openCubeSet Q⟩ : Opens (Vec d)))
      (G : Vec d → Vec d) (_ : MemLp G 2 volume) (C : Fin d → ℝ),
      (∀ i, HasSobolevNormLE θ (fun x => G x i) (C i)) →
      let Z : DoubledField d := ⟨v.grad, fun x i => j.1.1 x i⟩
      |∫ x in openCubeSet Q, vecDot (v.grad x) (G x)| ≤ B *
        (Real.sqrt K * Real.sqrt (∫ x in openCubeSet Q, doubledBlockPairingIntegrand (cubeDomain Q)
          (anchoredCellCoeff hgamma k (cubeDomain Q) ν reverse) Z Z x) +
          K * Real.sqrt (∫ x in openCubeSet Q, (j.1.2 x) ^ 2)) *
        Real.sqrt (∑ i, (C i) ^ 2) := by
  obtain ⟨B, hB, htest⟩ := exists_abs_integral_cellpair_gradient_test_le Q ha ha' hθ
  obtain ⟨A, hA, hproj⟩ := exists_cellpair_fractional_vector_projection_le d (by linarith : 0 < θ) hθ'
  refine ⟨B * A, mul_nonneg hB hA, ?_⟩
  intro gamma hgamma k ν reverse K hK hcost v j G hG C hC
  obtain ⟨hGnorm, hGres⟩ := hproj Q G hG C hC
  have h := htest hgamma k ν reverse hK hcost v j G
    (hG.mono_measure Measure.restrict_le_self) (A * Real.sqrt (∑ i, (C i) ^ 2))
    (mul_nonneg hA (Real.sqrt_nonneg _)) hGnorm hGres
  exact h.trans_eq (by ring)

end SpontaneousStochasticity.Cellpair
