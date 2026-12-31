module

public import MatrixChaos.Composition.NvJacobian.Version
public import MatrixChaos.Frozen.Defs.TendstoInL2
import MatrixChaos.Common.Euler.L2.Limit
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Dyadic Euler products of the transposed Jacobian converge in `L²`

The Euler products at the dyadic partition points of a modification agree almost surely with those
of the original process, so the `L²` limits of `IsEulerDriver.exists_limit_dyadic` transfer
(`sections/01-statements.tex:296`).
-/

public section

open MeasureTheory Filter Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Euler products over a fixed grid only see the driver at countably many times. -/
theorem eulerProduct_ae_congr {F F' : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (h : ∀ t, F t =ᵐ[P] F' t) (β : ℝ) (T : ℝ≥0) (N : ℕ) :
    eulerProduct F β T N =ᵐ[P] eulerProduct F' β T N := by
  filter_upwards [ae_all_iff.2 fun j : ℕ => h ((j : ℝ≥0) * T / N)] with ω hω
  unfold eulerProduct
  congr 1
  refine List.map_congr_left fun j _ => ?_
  have h1 := hω (j + 1)
  have h2 := hω j
  simp only [meshIncrement, Nat.cast_add, Nat.cast_one] at h1 ⊢
  rw [h1, h2]

variable {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The dyadic Euler products of `β (D W_·(x))ᵗ` on `[0, u]` converge in `L²(P)`. -/
theorem IsCompNoise.exists_tendstoInL2_eulerProduct_nvJac (hW : IsCompNoise P W Q)
    (hQ : IsIsotropicDivFreeCov Q) (β : ℝ) (u : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ N : Ω → Matrix (Fin d) (Fin d) ℝ,
      TendstoInL2 P (fun n : ℕ => eulerProduct (nvJac W x) β u (2 ^ n)) atTop N := by
  have := hW.gaussian.isProbabilityMeasure
  obtain ⟨G, C₀, hae, hG⟩ := hW.exists_isEulerDriver_nvJac hQ β x u
  obtain ⟨L, hL⟩ := hG.exists_limit_dyadic
  refine ⟨L, hL.1, fun i j => (hL.2 i j).congr fun n => eLpNorm_congr_ae ?_⟩
  have hfun : eulerProduct (fun t => β • nvJac W x t) 1 u (2 ^ n) =
      eulerProduct (nvJac W x) β u (2 ^ n) := by
    funext ω
    simp only [eulerProduct, meshIncrement, Pi.smul_apply, one_smul, smul_sub]
  have h1 := eulerProduct_ae_congr hae 1 u (2 ^ n)
  rw [hfun] at h1
  filter_upwards [h1] with ω h
  simp only [h]

end MatrixChaos
