module

public import SpontaneousStochasticity.Viscous.Data.Freezing
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.LocalizedTailData
public import Algsuperdiff.Section5.Field.ScaleDecompositionBounds
import Algsuperdiff.Section5.Field.LocalSplitBounds
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewAlgebra

/-! # Localized split-skew data for the deterministic whole-space coefficient

Adapted from the Superdiffusion library: `Algsuperdiff/Section5/Field/LocalSplitBounds.lean`,
`Algsuperdiff/Section5/Field/LocalizedTailData.lean`
-/

public section

namespace SpontaneousStochasticity.Viscous

open Homogenization Homogenization.Book.Ch02
open DivergenceFormProcess.Decay DivergenceFormProcess.Form
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open Algsuperdiff.Section5.Field (streamLogWeight)
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {gamma : ℝ} (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
  (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v})

include hgamma

private theorem rough_symm (x : Vec d) :
    symmPart (nu.1 • (1 : Mat d) + anchoredStream_rough j x) = nu.1 • (1 : Mat d) :=
  symmPart_scalar_add_skew rfl (anchoredStream_rough_skew hgamma j x)

private theorem rough_continuous (m : ℕ) :
    ContinuousOn (anchoredStream_rough j)
      {x | Algsuperdiff.StochasticProcess.Common.Regularity.MemAxisCubeClosure
        (fun _ ↦ -((3 : ℝ) ^ m)) (2 * (3 : ℝ) ^ m) x} :=
  (anchoredStream_rough_continuous hgamma j).continuousOn

/-- Upper ellipticity on the specified exhaustion cube for molecular diffusion plus the rough leg. -/
noncomputable def viscousRoughEllipticityUpper (m : ℕ) : ℝ :=
  axisCubeEllipticUpper (fun _ => -((3 : ℝ) ^ m)) (2 * (3 : ℝ) ^ m)
    nu.2 (rough_symm hgamma j nu) (by
      simpa only [add_sub_cancel_left] using rough_continuous hgamma j m)

theorem viscous_roughEllipticity (m : ℕ) :
    IsEllipticFieldOn nu.1 (viscousRoughEllipticityUpper hgamma j nu m)
      (wholeSpaceCube d m) (fun y => nu.1 • (1 : Mat d) + anchoredStream_rough j y) := by
  unfold viscousRoughEllipticityUpper
  exact isEllipticFieldOn_axisCubeEllipticUpper
    (fun _ => -((3 : ℝ) ^ m)) (2 * (3 : ℝ) ^ m) nu.2
    (rough_symm hgamma j nu) (by
      simpa only [add_sub_cancel_left] using rough_continuous hgamma j m)

/-- The logarithmic estimate used for both the rough norm and the smooth divergence. -/
@[expose] noncomputable def viscousLocalSplitBound (x : Vec d) (r : ℝ) : ℝ :=
  viscousLocalBoundConstant hgamma j * streamLogWeight (1 + euclideanNorm x + r)

theorem viscousLocalSplitBound_nonneg (x : Vec d) (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ viscousLocalSplitBound hgamma j x r := by
  exact mul_nonneg (viscousLocalBoundConstant_pos hgamma j).le
    (Algsuperdiff.Section5.Field.streamLogWeight_pos
      (Algsuperdiff.Section5.Field.one_le_streamSplitObservationRadius (x := x) hr)).le

private theorem local_split_bound {x y : Vec d} {r : ℝ} (hr : 0 ≤ r) (hy : y ∈ euclideanBall x r) :
    matrixOperatorNorm (anchoredStream_rough j y) ≤ viscousLocalSplitBound hgamma j x r ∧
    vecNorm (skewFieldDiv (anchoredStream_smooth j) y) ≤ viscousLocalSplitBound hgamma j x r := by
  let R := 1 + euclideanNorm x + r
  have hR : 1 ≤ R := Algsuperdiff.Section5.Field.one_le_streamSplitObservationRadius (x := x) hr
  have hyR : vecNorm y < R := by
    rw [viscous_vecNorm_eq_euclideanNorm]
    exact Algsuperdiff.Section5.Field.euclideanNorm_lt_streamSplitObservationRadius_of_mem hr hy
  obtain ⟨hs, hd⟩ := viscousLocalBoundConstant_spec hgamma j hR hyR
  have hlog : 1 ≤ 1 + Real.log R := le_add_of_nonneg_right (Real.log_nonneg hR)
  have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.2 (Or.inr hlog))
    (viscousLocalBoundConstant_pos hgamma j).le
  exact ⟨hs.trans h, hd.trans h⟩

private theorem local_rough_bound (x : Vec d) (r : ℝ) (hr : 0 ≤ r)
    (y : Vec d) (hy : y ∈ euclideanBall x r) (v : Vec d) :
    vecNormSq (matVecMul (anchoredStream_rough j y) v) ≤
      viscousLocalSplitBound hgamma j x r ^ 2 * vecNormSq v :=
  (vecNormSq_matVecMul_le_matrixOperatorNorm_sq_mul_vecNormSq _ _).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (matrixOperatorNorm_nonneg _) (local_split_bound hgamma j hr hy).1 2)
      (vecNormSq_nonneg _))

private theorem local_div_bound (x : Vec d) (r : ℝ) (hr : 0 ≤ r)
    (y : Vec d) (hy : y ∈ euclideanBall x r) :
    vecNormSq (skewFieldDiv (anchoredStream_smooth j) y) ≤ viscousLocalSplitBound hgamma j x r ^ 2 := by
  rw [← vecNorm_sq_eq_vecNormSq]
  exact pow_le_pow_left₀ (vecNorm_nonneg _) (local_split_bound hgamma j hr hy).2 2

variable [NeZero d] (hd : 2 ≤ d)

/-- Localized split data for the positive-viscosity anchored coefficient. -/
@[expose] noncomputable def viscousLocalizedSplit :
    WholeSpaceLocalizedSplitData (viscousAnalyticData hgamma j nu hd) where
  ks := anchoredStream_rough j
  kl := anchoredStream_smooth j
  split := by
    intro x
    rw [viscousAnalyticData_a, viscousAnalyticData_nu, anchoredStream_eq_rough_add_smooth, add_assoc]
  ksSkew := by exact anchoredStream_rough_skew hgamma j
  klSkew := by exact anchoredStream_smooth_skew hgamma j
  klContDiff := by exact anchoredStream_smooth_contDiff_entry hgamma j
  roughEllipticityUpper := viscousRoughEllipticityUpper hgamma j nu
  roughEllipticity := by exact viscous_roughEllipticity hgamma j nu
  holderExponent := 1 / 2
  holderExponent_mem := by constructor <;> norm_num
  delta := viscousFreezingDelta d
  delta_nonneg := by exact (viscousFreezingDelta_pos d).le
  delta_le := by rfl
  freezingRadius := viscousFreezingRadius hgamma j nu
  freezingRadius_pos := by exact viscousFreezingRadius_pos hgamma j nu
  smallContrast := by exact viscous_smallContrast hgamma j nu hd
  roughBound := viscousLocalSplitBound hgamma j
  smoothDivBound := viscousLocalSplitBound hgamma j
  roughBound_nonneg := by exact viscousLocalSplitBound_nonneg hgamma j
  smoothDivBound_nonneg := by exact viscousLocalSplitBound_nonneg hgamma j
  roughBound_spec := by exact local_rough_bound hgamma j
  smoothDivBound_spec := by exact local_div_bound hgamma j

theorem viscousLocalizedSplit_ks :
    (viscousLocalizedSplit hgamma j nu hd).ks = anchoredStream_rough j := rfl

theorem viscousLocalizedSplit_kl :
    (viscousLocalizedSplit hgamma j nu hd).kl = anchoredStream_smooth j := rfl

theorem viscousLocalizedSplit_roughEllipticityUpper :
    (viscousLocalizedSplit hgamma j nu hd).roughEllipticityUpper =
      viscousRoughEllipticityUpper hgamma j nu := rfl

theorem viscousLocalizedSplit_holderExponent :
    (viscousLocalizedSplit hgamma j nu hd).holderExponent = 1 / 2 := rfl

theorem viscousLocalizedSplit_delta :
    (viscousLocalizedSplit hgamma j nu hd).delta = viscousFreezingDelta d := rfl

theorem viscousLocalizedSplit_freezingRadius (x : Vec d) :
    (viscousLocalizedSplit hgamma j nu hd).freezingRadius x =
      (viscousFreezingAmplitude hgamma j nu / (1 + euclideanNorm x)) ^ (2 / gamma) := rfl

theorem viscousLocalizedSplit_roughBound (x : Vec d) (r : ℝ) :
    (viscousLocalizedSplit hgamma j nu hd).roughBound x r =
      viscousLocalBoundConstant hgamma j * streamLogWeight (1 + euclideanNorm x + r) := rfl

theorem viscousLocalizedSplit_smoothDivBound (x : Vec d) (r : ℝ) :
    (viscousLocalizedSplit hgamma j nu hd).smoothDivBound x r =
      viscousLocalBoundConstant hgamma j * streamLogWeight (1 + euclideanNorm x + r) := rfl

end SpontaneousStochasticity.Viscous
