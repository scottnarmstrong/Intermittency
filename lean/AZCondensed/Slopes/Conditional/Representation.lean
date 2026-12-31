module

public import AZCondensed.Frozen.Defs.twoLevelSigmaLin
public import AZCondensed.Slopes.Matrix.AffineWeight
import AZCondensed.Prelim.AffineFit.Weighted
import Algsuperdiff.Section5.Support.CubeCarrier
import Homogenization.Sobolev.H1.Algebra.H1Function

/-! # Weighted-gradient representation of the linear slope -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section5.Support
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Slopes

variable {d : ℕ}

private theorem zeroTrace_H1_restricted [NeZero d] {U V : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (hV : IsOpen V) (hVU : V ⊆ U)
    (w : ZeroTraceSobolev U) :
    ∃ f : H1Function V,
      f.toFun =ᵐ[volume.restrict V] (w.toL2 : Vec d → ℝ) ∧
      f.grad =ᵐ[volume.restrict V] hilbertVectorL2ToVectorL2 w.gradient := by
  obtain ⟨u, hu₁, hu₂⟩ := ZeroTraceSobolev.exists_h10Function hU w
  refine ⟨u.toH1Function.restrict hV hVU, ?_, ?_⟩
  · exact ae_restrict_of_ae_restrict_of_subset hVU
      (hu₁ ▸ u.toH1Function.coeFn_toScalarL2.symm)
  · have hg : u.toH1Function.grad =ᵐ[volume.restrict U]
        hilbertVectorL2ToVectorL2 w.gradient := by
      rw [← hu₂]
      filter_upwards [coeFn_hilbertVectorL2ToVectorL2 u.toH1Function.gradToHilbertVectorL2,
        u.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hy
      rw [hx, hy]
      rfl
    exact ae_restrict_of_ae_restrict_of_subset hVU hg

/-- The weighted-gradient identity used in the proof of Proposition 8.2, before the finite shell
expansion. -/
theorem twoLevelSigmaLin_eq_affineFitAverage (M : ABKModel d) (m L₁ c : ℤ)
    (z z' : Vec d) (hW : cube z L₁ ⊆ cube (0 : Vec d) m) (hV : cube z' c ⊆ cube z L₁)
    (ω : ℤ → ShellField d) :
    twoLevelSigmaLin M m L₁ c z z' ω =
      affineFitAverage z' c (fun x ↦ freshTensor M 0 m (m - c).toNat ω x -
        freshTensor M z L₁ (L₁ - c).toNat ω x -
        volumeAverageMat (cube z (L₁ - 2)) (freshTensor M 0 m (m - L₁).toNat ω)) := by
  have := neZero_of_model M
  have hUdom : IsOpenBoundedConvexDomain (cube (0 : Vec d) m) :=
    isOpenBoundedConvexDomain_cubeSetAt 0 m
  have hWdom : IsOpenBoundedConvexDomain (cube z L₁) :=
    isOpenBoundedConvexDomain_cubeSetAt z L₁
  have hVdom : IsOpenBoundedConvexDomain (cube z' c) :=
    isOpenBoundedConvexDomain_cubeSetAt z' c
  ext i j
  let ξ : Vec d := Pi.single j 1
  let B := volumeAverageMat (cube z (L₁ - 2)) (freshTensor M 0 m (m - L₁).toNat ω)
  let A := freshPairMatrix M 0 z m L₁ ω
  let η := matVecMul A ξ - ξ
  have hη : η i = B i j := by
    change matVecMul (1 + B) (Pi.single j 1) i - (Pi.single j (1 : ℝ) : Vec d) i = _
    rw [show matVecMul (1 + B) (Pi.single j 1) =
      fun k ↦ (1 + B) k j by exact Matrix.mulVec_single_one _ _]
    simp [Matrix.add_apply, Matrix.one_apply, Pi.single_apply]
  obtain ⟨u, hu, hug⟩ := zeroTrace_H1_restricted hUdom hVdom.isOpen (hV.trans hW)
    (freshSolutionZeroTrace M 0 m (m - c).toNat ω ξ)
  obtain ⟨v, hv, hvg⟩ := zeroTrace_H1_restricted hWdom hVdom.isOpen hV
    (freshSolutionZeroTrace M z L₁ (L₁ - c).toNat ω ξ)
  have : IsFiniteMeasure (volumeMeasureOn (cube z' c)) :=
    hVdom.isSobolevRegularDomain.isFiniteMeasure_restrict_volume
  let L := H1Function.affineOnIsSobolevRegularDomain hVdom.isSobolevRegularDomain η
  let f := u - v - L
  have hf : f.toFun =ᵐ[volume.restrict (cube z' c)]
      twoLevelFreshDifference M m L₁ c z ω ξ := by
    filter_upwards [hu, hv] with x hx hy
    simp only [f, H1Function.sub_toFun]
    rw [hx, hy, H1Function.affineOnIsSobolevRegularDomain_apply]
    unfold twoLevelFreshDifference freshSolutionFun
    change _ = vecDot ξ x + _ - (vecDot ξ x + _) - vecDot η x
    unfold vecDot
    ring
  have hg : ∀ᵐ x ∂volume.restrict (cube z' c),
      f.grad x i = freshTensor M 0 m (m - c).toNat ω x i j -
        freshTensor M z L₁ (L₁ - c).toNat ω x i j - B i j := by
    filter_upwards [hug, hvg] with x hx hy
    simp only [f, H1Function.sub_grad]
    change u.grad x i - v.grad x i - L.grad x i = _
    rw [hx, hy, H1Function.affineOnIsSobolevRegularDomain_grad, hη]
    rfl
  change affineSlope z' c (twoLevelFreshDifference M m L₁ c z ω ξ) i =
    volumeAverage (cube z' c) (fun x ↦ affineFitWeight z' c i x *
      (freshTensor M 0 m (m - c).toNat ω x i j -
        freshTensor M z L₁ (L₁ - c).toNat ω x i j - B i j))
  -- Use the two representations of the affine slope, respecting the representatives.
  have hw := Prelim.affineMinimizerPair_cube_weighted_grad z' c f i
  have h₁ : affineSlope z' c (twoLevelFreshDifference M m L₁ c z ω ξ) i =
      12 * (3 : ℝ) ^ (-2 * c) * volumeAverage (cube z' c) (fun x ↦ (x i - z' i) * f x) := by
    simp only [affineSlope, volumeAverageVec, volumeAverage, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    apply congrArg ((12 * (3 : ℝ) ^ (-2 * c)) * ·)
    apply congrArg ((volume (cube z' c)).toReal⁻¹ * ·)
    exact integral_congr_ae (hf.mono fun x hx ↦
      (mul_comm _ _).trans (congrArg ((x i - z' i) * ·) hx.symm))
  rw [h₁, hw.1.symm, hw.2]
  unfold volumeAverage
  congr 1
  exact integral_congr_ae (hg.mono fun x hx ↦ congrArg (affineFitWeight z' c i x * ·) hx)

end AZCondensed.Slopes
