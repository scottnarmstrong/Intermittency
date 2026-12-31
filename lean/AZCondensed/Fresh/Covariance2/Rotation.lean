module

public import AZCondensed.Fresh.AppShell.NestedScaling
public import AZCondensed.Model.Law.Invariance
public import Homogenization.Sobolev.Foundations.EuclideanL2CZ
import AZCondensed.Fresh.AppShell.ShellTensor
import AZCondensed.Fresh.Covariance2.LimitComparison
import AZCondensed.Fresh.Covariance2.LimitEquations
import AZCondensed.Fresh.Covariance.Rotation
import AZCondensed.Model.Measurability.Rotation

/-! Rotating the weak Poisson problem for the infinite-volume unit shell. -/

public section

open MeasureTheory Homogenization Filter Set Matrix DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AZCondensed.Fresh.Covariance
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ}

private theorem covariance_rotation_inverse (R : Mat d)
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) :
    matVecMul Rᵀ (matVecMul R x) = x := by
  change Rᵀ *ᵥ (R *ᵥ x) = x
  rw [mulVec_mulVec, (mem_orthogonalGroup_iff' _ _).1 hR, one_mulVec]

private theorem covariance_rotate_weakGradient {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {u : Vec d → ℝ} {G : Vec d → Vec d}
    (hu : LocallyIntegrable u volume)
    (hG : ∀ i, LocallyIntegrable (fun x ↦ G x i) volume)
    (hw : HasWeakGradientOn univ u G) :
    HasWeakGradientOn univ (fun x ↦ u (matVecMul R x))
      (fun x ↦ matVecMul Rᵀ (G (matVecMul R x))) := by
  intro i φ hφ hc _
  change (∫ x in univ, u (matVecMul R x) * euclideanCoordDeriv i φ x) =
    -(∫ x in univ, matVecMul Rᵀ (G (matVecMul R x)) i * φ x)
  simp only [Measure.restrict_univ]
  let T (A : Mat d) : Vec d →L[ℝ] Vec d := (Matrix.mulVecLin A).toContinuousLinearMap
  have hL := covariance_rotation_inverse R hR
  have hM (x : Vec d) : matVecMul R (matVecMul Rᵀ x) = x := by
    change R *ᵥ (Rᵀ *ᵥ x) = x
    rw [mulVec_mulVec, (mem_orthogonalGroup_iff _ _).1 hR, one_mulVec]
  let e : Vec d ≃ₜ Vec d :=
    ⟨⟨matVecMul Rᵀ, matVecMul R, hM, hL⟩, (T Rᵀ).continuous, (T R).continuous⟩
  let ψ := fun y ↦ φ (matVecMul Rᵀ y)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp (T Rᵀ).contDiff
  have hψc : HasCompactSupport ψ := hc.comp_homeomorph e
  have hφψ (x : Vec d) : φ x = ψ (matVecMul R x) := congrArg φ (hL x).symm
  have hcomp (f : Vec d → ℝ) : (∫ x, f (matVecMul R x)) = ∫ y, f y := by
    simpa only [Measure.restrict_univ] using
      Model.setIntegral_comp_rotation hR (U := univ) (V := univ) (by simp) f
  have hder (x : Vec d) : euclideanCoordDeriv i φ x =
      ∑ j, R j i * euclideanCoordDeriv j ψ (matVecMul R x) := by
    have hh := ((hψ.differentiable (by simp)) (matVecMul R x)).hasFDerivAt.comp x (T R).hasFDerivAt
    change HasFDerivAt (fun y ↦ ψ (matVecMul R y)) _ x at hh
    rw [← funext hφψ] at hh
    have hT : T R (basisVec i) = ∑ j : Fin d, R j i • basisVec j := by
      funext j
      change (R *ᵥ Pi.single i 1) j = _
      simp [Finset.sum_apply, Pi.smul_apply, basisVec_apply]
    simp only [euclideanCoordDeriv, hh.fderiv, ContinuousLinearMap.comp_apply, hT, map_sum,
      map_smul, smul_eq_mul]
  have h₁ (j : Fin d) : Integrable (fun y ↦ R j i * (u y * euclideanCoordDeriv j ψ y)) :=
    (hu.integrable_smul_right_of_hasCompactSupport
      (contDiff_euclideanCoordDeriv hψ j).continuous (hasCompactSupport_euclideanCoordDeriv hψc j)).const_mul _
  have h₂ (j : Fin d) : Integrable (fun y ↦ R j i * (G y j * ψ y)) :=
    ((hG j).integrable_smul_right_of_hasCompactSupport hψ.continuous hψc).const_mul _
  calc
    _ = ∫ y, ∑ j, R j i * (u y * euclideanCoordDeriv j ψ y) := by
      calc
        _ = ∫ x, ∑ j, R j i * (u (matVecMul R x) * euclideanCoordDeriv j ψ (matVecMul R x)) := by
          apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          rw [hder, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = _ := hcomp (fun y ↦ ∑ j, R j i * (u y * euclideanCoordDeriv j ψ y))
    _ = -(∫ y, ∑ j, R j i * (G y j * ψ y)) := by
      rw [integral_finsetSum _ (fun j _ ↦ h₁ j), integral_finsetSum _ (fun j _ ↦ h₂ j),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hh := hw j ψ hψ hψc (subset_univ _)
      simp only [Measure.restrict_univ] at hh
      rw [integral_const_mul, integral_const_mul, ← mul_neg]
      exact congrArg (R j i * ·) hh
    _ = _ := by
      apply congrArg Neg.neg
      calc
        _ = ∫ x, ∑ j, R j i * (G (matVecMul R x) j * ψ (matVecMul R x)) := (hcomp (fun y ↦ ∑ j, R j i * (G y j * ψ y))).symm
        _ = _ := by
          apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          change _ = (∑ j, R j i * G (matVecMul R x) j) * φ x
          rw [hφψ x, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring

variable [NeZero d]

/-- Lemma 4.3 (rotate poisson). The rotated potential has the conjugated gradient and solves the
Poisson problem for the rotated shell. Its gradient obeys the corresponding translation law. -/
theorem one_shell_limit_rotated_poisson
    (M : ABKModel d) (γ cstar : ℝ) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M)
    (W : (ℤ → ShellField d) → Vec d → Mat d)
    (hW : ∀ᵐ ω ∂M.P.toMeasure, Continuous (W ω) ∧
      ∀ K : Set (Vec d), IsCompact K → ∀ ε > (0 : ℝ),
        ∀ᶠ n : ℕ in atTop, ∀ x : cube (0 : Vec d) (n : ℤ), x.1 ∈ K →
          dist (oneShellTensorAt 0 n (ω 0) x) (W ω x.1) < ε)
    {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (ξ : Vec d) :
    let G (ω : ℤ → ShellField d) (x : Vec d) :=
      matVecMul Rᵀ (matVecMul (W ω (matVecMul R x)) (matVecMul R ξ))
    (∀ᵐ ω ∂M.P.toMeasure, ∃ w : Vec d → ℝ,
      HasWeakGradientOn univ w (fun x ↦ matVecMul (W ω x) (matVecMul R ξ)) ∧
      HasWeakGradientOn univ (fun x ↦ w (matVecMul R x)) (G ω) ∧
      ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        (∫ x, vecDot (euclideanGradient φ x) (G ω x)) =
          -(∫ x, vecDot (euclideanGradient φ x) (matVecMul (conjShell R (ω 0) x) ξ))) ∧
    ∀ x : Vec d, ∀ᵐ ω ∂M.P.toMeasure,
      G ω x = G (ShellField.translateSequence (matVecMul R x) ω) 0 := by
  intro G
  have hp := one_shell_limit_poisson_of_inputs one_shell_tensor_weak M W hW
  constructor
  · filter_upwards [hp, hW] with ω hω hcont
    obtain ⟨w, hw₂, hwG, hwP⟩ := hω (matVecMul R ξ)
    let K (x : Vec d) := matVecMul (W ω x) (matVecMul R ξ)
    let J (x : Vec d) := matVecMul (ω 0 x) (matVecMul R ξ)
    have hK : Continuous K := hcont.1.matrix_mulVec continuous_const
    have hJ : Continuous J := (ω 0).1.1.continuous.matrix_mulVec continuous_const
    have hwloc : LocallyIntegrable w volume := locallyIntegrable_iff.2 fun S hS ↦ by
      let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hS.measure_lt_top.ne
      exact (hw₂ S hS).1.integrable (by norm_num)
    refine ⟨w, hwG, covariance_rotate_weakGradient hR hwloc
      (fun i ↦ ((continuous_apply i).comp hK).locallyIntegrable) hwG, ?_⟩
    have hpair (V : Vec d → Vec d) (hV : Continuous V) (φ : Vec d → ℝ)
        (hf : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
        Integrable (fun x ↦ vecDot (euclideanGradient φ x) (V x)) := by
      unfold vecDot
      exact integrable_finsetSum _ fun i _ ↦ by
        have h : LocallyIntegrable (fun x ↦ V x i) volume :=
          ((continuous_apply i).comp hV).locallyIntegrable
        exact h.integrable_smul_left_of_hasCompactSupport (contDiff_euclideanCoordDeriv hf i).continuous
          (hasCompactSupport_euclideanCoordDeriv hc i)
    have hzero (φ : Vec d → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
        (∫ x, vecDot (euclideanGradient φ x) (K x + J x)) = 0 := by
      simp only [vecDot_add_right]
      exact (integral_add (hpair K hK φ hf hc) (hpair J hJ φ hf hc)).trans (by rw [hwP φ hf hc, neg_add_cancel])
    intro φ hφ hc
    let J' (x : Vec d) := matVecMul (conjShell R (ω 0) x) ξ
    have he (x : Vec d) : matVecMul Rᵀ (K (matVecMul R x) + J (matVecMul R x)) = G ω x + J' x := by
      change Rᵀ *ᵥ (K (matVecMul R x) + ((ω 0) (matVecMul R x)) *ᵥ (R *ᵥ ξ)) = _
      rw [mulVec_add, mulVec_mulVec, mulVec_mulVec]
      rfl
    have hg : Continuous (G ω) :=
      continuous_const.matrix_mulVec (hK.comp (continuous_const.matrix_mulVec continuous_id))
    have hj : Continuous J' := (conjShell R (ω 0)).1.1.continuous.matrix_mulVec continuous_const
    have hh := integral_gradient_dot_rotate_eq_zero hR hzero φ hφ hc
    simp_rw [he, vecDot_add_right] at hh
    rw [integral_add (hpair (G ω) hg φ hφ hc) (hpair J' hj φ hφ hc)] at hh
    exact eq_neg_of_add_eq_zero_left hh
  · intro x
    filter_upwards [one_shell_limit_stationary_of_inputs eLpNorm_one_shell_tensor_nested_sub_le
      γ cstar M hM hRot W hW (matVecMul R x)] with ω hω
    dsimp only [G]
    rw [show matVecMul R (0 : Vec d) = 0 from Matrix.mulVec_zero _, hω]

end AZCondensed
