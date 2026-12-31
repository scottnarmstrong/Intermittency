module

public import AZCondensed.Defs.Interface.ShellTensor
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Model.Law.Invariance
import AZCondensed.Fresh.Covariance2.Rotation
import AZCondensed.Fresh.Covariance2.LimitComparison
import AZCondensed.Fresh.Covariance2.LimitCentring
import AZCondensed.Fresh.Covariance2.LimitEquations
import AZCondensed.Fresh.Covariance.Rotation
import AZCondensed.Fresh.Covariance.ShellSigma
import AZCondensed.Fresh.Covariance.Trace
import AZCondensed.Fresh.StationaryGradient.WeakHarmonic
import AZCondensed.Fresh.Sums2.Harmonic
import AZCondensed.Fresh.AppShell.ShellTensor
import AZCondensed.Fresh.AppShell.NestedScaling
import AZCondensed.Fresh.AppShell.ValueMoments
import AZCondensed.Fresh.AppShell.Centring
import Mathlib.Algebra.Algebra.Bilinear

/-! Rotational covariance of the continuous infinite-volume unit shell. -/

public section

open MeasureTheory Homogenization Book.Ch02 Filter Set Matrix
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AZCondensed.Fresh.Covariance
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ} [NeZero d]

/-- Equation (4.26). Conjugating the origin value gives its value in the rotated environment almost
surely. Its law is invariant under the conjugation. -/
theorem one_shell_limit_rotation_law
    (M : ABKModel d) (γ cstar : ℝ) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M)
    (W : (ℤ → ShellField d) → Vec d → Mat d)
    (hW : ∀ᵐ ω ∂M.P.toMeasure, Continuous (W ω) ∧
      ∀ K : Set (Vec d), IsCompact K → ∀ ε > (0 : ℝ),
        ∀ᶠ n : ℕ in atTop, ∀ x : cube (0 : Vec d) (n : ℤ), x.1 ∈ K →
          dist (oneShellTensorAt 0 n (ω 0) x) (W ω x.1) < ε)
    (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    (fun ω ↦ R.1ᵀ * W ω 0 * R.1) =ᵐ[M.P.toMeasure] (fun ω ↦ W (rotateEnvironment R.1 ω) 0) ∧
    Measure.map (fun ω ↦ R.1ᵀ * W ω 0 * R.1) M.P.toMeasure =
      Measure.map (fun ω ↦ W ω 0) M.P.toMeasure := by
  let μ := M.P.toMeasure
  let A (B : Mat d) := R.1ᵀ * B * R.1
  let ρ := rotateEnvironment R.1ᵀ
  let σ := rotateEnvironment R.1
  have hRt : R.1ᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' _ _).1 R.2
  have hρ : MeasurePreserving ρ μ μ := (shellLaw_invariant M hRot 0 R.1ᵀ hRt).2.1
  have hσ : MeasurePreserving σ μ μ := (shellLaw_invariant M hRot 0 R.1 R.2).2.1
  have hτ (x : Vec d) : MeasurePreserving (ShellField.translateSequence x) μ μ :=
    (shellLaw_invariant M hRot x R.1 R.2).1
  have hInv (x : Vec d) : matVecMul R.1ᵀ (matVecMul R.1 x) = x := by
    change R.1ᵀ *ᵥ (R.1 *ᵥ x) = x
    rw [mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' _ _).1 R.2, one_mulVec]
  have hcancel (ω : ℤ → ShellField d) : ρ (σ ω) = ω := by
    funext k
    apply ShellField.ext
    intro x
    have h := (Matrix.mem_orthogonalGroup_iff _ _).1 R.2
    have hx : matVecMul R.1 (matVecMul R.1ᵀ x) = x := by
      change R.1 *ᵥ (R.1ᵀ *ᵥ x) = x
      rw [mulVec_mulVec, h, one_mulVec]
    change conjShell R.1ᵀ (conjShell R.1 (ω k)) x = _
    simp only [conjShell_apply, matTranspose, transpose_transpose, hx]
    calc
      _ = (R.1 * R.1ᵀ) * ω k x * (R.1 * R.1ᵀ) := by simp only [mul_assoc]
      _ = _ := by rw [h, one_mul, mul_one]
  have hcomm (x : Vec d) (ω : ℤ → ShellField d) :
      ρ (ShellField.translateSequence x ω) =
        ShellField.translateSequence (matVecMul R.1 x) (ρ ω) := by
    funext k
    have h := conjShell_translate R.1ᵀ (matVecMul R.1 x) (ω k)
    rw [hInv] at h
    exact h
  obtain ⟨h₂, h₀, F, hF, hFae⟩ :=
    one_shell_limit_centered_measurable_of_inputs eLpNorm_one_shell_tensor_nested_sub_le
      eLpNorm_one_shell_tensor_le one_shell_tensor_at_centered_measurable γ cstar M hM hRot W hW 0
  have hp := one_shell_limit_poisson_of_inputs one_shell_tensor_weak M W hW
  have hs := one_shell_limit_stationary_of_inputs eLpNorm_one_shell_tensor_nested_sub_le
    γ cstar M hM hRot W hW
  have H (i l : Fin d) : ∀ᵐ ω ∂μ, A (W (ρ ω) 0) i l = W ω 0 i l := by
    let L : Mat d →L[ℝ] ℝ := ((Matrix.entryLinearMap ℝ ℝ i l).comp
      ((LinearMap.mulRight ℝ R.1).comp (LinearMap.mulLeft ℝ R.1ᵀ))).toContinuousLinearMap
    let E : Mat d →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i l).toContinuousLinearMap
    let f (j : ShellField d) := L (F (conjShell R.1ᵀ j)) - E (F j)
    have hF₂ := h₂.ae_eq hFae
    have hF₀ := (integral_congr_ae hFae).symm.trans h₀
    have hL₂' := L.comp_memLp' hF₂
    have hL₂ : MemLp (fun ω : ℤ → ShellField d ↦ L (F (ρ ω 0))) 2 μ :=
      hL₂'.comp_measurePreserving hρ
    have hE₂ : MemLp (fun ω : ℤ → ShellField d ↦ E (F (ω 0))) 2 μ := E.comp_memLp' hF₂
    have hf : MemLp (fun ω : ℤ → ShellField d ↦ f (ω 0)) 2 μ := hL₂.sub hE₂
    have hM₀ : (∫ ω : ℤ → ShellField d, L (F (ρ ω 0)) ∂μ) = 0 := by
      have hh := integral_map hρ.measurable.aemeasurable (show
        AEStronglyMeasurable (fun ω : ℤ → ShellField d ↦ L (F (ω 0))) (Measure.map ρ μ) by
          rw [hρ.map_eq]
          exact hL₂'.aestronglyMeasurable)
      rw [hρ.map_eq] at hh
      exact hh.symm.trans ((L.integral_comp_comm (hF₂.integrable (by norm_num))).trans
        ((congrArg L hF₀).trans (map_zero L)))
    have hN₀ : (∫ ω : ℤ → ShellField d, E (F (ω 0)) ∂μ) = 0 :=
      (E.integral_comp_comm (hF₂.integrable (by norm_num))).trans
        ((congrArg E hF₀).trans (map_zero E))
    have hf₀ : (∫ ω : ℤ → ShellField d, f (ω 0) ∂μ) = 0 :=
      (integral_sub (hL₂.integrable (by norm_num)) (hE₂.integrable (by norm_num))).trans
        (by rw [hM₀, hN₀, sub_zero])
    have hfm : Measurable f :=
      (L.continuous.measurable.comp (hF.comp (continuous_conjShell R.1ᵀ).measurable)).sub
        (E.continuous.measurable.comp hF)
    let J (x : Vec d) (ω : ℤ → ShellField d) := A (W (ρ ω) (matVecMul R.1 x)) i l - W ω x i l
    have hJ (x : Vec d) : J x =ᵐ[μ] fun ω ↦ f (ShellField.translateSequence x ω 0) := by
      filter_upwards [hρ.quasiMeasurePreserving.ae (hs (matVecMul R.1 x)), hs x,
        (hτ x).quasiMeasurePreserving.ae hFae, (hρ.comp (hτ x)).quasiMeasurePreserving.ae hFae]
        with ω h₁ h₂ h₃ h₄
      change W (ρ (ShellField.translateSequence x ω)) 0 =
        F (ρ (ShellField.translateSequence x ω) 0) at h₄
      change A (W (ρ ω) (matVecMul R.1 x)) i l - W ω x i l = _
      rw [h₁, h₂, h₃, ← hcomm, h₄]
      rfl
    let ξ : Vec d := Pi.single l 1
    have hrot := (one_shell_limit_rotated_poisson M γ cstar hM hRot W hW R.2 ξ).1
    have hJh : ∀ᵐ ω ∂μ, ContDiff ℝ (2 : ℕ) (fun x ↦ J x ω) ∧
        ∀ x, euclideanCoordLaplacian (fun y ↦ J y ω) x = 0 := by
      filter_upwards [hρ.quasiMeasurePreserving.ae hrot, hp,
        hρ.quasiMeasurePreserving.ae hW, hW] with ω hω hω' hc hc'
      obtain ⟨w, _, hw, hwdiv⟩ := hω
      obtain ⟨v, _, hv, hvdiv⟩ := hω' ξ
      let G (x : Vec d) := matVecMul R.1ᵀ (matVecMul (W (ρ ω) (matVecMul R.1 x)) (matVecMul R.1 ξ))
      let K (x : Vec d) := matVecMul (W ω x) ξ
      have hG : Continuous G := continuous_const.matrix_mulVec
        ((hc.1.comp (continuous_const.matrix_mulVec continuous_id)).matrix_mulVec continuous_const)
      have hK : Continuous K := hc'.1.matrix_mulVec continuous_const
      have hconj : conjShell R.1 (ρ ω 0) = ω 0 := by
        apply ShellField.ext
        intro x
        have hR' := (Matrix.mem_orthogonalGroup_iff' _ _).1 R.2
        change conjShell R.1 (conjShell R.1ᵀ (ω 0)) x = (ω 0) x
        simp only [conjShell_apply, matTranspose, transpose_transpose, hInv]
        calc
          _ = (R.1ᵀ * R.1) * ω 0 x * (R.1ᵀ * R.1) := by simp only [mul_assoc]
          _ = _ := by rw [hR', one_mul, mul_one]
      have hdiv φ hφ hφc := by
        have hh := hwdiv φ hφ hφc
        rw [hconj] at hh
        exact hh.trans (hvdiv φ hφ hφc).symm
      have hhh := weakGradient_sub_isWeaklyHarmonic
        (fun j ↦ ((continuous_apply j).comp hG).locallyIntegrable)
        (fun j ↦ ((continuous_apply j).comp hK).locallyIntegrable) hw hv hdiv i
      have he : (fun x ↦ J x ω) = (fun x ↦ G x i - K x i) := by
        funext x
        let T : Mat d := W (ρ ω) (matVecMul R.1 x)
        let U : Mat d := W ω x
        change (R.1ᵀ * T * R.1) i l - U i l =
          (R.1ᵀ *ᵥ (T *ᵥ (R.1 *ᵥ Pi.single l 1))) i - (U *ᵥ Pi.single l 1) i
        rw [mulVec_mulVec, mulVec_mulVec]
        simp only [Matrix.mulVec_single_one, Matrix.col_apply]
      rw [he]
      have h := contDiff_and_laplacian_eq_zero_of_continuous_weaklyHarmonic
        (((continuous_apply i).comp hG).sub ((continuous_apply i).comp hK)) hhh
      exact ⟨h.1.of_le (by simp), h.2⟩
    have hfzero := AZCondensed.Fresh.Sums2.ae_eq_zero_of_harmonic_translate M hM.2.2 f hf
      (hfm.comp (measurable_zeroShell_pointSigma d)).aestronglyMeasurable hf₀ ⟨J, hJ, hJh⟩
    filter_upwards [hfzero, hFae, hρ.quasiMeasurePreserving.ae hFae] with ω hzero hω hω'
    rw [hω, hω']
    exact sub_eq_zero.mp hzero
  have he' : (fun ω ↦ A (W (ρ ω) 0)) =ᵐ[μ] (fun ω ↦ W ω 0) := by
    filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 (H i)] with ω hω
    exact Matrix.ext hω
  have he : (fun ω ↦ A (W ω 0)) =ᵐ[μ] (fun ω ↦ W (σ ω) 0) := by
    filter_upwards [hσ.quasiMeasurePreserving.ae he'] with ω hω
    change A (W (ρ (σ ω)) 0) = _ at hω
    rwa [hcancel] at hω
  refine ⟨he, (Measure.map_congr he).trans ?_⟩
  let U (ω : ℤ → ShellField d) := W ω 0
  change Measure.map (U ∘ σ) μ = Measure.map U μ
  let : TopologicalSpace.PseudoMetrizableSpace (Mat d) := by
    change TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ)
    infer_instance
  have hm : AEMeasurable U (Measure.map σ μ) := hσ.map_eq.symm ▸ h₂.aemeasurable
  rw [← hm.map_map_of_aemeasurable hσ.measurable.aemeasurable, hσ.map_eq]

end AZCondensed
