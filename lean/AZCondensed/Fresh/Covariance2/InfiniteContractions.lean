module

public import AZCondensed.Defs.Interface.ShellTensor
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import AZCondensed.Fresh.Covariance2.RotationLaw
import AZCondensed.Fresh.Covariance2.Normalization
import AZCondensed.Fresh.Covariance2.LimitCentring
import AZCondensed.Fresh.Covariance2.Trace
import AZCondensed.Fresh.Covariance.Algebra
import AZCondensed.Fresh.AppShell.ShellTensor
import AZCondensed.Fresh.AppShell.Centring
import AZCondensed.Fresh.AppShell.NestedScaling
import AZCondensed.Fresh.AppShell.ValueMoments
import AZCondensed.Fresh.AppShell.Increment

/-! Exact directional contractions of the infinite-volume unit shell. -/

public section

open MeasureTheory Homogenization Book.Ch02 Filter Set Matrix
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AZCondensed.Fresh.Covariance
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ} [NeZero d]
    (M : ABKModel d) (γ cstar : ℝ) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M)
    (W : (ℤ → ShellField d) → Vec d → Mat d)
    (hW : ∀ᵐ ω ∂M.P.toMeasure, Continuous (W ω) ∧
      ∀ K : Set (Vec d), IsCompact K → ∀ ε > (0 : ℝ),
        ∀ᶠ n : ℕ in atTop, ∀ x : cube (0 : Vec d) (n : ℤ), x.1 ∈ K →
          dist (oneShellTensorAt 0 n (ω 0) x) (W ω x.1) < ε)

include hM hRot hW in
private theorem covariance_origin_data :
    AEMeasurable (fun ω ↦ W ω 0) M.P.toMeasure ∧
    (∀ i l, MemLp (fun ω ↦ W ω 0 i l) 2 M.P.toMeasure) ∧
    (∀ R : Matrix.orthogonalGroup (Fin d) ℝ,
      Measure.map (fun ω ↦ R.1ᵀ * W ω 0 * R.1) M.P.toMeasure =
        Measure.map (fun ω ↦ W ω 0) M.P.toMeasure) := by
  obtain ⟨h₂, _, _, hF, he⟩ :=
    one_shell_limit_centered_measurable_of_inputs eLpNorm_one_shell_tensor_nested_sub_le
      eLpNorm_one_shell_tensor_le one_shell_tensor_at_centered_measurable γ cstar M hM hRot W hW 0
  exact ⟨((hF.comp ShellField.measurable_zeroShellMap).aemeasurable.congr he.symm),
    fun i l ↦ ((Matrix.entryLinearMap ℝ ℝ i l).toContinuousLinearMap).comp_memLp' h₂,
    fun R ↦ (one_shell_limit_rotation_law M γ cstar hM hRot W hW R).2⟩

omit [NeZero d] in
private theorem covariance_energy_integrable {μ : Measure (ℤ → ShellField d)}
    (A : (ℤ → ShellField d) → Mat d) (hA : ∀ i j, MemLp (fun ω ↦ A ω i j) 2 μ) (η : Vec d) :
    Integrable (fun ω ↦ vecNormSq (matVecMul (A ω) η)) μ := by
  have hC (i : Fin d) : MemLp (fun ω ↦ matVecMul (A ω) η i) 2 μ := by
    change MemLp (fun ω ↦ ∑ j : Fin d, A ω i j * η j) 2 μ
    exact memLp_finsetSum Finset.univ fun j _ ↦ (hA i j).mul_const (η j)
  change Integrable (fun ω ↦ ∑ i : Fin d, matVecMul (A ω) η i * matVecMul (A ω) η i) μ
  exact integrable_finsetSum _ fun i _ ↦ (hC i).integrable_mul (hC i)

include hM hRot hW in
/-- Equation (4.27). The directional quartic contraction is radial. -/
theorem one_shell_limit_quartic_radial (η : Vec d) (hη : vecNormSq η = 1) (y : Vec d) :
    (∫ ω, vecDot y (matVecMul (W ω 0) y) ^ 2 ∂M.P.toMeasure) =
      vecNormSq y ^ 2 * ∫ ω, vecDot η (matVecMul (W ω 0) η) ^ 2 ∂M.P.toMeasure := by
  obtain ⟨hm, _, hi⟩ := covariance_origin_data M γ cstar hM hRot W hW
  exact integral_quadratic_sq_eq_of_isotropic (fun ω ↦ W ω 0) hm hi η hη y

include hM hRot hW in
/-- Lemma 4.3 (quartic laplacian). The quartic contraction gives the symmetric-part energy, and the
zero expected matrix square removes its mixed product. -/
theorem one_shell_limit_quartic_eq_symm_energy (η : Vec d) (hη : vecNormSq η = 1) :
    ((d : ℝ) + 2) * (∫ ω, vecDot η (matVecMul (W ω 0) η) ^ 2 ∂M.P.toMeasure) =
      (1 / 2 : ℝ) * (∫ ω, vecNormSq (matVecMul (W ω 0 + (W ω 0)ᵀ) η) ∂M.P.toMeasure) ∧
    (1 / 2 : ℝ) * (∫ ω, vecNormSq (matVecMul (W ω 0 + (W ω 0)ᵀ) η) ∂M.P.toMeasure) =
      (1 / 2 : ℝ) * (∫ ω, (vecNormSq (matVecMul (W ω 0) η) +
        vecNormSq (matVecMul (W ω 0)ᵀ η)) ∂M.P.toMeasure) := by
  let μ := M.P.toMeasure
  let A (ω : ℤ → ShellField d) := W ω 0
  obtain ⟨hm, hentry, hi⟩ := covariance_origin_data M γ cstar hM hRot W hW
  have ht := one_shell_limit_trace_zero_of_inputs eLpNorm_one_shell_tensor_nested_sub_le
    eLpNorm_one_shell_tensor_le one_shell_tensor_at_centered_measurable
    one_shell_tensor_weak γ cstar M hM hRot W hW
  have htrace : ∀ᵐ ω ∂μ, ∑ i, A ω i i = 0 := ht.mono fun _ hw ↦ hw.1 0
  have hs := one_shell_limit_integral_square_zero_of_inputs eLpNorm_one_shell_tensor_nested_sub_le
    eLpNorm_one_shell_tensor_le one_shell_tensor_at_centered_measurable eLpNorm_one_shell_tensor_sub_le
    one_shell_tensor_weak γ cstar M hM hRot W hW
  have hsq (i l : Fin d) : (∫ ω, (A ω * A ω) i l ∂μ) = 0 := by
    have hg : Integrable (fun ω ↦ A ω * A ω) μ := by
      apply (integrable_pi_iff).2
      intro i
      apply (integrable_pi_iff).2
      intro l
      simp only [Matrix.mul_apply]
      exact integrable_finsetSum _ fun k _ ↦ (hentry i k).integrable_mul (hentry k l)
    let L : Mat d →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i l).toContinuousLinearMap
    exact (L.integral_comp_comm hg).trans ((congrArg L hs).trans (map_zero L))
  refine ⟨integral_symm_energy_eq_of_isotropic A hm hentry hi htrace η hη, ?_⟩
  rw [integral_symm_energy_eq_add_of_integral_square_eq_zero A hentry hsq,
    integral_add (covariance_energy_integrable A hentry η)
      (covariance_energy_integrable (fun ω ↦ (A ω)ᵀ) (fun i j ↦ hentry j i) η)]

include hM hRot hW in
/-- Lemma 4.3 (transpose energy). The transpose has the same normalized energy as the original
matrix in each unit direction. -/
theorem one_shell_limit_transpose_energy (η : Vec d) (hη : vecNormSq η = 1) :
    (∫ ω, vecNormSq (matVecMul (W ω 0)ᵀ η) ∂M.P.toMeasure) =
      (∫ ω, vecNormSq (matVecMul (W ω 0) η) ∂M.P.toMeasure) ∧
    (∫ ω, vecNormSq (matVecMul (W ω 0) η) ∂M.P.toMeasure) = cstar * Real.log 3 := by
  obtain ⟨hm, he, hi⟩ := covariance_origin_data M γ cstar hM hRot W hW
  exact ⟨integral_transpose_energy_eq_of_isotropic (fun ω ↦ W ω 0) hm he hi η hη,
    one_shell_limit_directional_energy M γ cstar hM hRot W hW η hη⟩

include hM hRot hW in
/-- Equation (4.28). The infinite-volume covariance contractions have the exact normalization in
every unit direction. -/
theorem one_shell_limit_contractions (η : Vec d) (hη : vecNormSq η = 1) :
    ((d : ℝ) + 2) * (∫ ω, vecDot η (matVecMul (W ω 0) η) ^ 2 ∂M.P.toMeasure) =
      (∫ ω, vecNormSq (matVecMul (W ω 0)ᵀ η) ∂M.P.toMeasure) ∧
    (∫ ω, vecNormSq (matVecMul (W ω 0)ᵀ η) ∂M.P.toMeasure) = cstar * Real.log 3 := by
  let A (ω : ℤ → ShellField d) := W ω 0
  obtain ⟨_, he, _⟩ := covariance_origin_data M γ cstar hM hRot W hW
  obtain ⟨hQ, hE⟩ := one_shell_limit_quartic_eq_symm_energy M γ cstar hM hRot W hW η hη
  obtain ⟨hT, hN⟩ := one_shell_limit_transpose_energy M γ cstar hM hRot W hW η hη
  rw [integral_add (covariance_energy_integrable A he η)
    (covariance_energy_integrable (fun ω ↦ (A ω)ᵀ) (fun i j ↦ he j i) η), ← hT] at hE
  exact ⟨(hQ.trans hE).trans (by ring), hT.trans hN⟩

end AZCondensed
