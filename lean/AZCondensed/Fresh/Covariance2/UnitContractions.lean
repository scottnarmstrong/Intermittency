module

public import AZCondensed.Fresh.AppShell.Average
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
import AZCondensed.Fresh.Covariance2.AverageComparison
import AZCondensed.Fresh.Covariance2.CompactLimit
import AZCondensed.Fresh.Covariance2.InfiniteContractions
import AZCondensed.Fresh.Covariance2.LimitComparison
import AZCondensed.Fresh.Covariance2.LimitCentring
import AZCondensed.Fresh.Covariance.CubeGeometry
import AZCondensed.Fresh.Covariance.Transfer
import AZCondensed.Fresh.AppShell.Centring
import AZCondensed.Fresh.AppShell.NestedScaling
import AZCondensed.Fresh.AppShell.ValueMoments
import Algsuperdiff.Section3.Cutoff.Symmetry
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! Transfer of the exact limiting normalization to the unit-shell averages. -/

public section

open MeasureTheory Homogenization Book.Ch02 Filter Set Matrix
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AZCondensed.Fresh.Covariance
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace AZCondensed

variable {d : ℕ} [NeZero d]
noncomputable local instance covarianceOperatorContinuousENorm {d : ℕ} : ContinuousENorm (Mat d) :=
  SeminormedAddGroup.toContinuousENorm

omit [NeZero d] in
private theorem covariance_operator_lp_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Mat d} (hf : AEStronglyMeasurable f μ) {r : ℝ} (hr : 0 ≤ r)
    (h : eLpNorm (fun ω ↦ matrixOperatorNorm (f ω)) 2 μ ≤ ENNReal.ofReal r) :
    MemLp f 2 μ ∧ lpNorm f 2 μ ≤ r := by
  simp only [matrixOperatorNorm_eq_l2_opNorm, eLpNorm_norm f hf] at h
  exact ⟨h.trans_lt ENNReal.ofReal_lt_top,
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hr))⟩

omit [NeZero d] in
private theorem covariance_transfer_exact_contractions {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y Z : Ω → Mat d} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hZ : AEStronglyMeasurable Z μ)
    {τ : Ω → Ω} (mp : MeasurePreserving τ μ μ) (hs : Y =ᵐ[μ] Z ∘ τ)
    (η : Vec d) (hη : vecNormSq η = 1) {C : ℝ}
    (hQ₀ : ((d : ℝ) + 2) * (∫ ω, vecDot η (matVecMul (Z ω) η) ^ 2 ∂μ) = C)
    (hT₀ : (∫ ω, vecNormSq (matVecMul (Z ω)ᵀ η) ∂μ) = C) :
    |(∫ ω, vecNormSq (matVecMul (X ω)ᵀ η) ∂μ) - C| +
      |((d : ℝ) + 2) * (∫ ω, vecDot η (matVecMul (X ω)ᵀ η) ^ 2 ∂μ) - C| ≤
      ((d : ℝ) + 3) * ((lpNorm X 2 μ + lpNorm Y 2 μ) * lpNorm (X - Y) 2 μ) := by
  have hcomp := abs_integral_transpose_contractions_sub_le hX hY η hη
  have hlaw (u : Mat d → ℝ) (hu : Continuous u) :
      (∫ ω, u (Y ω) ∂μ) = ∫ ω, u (Z ω) ∂μ := by
    have hmu : AEStronglyMeasurable (u ∘ Z) (Measure.map τ μ) := by
      rw [mp.map_eq]
      exact hu.comp_aestronglyMeasurable hZ
    have hh := integral_map mp.measurable.aemeasurable hmu
    rw [mp.map_eq] at hh
    exact (integral_congr_ae (hs.mono fun ω h ↦ congrArg u h)).trans hh.symm
  have hT := hlaw (fun a ↦ vecNormSq (matVecMul aᵀ η)) (by
    unfold vecNormSq vecDot matVecMul; fun_prop)
  have hQ := hlaw (fun a ↦ vecDot η (matVecMul aᵀ η) ^ 2) (by
    unfold vecDot matVecMul; fun_prop)
  have hQt : (∫ ω, vecDot η (matVecMul (Z ω)ᵀ η) ^ 2 ∂μ) =
      ∫ ω, vecDot η (matVecMul (Z ω) η) ^ 2 ∂μ :=
    integral_congr_ae (ae_of_all _ fun ω ↦ congrArg (· ^ 2) (dotProduct_transpose_mulVec (Z ω) η η))
  rw [hT, hQ, hQt, hT₀, hQ₀] at hcomp
  exact hcomp

/-- Lemma 4.3 (unit contractions). The unit-shell directional contractions on an interior set differ
from the infinite-volume normalization by at most the diameter and finite-volume errors. -/
theorem one_shell_average_unit_contractions :
    ∃ C : ℝ, 0 < C ∧
    ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (m : ℤ), 0 ≤ m → ∀ U : Set (Vec d), NullMeasurableSet U volume →
      U ⊆ cube (0 : Vec d) m → 0 < volume U →
      (∀ y ∈ U, ∀ a ∈ frontier (cube (0 : Vec d) m), (3 : ℝ) ^ m / 4 ≤ vecNorm (y - a)) →
      ∀ η : Vec d, vecNormSq η = 1 →
      let X (ω : ℤ → ShellField d) := volumeAverageMat U (oneShellTensor 0 m (ω 0))
      |(∫ ω, vecNormSq (matVecMul (X ω)ᵀ η) ∂M.P.toMeasure) - cstar * Real.log 3| +
      |((d : ℝ) + 2) * (∫ ω, vecDot η (matVecMul (X ω)ᵀ η) ^ 2 ∂M.P.toMeasure) -
        cstar * Real.log 3| ≤
      C * (Metric.diam ((WithLp.toLp 2 : Vec d → EuclideanSpace ℝ (Fin d)) '' U) +
        (3 : ℝ) ^ (-(d : ℝ) * (m : ℝ) / 2)) := by
  obtain ⟨A, hA, hAvg⟩ := one_shell_tensor_volume_average_moment (d := d)
  obtain ⟨B, hB, hComp⟩ := one_shell_average_limit_comparison (d := d)
  obtain ⟨C, hC, hPoint⟩ := eLpNorm_one_shell_tensor_le (d := d)
  obtain ⟨D, hD, hLim⟩ :=
    one_shell_limit_comparison_of_inputs (eLpNorm_one_shell_tensor_nested_sub_le (d := d))
  let J := A * Real.sqrt 2 + C * Real.sqrt 2 + D
  refine ⟨((d : ℝ) + 3) * J * B, by dsimp [J]; positivity, ?_⟩
  intro γ cstar M hM hR m hm U hU hUQ hU₀ hmargin η hη X
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hU₀.ne'
  obtain ⟨W, hW⟩ := one_shell_exists_locallyUniform_limit M γ cstar hM hR
  let μ := M.P.toMeasure
  let Y (ω : ℤ → ShellField d) := W ω x
  let Z (ω : ℤ → ShellField d) := W ω 0
  let δ := Metric.diam ((WithLp.toLp 2 : Vec d → EuclideanSpace ℝ (Fin d)) '' U) +
    (3 : ℝ) ^ (-(d : ℝ) * (m : ℝ) / 2)
  have hδ : 0 ≤ δ := add_nonneg Metric.diam_nonneg (by positivity)
  have hXYB := (hComp γ cstar M hM hR W hW m hm U hU hUQ hU₀ hmargin x hx).2
  obtain ⟨hXm, hXn⟩ := hAvg γ cstar M hM hR 0 m 0 hm U hU hUQ hU₀ hmargin 2 (by norm_num)
  have hXms : AEStronglyMeasurable X μ := (hXm.comp ShellField.measurable_zeroShellMap).aestronglyMeasurable
  have hXb : eLpNorm (fun ω ↦ matrixOperatorNorm (X ω)) 2 μ ≤ ENNReal.ofReal (A * Real.sqrt 2) := by
    simpa only [X, ENNReal.ofReal_ofNat, Int.cast_zero, mul_zero, Real.rpow_zero, mul_one] using hXn
  obtain ⟨hX₂, hXlp⟩ := covariance_operator_lp_bound hXms (by positivity) hXb
  have hO := mem_cube_and_margin_of_norm_le (0 : Vec d) 0 0 (by norm_num)
  let F (ω : ℤ → ShellField d) := oneShellTensorAt 0 0 (ω 0) ⟨0, hO.1⟩
  have hFs : AEStronglyMeasurable F μ :=
    ((measurable_one_shell_tensor_at 0 0 ⟨0, hO.1⟩).comp ShellField.measurable_zeroShellMap).aestronglyMeasurable
  have hFn : eLpNorm (fun ω ↦ matrixOperatorNorm (F ω)) 2 μ ≤ ENNReal.ofReal (C * Real.sqrt 2) := by
    have hh := (hPoint γ cstar M hM hR 0 0 0 le_rfl ⟨0, hO.1⟩ hO.2 2 (by norm_num)).2
    simpa only [F, ENNReal.ofReal_ofNat, Int.cast_zero, mul_zero, Real.rpow_zero, mul_one] using hh
  have hDF : eLpNorm (fun ω ↦ matrixOperatorNorm (Z ω - F ω)) 2 μ ≤ ENNReal.ofReal D := by
    have hh := (hLim γ cstar M hM hR W hW 0 0 le_rfl 0 (by norm_num) hO.1).2
    simpa only [Z, F, Int.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one] using hh
  obtain ⟨_, _, G, hG, hGa⟩ :=
    one_shell_limit_centered_measurable_of_inputs eLpNorm_one_shell_tensor_nested_sub_le
      eLpNorm_one_shell_tensor_le one_shell_tensor_at_centered_measurable γ cstar M hM hR W hW 0
  have hZms : AEStronglyMeasurable Z μ :=
    (hG.comp ShellField.measurable_zeroShellMap).aestronglyMeasurable.congr hGa.symm
  obtain ⟨hF₂, hFlp⟩ := covariance_operator_lp_bound hFs (by positivity) hFn
  obtain ⟨hDF₂, hDFlp⟩ := covariance_operator_lp_bound (hZms.sub hFs) hD.le hDF
  have he : Z - F + F = Z := sub_add_cancel _ _
  have hZ₂ : MemLp Z 2 μ := he ▸ hDF₂.add hF₂
  have hZlp : lpNorm Z 2 μ ≤ C * Real.sqrt 2 + D := by
    rw [← he]
    exact (lpNorm_add_le (g := F) hDF₂ (by norm_num)).trans ((add_le_add hDFlp hFlp).trans_eq (add_comm _ _))
  have hs : Y =ᵐ[μ] Z ∘ ShellField.translateSequence x :=
    one_shell_limit_stationary_of_inputs eLpNorm_one_shell_tensor_nested_sub_le γ cstar M hM hR W hW x
  have mp : MeasurePreserving (ShellField.translateSequence x) μ μ :=
    ⟨ShellField.measurable_translateSequence x, Cutoff.sequenceLaw_stationary M x⟩
  have hY₂ : MemLp Y 2 μ := (hZ₂.comp_measurePreserving mp).ae_eq hs.symm
  have hYlp : lpNorm Y 2 μ ≤ C * Real.sqrt 2 + D := by
    change (eLpNorm Y 2 μ).toReal ≤ _
    rw [eLpNorm_congr_ae hs, eLpNorm_comp_measurePreserving hZ₂.aestronglyMeasurable mp]
    exact hZlp
  obtain ⟨_, hXYlp⟩ := covariance_operator_lp_bound (hXms.sub hY₂.aestronglyMeasurable)
    (mul_nonneg hB.le hδ) hXYB
  have hnorm := one_shell_limit_contractions M γ cstar hM hR W hW η hη
  have hcomp' := covariance_transfer_exact_contractions hX₂ hY₂ hZms mp hs η hη
    (hnorm.1.trans hnorm.2) hnorm.2
  refine hcomp'.trans ?_
  have hJ : lpNorm X 2 μ + lpNorm Y 2 μ ≤ J := by dsimp [J]; linarith only [hXlp, hYlp]
  calc
    _ ≤ ((d : ℝ) + 3) * (J * (B * δ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hJ hXYlp lpNorm_nonneg (by dsimp [J]; positivity))
        (by positivity)
    _ = _ := by change _ = _ * δ; ring

end AZCondensed
