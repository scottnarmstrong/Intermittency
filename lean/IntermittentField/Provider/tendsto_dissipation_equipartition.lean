module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.height

import IntermittentField.Equipartition.AbsoluteError
import IntermittentField.Equipartition.ColumnMean
import IntermittentField.Equipartition.EnergyMean
import IntermittentField.Equipartition.FirstLimit
import IntermittentField.Equipartition.Measurable
import IntermittentField.Equipartition.PositiveError
import IntermittentField.Equipartition.Scales
import IntermittentField.Equipartition.StructureLimit
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Frozen.vecDot_energyTensor
import AnomalousScaling.Fresh.Vector.Moments
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Window.Objects

/-! Proof of `IntermittentField.tendsto_dissipation_equipartition`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

/-- Corollary 3.9(a) at `ν > 0`, under the hypotheses of Corollary 3.7(a): equipartition
(`e.dissipation.equi`) and, with `D_Q = ⨍_Q ν|∇u_m[e]|²` and `τ_n = 3^{2n}/σ̄_n`,
(`e.dissipation.rs`) (stated as a limit: the source says it is equivalent to the second one). -/
theorem tendsto_dissipation_equipartition (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    haveI : NeZero d := ⟨by omega⟩
    Tendsto (fun N ↦ ∫ ω, vecDot e (matVecMul (energyTensor (M N) (m N) (cube 0 (m N - 2)) ω) e)
      ∂(M N).P.toMeasure) atTop (𝓝 1) ∧
    Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦
        |vecDot e (matVecMul (energyTensor (M N) (m N) (cube (latticePt (n N) y) (n N)) ω) e) -
          Real.exp (-lam) * Book.Ch02.vecNorm (matVecMul (cubeMatrix (M N).nu_pos (m N) 0
            (cube (latticePt (n N) y) (n N)) ω) e) ^ 2|) ∂(M N).P.toMeasure) atTop (𝓝 0) ∧
    Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦
        |Book.Ch02.vecNorm (matVecMul (cubeMatrix (M N).nu_pos (m N) 0
            (cube (latticePt (n N) y) (n N)) ω) e) ^ 2 -
          (3 : ℝ) ^ (-2 * n N) * ((3 : ℝ) ^ (2 * n N) / sigmaBar (M N) (n N)) *
            volumeAverage (cube (latticePt (n N) y) (n N)) fun x ↦ (M N).nu *
              vecNormSq (solutionGrad (cube 0 (m N)) (cube_isDomain 0 (m N))
                (coeffField (M N).nu (m N) ω) (coeffField_isUniformlyElliptic (M N).nu_pos (m N) ω
                  (cube_isDomain 0 (m N)).2.1) e 0 x)|) ∂(M N).P.toMeasure) atTop (𝓝 0) := by
  classical
  let : NeZero d := ⟨by omega⟩
  have hn' (i : ℕ) : n i + 2 ≤ m i := by have := hn i; omega
  refine ⟨tendsto_equi_central_energy hd hcstar hγ hγ0 hM hRot m e he, ?_⟩
  let μ (i : ℕ) := (M i).P.toMeasure
  let I (i : ℕ) := cellIndex d (n i) (m i - 2)
  let : ∀ i, Fintype (I i) := fun i ↦ (finite_cellIndex d _ _).fintype
  let x (i : ℕ) (y : I i) := latticePt (n i) y.1
  let Q (i : ℕ) (y : I i) := cube (x i y) (n i)
  let X (i : ℕ) (y : I i) (ω : ℤ → ShellField d) :=
    Book.Ch02.vecNorm (matVecMul (cubeMatrix (M i).nu_pos (m i) 0 (Q i y) ω) e) ^ 2
  let Z (i : ℕ) (y : I i) (ω : ℤ → ShellField d) :=
    vecDot e (matVecMul (energyTensor (M i) (m i) (Q i y) ω) e)
  let r (i : ℕ) := sigmaBar (M i) (m i) / sigmaBar (M i) (n i)
  let Y (i : ℕ) (y : I i) (ω : ℤ → ShellField d) := r i * Z i y ω
  have hs (i : ℕ) (k : ℤ) : 0 < sigmaBar (M i) k := (Annealed.sigmaBar (M i) k).2
  have hr (i : ℕ) : 0 < r i := div_pos (hs i _) (hs i _)
  have hQ (i : ℕ) (y : I i) : Q i y ⊆ cube 0 (m i) := by
    have h := cell_subset_cube (hn' i) (z := 0) (z' := y.1) (by simp)
    change Q i y ⊆ cube (latticePt (n i) 0) (m i) at h
    simpa only [TwoLevel.latticePt_zero] using h
  have hXm (i : ℕ) (y : I i) : Measurable (X i y) := by
    have hb (ω : ℤ → ShellField d) :
        cubeMatrix (M i).nu_pos (m i) 0 (Q i y) ω =
          cellMatrix (M i).nu_pos (hn' i) (z := 0) (z' := y.1) (by simp) ω := by
      simpa only [TwoLevel.latticePt_zero] using!
        cubeMatrix_eq_cellMatrix (M i).nu_pos (hn' i) (z := 0) (z' := y.1) (by simp) ω
    dsimp only [X]
    simp_rw [hb]
    apply Measurable.pow_const
    refine Fresh.Vector.continuous_euclideanVecNorm.measurable.comp ?_
    have hm : Measurable (fun ω ↦
        cellMatrix (M i).nu_pos (hn' i) (z := 0) (z' := y.1) (by simp) ω) :=
      Measurable.of_eval fun j ↦ Measurable.of_eval fun k ↦
        measurable_cellMatrix (M i).nu_pos (hn' i) _ j k
    exact (show Measurable (fun B : Mat d ↦ B.mulVec e) by fun_prop).comp hm
  have hYm (i : ℕ) (y : I i) : Measurable (Y i y) :=
    (equi_measurable_energyTensor (M i) (m i) (n i) (x i y) e (hQ i y)).const_mul _
  have hY₀ (i : ℕ) (y : I i) (ω : ℤ → ShellField d) : 0 ≤ Y i y ω :=
    mul_nonneg (hr i).le (equi_energy_nonneg (M i) (m i) (n i) (x i y) e (hQ i y) ω)
  have ⟨hS, K, hK⟩ := tendsto_equi_structureFn_two hd hcstar hγ hγ0 hM hRot hn' hϱ hlim e he
  have hX := hS.congr fun i ↦
    (equi_forward_second_moment hd hcstar (M i) (hM i) (hRot i) (hn' i) e he).symm
  have hY := tendsto_equi_cell_energy hd hcstar hγ hγ0 hM hRot hn' hϱ hlim e he
  have hp := tendsto_equi_positive_error hd hcstar hγ hγ0 hM hRot hn' e he hK
  have ha : Tendsto (fun i ↦ (r i)⁻¹) atTop (𝓝 (Real.exp (-lam))) := by
    rw [Real.exp_neg]
    have hexp : 0 < Real.exp lam := zero_lt_one.trans_le (Real.one_le_exp hlam)
    exact (equi_sigmaBar_ratio_tendsto hd hcstar hγ hγ0 hM hRot hn' hlim).inv₀ hexp.ne'
  obtain ⟨habs, hscaled⟩ := tendsto_equi_absolute_errors μ I X Y hXm hYm
    (fun _ _ _ ↦ sq_nonneg _) hY₀ ENNReal.ofReal_ne_top ha hX hY hp
  have hscale (i : ℕ) (y : I i) (ω : ℤ → ShellField d) : (r i)⁻¹ * Y i y ω = Z i y ω := by
    simp only [Y, ← mul_assoc, inv_mul_cancel₀ (hr i).ne', one_mul]
  have hYeq (i : ℕ) (y : I i) (ω : ℤ → ShellField d) :
      Y i y ω = (3 : ℝ) ^ (-2 * n i) * ((3 : ℝ) ^ (2 * n i) / sigmaBar (M i) (n i)) *
        (volumeAverage (Q i y) fun x ↦ (M i).nu *
          vecNormSq (solutionGrad (cube 0 (m i)) (cube_isDomain 0 (m i))
            (coeffField (M i).nu (m i) ω) (coeffField_isUniformlyElliptic (M i).nu_pos (m i) ω
              (cube_isDomain 0 (m i)).2.1) e 0 x)) := by
    change r i * vecDot e (matVecMul (energyTensor (M i) (m i) (cube (x i y) (n i)) ω) e) = _
    rw [vecDot_energyTensor (M i) (m i) (x i y) (n i) (hQ i y) ω e,
      show -2 * n i = -(2 * n i) by ring, zpow_neg, ← mul_div_assoc,
      inv_mul_cancel₀ (zpow_ne_zero _ (by norm_num)), one_div, ← mul_assoc]
    congr 1
    dsimp only [r]
    field_simp [(hs i (m i)).ne', (hs i (n i)).ne']
  constructor
  · simpa only [hscale, Z, X, Q, x, I, μ] using hscaled
  · simpa only [hYeq, X, Q, x, I, μ] using habs

end

end IntermittentField.Provider
