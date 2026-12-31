module

public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.energyTensor
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.sigmaBar
import IntermittentField.Equipartition.Dirichlet
import IntermittentField.Equipartition.FirstLimit
import IntermittentField.Equipartition.Measurable
import IntermittentField.Equipartition.Scales
import IntermittentField.Equipartition.StructureLimit
import IntermittentField.Frozen.energyTensor_moment_le
import IntermittentField.Frozen.vecDot_energyTensor
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-! The mean dissipation of the fine cells, normalized at their scale. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology AnomalousScaling Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- Dissipation on any cube inside the Dirichlet cube is nonnegative. -/
theorem equi_energy_nonneg {d : ℕ} (M : ABKModel d) (m l : ℤ)
    (x e : Vec d) (hQ : cube x l ⊆ cube 0 m) (ω : ℤ → ShellField d) :
    0 ≤ vecDot e (matVecMul (energyTensor M m (cube x l) ω) e) := by
  let := neZero_of_model M
  rw [vecDot_energyTensor M m x l hQ ω e]
  exact mul_nonneg (inv_nonneg.mpr (Annealed.sigmaBar M m).2.le)
    (compare_average_nonneg (fun _ ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _)))

/-- Tiling and the central-cell limit give the mean fine-scale normalized dissipation. -/
theorem tendsto_equi_cell_energy {d : ℕ} (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {γ : ℕ → ℝ} (hγ : ∀ i, 0 < γ i)
    (hγ0 : Tendsto γ atTop (𝓝 0)) {M : ℕ → ABKModel d}
    (hM : ∀ i, IsShellModel (M i) (γ i) cstar) (hRot : ∀ i, IsRotationInvariant (M i))
    {m n : ℕ → ℤ} (hn : ∀ i, n i + 2 ≤ m i) {R : ℝ}
    (hϱ : ∀ i, molecularRatio (M i).nu (γ i) cstar (n i + 2) ≤ R) {lam : ℝ}
    (hlim : Tendsto (fun i ↦ height (M i).nu (γ i) cstar (m i) (n i)) atTop (𝓝 lam))
    (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    Tendsto (fun i ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n i) (m i - 2)) fun y ↦
      (sigmaBar (M i) (m i) / sigmaBar (M i) (n i)) *
        vecDot e (matVecMul (energyTensor (M i) (m i) (cube (latticePt (n i) y) (n i)) ω) e))
          ∂(M i).P.toMeasure) atTop (𝓝 (ENNReal.ofReal (Real.exp lam))) := by
  let κ : ℝ := 3 / 4
  let r (i : ℕ) := sigmaBar (M i) (m i) / sigmaBar (M i) (n i)
  let Y (i : ℕ) (ω : ℤ → ShellField d) :=
    vecDot e (matVecMul (energyTensor (M i) (m i) (cube 0 (m i - 2)) ω) e)
  have hr : Tendsto r atTop (𝓝 (Real.exp lam)) :=
    equi_sigmaBar_ratio_tendsto hd hcstar hγ hγ0 hM hRot hn hlim
  have hY : Tendsto (fun i ↦ ∫ ω, Y i ω ∂(M i).P.toMeasure) atTop (𝓝 1) :=
    tendsto_equi_central_energy hd hcstar hγ hγ0 hM hRot m e he
  have hR : 0 ≤ R := by
    apply le_trans _ (hϱ 0)
    unfold molecularRatio
    positivity [hcstar.1, hγ 0, (M 0).nu_pos]
  obtain ⟨H, _, hb⟩ := energyTensor_moment_le d hd cstar hcstar κ (by norm_num [κ])
  obtain ⟨δ, hδ, hb⟩ := hb 1 le_rfl
  obtain ⟨C, hb⟩ := hb (lam + 1)
  have hh := (equi_log_scale_limits hγ hγ0 (show 0 < κ by norm_num [κ])).1
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hr.mul hY)
  rw [mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [hh.eventually (eventually_ge_atTop (H * (1 + R))),
    hγ0.eventually (gt_mem_nhds hδ),
    hlim.eventually (gt_mem_nhds (show lam < lam + 1 by linarith))] with i hi hsmall hLi
  have hmi : m i - 2 ≤ m i := by omega
  have hni : n i ≤ m i - 2 := by have := hn i; omega
  have hQ : cube (0 : Vec d) (m i - 2) ⊆ cube 0 (m i) := compare_cube_mono 0 hmi
  have hm := equi_measurable_energyTensor (M i) (m i) (m i - 2) 0 e hQ
  have hnn : ∀ᵐ ω ∂(M i).P.toMeasure, 0 ≤ Y i ω :=
    Eventually.of_forall (equi_energy_nonneg (M i) (m i) (m i - 2) 0 e hQ)
  have hfin := hb R hR (γ i) (hγ i) hsmall.le hi (M i) (hM i) (hRot i) e he (n i)
    (m i) (hn i) (hϱ i) hLi.le
  simp_rw [Real.rpow_one, equi_cellAvg_energyTensor (M i) (m i) (m i - 2) (n i) hmi hni] at hfin
  have hint : Integrable (Y i) (M i).P.toMeasure :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2
      (hfin.trans_lt ENNReal.ofReal_lt_top)⟩
  have hr0 : 0 ≤ r i := div_nonneg (Annealed.sigmaBar (M i) (m i)).2.le
    (Annealed.sigmaBar (M i) (n i)).2.le
  change ENNReal.ofReal (r i * (∫ ω, Y i ω ∂(M i).P.toMeasure)) = _
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
    (hnn.mono fun _ hw ↦ mul_nonneg hr0 hw)]
  apply lintegral_congr
  intro ω
  congr 1
  have := equi_cellAvg_energyTensor (M i) (m i) (m i - 2) (n i) hmi hni ω e
  change _ = Y i ω at this
  change r i * Y i ω = _
  rw [← this]
  let : Fintype (cellIndex d (n i) (m i - 2)) := (finite_cellIndex d _ _).fintype
  simp only [cellAvg, finsum_eq_sum_of_fintype, ← Finset.mul_sum, mul_div_assoc, r]

end IntermittentField
