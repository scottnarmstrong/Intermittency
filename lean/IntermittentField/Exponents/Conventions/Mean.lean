module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
import IntermittentField.Frozen.integral_inviscidCellMatrix
import IntermittentField.Frozen.inviscidSolution_scaling
import IntermittentField.Frozen.tendsto_cubeMatrix_inviscidCellMatrix
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Inviscid.Cells.Mean
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Inviscid.Cells.Structure
import IntermittentField.Inviscid.Cells.Struct
import IntermittentField.Inviscid.Limit.Dict
import AnomalousScaling.Model.Core.Facts

/-!
# (e.ex.limit), second half: the mean of the cell matrix of `□_m` (08:20-22)

`E 𝔹^{(m,ν)}_{□_{m-2}} → b_γ Id` as `ν ↓ 0`, where `E 𝔹^{(0,0)}_{□_{-2}} = b_γ Id` (`integral_inviscidCellMatrix`).
By the exact scaling (`inviscidSolution_scaling`), `𝔹^{(m,0)}_{□_{m-2}}(ω) = 𝔹^{(0,0)}_{□_{-2}}(T_m ω)` and `T_m`
preserves the law; the `L¹` convergence of `tendsto_cubeMatrix_inviscidCellMatrix` gives the convergence of the means.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

theorem exconv_limit_mean (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ b : ℝ, |b - 1| ≤ 1 / 4 ∧
        (∀ i j : Fin d, ∫ ω, inviscidCellMatrix 0 0 (-2) ω i j ∂M.P.toMeasure = b * (1 : Mat d) i j) ∧
        ∀ (m : ℤ) (i j : Fin d), Tendsto (fun ν : {v : ℝ // 0 < v} ↦
          ∫ ω, cubeMatrix ν.2 m 0 (cube 0 (m - 2)) ω i j ∂M.P.toMeasure)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 (b * (1 : Mat d) i j)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, γ₁, hC, hγ₁, hmean⟩ := integral_inviscidCellMatrix d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, hsc⟩ := inviscidSolution_scaling d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, hcell⟩ := tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hcstar
  refine ⟨min (min γ₁ γ₂) γ₃, lt_min (lt_min hγ₁ hγ₂) hγ₃, fun γ hγ hle M hM hrot ↦ ?_⟩
  have h1 : γ ≤ γ₁ := (hle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have h2 : γ ≤ γ₂ := (hle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have h3 : γ ≤ γ₃ := hle.trans (min_le_right _ _)
  obtain ⟨hC4, hmean'⟩ := hmean γ hγ h1
  obtain ⟨b, hb, hbij⟩ := hmean' M hM hrot
  refine ⟨b, hb.trans hC4, fun i j ↦ (hbij i j).2, fun m i j ↦ ?_⟩
  obtain ⟨hmp, hae⟩ := hsc γ hγ h2 M hM hrot
  have := ivlim_neBot
  set F : Filter {v : ℝ // 0 < v} := comap Subtype.val (𝓝[>] 0) with hF
  have hz : latticePt (m - 2) (0 : Fin d → ℤ) = 0 := TwoLevel.latticePt_zero _
  -- the limit matrix of `□_m` is that of `□_0` after the dilation `T_m`
  have hid : ∀ᵐ ω ∂M.P.toMeasure, inviscidCellMatrix m (latticePt (m - 2) 0) (m - 2) ω =
      inviscidCellMatrix 0 0 (-2) (SpontaneousStochasticity.Shell.dilate γ m ω) := by
    filter_upwards [hae] with ω hω
    have := ivcells_cellMatrix_scale (m := 0) (k := m) (n := -2) (c := (0 : Vec d)) (ω := ω)
      (ω' := SpontaneousStochasticity.Shell.dilate γ m ω) (fun ξ y hy ↦ hω 0 m ξ y hy)
      ivcells_cube_two_subset
    rw [hz]
    simpa [add_comm, sub_eq_add_neg] using this
  have hemb := ivcells_measurableEmbedding_dilate (d := d) γ m
  have hmp' := hmp m
  have hint : Integrable (fun ω ↦ inviscidCellMatrix m (latticePt (m - 2) 0) (m - 2) ω i j)
      M.P.toMeasure ∧ ∫ ω, inviscidCellMatrix m (latticePt (m - 2) 0) (m - 2) ω i j ∂M.P.toMeasure =
        b * (1 : Mat d) i j := by
    have hI := (hbij i j).1
    have e1 : (fun ω ↦ inviscidCellMatrix m (latticePt (m - 2) 0) (m - 2) ω i j) =ᵐ[M.P.toMeasure]
        fun ω ↦ inviscidCellMatrix 0 0 (-2) (SpontaneousStochasticity.Shell.dilate γ m ω) i j :=
      hid.mono fun ω h ↦ congrFun (congrFun h i) j
    refine ⟨(((hmp'.integrable_comp_emb hemb).2 hI)).congr e1.symm, ?_⟩
    rw [integral_congr_ae e1]
    exact (hmp'.integral_comp hemb (fun ω ↦ inviscidCellMatrix 0 0 (-2) ω i j)).trans (hbij i j).2
  have h0 : (0 : Fin d → ℤ) ∈ cellIndex d (m - 2) (m - 2) := by
    simp [cellIndex]
    positivity
  have hsub : cube (0 : Vec d) (m - 2) ⊆ cube 0 m := by
    have := (gndesc_cell_subset (n := m - 2) (s := m) (x := (0 : Fin d → ℤ)) (by omega)
      (by simpa using h0)).2
    rwa [hz] at this
  obtain ⟨-, hcL⟩ := hcell γ hγ h3 M hM hrot m (m - 2) 0 (by rw [hz]; exact hsub)
  rw [hz] at hcL hint
  have hlim : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ‖cubeMatrix ν.2 m 0 (cube 0 (m - 2)) ω i j -
      inviscidCellMatrix m 0 (m - 2) ω i j‖ₑ ∂M.P.toMeasure) F (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hcL 1 one_pos)
      (fun _ ↦ zero_le) (fun ν ↦ lintegral_mono fun ω ↦ ?_)
    rw [Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_one]
    have := abs_entry_le_matrixOperatorNorm (cubeMatrix ν.2 m 0 (cube 0 (m - 2)) ω -
      inviscidCellMatrix m 0 (m - 2) ω) i j
    rwa [Matrix.sub_apply] at this
  have hFi : ∀ᶠ ν in F, Integrable (fun ω ↦ cubeMatrix ν.2 m 0 (cube 0 (m - 2)) ω i j) M.P.toMeasure := by
    filter_upwards [hlim.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with ν hν
    have hm : AEStronglyMeasurable (fun ω ↦ cubeMatrix ν.2 m 0 (cube 0 (m - 2)) ω i j) M.P.toMeasure :=
      ((measurable_pi_apply j).comp_aemeasurable ((measurable_pi_apply i).comp_aemeasurable
        (gndesc_aemeasurable_cubeMatrix { M with nu := ν.1, nu_pos := ν.2 } m 0
          (measurableSet_cube _ _) hsub))).aestronglyMeasurable
    have hd' : Integrable (fun ω ↦ cubeMatrix ν.2 m 0 (cube 0 (m - 2)) ω i j -
        inviscidCellMatrix m 0 (m - 2) ω i j) M.P.toMeasure :=
      ⟨hm.sub hint.1.aestronglyMeasurable, hν⟩
    convert hd'.add hint.1 using 1
    ext ω
    simp
  have := tendsto_integral_of_L1 _ hint.1.aestronglyMeasurable hFi hlim
  rwa [hint.2] at this

end IntermittentField
