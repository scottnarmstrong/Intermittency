module

public import IntermittentField.Inviscid.Cells.Limit
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
import AnomalousScaling.Frozen.inner_smallest_scale
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Frozen.cubeMatrix_eq_innerMatrix

/-!
# The mean of the inviscid cell matrix (07:307, (e.A.cells) and Theorem 3.1(b))

For `ν > 0`, `𝔹^{(0,ν)}_{□_{-2}} = Q_{□_0}` is the inner matrix (`cubeMatrix_eq_innerMatrix`), whose mean is
`(1 + β(ν)) I` with `|β| ≤ C√γ` (`inner_smallest_scale`, AZ Proposition 3.8). As `ν ↓ 0` the matrices converge in `L^1`
to `𝔹^{(0,0)}_{□_{-2}}` (`ivcells_tendsto_cubeMatrix`), so the mean of the limit is `b I`, `b = lim (1 + β(ν))`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

theorem ivcells_cube_two_subset {d : ℕ} : cube (0 : Vec d) (-2) ⊆ cube 0 0 := by
  rw [TwoLevel.chain_cube_eq_pi, TwoLevel.chain_cube_eq_pi]
  intro x hx i _
  have h1 := hx i (mem_univ i)
  have h4 : (3 : ℝ) ^ (-2 : ℤ) = 1 / 9 := by norm_num
  simp only [zpow_zero, mem_Ioo, h4] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

/-- The mean of the inviscid cell matrix `𝔹^{(0,0)}_{□_{-2}}`. -/
theorem ivcells_mean (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C γA : ℝ, 0 < C ∧ 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      C * Real.sqrt γ ≤ 1 / 4 ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ b : ℝ, |b - 1| ≤ C * Real.sqrt γ ∧ ∀ i j : Fin d,
        Integrable (fun ω ↦ inviscidCellMatrix 0 0 (-2) ω i j) M.P.toMeasure ∧
        ∫ ω, inviscidCellMatrix 0 0 (-2) ω i j ∂M.P.toMeasure = b * (1 : Mat d) i j := by
  obtain ⟨hmean, γ0, C0, hγ0, -, hC0, hbd⟩ := inner_smallest_scale d hd cstar hcstar
  obtain ⟨γ1, hγ1, hcell⟩ := ivcells_tendsto_cubeMatrix d hd cstar hcstar
  have hC0p : 0 < C0 := lt_of_lt_of_le one_pos hC0
  have hr : 0 < 1 / (16 * C0 ^ 2) := by positivity
  refine ⟨C0, min (min γ0 γ1) (1 / (16 * C0 ^ 2)), hC0p, lt_min (lt_min hγ0 hγ1) hr, fun γ hγ hle ↦ ⟨?_, ?_⟩⟩
  · have h : γ ≤ 1 / (16 * C0 ^ 2) := hle.trans (min_le_right _ _)
    have hs : Real.sqrt γ ≤ 1 / (4 * C0) := by
      refine (Real.sqrt_le_sqrt h).trans (le_of_eq ?_)
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      field_simp
      ring
    calc C0 * Real.sqrt γ ≤ C0 * (1 / (4 * C0)) := by gcongr
      _ = 1 / 4 := by field_simp
  · intro M hM hrot
    have h0 : γ ≤ γ0 := (hle.trans (min_le_left _ _)).trans (min_le_left _ _)
    have h1 : γ ≤ γ1 := (hle.trans (min_le_left _ _)).trans (min_le_right _ _)
    have hβ := (hbd γ hγ h0 M hM hrot).1.1
    obtain ⟨hcA, hcL⟩ := hcell γ hγ h1 M hM hrot 0 (-2) 0
      (by rw [TwoLevel.latticePt_zero]; exact ivcells_cube_two_subset)
    rw [TwoLevel.latticePt_zero] at hcA hcL
    have := ivlim_neBot
    set F : Filter {v : ℝ // 0 < v} := comap Subtype.val (𝓝[>] 0) with hF
    -- the matrices at positive viscosity
    have hA : ∀ (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d),
        cubeMatrix ν.2 0 0 (cube 0 (-2)) ω = innerMatrix ν.2 0 0 ω := fun ν ω ↦ by
      have := cubeMatrix_eq_innerMatrix ν.2 0 (0 : Vec d) ω
      rwa [zero_sub] at this
    have hm : ∀ ν : {v : ℝ // 0 < v}, Integrable (fun ω ↦ innerMatrix ν.2 0 0 ω) M.P.toMeasure ∧
        ∫ ω, innerMatrix ν.2 0 0 ω ∂M.P.toMeasure =
          (1 + meanInnerFactor M ⟨ν.1 * (3 : ℝ) ^ (-(M.gamma * ((0 : ℤ) : ℝ))),
            mul_pos ν.2 (by positivity)⟩) • (1 : Mat d) := fun ν ↦ hmean M 0 ν.1 ν.2
    set β : {v : ℝ // 0 < v} → ℝ := fun ν ↦ meanInnerFactor M ⟨ν.1 * (3 : ℝ) ^ (-(M.gamma * ((0 : ℤ) : ℝ))),
      mul_pos ν.2 (by positivity)⟩ with hβdef
    have hAint : ∀ (i j : Fin d) (ν : {v : ℝ // 0 < v}),
        Integrable (fun ω ↦ cubeMatrix ν.2 0 0 (cube 0 (-2)) ω i j) M.P.toMeasure := fun i j ν ↦ by
      simp only [hA]
      exact ((hm ν).1.eval i).eval j
    have hAval : ∀ (i j : Fin d) (ν : {v : ℝ // 0 < v}),
        ∫ ω, cubeMatrix ν.2 0 0 (cube 0 (-2)) ω i j ∂M.P.toMeasure = (1 + β ν) * (1 : Mat d) i j :=
      fun i j ν ↦ by
        simp only [hA]
        rw [← eval_integral (fun k ↦ ((hm ν).1.eval i).eval k) j, ← eval_integral (fun k ↦ (hm ν).1.eval k) i]
        exact (congrArg (fun A : Mat d ↦ A i j) (hm ν).2).trans (by simp [hβdef])
    -- a sequence of viscosities tending to `0`
    set νs : ℕ → {v : ℝ // 0 < v} := fun n ↦ ⟨1 / ((n : ℝ) + 1), by positivity⟩ with hνs
    have hseq : Tendsto νs atTop F := by
      refine tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ ?_⟩)
      · exact tendsto_one_div_add_atTop_nhds_zero_nat
      · exact (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
    have hentry : ∀ i j : Fin d, ∀ᵐ ω ∂M.P.toMeasure, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        cubeMatrix ν.2 0 0 (cube 0 (-2)) ω i j) F (𝓝 (inviscidCellMatrix 0 0 (-2) ω i j)) := fun i j ↦
      hcA.mono fun ω h ↦ tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i) j
    have hL1 := hcL 1 one_pos
    have hU : ∀ i j : Fin d, Integrable (fun ω ↦ inviscidCellMatrix 0 0 (-2) ω i j) M.P.toMeasure ∧
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫ ω, cubeMatrix ν.2 0 0 (cube 0 (-2)) ω i j ∂M.P.toMeasure) F
          (𝓝 (∫ ω, inviscidCellMatrix 0 0 (-2) ω i j ∂M.P.toMeasure)) := fun i j ↦ by
      have hUm : AEStronglyMeasurable (fun ω ↦ inviscidCellMatrix 0 0 (-2) ω i j) M.P.toMeasure :=
        aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hAint i j (νs n)).aestronglyMeasurable)
          ((hentry i j).mono fun ω h ↦ h.comp hseq)
      have hlim : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ‖cubeMatrix ν.2 0 0 (cube 0 (-2)) ω i j -
          inviscidCellMatrix 0 0 (-2) ω i j‖ₑ ∂M.P.toMeasure) F (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1 (fun _ ↦ zero_le) (fun ν ↦ ?_)
        refine lintegral_mono fun ω ↦ ?_
        rw [Real.enorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.rpow_one]
        exact abs_entry_le_matrixOperatorNorm (cubeMatrix ν.2 0 0 (cube 0 (-2)) ω -
          inviscidCellMatrix 0 0 (-2) ω) i j
      obtain ⟨ν₀, hν₀⟩ := (hlim.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))).exists
      have hdiff : Integrable (fun ω ↦ cubeMatrix ν₀.2 0 0 (cube 0 (-2)) ω i j -
          inviscidCellMatrix 0 0 (-2) ω i j) M.P.toMeasure :=
        ⟨(hAint i j ν₀).aestronglyMeasurable.sub hUm, hν₀.trans ENNReal.one_lt_top⟩
      have hUi : Integrable (fun ω ↦ inviscidCellMatrix 0 0 (-2) ω i j) M.P.toMeasure := by
        exact ((hAint i j ν₀).sub hdiff).congr (ae_of_all _ fun ω ↦ by simp)
      exact ⟨hUi, tendsto_integral_of_L1' _ (Eventually.of_forall fun ν ↦ hAint i j ν)
        (hlim.congr fun ν ↦
          (eLpNorm_one_eq_lintegral_enorm ((hAint i j ν).aestronglyMeasurable.sub hUm)).symm)⟩
    have hlimij : ∀ i j : Fin d, Tendsto (fun ν : {v : ℝ // 0 < v} ↦ (1 + β ν) * (1 : Mat d) i j) F
        (𝓝 (∫ ω, inviscidCellMatrix 0 0 (-2) ω i j ∂M.P.toMeasure)) := fun i j ↦
      (hU i j).2.congr fun ν ↦ hAval i j ν
    set i0 : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ with hi0
    set b : ℝ := ∫ ω, inviscidCellMatrix 0 0 (-2) ω i0 i0 ∂M.P.toMeasure with hb
    have hbt : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ 1 + β ν) F (𝓝 b) := by
      simpa using hlimij i0 i0
    refine ⟨b, ?_, fun i j ↦ ⟨(hU i j).1, ?_⟩⟩
    · refine le_of_tendsto' ((hbt.sub_const 1).abs) fun ν ↦ ?_
      simpa using hβ _
    · by_cases hij : i = j
      · subst hij
        have h1 := hlimij i i
        simp only [Matrix.one_apply_eq, mul_one] at h1
        rw [tendsto_nhds_unique h1 hbt]
        simp
      · have h2 : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ (1 + β ν) * (1 : Mat d) i j) F (𝓝 0) := by
          simp only [Matrix.one_apply_ne hij, mul_zero]
          exact tendsto_const_nhds
        rw [tendsto_nhds_unique (hlimij i j) h2]
        simp [Matrix.one_apply_ne hij]

end IntermittentField
