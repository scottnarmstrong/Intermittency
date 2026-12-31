module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import MatrixChaos.Frozen.Defs.frobNorm
import IntermittentField.Exponents.Conventions.Frob.Jensen
import IntermittentField.Exponents.Conventions.Frob.Pos
import IntermittentField.Exponents.Conventions.Frob.Pull
import IntermittentField.Exponents.Conventions.Limit
import IntermittentField.Frozen.tendsto_cubeMatrix_inviscidCellMatrix
import IntermittentField.Frozen.inviscidStructureFn_eq
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Inviscid.Cells.Mean
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Genealogy.Descent.Average
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Model.Core.Facts

/-!
# (e.ex.frob) at `ν = 0` (08:26-35)

`𝒮⁰_p[e''] ≤ E ⨍_Q |𝔹⁰_Q|_F^p ≤ d^{p/2} 𝒮⁰_p[e']`: the lower bound is pointwise (`|Bᵗe''| ≤ |B|_F`), the
upper bound is Fatou's lemma along `ν_k = 1/(k+1)` from `exconv_frob` and `exconv_limit`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- (e.ex.frob) for `ν = 0`, for the cells of scale `n` in `□_m`. -/
theorem exconv_frob_zero (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' e'' : Vec d, vecNorm e' = 1 → vecNorm e'' = 1 → ∀ p : ℝ, 2 ≤ p →
      ∀ (m n : ℤ) (hl : n + 2 ≤ m),
        inviscidStructureFn M e'' p (m - n) (by omega) ≤ ∫⁻ ω, ENNReal.ofReal
            (cellAvg (cellIndex d n (m - 2)) fun y ↦ MatrixChaos.frobNorm
              (inviscidCellMatrix m (latticePt n y) n ω) ^ p) ∂M.P.toMeasure ∧
        ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦ MatrixChaos.frobNorm
              (inviscidCellMatrix m (latticePt n y) n ω) ^ p) ∂M.P.toMeasure ≤
          ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * inviscidStructureFn M e' p (m - n) (by omega) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ1, h1, Hc⟩ := tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hcstar
  obtain ⟨γ2, h2, Hs⟩ := inviscidStructureFn_eq d hd cstar hcstar
  obtain ⟨γ3, h3, HL⟩ := exconv_limit d hd cstar hcstar
  refine ⟨min γ1 (min γ2 γ3), lt_min h1 (lt_min h2 h3), fun γ hγ hle M hM hrot e' e'' he' he'' p hp m n hl ↦ ?_⟩
  have hle1 := hle.trans (min_le_left _ _)
  have hle2 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle3 := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hp0 : 0 < p := by linarith
  set S := cellIndex d n (m - 2) with hS
  have hfin : S.Finite := finite_cellIndex d n (m - 2)
  have := hfin.to_subtype
  have := Fintype.ofFinite S
  have hz0 : latticePt n (0 : Fin d → ℤ) = 0 := TwoLevel.latticePt_zero n
  have hmem : ∀ y : S, (y : Fin d → ℤ) - 0 ∈ S := fun y ↦ by simp
  have hsub : ∀ y : S, cube (latticePt n (y : Fin d → ℤ)) n ⊆ cube 0 m := fun y ↦ by
    simpa [hz0] using (gndesc_cell_subset (x := 0) hl (hmem y)).2
  refine ⟨?_, ?_⟩
  · rw [← (Hs γ hγ hle2 M hM hrot e'' he'' p hp m n hl).1]
    refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
    simp only [cellAvg, finsum_eq_sum_of_fintype]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ Real.rpow_le_rpow (vecNorm_nonneg _)
      (exconv_vecNorm_transpose_le_frobNorm _ he'') hp0.le) (by positivity)
  set ν : ℕ → {v : ℝ // 0 < v} := fun k ↦ ⟨1 / ((k : ℝ) + 1), by positivity⟩ with hνd
  have hseq : Tendsto ν atTop (comap Subtype.val (𝓝[>] 0)) :=
    tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k ↦ (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))⟩)
  let Mν : ℕ → ABKModel d := fun k ↦ { M with nu := (ν k).1, nu_pos := (ν k).2 }
  let F : ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun k ω ↦ ENNReal.ofReal (cellAvg S fun y ↦
    MatrixChaos.frobNorm (cellMatrix (ν k).2 hl (z := 0) (z' := y) (by simp) ω) ^ p)
  have hcont := exconv_continuous_frobNorm_rpow (d := d) hp0.le
  have hae : ∀ᵐ ω ∂M.P.toMeasure, Tendsto (fun k ↦ F k ω) atTop (𝓝 (ENNReal.ofReal (cellAvg S fun y ↦
      MatrixChaos.frobNorm (inviscidCellMatrix m (latticePt n y) n ω) ^ p))) := by
    filter_upwards [(ae_all_iff (ι := S)).2 fun y ↦
      (Hc γ hγ hle1 M hM hrot m n y (hsub y)).1] with ω hω
    have key : ∀ y : S, Tendsto (fun k ↦ cellMatrix (ν k).2 hl (z := 0) (z' := (y : Fin d → ℤ))
        (hmem y) ω) atTop (𝓝 (inviscidCellMatrix m (latticePt n (y : Fin d → ℤ)) n ω)) := fun y ↦ by
      have hB : ∀ ν' : {v : ℝ // 0 < v}, cubeMatrix ν'.2 m 0 (cube (latticePt n (y : Fin d → ℤ)) n) ω =
          cellMatrix ν'.2 hl (z := 0) (z' := (y : Fin d → ℤ)) (hmem y) ω := fun ν' ↦ by
        have := cubeMatrix_eq_cellMatrix ν'.2 hl (z := 0) (z' := (y : Fin d → ℤ)) (hmem y) ω
        rwa [hz0] at this
      have h2 := hω y
      simp only [hB] at h2
      exact h2.comp hseq
    have hsum : Tendsto (fun k ↦ ∑ y : S, MatrixChaos.frobNorm
        (cellMatrix (ν k).2 hl (z := 0) (z' := (y : Fin d → ℤ)) (hmem y) ω) ^ p) atTop
        (𝓝 (∑ y : S, MatrixChaos.frobNorm (inviscidCellMatrix m (latticePt n (y : Fin d → ℤ)) n ω) ^ p)) :=
      tendsto_finsetSum _ fun y _ ↦ (hcont.tendsto _).comp (key y)
    simp only [F, cellAvg, finsum_eq_sum_of_fintype]
    exact (ENNReal.continuous_ofReal.tendsto _).comp (hsum.div_const _)
  have hmeas : ∀ k, Measurable (F k) := fun k ↦ exconv_measurable_cellAvg (Mν k) hl
    (f := fun B ↦ MatrixChaos.frobNorm B ^ p) hcont.measurable
  have hlim : Tendsto (fun k ↦ ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * structureFn (Mν k) e' p m n hl) atTop
      (𝓝 (ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * inviscidStructureFn M e' p (m - n) (by omega))) :=
    ENNReal.Tendsto.const_mul ((HL γ hγ hle3 M hM hrot e' he' p hp m n hl).comp hseq)
      (Or.inr ENNReal.ofReal_ne_top)
  have hFat : ∫⁻ ω, liminf (fun k ↦ F k ω) atTop ∂M.P.toMeasure ≤
      liminf (fun k ↦ ∫⁻ ω, F k ω ∂M.P.toMeasure) atTop := lintegral_liminf_le hmeas
  calc _ ≤ ∫⁻ ω, liminf (fun k ↦ F k ω) atTop ∂M.P.toMeasure :=
        lintegral_mono_ae (hae.mono fun ω h ↦ h.liminf_eq.ge)
    _ ≤ liminf (fun k ↦ ∫⁻ ω, F k ω ∂M.P.toMeasure) atTop := hFat
    _ ≤ liminf (fun k ↦ ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * structureFn (Mν k) e' p m n hl) atTop :=
        liminf_le_liminf (Eventually.of_forall fun k ↦ (exconv_frob (Mν k) hrot he' he' hp hl).2)
    _ = _ := hlim.liminf_eq

end IntermittentField
