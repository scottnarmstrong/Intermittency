module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import LagrangianIntermittency.PathMoments.LowerGradient.Cells
public import ScalarMultifractal.Paths.Rate.Selection

import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Block.Remainders.Columns
import IntermittentField.Crossover.Columns.Moments
import IntermittentField.Exponents.Dimension.Kernel
import IntermittentField.Ext.Join.StructureLimit
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Zero.Corollaries.Average
import IntermittentField.Zero.Corollaries.Diff
import LagrangianIntermittency.PathMoments.LowerCell.Cell

/-!
# The viscous column moments and the inviscid structure function

`sections/12-paths.tex:24-28`. The columns of the cell matrices at two viscosities below `ν` differ by the selection
supremum over `3^n`, the column and the row moments are comparable, and the row moments converge to `S⁰_p(N)` as the
viscosity decreases to zero. So `S⁰_p(m-n)` is at most a constant times the column moment at the viscosity `ν`, plus
the moment of the selection supremum.
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency LagrangianIntermittency.PathMoments
open scoped ENNReal

namespace ScalarMultifractal.Paths.Rate

variable {d : ℕ}

/-- The row moments and the column moments, in any two directions, agree up to `d^{p/2}`. -/
private theorem structureFn_le_and_columnMoment_le (M : ABKModel d) (hd : 2 ≤ d) {γ cstar : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M) {n m : ℤ}
    (hm : n + 2 ≤ m) {p : ℝ} (hp : 2 ≤ p) {e ξ : Vec d} (he : Book.Ch02.vecNorm e = 1)
    (hξ : Book.Ch02.vecNorm ξ = 1) :
    structureFn M e p m n hm ≤ ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * ljlowB_columnMoment M p m n Set.univ ξ ∧
    ljlowB_columnMoment M p m n Set.univ e ≤
      ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * ljlowB_columnMoment M p m n Set.univ ξ := by
  have := neZero_of_model M
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hcol (ξ : Vec d) : ljlowB_columnMoment M p m n Set.univ ξ =
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦ Book.Ch02.vecNorm
        (matVecMul (cellMatrix M.nu_pos hm (z := 0) (z' := y) (by simp) ω) ξ) ^ p) ∂M.P.toMeasure := by
    refine lintegral_congr fun ω ↦ congrArg ENNReal.ofReal (congrArg (cellAvg _) (funext fun y ↦ ?_))
    rw [Set.indicator_of_mem (Set.mem_univ _), ← cubeMatrix_eq_cellMatrix M.nu_pos hm (z := 0) (z' := y.1) (by simp) ω,
      TwoLevel.latticePt_zero]
  have h1 := columns_signedPerm_moment_bounds hd hcstar M hM hRot hm hp ξ hξ
  have h2 := columns_signedPerm_moment_bounds hd hcstar M hM hRot hm hp e he
  dsimp only at h1 h2
  rw [← hcol, neg_div] at h1 h2
  have key {Z X : ℝ≥0∞} (h : ENNReal.ofReal ((d : ℝ) ^ (-(p / 2))) * Z ≤ X) :
      Z ≤ ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * X := by
    refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl h)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hd0, add_neg_cancel, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul]
  exact ⟨h2.2.2.2.trans (key h1.1), h2.2.1.trans (key h1.1)⟩

/-- The `k`-th column moments at two viscosities `t ≤ ν`. -/
private theorem columnMoment_single_le [NeZero d] (M : ABKModel d) {n m : ℤ} (hm : n + 2 ≤ m) {p : ℝ} (hp : 2 ≤ p)
    (k : Fin d) {ν t : {v : ℝ // 0 < v}} (ht : t.1 ≤ ν.1) :
    ljlowB_columnMoment { M with nu := t.1, nu_pos := t.2 } p m n Set.univ (Pi.single k 1) ≤
      ENNReal.ofReal (2 ^ p) * ljlowB_columnMoment { M with nu := ν.1, nu_pos := ν.2 } p m n Set.univ (Pi.single k 1) +
        ENNReal.ofReal ((4 * Real.sqrt d * ((3 : ℝ) ^ n)⁻¹) ^ p) *
          ∫⁻ ω, ivlim_osc m (Pi.single k 1) ω ν.1 ^ p ∂M.P.toMeasure := by
  have hp0 : 0 < p := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_neZero d
  set I := cellIndex d n (m - 2)
  have hfin : I.Finite := finite_cellIndex d n (m - 2)
  set B : {v : ℝ // 0 < v} → (Fin d → ℤ) → (ℤ → ShellField d) → ℝ := fun t y ω ↦ Book.Ch02.vecNorm
    (matVecMul (cubeMatrix t.2 m 0 (cube (latticePt n y) n) ω) (Pi.single k 1)) with hB
  have hBm (y : Fin d → ℤ) (hy : y ∈ I) : Measurable fun ω ↦ B ν y ω ^ p := by
    have h1 (i j : Fin d) : Measurable fun ω ↦ cubeMatrix ν.2 m 0 (cube (latticePt n y) n) ω i j := by
      have h := measurable_cellMatrix ν.2 hm (z := 0) (z' := y) (by simpa using hy) i j
      simp only [← cubeMatrix_eq_cellMatrix, TwoLevel.latticePt_zero] at h
      exact h
    refine Measurable.pow_const (Continuous.measurable (f := Book.Ch02.vecNorm) ?_ |>.comp
      (Measurable.of_eval fun i ↦ ?_)) p
    · exact continuous_norm.comp (PiLp.continuous_toLp 2 _)
    · exact Finset.measurable_fun_sum _ fun j _ ↦ (h1 i j).mul_const _
  have hF : Measurable fun ω ↦ ENNReal.ofReal (2 ^ p) * ENNReal.ofReal (cellAvg I fun y ↦ B ν y ω ^ p) := by
    have := hfin.fintype
    refine (Measurable.ennreal_ofReal ?_).const_mul _
    simp only [cellAvg, finsum_eq_sum_of_fintype]
    exact (Finset.measurable_fun_sum _ fun y _ ↦ hBm y.1 y.2).div_const _
  have hpt (ω : ℤ → ShellField d) : ENNReal.ofReal (cellAvg I fun y ↦ B t y ω ^ p) ≤
      ENNReal.ofReal (2 ^ p) * ENNReal.ofReal (cellAvg I fun y ↦ B ν y ω ^ p) +
        ENNReal.ofReal ((4 * Real.sqrt d * ((3 : ℝ) ^ n)⁻¹) ^ p) * ivlim_osc m (Pi.single k 1) ω ν.1 ^ p := by
    set S := ivlim_osc m (Pi.single k 1) ω ν.1 with hS
    by_cases hSt : S = ⊤
    · rw [hSt, ENNReal.top_rpow_of_pos hp0, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne', add_top]
      exact le_top
    have hs := ENNReal.toReal_nonneg (a := S)
    have havg : 0 ≤ cellAvg I fun y ↦ B ν y ω ^ p :=
      div_nonneg (finsum_nonneg fun y ↦ Real.rpow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)
    rw [← ENNReal.ofReal_toReal hSt, ENNReal.ofReal_rpow_of_nonneg hs hp0.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) havg) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (zcor_cellAvg_le hfin (zcor_cellIndex_nonempty (by omega))
      (fun y ↦ B t y ω ^ p) (fun y ↦ B ν y ω ^ p) _ _ fun y hy ↦ ?_)
    have hQ : cube (latticePt n y) n ⊆ cube 0 m :=
      (TwoLevel.chainA_cube_subset _ (by omega : n ≤ n + 1)).trans (ljlowA_cube_succ_subset hm hy)
    have hcol (t : {v : ℝ // 0 < v}) : matVecMul (cubeMatrix t.2 m 0 (cube (latticePt n y) n) ω) (Pi.single k 1) =
        fun i ↦ cubeMatrix t.2 m 0 (cube (latticePt n y) n) ω i k := by
      funext i
      simp [matVecMul, Pi.single_apply]
    have hb : B t y ω ≤ B ν y ω + 2 * Real.sqrt d * ((3 : ℝ) ^ n)⁻¹ * S.toReal := by
      simp only [hB]
      rw [← sub_add_cancel (matVecMul (cubeMatrix t.2 m 0 (cube (latticePt n y) n) ω) (Pi.single k 1))
        (matVecMul (cubeMatrix ν.2 m 0 (cube (latticePt n y) n) ω) (Pi.single k 1)), add_comm]
      refine (TwoLevel.chain_vecNorm_add_le _ _).trans (add_le_add le_rfl ?_)
      refine (Dimension.vecNorm_le_sqrt_mul_norm _).trans ?_
      rw [hcol, hcol]
      refine (mul_le_mul_of_nonneg_left (norm_cubeMatrix_col_sub_le M hQ k ht le_rfl hSt)
        (Real.sqrt_nonneg _)).trans_eq ?_
      ring
    have hB0 : 0 ≤ B ν y ω := norm_nonneg _
    set b := 2 * Real.sqrt d * ((3 : ℝ) ^ n)⁻¹ * S.toReal with hbd
    have hb0 : 0 ≤ b := by positivity
    calc B t y ω ^ p ≤ (B ν y ω + b) ^ p := Real.rpow_le_rpow (norm_nonneg _) hb hp0.le
      _ ≤ 2 ^ p * (B ν y ω ^ p + b ^ p) := zcor_rpow_add_le hB0 hb0 hp0
      _ = _ := by
          rw [mul_add, ← Real.mul_rpow (by norm_num) hb0, ← Real.mul_rpow (by positivity) hs, hbd]
          ring_nf
  simp only [ljlowB_columnMoment, Set.indicator_univ]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left hF, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- **`S⁰_p(m-n)` and the column moment at the viscosity `ν`**, when the selection supremum has the norm `B` in `L^p`. -/
theorem exists_inviscidStructureFn_le_columnMoment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ p : ℝ, 2 ≤ p → ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℤ) (hm : n + 2 ≤ m) (ν : {v : ℝ // 0 < v}) (B : ℝ), 0 ≤ B →
    (∀ k : Fin d, (∫⁻ ω, ivlim_osc m (Pi.single k 1) ω ν.1 ^ p ∂M.P.toMeasure) ^ (1 / p) ≤ ENNReal.ofReal B) →
    ∀ e ξ : Vec d, Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm ξ = 1 →
      inviscidStructureFn M e p (m - n) (by omega) ≤
        ENNReal.ofReal C * ljlowB_columnMoment { M with nu := ν.1, nu_pos := ν.2 } p m n Set.univ ξ +
          ENNReal.ofReal (C * (((3 : ℝ) ^ n)⁻¹ * B) ^ p) := by
  have : NeZero d := ⟨by omega⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨γ₀, hγ₀, H⟩ := exjoin_structure_limit d hd cstar hcstar
  refine ⟨γ₀, hγ₀, fun γ hγ hle M hM hRot p hp ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  set D : ℝ := (d : ℝ) ^ (p / 2) with hD
  have hD0 : 0 < D := by positivity
  refine ⟨D * 2 ^ p * D + D * (4 * Real.sqrt d) ^ p, by positivity, fun m n hm ν B hB hS e ξ he hξ ↦ ?_⟩
  have := ivlim_neBot
  refine le_of_tendsto (H γ hγ hle M hM hRot e he p hp0 m n hm) ?_
  have hev : ∀ᶠ t : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0), t.1 ≤ ν.1 :=
    tendsto_comap.eventually (nhdsWithin_le_nhds (Iic_mem_nhds ν.2))
  filter_upwards [hev] with t ht
  let k : Fin d := ⟨0, by omega⟩
  have hk : Book.Ch02.vecNorm (Pi.single k 1 : Vec d) = 1 := bkrem_vecNorm_single k
  have h1 := (structureFn_le_and_columnMoment_le { M with nu := t.1, nu_pos := t.2 } hd hcstar hM hRot hm hp he hk).1
  have h2 := (structureFn_le_and_columnMoment_le { M with nu := ν.1, nu_pos := ν.2 } hd hcstar hM hRot hm hp hk hξ).2
  have h3 := columnMoment_single_le M hm hp k ht
  have h4 : ∫⁻ ω, ivlim_osc m (Pi.single k 1) ω ν.1 ^ p ∂M.P.toMeasure ≤ ENNReal.ofReal (B ^ p) := by
    have := ENNReal.rpow_le_rpow (hS k) hp0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hB hp0.le] at this
  refine h1.trans ((mul_le_mul' le_rfl (h3.trans (add_le_add (mul_le_mul' le_rfl h2) (mul_le_mul' le_rfl h4)))).trans ?_)
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hD0.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hD0.le]
  refine add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))) le_rfl)
    (ENNReal.ofReal_le_ofReal ?_)
  rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc ((4 * Real.sqrt d) ^ p),
    ← Real.mul_rpow (by positivity) hB, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

end ScalarMultifractal.Paths.Rate
