module

public import IntermittentField.Frozen.Defs.cubeMatrix
public import QuenchedIntermittency.Ext.UpdB.QuadrupoleGrowth.Sample
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import IntermittentField.Exponents.Second.Step
import QuenchedIntermittency.Separation.Growth.Induction.Top
import QuenchedIntermittency.Separation.Growth.Main.Bottom
import QuenchedIntermittency.Separation.Growth.Main.ShiftedField

/-!
# The top scale and the cell

The first part of Step D6.3 and Step D6.4 of *Quenched intermittency* (`sections/13-bshells.tex:277`
and `:282`): the slope and the excess of the solution at the scale `m - 2`, and the average of its
gradient on `□_n` in terms of the slope at the last scale of the recursion.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open AnomalousScaling AnomalousScaling.FirstOrder AnomalousScaling.Root AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.QuadrupoleGrowth

/-- `u` is a solution in `□_m` with the boundary values `x ↦ e₁·x`. -/
structure IsCellSolution {d : ℕ} [NeZero d] (M : ABKModel d) (ω : ℤ → ShellField d) (m : ℤ)
    (u : H1Function (cube (0 : Vec d) m)) : Prop where
  weak : IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube 0 m) u 0
  boundary : ∃ w : H10Function (cube (0 : Vec d) m),
    w.toH1Function.toFun =ᵐ[volume.restrict (cube (0 : Vec d) m)]
      fun x ↦ u.toFun x - vecDot (basisVec 0) x

/-- **The top scale (Step D6.3).** If `E_full(m) ≤ ε` and `C ε ≤ 1/25`, then `a_{m-2} ≥ 9/10`, the
slope `ξ_{m-2}` is within `a_{m-2}/10` of `a_{m-2} e₁`, and `d_{m-2} ≤ 2 C ε`. -/
theorem exists_top_scale (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (m : ℤ)
      (u : H1Function (cube (0 : Vec d) m)), IsCellSolution M ω m u → ∀ ε : ℝ,
      homogErrorS (1 / 64) 1 0 m (coeffField M.nu m ω) (sigmaBar M m) ≤ ε → ε ≤ 1 / 4 →
      C * ε ≤ 1 / 25 →
      let ξ := originSlope (m - 2) u.toFun
      9 / 10 ≤ ξ 0 ∧ vecNorm (ξ - ξ 0 • basisVec 0) ≤ ξ 0 / 10 ∧
        affineExcessScaled m (cube 0 m) u.toFun / ξ 0 ≤ 2 * C * ε := by
  obtain ⟨C, hC, htop⟩ := Separation.qigrowB_top d hd
  refine ⟨C, hC, ?_⟩
  intro M ω m u hu ε hε hε4 hCε ξ
  have hb : vecNorm (basisVec (0 : Fin d)) = 1 := IntermittentField.extwo_vecNorm_single 0
  have h := htop m (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω (isBox_cube (0 : Vec d) m).isBounded) M.nu M.nu_pos
    (.of_forall fun x ↦ osa_symmPart_coeffField M.nu m ω x) (sigmaBar M m) (Annealed.sigmaBar M m).2
    (basisVec 0) hb u hu.weak hu.boundary (hε.trans hε4)
  have hmem : MemLp u.toFun 2 (volume.restrict (cube (0 : Vec d) (m - 2))) :=
    u.memL2.mono_measure (Measure.restrict_mono (compare_cube_mono 0 (by omega)) le_rfl)
  have h1 : vecNorm (ξ - basisVec 0) + affineExcessScaled m (cube 0 m) u.toFun ≤ C * ε := by
    simp only [ξ]
    rw [originSlope_eq hmem]
    exact h.trans (mul_le_mul_of_nonneg_left hε hC.le)
  have hE := affineExcessScaled_nonneg' m (cube (0 : Vec d) m) u.toFun
  have hn := vecNorm_nonneg (ξ - basisVec 0)
  have h2 : |ξ 0 - 1| ≤ C * ε := by
    have h3 := compare_abs_le_vecNorm (ξ - basisVec 0) 0
    have h4 : (ξ - basisVec 0 : Vec d) 0 = ξ 0 - 1 := by simp [basisVec]
    rw [h4] at h3
    linarith only [h3, h1, hE]
  have h5 := abs_le.1 h2
  have h6 : 9 / 10 ≤ ξ 0 := by linarith only [h5.1, hCε]
  refine ⟨h6, ?_, ?_⟩
  · have e : ξ - ξ 0 • basisVec 0 = (ξ - basisVec 0) + (-(ξ 0 - 1)) • basisVec 0 := by module
    have h7 := chain_vecNorm_add_le (ξ - basisVec 0) ((-(ξ 0 - 1)) • basisVec 0)
    rw [← e, chain_vecNorm_smul, abs_neg, hb, mul_one] at h7
    linarith only [h7, h2, h1, hE, hCε, h6]
  · rw [div_le_iff₀ (by linarith only [h6])]
    have hCε0 : 0 ≤ C * ε := by linarith only [h1, hE, hn]
    have h8 := mul_le_mul_of_nonneg_left h6 hCε0
    linarith only [h8, h1, hn, hCε0]

/-- **The cell (Step D6.4).** The average of `∇u` on `□_n` is at least half the first coordinate of
the slope at a scale `l ∈ (n, n + J + 2]`, if the relative excess at `l` is small. -/
theorem exists_cell_readout (d : ℕ) [NeZero d] (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (m l n : ℤ), l + 2 ≤ m →
      l - (J + 2) ≤ n → n < l → ∀ u : H1Function (cube (0 : Vec d) m),
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube 0 m) u 0 →
      sigmaBar M (l + 2) ≤ 2 * sigmaBar M l →
      homogErrorS (1 / 64) 1 0 l (Separation.qibTilde M.nu ω m l) (sigmaBar M l) ≤ 1 / 4 →
      homogErrorS (1 / 64) 1 0 (l + 2) (Separation.qibTilde M.nu ω m (l + 2))
        (sigmaBar M (l + 2)) ≤ 1 / 4 →
      let ξ := originSlope l u.toFun
      ∀ X : ℝ, 0 ≤ X → X ≤ 1 → 0 < ξ 0 → vecNorm (ξ - ξ 0 • basisVec 0) ≤ ξ 0 / 4 →
      affineExcessScaled (l + 2) (cube 0 (l + 2)) u.toFun / ξ 0 ≤ X →
      C * X ^ (1 / 4 : ℝ) ≤ 1 / 2 →
      ξ 0 / 2 ≤ vecNorm (volumeAverageVec (cube 0 n) u.grad) := by
  obtain ⟨C, hC, hread⟩ := Separation.qigrowC_bottom_readout d ((J : ℤ) + 2)
  refine ⟨C, hC, ?_⟩
  intro M ω m l n hlm hln hnl u hu hratio he1 he2 ξ X hX0 hX1 ha hcone hexc hCX
  let z : ShellField d := ShellField.zero d
  have h0 (x : Vec d) : Separation.qigrowA_shiftSum 0 z 1 ∅ x = 0 := Finset.sum_empty
  have herr (q : ℤ) : Separation.qigrowA_error M ω m q 0 z 1 ∅ =
      homogErrorS (1 / 64) 1 0 q (Separation.qibTilde M.nu ω m q) (sigmaBar M q) := by
    rw [Separation.qigrowA_error_eq_prefix M ω m q 0 z 1 ∅ (by simp),
      Separation.qigrowA_prefixError_empty]
  have hmem : MemLp u.toFun 2 (volume.restrict (cube (0 : Vec d) l)) :=
    u.memL2.mono_measure (Measure.restrict_mono (compare_cube_mono 0 (by omega)) le_rfl)
  have hξ : affineSlope (cube 0 l) (cube_isDomain 0 l)
      ((u.restrict (cube_isDomain 0 l).1 (compare_cube_mono 0 (show l ≤ m by omega))).memL2.toLp
        (u.restrict (cube_isDomain 0 l).1 (compare_cube_mono 0 (show l ≤ m by omega))).toFun) = ξ :=
    (originSlope_eq hmem).symm
  have key := hread M ω 0 1 z ∅ m l n hlm hln hnl u (by simpa only [h0, add_zero] using hu) hratio
    ((herr l).trans_le he1) ((herr (l + 2)).trans_le he2)
  simp only at key
  rw [hξ] at key
  have h1 := key X hX0 hX1 ha hcone hexc
  have h2 := (compare_abs_le_vecNorm (volumeAverageVec (cube 0 n) u.grad - ξ) 0).trans
    (h1.trans (mul_le_mul_of_nonneg_right hCX ha.le))
  have h3 := (abs_le.1 h2).1
  rw [Pi.sub_apply] at h3
  have h4 := (le_abs_self _).trans (compare_abs_le_vecNorm (volumeAverageVec (cube 0 n) u.grad) 0)
  linarith only [h3, h4]

/-- The solution whose average gradient on `□_n` is `𝐁_{□_n} e₁`. -/
theorem exists_cell_solution {d : ℕ} [NeZero d] (M : ABKModel d) {ω : ℤ → ShellField d}
    (hω : Cutoff.LowerTailGood ω) {m n : ℤ} (hnm : n ≤ m) :
    ∃ u : H1Function (cube (0 : Vec d) m), IsCellSolution M ω m u ∧
      matVecMul (IntermittentField.cubeMatrix M.nu_pos m 0 (cube 0 n) ω) (basisVec 0) =
        volumeAverageVec (cube 0 n) u.grad := by
  let z : ShellField d := ShellField.zero d
  have h0 (x : Vec d) : Separation.qigrowA_shiftSum 0 z 1 ∅ x = 0 := Finset.sum_empty
  have hω' : Separation.qicm_addShells ω (Separation.qicm_shellShift 0 z 1 ∅) = ω := by
    funext k
    refine ShellField.ext fun x ↦ ?_
    change ω k x + Separation.qicm_shellShift 0 z 1 ∅ k x = ω k x
    rw [Separation.qicm_shellShift_apply, ite_eq_right (Finset.notMem_empty k), add_zero]
  obtain ⟨u, h1, h2, h3⟩ := Separation.qigrowC_shifted_solution M hω 0 1 z hnm ∅ (by simp)
  rw [hω'] at h3
  exact ⟨u, ⟨by simpa only [h0, add_zero] using h1, h2⟩, h3⟩

end QuenchedIntermittency.QuadrupoleGrowth
