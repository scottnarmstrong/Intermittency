module

public import AnomalousScaling.Ext.Increment.PointValues
public import AnomalousScaling.Ext.Increment.Comparison
public import AnomalousScaling.Root.Moments.Centre
public import AnomalousScaling.Frozen.Defs.cellMatrix
public import Algsuperdiff.Section4.Support.AffineExcess
import AnomalousScaling.Ext.Increment.CellSlope
import AnomalousScaling.Ext.Increment.Geometry
import AnomalousScaling.Ext.Increment.LocalError
import AnomalousScaling.Ext.Increment.RigidMotion
import AnomalousScaling.Frozen.eq_cellMatrix_iff
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.Ext.Increment.Telescope
import AnomalousScaling.Prelim.Compare.FaceGeometry
import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Algsuperdiff.Section4.Provider.ExcessDecay.MeanControlReduction

/-!
# Reading increments from the local excess

AZ, Section 14, lines 146–152 and 175. Apply the affine fit on the central parent cube, and compare
its slope to the averaged weak gradient on the cell.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AnomalousScaling

open Root AnomalousScaling.FirstOrder TwoLevel

/-- Coordinate of the transposed cell matrix as a directional gradient
average. -/
private theorem inc_cell_coordinate {d : ℕ} [NeZero d] {ν : ℝ} (hν : 0 < ν)
    {n m : ℤ} (hm : n + 2 ≤ m) {z z' : Fin d → ℤ}
    (hz : z' - z ∈ cellIndex d n (m - 2)) (ω : ℤ → ShellField d)
    (k : Fin d) (e' : Vec d) :
    matVecMul (matTranspose (cellMatrix hν hm hz ω)) e' k =
      vecDot (cubeAverage hν m (latticePt n z) ω (cube (latticePt n z') n) (Pi.single k 1)) e' := by
  have hh : matVecMul (cellMatrix hν hm hz ω) (Pi.single k 1) =
      cubeAverage hν m (latticePt n z) ω (cube (latticePt n z') n) (Pi.single k 1) :=
    (eq_cellMatrix_iff hν hm hz ω _).1 rfl (Pi.single k 1)
  rw [← hh]
  simp [matVecMul, matTranspose, vecDot, Pi.single_apply, mul_ite]

/-- Pointwise reduction of the increment error to two oscillations of means,
the central excess, and the local comparison error. -/
theorem inc_short_readout (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ν : ℝ}, ∀ hν : 0 < ν, ∀ {n m : ℤ}, ∀ hm : n + 2 ≤ m,
    ∀ {z z' : Fin d → ℤ}, ∀ hz : z' - z ∈ cellIndex d n (m - 2),
    ∀ (ϑ : cube (0 : Vec d) 0) {r : ℝ},
    ∀ hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1),
    ∀ {e' : Vec d}, ∀ he' : vecNorm e' = 1, ∀ (ω : ℤ → ShellField d) (k : Fin d),
    let x := latticePt n z
    let y := latticePt n z'
    let U := cube x m
    let a := fun t ↦ coeffField ν m ω t
    let a' := fun t ↦ a t - rootCutoffShift ν 1 y (n + 1) m ω
    let hU := cube_isDomain x m
    let ha := coeffField_isUniformlyElliptic hν m ω hU.2.1
    let b₀ := y + (3 : ℝ) ^ n • ϑ.1
    let b₁ := b₀ + r • e'
    ∀ (u : H1Function U), IsDivFormWeakSolutionOn a U u 0 →
    u.toFun =ᵐ[volume.restrict U] solutionFun U hU a ha (Pi.single k 1) 0 →
    u.grad =ᵐ[volume.restrict U] solutionGrad U hU a ha (Pi.single k 1) 0 →
    ∀ v : Vec d → ℝ, ContinuousOn v U → IntegrableOn v U →
    v =ᵐ[volume.restrict U] u.toFun →
    ∀ σ : ℝ, 0 < σ →
    |incrementVector hν n m hm z z' hz ϑ r hr e' he' ω k -
      matVecMul (matTranspose (cellMatrix hν hm hz ω)) e' k| ≤
      r⁻¹ * (|v b₀ - volumeAverage (cube b₀ (n - 1)) v| +
        |v b₁ - volumeAverage (cube b₁ (n - 1)) v|) +
      C * (affineExcessScaled (n + 1) (cube y (n + 1)) u.toFun +
        homogErrorS (1 / 16) 1 y (n + 1) a' σ * foEnergy σ ν (cube y (n + 1)) u.grad) := by
  obtain ⟨K, hK, H⟩ := inc_cell_slope_comparison d hd
  let L := Real.sqrt ((9 : ℝ) ^ d)
  let C := K + 54 * L
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro ν hν n m hm z z' hz ϑ r hr e' he' ω k x y U a a' hU ha b₀ b₁
    u hu huf hug v hvc hvi hva σ hσ
  obtain ⟨hy, _, _, hb₀, hb₁⟩ := inc_endpoints_subcubes hm hz ϑ hr he'
  let P := cube y (n + 1)
  have hPU : P ⊆ U := inc_cube_subset hy (by omega)
  let w := u.restrict (cube_isDomain y (n + 1)).1 hPU
  have hw : w.toFun = u.toFun := rfl
  have hL2 : MemLp u.toFun 2 (volume.restrict P) := u.memL2.mono_measure (Measure.restrict_mono hPU le_rfl)
  obtain ⟨c, hfit⟩ := affineMinimizer_toLp (isBox_cube y (n + 1)).affineDomain hL2
  let g := affineSlope P (isBox_cube y (n + 1)).affineDomain (hL2.toLp u.toFun)
  let E := affineExcessScaled (n + 1) P u.toFun
  have hE : 0 ≤ E := mul_nonneg (zpow_nonneg zero_le_three _) (affineExcessRaw_nonneg _ _)
  let T := homogErrorS (1 / 16) 1 y (n + 1) a' σ * foEnergy σ ν P u.grad
  have hT : 0 ≤ T := mul_nonneg (homogErrorS_nonneg (by norm_num) ..) (foEnergy_nonneg ..)
  have hfit' : affineDistOn P u.toFun c g = (3 : ℝ) ^ (n + 1) * E := by
    dsimp only [E]
    rw [show affineDistOn P u.toFun c g = affineExcessRaw P u.toFun from hfit,
      affineExcessScaled, ← mul_assoc, ← zpow_add₀ three_ne_zero, add_neg_cancel, zpow_zero, one_mul]
  have hmean (b : Vec d) (hb : cube b (n - 1) ⊆ P) :
      |volumeAverage (cube b (n - 1)) v - affineEval c g b| ≤ L * ((3 : ℝ) ^ (n + 1) * E) := by
    have hh := inc_average_sub_affine_le (g := g) (c := c) hb hL2
    have he : volumeAverage (cube b (n - 1)) v = volumeAverage (cube b (n - 1)) u.toFun := by
      unfold volumeAverage
      rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (hb.trans hPU) hva)]
    rw [he]
    change _ ≤ Real.sqrt (((3 : ℝ) ^ (n + 1 - (n - 1))) ^ d) * affineDistOn P u.toFun c g at hh
    simpa only [show n + 1 - (n - 1) = 2 by omega, show (3 : ℝ) ^ (2 : ℤ) = 9 by norm_num,
      hfit', L] using hh
  have hV : cube y n ⊆ U := (compare_cube_mono y (by omega : n ≤ n + 1)).trans hPU
  have hgrad : volumeAverageVec (cube y n) u.grad =
      cubeAverage hν m x ω (cube y n) (Pi.single k 1) := by
    ext j
    unfold cubeAverage volumeAverageVec volumeAverage
    rw [integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hV hug).mono
      fun t ht ↦ congrFun ht j)]
  obtain ⟨haa, hs, hsol⟩ := inc_local_equation hν hPU ω hu
  have hK' := H y n a' haa ν hν hs σ hσ w hsol c g
  have hgrad' : vecNorm (volumeAverageVec (cube y n) u.grad - g) ≤ K * (E + T) := by
    change vecNorm (volumeAverageVec (cube y n) u.grad - g) ≤
      K * ((3 : ℝ) ^ (-(n + 1)) * affineDistOn P u.toFun c g + T) at hK'
    rw [hfit', ← mul_assoc, ← zpow_add₀ three_ne_zero, neg_add_cancel, zpow_zero, one_mul] at hK'
    exact hK'
  have hinc := incrementVector_eq_continuousEndpoints hν hm z z' hz ϑ hr he' ω k hvc hvi
    (hva.trans huf)
  rw [hinc, inc_cell_coordinate, ← hgrad]
  have hr0 : 0 < r := (zpow_pos three_pos _).trans hr.1
  have hdif : affineEval c g b₁ - affineEval c g b₀ = r * vecDot g e' := by
    change affineEval c g (b₀ + r • e') - affineEval c g b₀ = _
    simp only [affineEval, vecDot_add_right, vecDot_smul_right]
    ring
  have hdecomp : (v b₁ - v b₀) / r - vecDot (volumeAverageVec (cube y n) u.grad) e' =
      r⁻¹ * ((v b₁ - affineEval c g b₁) - (v b₀ - affineEval c g b₀)) -
        vecDot (volumeAverageVec (cube y n) u.grad - g) e' := by
    have h := hdif
    change _ = _ - ((volumeAverageVec (cube y n) u.grad - g) ⬝ᵥ e')
    rw [sub_dotProduct]
    change _ = _ - (vecDot (volumeAverageVec (cube y n) u.grad) e' - vecDot g e')
    field_simp
    linarith only [h]
  rw [hdecomp]
  have hscale : r⁻¹ * (3 : ℝ) ^ (n + 1) ≤ 27 := by
    rw [inv_mul_eq_div, div_le_iff₀ hr0]
    have h3 : (3 : ℝ) ^ (n + 1) = 27 * 3 ^ (n - 2) := by
      conv_lhs => rw [show n + 1 = 3 + (n - 2) by omega]
      rw [zpow_add₀ three_ne_zero]
      norm_num
    rw [h3]
    exact mul_le_mul_of_nonneg_left hr.1.le (by norm_num)
  let R₀ := |v b₀ - volumeAverage (cube b₀ (n - 1)) v|
  let R₁ := |v b₁ - volumeAverage (cube b₁ (n - 1)) v|
  have hread (b : Vec d) (hb : cube b (n - 1) ⊆ P) :
      |v b - affineEval c g b| ≤ |v b - volumeAverage (cube b (n - 1)) v| +
        L * ((3 : ℝ) ^ (n + 1) * E) :=
    (abs_sub_le _ (volumeAverage (cube b (n - 1)) v) _).trans (add_le_add_right (hmean b hb) _)
  have hdot := abs_vecDot_le_vecNorm_mul_vecNorm (volumeAverageVec (cube y n) u.grad - g) e'
  rw [he', mul_one] at hdot
  have hres : |r⁻¹ * ((v b₁ - affineEval c g b₁) - (v b₀ - affineEval c g b₀))| ≤
      r⁻¹ * ((R₁ + L * ((3 : ℝ) ^ (n + 1) * E)) + (R₀ + L * ((3 : ℝ) ^ (n + 1) * E))) := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hr0.le)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hread b₁ hb₁) (hread b₀ hb₀)))
      (inv_nonneg.2 hr0.le)
  refine (abs_sub _ _).trans ((add_le_add hres (hdot.trans hgrad')).trans ?_)
  change r⁻¹ * ((R₁ + L * ((3 : ℝ) ^ (n + 1) * E)) + (R₀ + L * ((3 : ℝ) ^ (n + 1) * E))) +
    K * (E + T) ≤ r⁻¹ * (R₀ + R₁) + C * (E + T)
  calc
    _ = r⁻¹ * (R₀ + R₁) + K * (E + T) +
        2 * ((r⁻¹ * (3 : ℝ) ^ (n + 1)) * (L * E)) := by ring
    _ ≤ r⁻¹ * (R₀ + R₁) + K * (E + T) + 2 * (27 * (L * E)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hscale (mul_nonneg hL hE)) (by norm_num : (0 : ℝ) ≤ 2)) _
    _ ≤ r⁻¹ * (R₀ + R₁) + K * (E + T) + 2 * (27 * (L * (E + T))) := by gcongr; exact le_add_of_nonneg_right hT
    _ = _ := by dsimp only [C]; ring

end AnomalousScaling
