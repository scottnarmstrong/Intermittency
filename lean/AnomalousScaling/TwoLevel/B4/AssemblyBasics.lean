module

public import AnomalousScaling.TwoLevel.Defs.Solutions
public import AnomalousScaling.TwoLevel.Defs.Box
public import AnomalousScaling.TwoLevel.Defs.Partition
public import AnomalousScaling.Frozen.Defs.pairIndex
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section4.Support.NormalizedL2
import AnomalousScaling.Weighted.Basic.Homogeneity
import AnomalousScaling.Model.BlockLinear.Linearity
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.B12.ConfigDipoles
import AnomalousScaling.TwoLevel.Dipole.Representer
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.LocalStability.Exact.Adjoint
import AnomalousScaling.Prelim.CountGeo.Paths

/-!
# Representatives and oscillations for the assembly of Theorem 9.2(b)

Elementary facts used when the window estimates, which are stated for unit slopes, are applied to
the three chains (`sections/09-two-levels.tex:552-562`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open DivergenceFormProcess.Form
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

theorem twoRem_vecNorm_smul (t : ℝ) (v : Vec d) : vecNorm (t • v) = |t| * vecNorm v := by
  unfold vecNorm
  rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

/-- Every vector is its length times a unit vector. -/
theorem twoRem_exists_unit [NeZero d] (v : Vec d) :
    ∃ e : Vec d, vecNorm e = 1 ∧ v = vecNorm v • e := by
  rcases eq_or_ne v 0 with h | h
  · refine ⟨basisVec 0, ?_, ?_⟩
    · refine (pow_eq_one_iff_of_nonneg (vecNorm_nonneg _) two_ne_zero).1 ?_
      rw [vecNorm_sq_eq_vecNormSq]
      simp [vecNormSq, vecDot, basisVec, Pi.single_apply]
    · have h0 : vecNorm (0 : Vec d) = 0 := by simp [vecNorm]
      rw [h, h0, zero_smul]
  · have hpos : vecNorm v ≠ 0 := by
      simp only [vecNorm, ne_eq, norm_eq_zero, WithLp.toLp_eq_zero]
      exact h
    refine ⟨(vecNorm v)⁻¹ • v, ?_, (smul_inv_smul₀ hpos v).symm⟩
    rw [twoRem_vecNorm_smul, abs_of_nonneg (inv_nonneg.2 (vecNorm_nonneg v)),
      inv_mul_cancel₀ hpos]

/-- The solution with affine datum has an `H¹` representative with its equation and its
boundary condition. -/
theorem twoRem_exists_solution_rep [NeZero d] (z : Vec d) (l : ℤ) (a : CoeffField d)
    (ha : IsUniformlyElliptic (cube z l) a) (ξ : Vec d) :
    ∃ u : H1Function (cube z l),
      u.toFun =ᵐ[volume.restrict (cube z l)]
        solutionFun (cube z l) (cube_isDomain z l) a ha ξ 0 ∧
      IsDivFormWeakSolutionOn a (cube z l) u 0 ∧
      ∃ w : H10Function (cube z l), w.toH1Function.toFun =ᵐ[volume.restrict (cube z l)]
        fun x ↦ u.toFun x - vecDot ξ x := by
  obtain ⟨u, ⟨ψ, hψ⟩, hu, -, heq⟩ := Weighted.exists_h1_of_isWeakSolution
    (LocalStability.isOpenBoundedConvexDomain_cube z l)
    ((eq_solution_iff _ (cube_isDomain z l) a ha ξ 0 _).1 rfl)
  refine ⟨u, hu, isDivFormWeakSolutionOn_def.2 fun φ ↦ (heq φ).trans (congrArg Neg.neg ?_), ψ,
    .of_forall fun x ↦ by rw [hψ]; exact (add_sub_cancel_left _ _).symm⟩
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict (cube z l))] with x hx
  rw [hx]

/-- The solution with zero forcing is linear in the slope. -/
theorem twoRem_solutionFun_smul [NeZero d] (z : Vec d) (l : ℤ) (a : CoeffField d)
    (ha : IsUniformlyElliptic (cube z l) a) (t : ℝ) (e : Vec d) :
    solutionFun (cube z l) (cube_isDomain z l) a ha (t • e) 0 =ᵐ[volume.restrict (cube z l)]
      fun x ↦ t * solutionFun (cube z l) (cube_isDomain z l) a ha e 0 x := by
  have hD := cube_isDomain z l
  have hzero : solutionZeroTrace (cube z l) hD a ha 0 0 = 0 := by
    have h := Model.solutionZeroTrace_smul_add hD ha 1 0 0 0 0
    simp only [one_smul, add_zero] at h
    exact left_eq_add.1 h
  have hlin : solutionZeroTrace (cube z l) hD a ha (t • e) 0 =
      t • solutionZeroTrace (cube z l) hD a ha e 0 := by
    have h := Model.solutionZeroTrace_smul_add hD ha t e 0 0 0
    simp only [add_zero, smul_zero, hzero] at h
    exact h
  unfold solutionFun
  rw [hlin, map_smul]
  filter_upwards [Lp.coeFn_smul t (ZeroTraceSobolev.toL2
    (solutionZeroTrace (cube z l) hD a ha e 0))] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul, vecDot_smul_left, mul_add]

/-- The grandchild centre is deep inside the child and the parent. -/
theorem twoRem_cube_grandchild_subset {n L' L m : ℤ} (hLm : L < m)
    (i : pairIndex d n L' L m) :
    cube (latticePt n i.1.2) (m - 1) ⊆ cube (latticePt n (0 : Fin d → ℤ)) m ∧
      cube (latticePt n i.1.2) (L - 1) ⊆ cube (latticePt n i.1.1) L := by
  obtain ⟨h1, h2⟩ := twoLevel_pairIndex_centre_bounds hLm i
  have hb (z : Vec d) (l : ℤ) : cube z l = Metric.ball z ((3 : ℝ) ^ l / 2) :=
    azDipole_cube_eq_ball z l
  have h3 (l : ℤ) : (3 : ℝ) ^ (l - 1) = (3 : ℝ) ^ l / 3 := by
    rw [zpow_sub_one₀ three_ne_zero, div_eq_mul_inv]
  have h9 (l : ℤ) : (3 : ℝ) ^ (l - 2) = (3 : ℝ) ^ l / 9 := by
    rw [zpow_sub₀ three_ne_zero, div_eq_mul_inv, div_eq_mul_inv]
    norm_num
  constructor
  · rw [hb, hb, twoLevel_latticePt_zero]
    refine Metric.ball_subset_ball' ?_
    rw [dist_zero_right, h3]
    rw [h9] at h1
    linarith only [h1, zpow_pos (three_pos (α := ℝ)) m]
  · rw [hb, hb]
    refine Metric.ball_subset_ball' ?_
    rw [dist_eq_norm, h3]
    rw [h9] at h2
    linarith only [h2, zpow_pos (three_pos (α := ℝ)) L]

theorem twoRem_centre_mem_cube (z : Vec d) (l : ℤ) : z ∈ cube z l :=
  mem_cube_iff_norm_sub_lt.2 (by
    rw [sub_self, norm_zero]
    exact div_pos (zpow_pos three_pos _) two_pos)

/-- The cube oscillation is absolutely homogeneous. -/
theorem twoRem_cubeOscillation_const_mul (U : Set (Vec d)) (l : ℤ) (t : ℝ) (φ : Vec d → ℝ) :
    cubeOscillation U l (fun x ↦ t * φ x) = |t| * cubeOscillation U l φ := by
  have ha : volumeAverage U (fun x ↦ t * φ x) = t * volumeAverage U φ := by
    unfold volumeAverage
    rw [integral_const_mul, mul_left_comm]
  unfold cubeOscillation
  rw [ha]
  simp only [← mul_sub]
  rw [normalizedL2On_const_mul, mul_left_comm]

theorem twoRem_averagedOscillation_const_mul (z : Vec d) (mΞ l : ℤ) (t : ℝ) (φ : Vec d → ℝ)
    (V : Set (Vec d)) :
    averagedOscillation z mΞ l (fun x ↦ t * φ x) V = |t| * averagedOscillation z mΞ l φ V := by
  unfold averagedOscillation
  have h : volumeAverage V (fun x ↦
        cubeOscillation (cube x l ∩ cube z mΞ) (min l mΞ) (fun y ↦ t * φ y) ^ 2) =
      t ^ 2 * volumeAverage V fun x ↦
        cubeOscillation (cube x l ∩ cube z mΞ) (min l mΞ) φ ^ 2 := by
    unfold volumeAverage
    simp only [twoRem_cubeOscillation_const_mul, mul_pow, sq_abs]
    rw [integral_const_mul, mul_left_comm]
  rw [h, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

/-- A bound for the oscillations on the boxes of a cube bounds the averaged oscillations. -/
theorem twoRem_averagedOscillation_le_of_boxes {z : Vec d} {mΞ l c : ℤ} {V : Set (Vec d)}
    (hV : MeasurableSet V) (hVΞ : V ⊆ cube z mΞ) (hl : c - 1 ≤ min l mΞ) {φ : Vec d → ℝ}
    {B : ℝ≥0∞} (H : ∀ (U : Set (Vec d)) (i : ℤ), IsBox U i → U ⊆ cube z mΞ → c - 1 ≤ i →
      ENNReal.ofReal (cubeOscillation U i φ) ≤ B) :
    ENNReal.ofReal (averagedOscillation z mΞ l φ V) ≤ B := by
  rcases eq_or_ne B ⊤ with hB | hB
  · rw [hB]
    exact le_top
  rw [← ENNReal.ofReal_toReal hB]
  refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_left ENNReal.toReal_nonneg).2 ?_)
  have hVfin : volume V < ⊤ :=
    (measure_mono hVΞ).trans_lt (cube_isDomain z mΞ).2.1.measure_lt_top
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hVfin.ne
  have hpt : ∀ x ∈ V,
      cubeOscillation (cube x l ∩ cube z mΞ) (min l mΞ) φ ^ 2 ≤ B.toReal ^ 2 := by
    intro x hx
    have h0 : 0 ≤ cubeOscillation (cube x l ∩ cube z mΞ) (min l mΞ) φ :=
      mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)
    have h := H _ _ (isBox_cube_inter (hVΞ hx) l) Set.inter_subset_right hl
    exact pow_le_pow_left₀ h0 ((ENNReal.ofReal_le_iff_le_toReal hB).1 h) 2
  have hint := integral_mono_of_nonneg (μ := volume.restrict V)
    (.of_forall fun x ↦ sq_nonneg (cubeOscillation (cube x l ∩ cube z mΞ) (min l mΞ) φ))
    (integrable_const (B.toReal ^ 2)) (ae_restrict_of_forall_mem hV hpt)
  rw [setIntegral_const, smul_eq_mul, measureReal_def] at hint
  unfold volumeAverage
  refine (mul_le_mul_of_nonneg_left hint (inv_nonneg.2 ENNReal.toReal_nonneg)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (sq_nonneg _) inv_mul_le_one

/-- The weighted oscillation sum is quadratic in the function. -/
theorem twoRem_weightedOscillation_const_mul (z : Vec d) (mΞ i : ℤ) (t : ℝ) (ht : 0 ≤ t)
    (φ : Vec d → ℝ) (V : Set (Vec d)) {B : ℝ≥0∞}
    (H : ∑' l : {l : ℤ // l ≤ i}, ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((i - l : ℤ) : ℝ)) *
      averagedOscillation z mΞ l φ V ^ 2) ≤ B ^ 2) :
    ∑' l : {l : ℤ // l ≤ i}, ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((i - l : ℤ) : ℝ)) *
      averagedOscillation z mΞ l (fun x ↦ t * φ x) V ^ 2) ≤ (ENNReal.ofReal t * B) ^ 2 := by
  have h : ∀ l : {l : ℤ // l ≤ i},
      ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((i - l : ℤ) : ℝ)) *
        averagedOscillation z mΞ l (fun x ↦ t * φ x) V ^ 2) =
      ENNReal.ofReal t ^ 2 * ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((i - l : ℤ) : ℝ)) *
        averagedOscillation z mΞ l φ V ^ 2) := by
    intro l
    rw [twoRem_averagedOscillation_const_mul, abs_of_nonneg ht, ← ENNReal.ofReal_pow ht,
      ← ENNReal.ofReal_mul (sq_nonneg t)]
    congr 1
    ring
  simp only [h]
  rw [ENNReal.tsum_mul_left, mul_pow]
  exact mul_le_mul' le_rfl H

end AnomalousScaling.TwoLevel
