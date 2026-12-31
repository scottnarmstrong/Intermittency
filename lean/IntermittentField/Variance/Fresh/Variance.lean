module

public import AnomalousScaling.Frozen.Defs.freshMatrix
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Model.Core.Facts
public import Mathlib.Probability.Moments.Variance
import IntermittentField.Variance.Fresh.Geometry
import IntermittentField.Variance.Fresh.EfronStein
import IntermittentField.Variance.Fresh.ShellEstimates
import AnomalousScaling.Block.Block.Matrix
import AnomalousScaling.Fresh.Fresh.OneShellAverage
import AnomalousScaling.Fresh.Fresh.Ratio
import AnomalousScaling.Fresh.Fresh.SecondMoments
import AnomalousScaling.Fresh.Shell.Stationary
import AnomalousScaling.Fresh.Shell.Displays
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.Pullback.Independence
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Variance of the fresh-shell average

Step 2 of the proof of Corollary 3.12(b)
(06-genealogy.tex:184–190). The variance contribution of a shell is estimated
using the finite range of its localized solutions and their squared localization error.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02 Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Fresh
open scoped ENNReal NNReal Matrix.Norms.Elementwise ProbabilityTheory

namespace IntermittentField.Variance

private theorem integral_average_sq_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {μ : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i, MemLp (f i) 2 μ)
    {B : ℝ} (hB : ∀ i, ∫ ω, f i ω ^ 2 ∂μ ≤ B) :
    ∫ ω, ((∑ i, f i ω) / Fintype.card ι) ^ 2 ∂μ ≤ B := by
  have hN : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hm : MemLp (fun ω ↦ (∑ i, f i ω) / Fintype.card ι) 2 μ := by
    simpa only [div_eq_mul_inv, mul_comm _ ((Fintype.card ι : ℝ)⁻¹)] using
      (memLp_finsetSum Finset.univ fun i _ ↦ hf i).const_mul ((Fintype.card ι : ℝ)⁻¹)
  calc
    _ ≤ ∫ ω, (∑ i, f i ω ^ 2) / Fintype.card ι ∂μ := by
      refine integral_mono hm.integrable_sq
        ((integrable_finsetSum _ fun i _ ↦ (hf i).integrable_sq).div_const _) (fun ω ↦ ?_)
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι ↦ (1 : ℝ)) (fun i ↦ f i ω)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at h
      rw [div_pow, le_div_iff₀ hN]
      field_simp
      nlinarith only [h, hN]
    _ ≤ B := by
      rw [integral_div, integral_finsetSum _ (fun i _ ↦ (hf i).integrable_sq), div_le_iff₀ hN]
      exact (Finset.sum_le_sum fun i _ ↦ hB i).trans_eq (by simp [mul_comm])

/-- An average of square-integrable variables of variance at most `B`, each independent of all but a
proportion `p` of the others, has variance at most `p * B`. -/
theorem variance_average_le_of_range {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ι → Ω → ℝ}
    (hf : ∀ i, MemLp (f i) 2 μ) {B p : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i, variance (f i) μ ≤ B) (near : ι → ι → Prop) [DecidableRel near]
    (hp : ∀ i, ((Finset.univ.filter (near i)).card : ℝ) ≤ Fintype.card ι * p)
    (hfar : ∀ i j, ¬ near i j → IndepFun (f i) (f j) μ) :
    variance (fun ω ↦ (∑ i, f i ω) / Fintype.card ι) μ ≤ p * B := by
  have hN : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  simp_rw [div_eq_mul_inv, mul_comm _ ((Fintype.card ι : ℝ)⁻¹)]
  rw [variance_const_mul, variance_fun_sum hf]
  have hcov (i j : ι) : covariance (f i) (f j) μ ≤ if near i j then B else 0 := by
    split_ifs with h
    · have hpos := variance_nonneg (f i - f j) μ
      rw [variance_sub (hf i) (hf j)] at hpos
      linarith only [hpos, hB i, hB j]
    · exact le_of_eq ((hfar i j h).covariance_eq_zero (hf i) (hf j))
  calc
    _ ≤ (Fintype.card ι : ℝ)⁻¹ ^ 2 *
        ∑ i, ∑ j, if near i j then B else 0 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun j _ ↦ hcov i j) (sq_nonneg _)
    _ ≤ (Fintype.card ι : ℝ)⁻¹ ^ 2 * ∑ _i : ι, (Fintype.card ι : ℝ) * p * B := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (sq_nonneg _)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hp i) hB0
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      field_simp

/-- `Var f ≤ 2 Var g + 2 E (f - g)²`. -/
theorem variance_le_two_variance_add_two_error {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    variance f μ ≤ 2 * variance g μ + 2 * ∫ ω, (f ω - g ω) ^ 2 ∂μ := by
  have h₁ := variance_nonneg (g - (f - g)) μ
  have h₂ := variance_le_expectation_sq (hf.sub hg).aestronglyMeasurable
  have he : g + (f - g) = f := by abel
  rw [variance_sub hg (hf.sub hg)] at h₁
  have h₃ := variance_add hg (hf.sub hg)
  rw [he] at h₃
  change variance (f - g) μ ≤ ∫ ω, (f ω - g ω) ^ 2 ∂μ at h₂
  linarith only [h₁, h₂, h₃]

variable {d : ℕ}

/-- Interior fresh cells lie inside the ambient cube. -/
theorem freshCell_subset [NeZero d] {m : ℤ} {g : ℕ} (y : cellIndex d (m - g - 2) (m - 2)) :
    cube (latticePt (m - g - 2) y.val) (m - g - 2) ⊆ cube (0 : Vec d) m := by
  have h := cell_subset_cube (n := m - g - 2) (l := m) (z := 0) (z' := y.val)
    (by omega) (by simpa only [sub_zero] using y.property)
  have he : ((3 : ℝ) ^ (m - (g : ℤ) - 2) • fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by
    ext i
    simp
  simpa only [latticePt, he] using h

private theorem integral_lipschitz_sub_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → Mat d} {f : Mat d → ℝ} {L B : ℝ} (hf : ∀ A B, |f A - f B| ≤ L * matrixOperatorNorm (A - B))
    (hX : MemLp (fun ω ↦ f (X ω)) 2 μ) (hY : MemLp (fun ω ↦ f (Y ω)) 2 μ)
    (hm : MemLp (fun ω ↦ matrixOperatorNorm (X ω - Y ω)) 2 μ)
    (hB : ∫ ω, matrixOperatorNorm (X ω - Y ω) ^ 2 ∂μ ≤ B) :
    ∫ ω, (f (X ω) - f (Y ω)) ^ 2 ∂μ ≤ L ^ 2 * B := by
  calc
    _ ≤ ∫ ω, L ^ 2 * matrixOperatorNorm (X ω - Y ω) ^ 2 ∂μ := by
      refine integral_mono (hX.sub hY).integrable_sq (hm.integrable_sq.const_mul _) fun ω ↦ ?_
      simpa only [sq_abs, mul_pow] using
        pow_le_pow_left₀ (abs_nonneg _) (hf (X ω) (Y ω)) 2
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hB (sq_nonneg L)

private theorem operator_norm_scaled_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (a : ℝ) (X : Ω → Mat d) {B : ℝ}
    (hX : MemLp (fun ω ↦ matrixOperatorNorm (X ω)) 2 μ)
    (hB : ∫ ω, matrixOperatorNorm (X ω) ^ 2 ∂μ ≤ B) :
    MemLp (fun ω ↦ matrixOperatorNorm (a • X ω)) 2 μ ∧
      ∫ ω, matrixOperatorNorm (a • X ω) ^ 2 ∂μ ≤ a ^ 2 * B := by
  simp only [AnomalousScaling.Block.blk_matrixOperatorNorm_smul, mul_pow, sq_abs, integral_const_mul]
  exact ⟨hX.const_mul |a|, mul_le_mul_of_nonneg_left hB (sq_nonneg _)⟩

private theorem shell_decay (d : ℕ) {r z : ℤ} (hr : 0 ≤ r) (hz : 2 * z ≤ 4 - r) :
    ((3 : ℝ) ^ z) ^ d ≤ (9 : ℝ) ^ d * ((3 : ℝ) ^ (-(d : ℝ) / 2)) ^ r.toNat := by
  have hzR : 2 * (z : ℝ) ≤ 4 - (r : ℝ) := by exact_mod_cast hz
  have hz' : (z : ℝ) ≤ 2 - (r : ℝ) / 2 := by linarith only [hzR]
  have he : (3 : ℝ) ^ (2 - (r : ℝ) / 2) = 9 * (3 : ℝ) ^ (-(r : ℝ) / 2) := by
    rw [sub_eq_add_neg, ← neg_div, Real.rpow_add (by norm_num)]
    norm_num
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hz'
  rw [Real.rpow_intCast, he] at h
  refine (pow_le_pow_left₀ (zpow_nonneg (by norm_num) _) h d).trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ (-(r : ℝ) / 2)) d, ← Real.rpow_natCast _ r.toNat,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  congr 2
  have hc : (r.toNat : ℝ) = (r : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hr
  rw [hc]
  ring

private theorem exists_variance_oneShell_cellAvg_le (d : ℕ) [NeZero d]
    {cstar B : ℝ} (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → ∀ (m : ℤ) (g : ℕ), γ * g ≤ B →
    ∀ k ∈ Finset.Ioc (m - (g : ℤ)) m,
    ∀ (θ : cellIndex d (m - g - 2) (m - 2) → Mat d → ℝ) (S L : ℝ),
      (∀ y, Measurable (θ y)) → (∀ y A, |θ y A| ≤ S) →
      (∀ y A A', |θ y A - θ y A'| ≤ L * matrixOperatorNorm (A - A')) →
    variance (fun ω : ℤ → ShellField d ↦ cellAvg (cellIndex d (m - g - 2) (m - 2)) fun y ↦
      θ y ((sigmaBar M (m - g))⁻¹ • volumeAverageMat
        (cube (latticePt (m - g - 2) y.val) (m - g - 2))
        (oneShellMatrix (cube_isDomain (0 : Vec d) m) (ω k)))) M.P.toMeasure ≤
      C * L ^ 2 * γ * ((3 : ℝ) ^ (-(d : ℝ) / 2)) ^ (m - k).toNat := by
  obtain ⟨K, hK, havg⟩ := exists_psi2Norm_oneShellAverage_le d
  obtain ⟨K₀, γ₀, hK₀, hγ₀, hratio⟩ := exists_freshMatrix_shell_ratio d (B := B) hcstar
  obtain ⟨E, hE, hloc⟩ := exists_lintegral_sq_sub_trace_le d
  obtain ⟨D, hD⟩ := exists_nat_ge (1 + Real.sqrt d)
  let A := (3 * K * K₀) ^ 2
  let J := (d : ℝ) ^ 2 * E * K₀ ^ 2
  let P := (2 * (D : ℝ) + 1) ^ d
  let C := A + 2 * (P * A + J) * (9 : ℝ) ^ d
  refine ⟨C, γ₀, by dsimp [C, A, P, J]; positivity, hγ₀, ?_⟩
  intro γ hγ hsmall M hM m g hg k hk θ S L hθ hS hLip
  classical
  let n : ℤ := m - g - 2
  let ι := cellIndex d n (m - 2)
  let Ω := ℤ → ShellField d
  let μ : Measure Ω := M.P.toMeasure
  let a := (sigmaBar M (m - g))⁻¹
  let I (y : ι) := cube (latticePt n y.val) n
  let X (y : ι) (ω : Ω) : Mat d :=
    a • volumeAverageMat (I y) (oneShellMatrix (cube_isDomain (0 : Vec d) m) (ω k))
  let Y (y : ι) (ω : Ω) := θ y (X y ω)
  let hfin := finite_cellIndex_of_le (d := d) (k := n) (l := m - 2) (by dsimp [n]; omega)
  let inst : Fintype ι := hfin.fintype
  have hN : 0 < (Nat.card ι : ℝ) := by
    rw [freshShell_card_cells (show n ≤ m - 2 by dsimp [n]; omega)]
    positivity
  have : Nonempty ι := (Nat.card_pos_iff.1 (by exact_mod_cast hN)).1
  have hm (W : Set (Vec d)) (hW : IsOpen W ∧ Bornology.IsBounded W ∧ W.Nonempty)
      (y : ι) (hy : I y ⊆ W) :
      Measurable (fun ω : Ω ↦ a • volumeAverageMat (I y) (oneShellMatrix hW (ω k))) := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    exact ((measurable_average_oneShellMatrix hW (measurableSet_cube _ _) hy
      (volume_cube_pos _ _) i j).comp (measurable_pi_apply k)).const_mul a
  have hσ : 0 < sigmaBar M (m - g) := (Annealed.sigmaBar M (m - g)).2
  have hr : a * (3 : ℝ) ^ (γ * (k : ℝ)) ≤ K₀ * Real.sqrt γ := by
    dsimp [a]
    rw [← div_eq_inv_mul, div_le_iff₀ hσ, mul_comm (K₀ * Real.sqrt γ)]
    exact (hratio γ hγ hsmall M hM m g hg k hk).1
  have hr₂ := pow_le_pow_left₀ (by dsimp [a]; positivity) hr 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hγ.le] at hr₂
  have hmoment (b : Vec d) (l : ℤ) (y : ι) (hy : I y ⊆ cube b l) :
      let N := fun ω : Ω ↦ matrixOperatorNorm
        (a • volumeAverageMat (I y) (oneShellMatrix (cube_isDomain b l) (ω k)))
      MemLp N 2 μ ∧ ∫ ω, N ω ^ 2 ∂μ ≤ A * γ := by
    have hh := memLp_two_and_integral_sq_le_of_psi2Norm
      (ShellField.continuous_matrixOperatorNorm.measurable.comp
        (show Measurable (fun ω : Ω ↦ volumeAverageMat (I y) (oneShellMatrix (cube_isDomain b l)
          (ω k))) from Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
            (measurable_average_oneShellMatrix (cube_isDomain b l) (measurableSet_cube _ _) hy
              (volume_cube_pos _ _) i j).comp (measurable_pi_apply k)))
      (by positivity) (havg M γ cstar hM k l b (I y) (measurableSet_cube _ _) hy (volume_cube_pos _ _))
    obtain ⟨hmom, h⟩ := operator_norm_scaled_moment a _ hh.1 hh.2
    refine ⟨hmom, h.trans ?_⟩
    calc
      _ = (3 * K) ^ 2 * (a ^ 2 * ((3 : ℝ) ^ (γ * (k : ℝ))) ^ 2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hr₂ (sq_nonneg _)).trans_eq (by dsimp [A]; ring)
  have hY (y : ι) : MemLp (Y y) 2 μ :=
    MemLp.of_bound ((hθ y).comp (hm _ (cube_isDomain _ _) y (freshCell_subset y))).aestronglyMeasurable
      S (.of_forall fun ω ↦ hS y (X y ω))
  have havgMem (f : ι → Ω → ℝ) (hf : ∀ y, MemLp (f y) 2 μ) :
      MemLp (fun ω ↦ (∑ y, f y ω) / Fintype.card ι) 2 μ := by
    simpa only [div_eq_mul_inv, mul_comm _ ((Fintype.card ι : ℝ)⁻¹)] using
      (memLp_finsetSum Finset.univ fun i _ ↦ hf i).const_mul ((Fintype.card ι : ℝ)⁻¹)
  have htest (y : ι) {U : Ω → Mat d} (hU : MemLp (fun ω ↦ θ y (U ω)) 2 μ)
      (hmom : MemLp (fun ω ↦ matrixOperatorNorm (U ω)) 2 μ)
      (hbound : ∫ ω, matrixOperatorNorm (U ω) ^ 2 ∂μ ≤ A * γ) :
      variance (fun ω ↦ θ y (U ω)) μ ≤ L ^ 2 * (A * γ) := by
    refine (variance_sub_const hU.aestronglyMeasurable (θ y 0)).symm.le.trans
      ((variance_le_expectation_sq (hU.sub (memLp_const (θ y 0))).aestronglyMeasurable).trans ?_)
    exact integral_lipschitz_sub_sq_le (hLip y) hU (memLp_const (θ y 0))
      (by simpa only [sub_zero] using hmom) (by simpa only [sub_zero] using hbound)
  change variance (fun ω ↦ cellAvg ι (fun y ↦ Y y ω)) μ ≤ _
  simp only [cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  have hkm := (Finset.mem_Ioc.1 hk).2
  by_cases hkm' : k = m
  · rw [hkm', sub_self, Int.toNat_zero, pow_zero, mul_one]
    have htop := variance_average_le_of_range hY (B := L ^ 2 * (A * γ)) (p := 1)
      (by positivity) (fun y ↦ by
        have h := hmoment (0 : Vec d) m y (freshCell_subset y)
        exact htest y (hY y) h.1 h.2) (fun _ _ ↦ True) (by simp) (fun _ _ h ↦ (h trivial).elim)
    rw [one_mul] at htop
    refine htop.trans ?_
    calc
      L ^ 2 * (A * γ) = A * L ^ 2 * γ := by ring
      _ ≤ C * L ^ 2 * γ := by
        gcongr
        exact le_add_of_nonneg_right (by positivity)
  let s : ℤ := (k + m) / 2
  have hns : n + 2 ≤ s := by
    have hlow := (Finset.mem_Ioc.1 hk).1
    dsimp [n, s]
    omega
  have hks : k ≤ s := by dsimp [s]; omega
  have hsm : s < m := by dsimp [s]; omega
  let W (y : ι) := cube (latticePt n y.val) s
  have hgeo (y : ι) := freshShell_local_cube y.property hns hsm
  let X' (y : ι) (ω : Ω) := a • volumeAverageMat (I y)
    (oneShellMatrix (cube_isDomain (latticePt n y.val) s) (ω k))
  let Y' (y : ι) (ω : Ω) := θ y (X' y ω)
  have hY' (y : ι) : MemLp (Y' y) 2 μ :=
    MemLp.of_bound ((hθ y).comp (hm _ (cube_isDomain _ _) y (hgeo y).1)).aestronglyMeasurable
      S (.of_forall fun ω ↦ hS y (X' y ω))
  let p := P * ((3 : ℝ) ^ (s - (m - 2))) ^ d
  let near (y z : ι) : Prop := ∀ i, |z.val i - y.val i| ≤ (D : ℤ) * 3 ^ (s - n).toNat
  have hvar' : variance (fun ω ↦ (∑ y, Y' y ω) / Fintype.card ι) μ ≤ p * (L ^ 2 * (A * γ)) := by
    refine variance_average_le_of_range hY' (by positivity) (fun y ↦ ?_) near (fun y ↦ ?_)
      (fun y z hyz ↦ ?_)
    · have h := hmoment (latticePt n y.val) s y (hgeo y).1
      exact htest y (hY' y) h.1 h.2
    · simpa only [p, P, Nat.card_eq_fintype_card, Fintype.card_subtype, mul_assoc] using
        freshShell_card_neighbors_le (show n ≤ m - 2 by dsimp [n]; omega) (show n ≤ s by omega) D y.val
    · have hy (z : ι) : Measurable[sigmaLE M k (W z)] (Y' z) := by
        let _ : MeasurableSpace Ω := sigmaLE M k (W z)
        refine (hθ z).comp (Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_)
        exact (((measurable_oneShellAverage_sigmaLE M k (cube_isDomain _ _)
          (measurableSet_cube _ _) (hgeo z).1).eval (a := i)).eval (a := j)).const_mul a
      exact indep_of_indep_of_le_right
        (indep_of_indep_of_le_left
          (indep_sigmaLE M hM.2.2 k (measurableSet_cube _ _) (measurableSet_cube _ _)
            (fun _ hx _ hx' ↦ freshShell_range_le_of_not_near (by omega) hks hD hyz hx hx'))
          (hy y).comap_le)
        (hy z).comap_le
  have herror (y : ι) :
      MemLp (fun ω ↦ matrixOperatorNorm (X y ω - X' y ω)) 2 μ ∧
        ∫ ω, matrixOperatorNorm (X y ω - X' y ω) ^ 2 ∂μ ≤
          J * γ * ((3 : ℝ) ^ (k - (s - 1))) ^ d := by
    let b := E * ((3 : ℝ) ^ (γ * (k : ℝ))) ^ 2 * ((3 : ℝ) ^ (k - (s - 1))) ^ d
    have hh := oneShellAverage_sub_secondMoment_le M k (cube_isDomain (latticePt n y.val) s)
      (cube_isDomain (0 : Vec d) m) (measurableSet_cube _ _) (hgeo y).1 (freshCell_subset y)
      (volume_cube_pos _ _) (b := b) (by positivity) (fun x hx ↦ ?_)
    · obtain ⟨hmom, hh⟩ := operator_norm_scaled_moment a _ hh.1 hh.2
      simp only [X, X', ← smul_sub]
      refine ⟨hmom, hh.trans ?_⟩
      calc
        _ = ((d : ℝ) ^ 2 * E * ((3 : ℝ) ^ (k - (s - 1))) ^ d) *
            (a ^ 2 * ((3 : ℝ) ^ (γ * (k : ℝ))) ^ 2) := by dsimp [b]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hr₂ (by positivity)).trans_eq (by dsimp [J]; ring)
    · have h := (hloc M γ cstar hM k (W y) (cube (0 : Vec d) m) (cube_isDomain _ _)
        (cube_isDomain _ _) (hgeo y).2.1 x ((hgeo y).1 hx) ((3 : ℝ) ^ (s - 1))
        (by positivity) ((hgeo y).2.2 x hx)).2.1
      rw [← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)] at h
      convert h using 2
      funext ω
      congr 2
      rw [← neg_sub (oneShellMatrix (cube_isDomain (0 : Vec d) m) (ω k) x)]
      simp only [matrixOperatorNorm, map_neg, norm_neg]
  have hd (z : ℤ) (hz : 2 * z ≤ 4 - (m - k)) :=
    shell_decay d (sub_nonneg.mpr hkm) hz
  have hv := variance_le_two_variance_add_two_error (havgMem Y hY) (havgMem Y' hY')
  have herr : (∫ ω, ((∑ y, Y y ω) / Fintype.card ι -
        (∑ y, Y' y ω) / Fintype.card ι) ^ 2 ∂μ) ≤
      L ^ 2 * (J * γ * ((3 : ℝ) ^ (k - (s - 1))) ^ d) := by
    simp only [← sub_div, ← Finset.sum_sub_distrib]
    exact integral_average_sq_le (fun y ↦ (hY y).sub (hY' y)) fun y ↦
      integral_lipschitz_sub_sq_le (hLip y) (hY y) (hY' y) (herror y).1 (herror y).2
  refine hv.trans ((add_le_add (mul_le_mul_of_nonneg_left hvar' (by norm_num))
    (mul_le_mul_of_nonneg_left herr (by norm_num))).trans ?_)
  dsimp [p]
  calc
    _ ≤ 2 * (P * ((9 : ℝ) ^ d * ((3 : ℝ) ^ (-(d : ℝ) / 2)) ^ (m - k).toNat) *
          (L ^ 2 * (A * γ))) + 2 * (L ^ 2 *
        (J * γ * ((9 : ℝ) ^ d * ((3 : ℝ) ^ (-(d : ℝ) / 2)) ^ (m - k).toNat))) := by
      gcongr <;> apply hd <;> dsimp [s] <;> omega
    _ ≤ _ := by
      calc
        _ = (2 * (P * A + J) * (9 : ℝ) ^ d) * L ^ 2 * γ *
            ((3 : ℝ) ^ (-(d : ℝ) / 2)) ^ (m - k).toNat := by ring
        _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_left (by positivity)

/-- The average of bounded Lipschitz tests of the fresh matrices has variance at most
`C * L ^ 2 * γ`, uniformly over the height of the fresh interval with `γ * g ≤ B`. -/
theorem exists_variance_freshMatrix_cellAvg_le (d : ℕ) [NeZero d]
    {cstar B : ℝ} (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → ∀ (m : ℤ) (g : ℕ), γ * g ≤ B →
    ∀ (θ : cellIndex d (m - g - 2) (m - 2) → Mat d → ℝ) (S L : ℝ),
      (∀ y, Measurable (θ y)) → (∀ y A, |θ y A| ≤ S) →
      (∀ y A A', |θ y A - θ y A'| ≤ L * matrixOperatorNorm (A - A')) →
    let F := fun ω ↦ cellAvg (cellIndex d (m - g - 2) (m - 2)) fun y ↦
      θ y (freshMatrix M 0 m g (cube (latticePt (m - g - 2) y.val) (m - g - 2))
        ⟨measurableSet_cube _ _, freshCell_subset y, volume_cube_pos _ _⟩ ω)
    MemLp F 2 M.P.toMeasure ∧ variance F M.P.toMeasure ≤ C * L ^ 2 * γ := by
  obtain ⟨C, γ₀, hC, hγ₀, hshell⟩ := exists_variance_oneShell_cellAvg_le d (B := B) hcstar
  let q := (3 : ℝ) ^ (-(d : ℝ) / 2)
  have hq₀ : 0 < q := by dsimp [q]; positivity
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hd])
  refine ⟨C * (1 - q)⁻¹, γ₀, by positivity, hγ₀, ?_⟩
  intro γ hγ hsmall M hM m g hg θ S L hθ hS hLip F
  classical
  let n : ℤ := m - g - 2
  let ι := cellIndex d n (m - 2)
  let hfin := finite_cellIndex_of_le (d := d) (k := n) (l := m - 2) (by dsimp [n]; omega)
  let _ : Fintype ι := hfin.fintype
  let K := Finset.Ioc (m - (g : ℤ)) m
  let μ := M.P.toMeasure
  let a := (sigmaBar M (m - g))⁻¹
  let A (y : ι) (z : ShellField d) := a • volumeAverageMat
    (cube (latticePt n y.val) n) (oneShellMatrix (cube_isDomain (0 : Vec d) m) z)
  have hA (y : ι) : Measurable (A y) := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (measurable_average_oneShellMatrix (cube_isDomain _ _) (measurableSet_cube _ _)
      (freshCell_subset y) (volume_cube_pos _ _) i j).const_mul a
  let f (x : K → ShellField d) := cellAvg ι fun y ↦ θ y (∑ k : K, A y (x k))
  have hm (u : ι → Mat d → ℝ) (hu : ∀ y, Measurable (u y))
      {Z : Type} [MeasurableSpace Z] {T : ι → Z → Mat d} (hT : ∀ y, Measurable (T y)) :
      Measurable (fun z ↦ cellAvg ι fun y ↦ u y (T y z)) := by
    simp only [cellAvg, finsum_eq_sum_of_fintype]
    exact (Finset.measurable_sum _ fun y _ ↦ (hu y).comp (hT y)).div_const _
  have hf : Measurable f := by
    refine hm θ hθ (T := fun y (x : K → ShellField d) ↦ ∑ k : K, A y (x k)) fun y ↦ ?_
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    simpa only [Matrix.sum_apply, Function.comp_apply] using
      Finset.measurable_sum Finset.univ (fun (k : K) _ ↦
        (((hA y).eval (a := i)).eval (a := j)).comp (measurable_pi_apply k))
  have hb (x : K → ShellField d) : ‖f x‖ ≤ S := by
    change |cellAvg ι (fun y ↦ θ y (∑ k : K, A y (x k)))| ≤ S
    simp only [cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
    have hN : 0 < (Fintype.card ι : ℝ) := by
      rw [← Nat.card_eq_fintype_card, freshShell_card_cells (show n ≤ m - 2 by dsimp [n]; omega)]
      positivity
    rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun y _ ↦ hS y _).trans_eq (by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm]
        rfl))
  let R (ω : ℤ → ShellField d) (k : K) := ω k.val
  let ν (k : K) := μ.map (fun ω : ℤ → ShellField d ↦ ω k.val)
  have hR : Measurable R := Measurable.of_eval fun k ↦ measurable_pi_apply k.val
  have : ∀ k : K, IsProbabilityMeasure (ν k) := fun k ↦
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply k.val).aemeasurable).2 inferInstance
  have hlaw : μ.map R = Measure.pi ν :=
    (M.shellPrefix.independent.precomp (g := fun k : K ↦ k.val) Subtype.val_injective).map_fun_eq_pi_map
      (fun _ ↦ (measurable_pi_apply _).aemeasurable)
  have hF : F =ᵐ[μ] f ∘ R := by
    filter_upwards [freshMatrix_eq_sum_oneShellMatrix M] with ω hω
    dsimp [F, f, Function.comp_def]
    congr 1
    funext y
    rw [hω, ← Finset.smul_sum, ← Finset.sum_attach]
  refine ⟨(MemLp.of_bound (hf.comp hR).aestronglyMeasurable S (.of_forall fun ω ↦ hb (R ω))).ae_eq
    hF.symm, ?_⟩
  rw [variance_congr hF, ← variance_map hf.aemeasurable hR.aemeasurable, hlaw]
  refine (variance_pi_le_sum_integral_variance_update ν f hf hb).trans ?_
  have hslice (k : K) (x : K → ShellField d) :
      variance (fun z ↦ f (Function.update x k z)) (ν k) ≤ C * L ^ 2 * γ * q ^ (m - k.val).toNat := by
    let θ' (y : ι) (Z : Mat d) := θ y ((∑ j ∈ Finset.univ.erase k, A y (x j)) + Z)
    have hθ' (y : ι) : Measurable (θ' y) := (hθ y).comp (Measurable.of_eval fun i ↦
      Measurable.of_eval fun j ↦ measurable_const.add ((measurable_pi_apply j).comp
        (measurable_pi_apply i)))
    have he (z : ShellField d) : f (Function.update x k z) = cellAvg ι fun y ↦ θ' y (A y z) := by
      dsimp [f, θ']
      congr 1
      funext y
      congr 1
      change (∑ j : K, A y (Function.update x k z j)) =
        (∑ j ∈ Finset.univ.erase k, A y (x j)) + A y z
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp_rw [he]
    rw [variance_map (hm θ' hθ' hA).aemeasurable (measurable_pi_apply k.val).aemeasurable]
    exact hshell γ hγ hsmall M hM m g hg k.val k.property θ' S L hθ'
      (fun y Z ↦ hS y ((∑ j ∈ Finset.univ.erase k, A y (x j)) + Z))
      (fun y Z Z' ↦ by
        dsimp only [θ']
        simpa only [add_sub_add_left_eq_sub] using hLip y
          ((∑ j ∈ Finset.univ.erase k, A y (x j)) + Z)
          ((∑ j ∈ Finset.univ.erase k, A y (x j)) + Z'))
  calc
    _ ≤ ∑ k : K, C * L ^ 2 * γ * q ^ (m - k.val).toNat :=
      Finset.sum_le_sum fun k _ ↦ (integral_mono_of_nonneg
        (.of_forall fun x ↦ variance_nonneg _ _) (integrable_const _) (.of_forall (hslice k))).trans_eq
        (by simp)
    _ = C * L ^ 2 * γ * ∑ k : K, q ^ (m - k.val).toNat := by rw [Finset.mul_sum]
    _ ≤ _ := by
      have hinj : Function.Injective (fun k : K ↦ (m - k.val).toNat) := by
        intro i j h
        have hi := (Finset.mem_Ioc.1 i.property).2
        have hj := (Finset.mem_Ioc.1 j.property).2
        apply Subtype.ext
        change (m - i.val).toNat = (m - j.val).toNat at h
        omega
      have hsum : ∑ k : K, q ^ (m - k.val).toNat ≤ (1 - q)⁻¹ := by
        rw [← tsum_geometric_of_lt_one hq₀.le hq₁, ← Finset.sum_image hinj.injOn]
        exact Summable.sum_le_tsum _ (fun j _ ↦ pow_nonneg hq₀.le j)
          (summable_geometric_of_lt_one hq₀.le hq₁)
      calc
        _ ≤ C * L ^ 2 * γ * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = _ := by ring

end IntermittentField.Variance
