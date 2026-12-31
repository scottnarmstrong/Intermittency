module

public import AZCondensed.Frozen.Defs.threeScaleLadder
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Scale arithmetic and moment conversions in the scalar bias calculation. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Slopes

theorem band_row_top_triple (n g₀ h : ℤ) (J k : ℕ) (hJ : 64 ≤ J) (hk : 3 * J ≤ k)
    (hh : 0 ≤ h) (hg₀ : n + 2 ≤ g₀) :
    let m := ladderScale g₀ h k
    let L := m - h
    let c := m - ((J : ℤ) + 1) * h
    (threeScaleLadder n g₀ h J k)[0]? = some m ∧
    (threeScaleLadder n g₀ h J k)[1]? = some L ∧
    (threeScaleLadder n g₀ h J k)[2]? = some c := by
  intro m L c
  have hcut : n + 2 + (J : ℤ) * h ≤ m - h - (J : ℤ) * h := by
    have H := mul_nonneg (show 0 ≤ (k : ℤ) - (1 + 2 * J) by omega) hh
    dsimp only [m, ladderScale]
    linarith only [H, hg₀]
  have h := show m - h - (J : ℤ) * h = c by dsimp only [c]; ring
  refine ⟨rfl, rfl, ?_⟩
  have hkpos : 0 < k := by omega
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
  unfold threeScaleLadder
  simp only [List.range_succ_eq_map, List.map_cons, Nat.cast_zero, zero_add, one_mul,
    List.cons_append, List.nil_append, List.getElem?_cons_succ]
  rw [List.filter_cons, ite_eq_left (decide_eq_true hcut), List.cons_append, List.getElem?_cons_zero, h]

theorem band_row_eLpNorm_norm_two_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hm : AEStronglyMeasurable X μ) (hX : ∀ ω, 0 ≤ X ω) :
    eLpNorm X 2 μ = (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hm]
  simp only [ENNReal.toReal_ofNat, Real.enorm_of_nonneg (hX _)]

/-- Dropping the nonnegative part of the weight decreases the second moment. -/
theorem band_row_eLpNorm_two_le_weighted {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Z : Ω → ℝ} (hm : AEStronglyMeasurable X μ) (hX : ∀ ω, 0 ≤ X ω) (hZ : ∀ ω, 0 ≤ Z ω) :
    eLpNorm X 2 μ ≤
      (∫⁻ ω, ENNReal.ofReal (1 + Z ω) * (ENNReal.ofReal (X ω)) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [band_row_eLpNorm_norm_two_eq hm hX]
  refine ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦ ?_) (by norm_num)
  have hz : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + Z ω) := by
    simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (hZ ω) : (1 : ℝ) ≤ 1 + Z ω))
  exact le_mul_of_one_le_left' hz

/-- The expected slope entry can be estimated by its difference from a
centered matrix. -/
theorem band_row_abs_integral_matrix_entry_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S T : Ω → Mat d} {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ i j : Fin d, Integrable (fun ω ↦ T ω i j) μ ∧ (∫ ω, T ω i j ∂μ) = 0)
    (hm : AEMeasurable (fun ω ↦ S ω - T ω) μ)
    (hD : eLpNorm (fun ω ↦ matrixOperatorNorm (S ω - T ω)) 2 μ ≤ ENNReal.ofReal C)
    (i j : Fin d) : |∫ ω, S ω i j ∂μ| ≤ C := by
  let F (ω : Ω) := S ω i j - T ω i j
  let X (ω : Ω) := matrixOperatorNorm (S ω - T ω)
  have hX : MemLp X 2 μ := hD.trans_lt ENNReal.ofReal_lt_top
  have hf : AEStronglyMeasurable F μ :=
    ((measurable_pi_apply j).comp_aemeasurable
      ((measurable_pi_apply i).comp_aemeasurable hm)).aestronglyMeasurable
  have hi : Integrable F μ := (hX.integrable (by norm_num)).mono' hf
    (.of_forall fun ω ↦ abs_entry_le_matrixOperatorNorm (S ω - T ω) i j)
  have hA : (∫ ω, S ω i j ∂μ) = ∫ ω, F ω ∂μ := by
    have he (ω : Ω) : S ω i j = F ω + T ω i j := (sub_add_cancel _ _).symm
    simp_rw [he]
    rw [integral_add hi (hT i j).1, (hT i j).2, add_zero]
  rw [hA]
  apply (ENNReal.ofReal_le_ofReal_iff hC).1
  calc
    _ = ‖∫ ω, F ω ∂μ‖ₑ := (Real.enorm_eq_ofReal_abs _).symm
    _ ≤ ∫⁻ ω, ‖F ω‖ₑ ∂μ := enorm_integral_le_lintegral_enorm F
    _ ≤ eLpNorm X 1 μ := by
      rw [eLpNorm_one_eq_lintegral_enorm hX.aestronglyMeasurable]
      apply lintegral_mono
      intro ω
      change ‖F ω‖ₑ ≤ ‖X ω‖ₑ
      rw [Real.enorm_eq_ofReal_abs, Real.enorm_of_nonneg (matrixOperatorNorm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (abs_entry_le_matrixOperatorNorm (S ω - T ω) i j)
    _ ≤ _ := (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans hD

/-- A finite sum of centered, integrable matrices is centered entrywise,
also when the sum represents the field only almost everywhere. -/
theorem band_row_integral_entry_eq_zero_of_ae_sum {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} (s : Finset ι) (G : ι → Ω → Mat d) (T : Ω → Mat d)
    (hG : ∀ r ∈ s, Integrable (G r) μ ∧ (∫ ω, G r ω ∂μ) = 0)
    (heq : ∀ᵐ ω ∂μ, T ω = ∑ r ∈ s, G r ω) (i j : Fin d) :
    Integrable (fun ω ↦ T ω i j) μ ∧ (∫ ω, T ω i j ∂μ) = 0 := by
  let E : Mat d →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  have he (r : ι) (hr : r ∈ s) :
      Integrable (fun ω ↦ G r ω i j) μ ∧ (∫ ω, G r ω i j ∂μ) = 0 :=
    ⟨E.integrable_comp (hG r hr).1,
      (E.integral_comp_comm (hG r hr).1).trans ((congrArg E (hG r hr).2).trans (map_zero E))⟩
  have hp : (fun ω ↦ T ω i j) =ᵐ[μ] (fun ω ↦ ∑ r ∈ s, G r ω i j) :=
    heq.mono fun ω h ↦ by simpa only [Matrix.sum_apply] using congrFun (congrFun h i) j
  refine ⟨(integrable_finsetSum _ (fun r hr ↦ (he r hr).1)).congr hp.symm, ?_⟩
  rw [integral_congr_ae hp, integral_finsetSum _ (fun r hr ↦ (he r hr).1)]
  exact Finset.sum_eq_zero fun r hr ↦ (he r hr).2

/-- The local range absorbs the term (pgamma) on the scale (sqrt{gamma/h}). -/
theorem band_row_p_gamma_le_sqrt_ratio {p γ h : ℝ} (hp : 0 ≤ p) (hγ : 0 < γ) (hh : 0 < h)
    (hlocal : p ^ 2 * γ * h ≤ 1) : p * γ ≤ Real.sqrt (γ / h) := by
  apply (sq_le_sq₀ (mul_nonneg hp hγ.le) (Real.sqrt_nonneg _)).mp
  rw [mul_pow, Real.sq_sqrt (div_nonneg hγ.le hh.le), le_div_iff₀ hh]
  calc
    _ = γ * (p ^ 2 * γ * h) := by ring
    _ ≤ γ := (mul_le_mul_of_nonneg_left hlocal hγ.le).trans_eq (mul_one _)

end AZCondensed.Slopes
