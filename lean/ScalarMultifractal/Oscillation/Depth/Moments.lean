module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeFaceGrad
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.WindowAB.CubicMaximum
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import ScalarMultifractal.Oscillation.Depth.Pointwise

/-!
# Minkowski's inequality for the oscillations over cells

`sections/06-pressure.tex:121` (Step 3 of the proof of Proposition 6.5(a)). Minkowski's inequality for the measure
`∑_I |I| δ_I ⊗ ℙ`, applied to the deterministic bound of Step 1:
`V(m, K) ≤ C_d ∑_j (j+1) 3^{-j} (∑_I |I| 𝔼 L_j(I)^p)^{1/p}`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Oscillation.Depth

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Minkowski's inequality for a series and the measure `∑_{i ∈ S} w_i δ_i ⊗ μ`. -/
theorem rpow_sum_lintegral_tsum_le {ι : Type*} (μ : Measure Ω) (S : Finset ι) (w : ι → ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p)
    (f : ℕ → ι → Ω → ℝ≥0∞) (hf : ∀ j, ∀ i ∈ S, AEMeasurable (f j i) μ) :
    (∑ i ∈ S, w i * ∫⁻ ω, (∑' j, f j i ω) ^ p ∂μ) ^ (1 / p) ≤
      ∑' j, (∑ i ∈ S, w i * ∫⁻ ω, f j i ω ^ p ∂μ) ^ (1 / p) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let _ : MeasurableSpace S := ⊤
  let g (j : ℕ) (x : S × Ω) : ℝ≥0∞ := (hf j x.1 x.1.2).mk _ x.2
  have hg (j : ℕ) : Measurable (g j) := measurable_from_prod_countable_right fun i ↦ (hf j i i.2).measurable_mk
  let ρ : Measure (S × Ω) := ∑ i : S, w i • μ.map (Prod.mk i)
  have hρ (F : S × Ω → ℝ≥0∞) (hF : Measurable F) : ∫⁻ x, F x ∂ρ = ∑ i : S, w i * ∫⁻ ω, F (i, ω) ∂μ := by
    rw [lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lintegral_smul_measure, lintegral_map hF measurable_prodMk_left, smul_eq_mul]
  have hnorm (F : S × Ω → ℝ≥0∞) (hF : Measurable F) :
      eLpNorm F (ENNReal.ofReal p) ρ = (∑ i : S, w i * ∫⁻ ω, F (i, ω) ^ p ∂μ) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
      hF.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    simp only [enorm_eq_self]
    rw [hρ _ (hF.pow_const p)]
  have h := TwoLevel.windowAB_eLpNorm_tsum_le (μ := ρ) hg (ENNReal.one_le_ofReal.2 hp) ENNReal.ofReal_ne_top
  rw [hnorm _ (Measurable.tsum hg)] at h
  simp only [hnorm _ (hg _)] at h
  have hl : ∑ i ∈ S, w i * ∫⁻ ω, (∑' j, f j i ω) ^ p ∂μ = ∑ i : S, w i * ∫⁻ ω, (∑' j, g j (i, ω)) ^ p ∂μ := by
    rw [← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (w i * ·) (lintegral_congr_ae ?_)
    filter_upwards [ae_all_iff.2 fun j ↦ (hf j i i.2).ae_eq_mk] with ω hω
    exact congrArg (· ^ p) (tsum_congr hω)
  have hr (j : ℕ) : ∑ i ∈ S, w i * ∫⁻ ω, f j i ω ^ p ∂μ = ∑ i : S, w i * ∫⁻ ω, g j (i, ω) ^ p ∂μ := by
    rw [← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (w i * ·) (lintegral_congr_ae ?_)
    filter_upwards [(hf j i i.2).ae_eq_mk] with ω hω
    exact congrArg (· ^ p) hω
  simpa only [hl, hr] using h

/-- A bound `f_i ≤ t H` for all `i ∈ S` passes to the weighted norm when the weights sum to at most one. -/
theorem rpow_sum_lintegral_le_of_le {ι : Type*} (μ : Measure Ω) {S : Finset ι} {w : ι → ℝ≥0∞} (hw : ∑ i ∈ S, w i ≤ 1)
    {p : ℝ} (hp : 0 < p) {f : ι → Ω → ℝ≥0∞} {H : Ω → ℝ≥0∞} {t : ℝ≥0∞} (ht : t ≠ ⊤)
    (hf : ∀ i ∈ S, ∀ᵐ ω ∂μ, f i ω ≤ t * H ω) :
    (∑ i ∈ S, w i * ∫⁻ ω, f i ω ^ p ∂μ) ^ (1 / p) ≤ t * (∫⁻ ω, H ω ^ p ∂μ) ^ (1 / p) := by
  have hi : ∀ i ∈ S, ∫⁻ ω, f i ω ^ p ∂μ ≤ t ^ p * ∫⁻ ω, H ω ^ p ∂μ := fun i hi ↦ by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ht)]
    refine lintegral_mono_ae ((hf i hi).mono fun ω h ↦ ?_)
    exact (ENNReal.rpow_le_rpow h hp.le).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hp.le)
  have h : ∑ i ∈ S, w i * ∫⁻ ω, f i ω ^ p ∂μ ≤ t ^ p * ∫⁻ ω, H ω ^ p ∂μ :=
    (Finset.sum_le_sum fun i h ↦ mul_le_mul' le_rfl (hi i h)).trans <| by
      rw [← Finset.sum_mul]; exact mul_le_of_le_one_left zero_le hw
  refine (ENNReal.rpow_le_rpow h (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- **Steps 1 and 3.** For random continuous functions `u` whose face gradients on the cells are `G` almost surely
(`G c n ω = 𝔹_Q(ω) ξ` for `u = u_ξ`), finitely many cells `I` of scale `-m`, weights `w_I` and `p ≥ 1`,
`(∑_I w_I 𝔼 (3^m osc_I u)^p)^{1/p} ≤ C_d ∑_j (j+1) 3^{-j} (∑_I w_I 𝔼 L_j(I)^p)^{1/p}`. -/
theorem exists_rpow_sum_osc_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (u : Ω → Vec d → ℝ) (G : Vec d → ℤ → Ω → Vec d),
      (∀ ω, Continuous (u ω)) → (∀ᵐ ω ∂μ, ∀ c n, cubeFaceGrad c n (u ω) = G c n ω) →
      ∀ (m : ℕ) (S : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℝ≥0∞) (p : ℝ), 1 ≤ p →
        (∀ z ∈ S, ∀ j : ℕ, ∀ y ∈ cellIndex d (-((m : ℤ) + j)) (-(m : ℤ)), AEMeasurable (fun ω ↦ ENNReal.ofReal
          (vecNorm (G (latticePt (-(m : ℤ)) z + latticePt (-((m : ℤ) + j)) y) (-((m : ℤ) + j)) ω))) μ) →
        (∑ z ∈ S, w z * ∫⁻ ω, (ENNReal.ofReal ((3 : ℝ) ^ m) *
            Metric.ediam (u ω '' cube (latticePt (-(m : ℤ)) z) (-(m : ℤ)))) ^ p ∂μ) ^ (1 / p) ≤
          ENNReal.ofReal C * ∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 1) * (3 : ℝ) ^ (-(j : ℤ))) *
            (∑ z ∈ S, w z * ∫⁻ ω, (⨆ y ∈ cellIndex d (-((m : ℤ) + j)) (-(m : ℤ)), ENNReal.ofReal (vecNorm
              (G (latticePt (-(m : ℤ)) z + latticePt (-((m : ℤ) + j)) y) (-((m : ℤ) + j)) ω))) ^ p ∂μ) ^ (1 / p) := by
  obtain ⟨C, hC, H⟩ := exists_osc_le_tsum d
  refine ⟨C, hC, fun {Ω} _ μ u G hu hG m S w p hp hm ↦ ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hinv : (0 : ℝ) ≤ 1 / p := by positivity
  let L (j : ℕ) (z : Fin d → ℤ) (ω : Ω) : ℝ≥0∞ := ⨆ y ∈ cellIndex d (-((m : ℤ) + j)) (-(m : ℤ)), ENNReal.ofReal (vecNorm
    (G (latticePt (-(m : ℤ)) z + latticePt (-((m : ℤ) + j)) y) (-((m : ℤ) + j)) ω))
  let c (j : ℕ) : ℝ≥0∞ := ENNReal.ofReal C * ENNReal.ofReal (((j : ℝ) + 1) * (3 : ℝ) ^ (-(j : ℤ)))
  have hc (j : ℕ) : c j ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hL (j : ℕ) : ∀ z ∈ S, AEMeasurable (L j z) μ := fun z hz ↦
    AEMeasurable.biSup _ (finite_cellIndex d _ _).countable fun y hy ↦ hm z hz j y hy
  have hosc : ∀ᵐ ω ∂μ, ∀ z, ENNReal.ofReal ((3 : ℝ) ^ m) * Metric.ediam (u ω '' cube (latticePt (-(m : ℤ)) z) (-(m : ℤ))) ≤
      ∑' j, c j * L j z ω := by
    filter_upwards [hG] with ω hω z
    have h := H (u ω) (hu ω) m z
    simp only [hω, zpow_natCast] at h
    refine (mul_le_mul' le_rfl (Metric.ediam_mono (Set.image_mono subset_closure))).trans (h.trans_eq ?_)
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun j ↦ (mul_assoc _ _ _).symm
  calc _ ≤ (∑ z ∈ S, w z * ∫⁻ ω, (∑' j, c j * L j z ω) ^ p ∂μ) ^ (1 / p) := by
        refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun z _ ↦ mul_le_mul' le_rfl (lintegral_mono_ae ?_)) hinv
        exact hosc.mono fun ω h ↦ ENNReal.rpow_le_rpow (h z) hp0.le
    _ ≤ ∑' j, (∑ z ∈ S, w z * ∫⁻ ω, (c j * L j z ω) ^ p ∂μ) ^ (1 / p) :=
        rpow_sum_lintegral_tsum_le μ S w hp (fun j z ω ↦ c j * L j z ω) fun j z hz ↦ (hL j z hz).const_mul _
    _ = ∑' j, c j * (∑ z ∈ S, w z * ∫⁻ ω, L j z ω ^ p ∂μ) ^ (1 / p) := by
        refine tsum_congr fun j ↦ ?_
        have e (z : Fin d → ℤ) : w z * ∫⁻ ω, (c j * L j z ω) ^ p ∂μ = c j ^ p * (w z * ∫⁻ ω, L j z ω ^ p ∂μ) := by
          simp only [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le (hc j)), mul_left_comm]
        rw [Finset.sum_congr rfl fun z _ ↦ e z, ← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ hinv, ← ENNReal.rpow_mul,
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    _ = _ := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun j ↦ mul_assoc _ _ _

end ScalarMultifractal.Oscillation.Depth
