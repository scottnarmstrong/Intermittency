module

public import AnomalousScaling.Prelim.Defs.Seminorms
import IntermittentField.Exponents.Oscillation.Limit.Lip

/-!
# `M(U; f_i) → M(U; g)` when `f_i → g` in `L^∞(D)` (08:180)

By `exosc_oscillation_sub_le`, `|M(U; f) - M(U; g)| ≤ 3^{-l} ‖f - g‖_{L̲²(U)} ≤ 3^{-l} ‖f - g‖_{L^∞(D)}`
for `U ⊆ D`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Algsuperdiff.Section4.Support Filter Topology
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

private theorem exoscl_normalizedL2_le {U D : Set (Vec d)} (hpos : 0 < (volume U).toReal)
    (hsub : U ⊆ D) {h : Vec d → ℝ} (hh : MemLp h 2 (volume.restrict U)) {ε : ℝ} (hε : 0 ≤ ε)
    (hb : eLpNorm h ⊤ (volume.restrict D) ≤ ENNReal.ofReal ε) : normalizedL2On U h ≤ ε := by
  have hD : ∀ᵐ x ∂volume.restrict D, |h x| ≤ ε := by
    filter_upwards [enorm_ae_le_eLpNormEssSup h (volume.restrict D)] with x hx
    have := hx.trans (eLpNormEssSup_le_eLpNorm_top.trans hb)
    rwa [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hε] at this
  have hU : ∀ᵐ x ∂volume.restrict U, h x ^ 2 ≤ ε ^ 2 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hD] with x hx
    exact (sq_abs (h x)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hx 2)
  have hfin : volume U < ⊤ := by
    by_contra hc
    rw [not_lt, top_le_iff] at hc
    simp [hc] at hpos
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hfin⟩
  refine normalizedL2On_le_of_sq_le hε ?_
  unfold volumeAverage
  have := integral_mono_ae hh.integrable_sq (integrable_const (ε ^ 2)) hU
  rw [setIntegral_const, measureReal_def, smul_eq_mul] at this
  exact (mul_le_mul_of_nonneg_left this (inv_nonneg.2 hpos.le)).trans_eq (inv_mul_cancel_left₀ hpos.ne' _)

/-- `M(U; ·)` is continuous for the convergence in `L^∞(D) ⊇ U`, on `L²(U)`. -/
theorem exosc_tendsto_oscillation {ι : Type*} {F : Filter ι} {U D : Set (Vec d)} (hm : MeasurableSet U)
    (hpos : 0 < (volume U).toReal) (hfin : volume U ≠ ⊤) (hsub : U ⊆ D) (l : ℤ) {f : ι → Vec d → ℝ}
    {g : Vec d → ℝ} (hf : ∀ i, MemLp (f i) 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U))
    (h : Tendsto (fun i ↦ eLpNorm (fun x ↦ f i x - g x) ⊤ (volume.restrict D)) F (𝓝 0)) :
    Tendsto (fun i ↦ cubeOscillation U l (f i)) F (𝓝 (cubeOscillation U l g)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h3 : 0 < (3 : ℝ) ^ (-l) := zpow_pos (by norm_num) _
  set δ : ℝ := ε / (2 * (3 : ℝ) ^ (-l)) with hδ
  have hδ0 : 0 < δ := by positivity
  filter_upwards [h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ0))] with i hi
  rw [Real.dist_eq]
  calc |cubeOscillation U l (f i) - cubeOscillation U l g|
      ≤ (3 : ℝ) ^ (-l) * normalizedL2On U (fun x ↦ f i x - g x) :=
        exosc_oscillation_sub_le hm hpos hfin l (hf i) hg
    _ ≤ (3 : ℝ) ^ (-l) * δ :=
        mul_le_mul_of_nonneg_left (exoscl_normalizedL2_le hpos hsub ((hf i).sub hg) hδ0.le hi.le) h3.le
    _ < ε := by rw [hδ]; field_simp; linarith

end IntermittentField
