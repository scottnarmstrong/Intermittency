module

public import MatrixChaos.Composition.Backward.Partition
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
import MatrixChaos.Composition.Instance.Driver
import MatrixChaos.Composition.Moments.Position
import MatrixChaos.Composition.Moments.Jacobian

/-! Uniform moment bounds for positions and Jacobians of the backward Euler schemes. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {g : ℝ≥0 → ℝ}

private theorem backFlow_lintegral_enorm_pow_le {F : Type*} [NormedAddCommGroup F] {f : Ω → F}
    {q : ℕ} {c : ℝ} (h : Integrable (fun ω => ‖f ω‖ ^ q) P ∧ ∫ ω, ‖f ω‖ ^ q ∂P ≤ c) :
    ∫⁻ ω, ‖f ω‖ₑ ^ q ∂P ≤ ENNReal.ofReal c := by
  have he (ω : Ω) : ‖f ω‖ₑ ^ q = ENNReal.ofReal (‖f ω‖ ^ q) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ← ofReal_norm]
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal h.1 (.of_forall fun _ => by positivity)]
  exact ENNReal.ofReal_le_ofReal h.2

private theorem backFlow_edist_time {s t : ℝ≥0} (hst : s ≤ t) :
    edist s t = (↑(t - s) : ℝ≥0∞) := by
  rw [edist_dist, NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hst)),
    neg_sub, ← NNReal.coe_sub hst, ENNReal.ofReal_coe_nnreal]

/-- On a bounded time interval all backward Euler schemes have uniform spatial
moments and small-time bounds from the identity. -/
theorem backFlow_euler_moments [IsProbabilityMeasure P] (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (T : ℝ≥0) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ {s t : ℝ≥0}, s ≤ t → t ≤ T → ∀ {N : ℕ}, 0 < N →
      ∀ x y : EuclideanSpace ℝ (Fin d),
      let A := compEulerBack W g s t N
      let J (ω : Ω) (z : EuclideanSpace ℝ (Fin d)) := fderiv ℝ (A ω) z
      (∫⁻ ω, ‖A ω x - x‖ₑ ^ q ∂P) ≤ C * edist s t ^ ((q : ℝ) / 2) ∧
      (∫⁻ ω, ‖A ω x - A ω y‖ₑ ^ q ∂P) ≤ C * edist x y ^ q ∧
      (∫⁻ ω, ‖J ω x - 1‖ₑ ^ q ∂P) ≤ C * edist s t ^ ((q : ℝ) / 2) ∧
      (∫⁻ ω, ‖J ω x - J ω y‖ₑ ^ q ∂P) ≤ C * edist x y ^ q ∧
      (∫⁻ ω, ‖J ω x‖ₑ ^ q ∂P) ≤ C := by
  let h := hW.isFlowDriver_rev hd hQ T
  let κ (v : ℝ≥0) := Real.sqrt (g (T - v))
  have hκ : Continuous κ := Real.continuous_sqrt.comp (hg.comp (continuous_const.sub continuous_id))
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hκ.continuousOn
  have hb (a v : ℝ≥0) (_ : 0 ≤ a) (hav : a ≤ v) (hv : v ≤ T) : |κ v| ≤ B :=
    hB v ⟨(zero_le : 0 ≤ a).trans hav, hv⟩
  obtain ⟨C₁, h₁⟩ := h.exists_moment_flowEuler_sub_self_le B hq
  obtain ⟨C₂, h₂⟩ := h.exists_moment_flowEuler_sub_le B hq
  obtain ⟨C₃, h₃⟩ := h.exists_moment_fderiv_flowEuler_sub_one_le B hq
  obtain ⟨C₄, h₄⟩ := h.exists_moment_fderiv_flowEuler_sub_le B hq
  obtain ⟨C₅, h₅⟩ := h.exists_moment_fderiv_flowEuler_le B hq
  let C := max 1 (max C₁.toNNReal (max C₂.toNNReal (max C₃.toNNReal (max C₄.toNNReal C₅.toNNReal))))
  have hle (c : ℝ) (hc : c.toNNReal ≤ C) : ENNReal.ofReal c ≤ (C : ℝ≥0∞) := ENNReal.coe_le_coe.2 hc
  refine ⟨C, le_max_left _ _, fun {s t} hst ht {N} hN x y => ?_⟩
  let π := gridOn (T - t) (T - s) N
  have hπ := pairwise_gridOn (T - t) (T - s) N
  have hmem {v : ℝ≥0} (hv : v ∈ π) : v ∈ Icc (T - t) (T - s) :=
    mem_Icc_of_mem_gridOn (tsub_le_tsub_left hst T) hv
  have hmem' (v : ℝ≥0) (hv : v ∈ π) : v ∈ Icc 0 T := ⟨zero_le, (hmem hv).2.trans tsub_le_self⟩
  have htime : ENNReal.ofReal (((T - s - (T - t) : ℝ≥0) : ℝ) ^ ((q : ℝ) / 2)) =
      edist s t ^ ((q : ℝ) / 2) := by
    rw [tsub_tsub_tsub_cancel_left ht, backFlow_edist_time hst, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  have hspace : ENNReal.ofReal (‖x - y‖ ^ q) = edist x y ^ q := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, edist_eq_enorm_sub]
  have hmul {c b : ℝ} (hc : c.toNNReal ≤ C) (hb : 0 ≤ b) :
      ENNReal.ofReal (c * b) ≤ (C : ℝ≥0∞) * ENNReal.ofReal b := by
    rw [ENNReal.ofReal_mul' hb]
    exact mul_le_mul_of_nonneg_right (hle c hc) zero_le
  dsimp only
  rw [compEulerBack_eq_flowEuler_horizon hst ht hN]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← htime]
    exact (backFlow_lintegral_enorm_pow_le
      (h₁ (fun _ v => κ v) hb π hπ (T - t) (T - s) zero_le tsub_le_self (fun _ => hmem) x)).trans
        (hmul (by simp [C, le_max_iff]) (by positivity))
  · rw [← hspace]
    exact (backFlow_lintegral_enorm_pow_le (h₂ (fun _ v => κ v) hb π hπ hmem' x y)).trans
      (hmul (by simp [C, le_max_iff]) (by positivity))
  · rw [← htime]
    exact (backFlow_lintegral_enorm_pow_le
      (h₃ (fun _ v => κ v) hb π hπ (T - t) (T - s) zero_le tsub_le_self (fun _ => hmem) x)).trans
        (hmul (by simp [C, le_max_iff]) (by positivity))
  · rw [← hspace]
    exact (backFlow_lintegral_enorm_pow_le (h₄ (fun _ v => κ v) hb π hπ hmem' x y)).trans
      (hmul (by simp [C, le_max_iff]) (by positivity))
  · exact (backFlow_lintegral_enorm_pow_le (h₅ (fun _ v => κ v) hb π hπ hmem' x)).trans
      (hle C₅ (by simp [C, le_max_iff]))

end MatrixChaos
