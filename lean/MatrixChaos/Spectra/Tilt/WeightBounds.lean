module

public import MatrixChaos.Spectra.Flow
import MatrixChaos.Spectra.FlowSpace
import MatrixChaos.Spectra.QR.Algebra

/-! Pathwise local bounds for the tilt and its inverse (`12-spectra.tex:86`). -/

public section

open MeasureTheory Matrix
open scoped NNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {hd : 2 ≤ d} {hv0 : 0 < energyExponent d σS2 β}
  {θ : Fin d → ℝ} {hθ : θ ∈ sumZero d}
  {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {hΞm : Measurable Ξ} {hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ}

/-- The operator norm is a continuous function of the entries. -/
private theorem continuous_matrixOpNorm : Continuous (matrixOpNorm (d := d)) :=
  continuous_norm.comp (LinearMap.continuous_of_finiteDimensional
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearMap)

/-- At every time and for every sample, the logarithm of the tilt is bounded by a continuous
function of the point, whatever the frame field. -/
theorem exists_continuous_tiltWeight_bounds (hE' : IsSmoothContVersion hX β E') (t : ℝ≥0)
    (ω : Ω) :
    ∃ H : EuclideanSpace ℝ (Fin d) → ℝ, Continuous H ∧ ∀ x,
      let w := tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ t ω x
        (detOneFlow_mul_frame_det_ne_zero hE' hΞ t ω x)
      Real.exp (-H x) ≤ w ∧ w ≤ Real.exp (H x) := by
  let v := energyExponent d σS2 β
  let Γ := detOneFlow σS2 σΩ2 β E' t ω
  let I := qrRate d hd v hv0 (tiltPoint d hd v θ hθ)
  have hΓc : Continuous Γ := continuous_detOneFlow hE' t ω
  have hΓ (x) : (Γ x).det ≠ 0 := detOneFlow_det_ne_zero hE' t ω x
  have hΓi : Continuous fun x => (Γ x)⁻¹ := by
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
    exact (hΓc.matrix_det.inv₀ hΓ).smul hΓc.matrix_adjugate
  have hpos (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) : 0 < matrixOpNorm M := by
    refine norm_pos_iff.2 fun h => hM ?_
    have hz : M = 0 := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).injective
      (h.trans (map_zero _).symm)
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    rw [hz, Matrix.det_zero]
  have hΓi0 (x) : ((Γ x)⁻¹).det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero (hΓ x)
  let N (x) := |Real.log (matrixOpNorm (Γ x))| + |Real.log (matrixOpNorm (Γ x)⁻¹)|
  have hN : Continuous N :=
    ((continuous_matrixOpNorm.comp hΓc).log fun x => (hpos _ (hΓ x)).ne').abs.add
      ((continuous_matrixOpNorm.comp hΓi).log fun x => (hpos _ (hΓi0 x)).ne').abs
  let H (x) := ∑ i, |θ i| * (N x + |(t : ℝ) * qrDrift d hd v i|) + |I * t|
  refine ⟨H, (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (hN.add continuous_const)).add continuous_const, fun x => ?_⟩
  have hL (i : Fin d) : |qrLog (Γ x * Ξ x) (detOneFlow_mul_frame_det_ne_zero hE' hΞ t ω x) i| ≤
      N x := by
    obtain ⟨h₁, h₂⟩ := qrLog_exp_bounds (Γ x) (Ξ x) (hΞ x)
      (detOneFlow_mul_frame_det_ne_zero hE' hΞ t ω x) i
    have hl := Real.log_le_log (inv_pos.2 (hpos _ (hΓi0 x))) h₁
    have hu := Real.log_le_log (Real.exp_pos _) h₂
    rw [Real.log_exp, Real.log_inv] at hl
    rw [Real.log_exp] at hu
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith [le_abs_self (Real.log (matrixOpNorm (Γ x)⁻¹)),
        abs_nonneg (Real.log (matrixOpNorm (Γ x)))]
    · linarith [le_abs_self (Real.log (matrixOpNorm (Γ x))),
        abs_nonneg (Real.log (matrixOpNorm (Γ x)⁻¹))]
  have hz : |θ ⬝ᵥ (qrLog (Γ x * Ξ x) (detOneFlow_mul_frame_det_ne_zero hE' hΞ t ω x) -
      (t : ℝ) • qrDrift d hd v) - I * t| ≤ H x := by
    refine (abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)) le_rfl)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hL i) le_rfl))
      (abs_nonneg _)
  exact ⟨Real.exp_le_exp.2 (abs_le.1 hz).1, Real.exp_le_exp.2 (abs_le.1 hz).2⟩

end MatrixChaos.Spectra
