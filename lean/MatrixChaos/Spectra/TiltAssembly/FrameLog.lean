module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.SatisfiesK2
import MatrixChaos.Spectra.FlowSpace
import MatrixChaos.Spectra.QR.Algebra
import MatrixChaos.Spectra.Brownian.Pathwise
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1

/-! The QR log-lengths in a constant frame as a random field: measurability, continuity in space,
and a pathwise bound by the operator norm valid at all points at once (`12-spectra.tex:161`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Set TopologicalSpace
open scoped NNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Ξ₀ : Matrix (Fin d) (Fin d) ℝ}

/-- The QR log-lengths `L(t, x)` of the smooth version in a constant frame (`12-spectra.tex:51`). -/
@[expose] noncomputable def frameLog (hE' : IsSmoothContVersion hX β E')
    (hΞ₀ : Ξ₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ) (t : ℝ≥0) (ω : Ω)
    (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  qrLog (detOneFlow σS2 σΩ2 β E' t ω x * Ξ₀)
    (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ₀) t ω x)

theorem measurable_frameLog (hE' : IsSmoothContVersion hX β E')
    (hΞ₀ : Ξ₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ) (t : ℝ≥0) :
    Measurable (Function.uncurry (frameLog hE' hΞ₀ t)) := by
  have hL : Continuous fun M : Matrix (Fin d) (Fin d) ℝ =>
      (Real.exp (β ^ 2 * tensorH σS2 σΩ2 * t / 2) • M) * Ξ₀ :=
    (continuous_const_smul _).matrix_mul continuous_const
  exact measurable_qrLog (hL.measurable.comp (hE'.1.2.2.1 t))
    (fun p => detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ₀) t p.1 p.2)

theorem continuous_frameLog (hE' : IsSmoothContVersion hX β E')
    (hΞ₀ : Ξ₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ) (t : ℝ≥0) (ω : Ω) :
    Continuous (frameLog hE' hΞ₀ t ω) := by
  have hG : Continuous fun x => detOneFlow σS2 σΩ2 β E' t ω x * Ξ₀ :=
    (continuous_detOneFlow hE' t ω).matrix_mul continuous_const
  exact continuous_qrLog_of_det_ne_zero hG
    (fun x => detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ₀) t ω x)

/-- Almost surely the lengths are bounded by the logarithm of the operator norm at every point and
every integer time. -/
theorem ae_forall_frameLog_le (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hE' : IsSmoothContVersion hX β E') (hΞ₀ : Ξ₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      frameLog hE' hΞ₀ n ω x ∈ sumZero d ∧
      ‖frameLog hE' hΞ₀ n ω x‖ ≤
        ((d : ℝ) - 1) * Real.log (matrixOpNorm (detOneFlow σS2 σΩ2 β E' n ω x)) := by
  have hk₀1 : k₀ 0 = 1 := by
    rw [hk₀.2.2.2.2.2.2 0]
    simpa only [sub_zero, one_mul, pow_two] using hk₀.2.2.2.2.2.1
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  filter_upwards [ae_forall_det_detOneFlow hd hS hΩ (hk₀.satisfiesK1 hd) hk₀1 hE'] with ω hω
  intro n x
  have hdet := hω n x
  have hG := detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ₀) n ω x
  have hb := fun i => abs_qrLog_le (detOneFlow σS2 σΩ2 β E' n ω x) Ξ₀ hΞ₀ hG
    (by rw [hdet, abs_one]) i
  refine ⟨qrLog_mem_sumZero _ hG ?_, ?_⟩
  · rw [det_mul, hdet, one_mul, ← Real.norm_eq_abs]
    exact CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hΞ₀)
  · exact (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (hb ⟨0, by omega⟩))).2 hb

end MatrixChaos.Spectra
