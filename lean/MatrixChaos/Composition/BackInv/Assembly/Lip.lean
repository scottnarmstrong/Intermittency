module

public import MatrixChaos.Composition.BackInv.Assembly.Estimate
import MatrixChaos.Composition.BackInv.Dep.Export
import MatrixChaos.Composition.Driver.Euler

/-! # A Lipschitz majorant for `φ^N` on the ball of radius `‖ψ^N(y)‖ + 2`

For a point `y` there is `M < ∞` such that for every `N ≥ 1` the supremum of `‖Dφ^N‖²` over the ball
of radius `‖ψ^N(y)‖ + 2` is dominated by a measurable `H` with `∫⁻ H ≤ M`.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {g : ℝ≥0 → ℝ} {s t : ℝ≥0}

theorem differentiable_compEulerFlow (hW : IsCompNoise P W Q) (N : ℕ) (ω : Ω) :
    Differentiable ℝ (compEulerFlow W g s t N ω) := by
  rw [compEulerFlow_eq_eulerFwdFrom, eulerFwdFrom_eq_flowEuler]
  exact differentiable_flowEuler (fun u ω => ((hW.smooth u ω).differentiable (by norm_num)).neg) _ ω

theorem exists_lipschitz_majorant [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) (hg : Continuous g) (hst : s ≤ t)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ N : ℕ, 0 < N → ∃ H : Ω → ℝ≥0∞, Measurable H ∧
      (∀ ω, ⨆ z : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
        (‖compEulerBack W g s t N ω y‖ + 2),
        ‖fderiv ℝ (compEulerFlow W g s t N ω) z‖ₑ ^ 2 ≤ H ω) ∧ ∫⁻ ω, H ω ∂P ≤ M := by
  obtain ⟨B0, hB0⟩ := backInv_exists_sqrt_bound hg 0 t
  have hB0' : ∀ u, u ≤ t → Real.sqrt (g u) ≤ B0 := fun u hu =>
    (le_abs_self _).trans (hB0 u ⟨zero_le, hu⟩)
  obtain ⟨CD, -, hCD⟩ := hW.lintegral_sup_fderiv_eulerFwdFrom_randomBall_le hd hQ t B0 2
  set q := 4 * (2 + d + 1) with hq
  obtain ⟨Cq, hCq0, hCq⟩ := exists_lintegral_compEulerBack_le hd hQ hW hg t (q := q) (by omega)
  set K : ℝ := 2 ^ (q - 1) * (Cq * (1 + ‖y‖ ^ q) + 2 ^ q) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨ENNReal.ofReal (CD * (1 + K)), ENNReal.ofReal_ne_top, fun N hN => ?_⟩
  have hBm : Measurable fun ω => compEulerBack W g s t N ω y :=
    measurable_compEulerBack_apply hW hst hN y
  have hRm : Measurable fun ω => ‖compEulerBack W g s t N ω y‖ + 2 := hBm.norm.add_const 2
  have hmom : ∫⁻ ω, ‖‖compEulerBack W g s t N ω y‖ + 2‖ₑ ^ q ∂P ≤ ENNReal.ofReal K := by
    have h := backFlow_lintegral_add_pow_le (P := P) (F := ℝ)
      (f := fun ω => ‖compEulerBack W g s t N ω y‖) (k := fun _ => (2 : ℝ)) (q := q) (by omega)
      (hBm.norm.enorm.pow_const q).aemeasurable
    refine h.trans ?_
    have h1 := hCq (s' := s) hst N y
    simp only [enorm_norm, lintegral_const, measure_univ, mul_one] at h1 ⊢
    have h2 : ‖(2 : ℝ)‖ₑ ^ q = ENNReal.ofReal (2 ^ q) := by
      rw [ENNReal.ofReal_pow (by norm_num), ← ofReal_norm]; norm_num
    rw [h2]
    calc _ ≤ (2 : ℝ≥0∞) ^ (q - 1) * (ENNReal.ofReal (Cq * (1 + ‖y‖ ^ q)) + ENNReal.ofReal (2 ^ q)) := by
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), hK,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
          simp
  obtain ⟨H, hHm, hH, hHi⟩ := hCD (g := g) hB0' s t hst le_rfl N 0 N (by omega)
    (fun ω => ‖compEulerBack W g s t N ω y‖ + 2) hRm hK0 hmom
  refine ⟨H, hHm, fun ω => ?_, hHi⟩
  simpa only [compEulerFlow_eq_eulerFwdFrom] using hH ω

end MatrixChaos
