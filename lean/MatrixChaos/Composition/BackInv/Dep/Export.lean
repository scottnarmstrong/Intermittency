module

public import MatrixChaos.Composition.BackInv.Dep.Bridge
public import MatrixChaos.Composition.BackInv.Dep.RandomTaylor
public import MatrixChaos.Composition.Smooth.Version.Driver
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov

/-! # Estimates (2) and (4) for the partial forward compositions `Φ_j`

For the partial forward composition `Φ = eulerFwdFrom W g s t N j ω k` (`k` Euler steps from the
grid index `j`; `Φ_{j+1}` is `j + 1, N - (j + 1)`) the constants below depend only on `d`, `p`, the
horizon `Λ`, the bound `B` of `√g` on `[0, Λ]`, and the noise; not on `N`, `j`, `k`, `s`, `t`, `g`,
the radius or the points.

* `lintegral_sup_fderiv_eulerFwdFrom_randomBall_le`, `lintegral_sup_fderiv2_eulerFwdFrom_randomBall_le`:
  `sup_{|y| ≤ R} ‖DΦ(y)‖^p` and `sup_{|y| ≤ R} ‖D²Φ(y)‖^p` over the ball of a random radius `R`
  with `E |R|^{4(p+d+1)} ≤ K` are dominated by a measurable `H` with `E H ≤ C (1 + K)`.
* `integral_norm_eulerFwdFrom_taylor_remainder_le`: for random `Z`, `e` with moments of order
  `4(d+3)` bounded by `K` and `‖e‖_{L⁴} ≤ ε`,
  `E ‖Φ(Z + e) - Φ(Z) - DΦ(Z) e‖ ≤ C (1 + K) ε²`.

They are obtained from `-W` being a flow driver of order `2` (`isFlowDriverK_forward`).
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- **(2) First derivative on a random ball.** For `g` with `√g ≤ B` on `[0, Λ]`, `s ≤ t ≤ Λ`,
`j + k ≤ N`, a measurable radius `R` with `E |R|^{4(p+d+1)} ≤ K`: `sup_{|y| ≤ R} ‖DΦ(y)‖^p ≤ H` with
`H` measurable and `E H ≤ C (1 + K)`. -/
theorem IsCompNoise.lintegral_sup_fderiv_eulerFwdFrom_randomBall_le [IsProbabilityMeasure P]
    (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) (Λ : ℝ≥0) (B : ℝ)
    (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℝ≥0 → ℝ, (∀ u, u ≤ Λ → Real.sqrt (g u) ≤ B) →
      ∀ s t : ℝ≥0, s ≤ t → t ≤ Λ → ∀ N j k : ℕ, j + k ≤ N →
      ∀ (R : Ω → ℝ) {K : ℝ}, Measurable R → 0 ≤ K →
      (∫⁻ ω, ‖R ω‖ₑ ^ (4 * (p + d + 1)) ∂P) ≤ ENNReal.ofReal K →
      ∃ H : Ω → ℝ≥0∞, Measurable H ∧
        (∀ ω, ⨆ y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R ω),
          ‖fderiv ℝ (eulerFwdFrom W g s t N j ω k) y‖ₑ ^ p ≤ H ω) ∧
        ∫⁻ ω, H ω ∂P ≤ ENNReal.ofReal (C * (1 + K)) := by
  obtain ⟨C, hC, h⟩ := (hW.isFlowDriverK_forward hd hQ 2 0 Λ).exists_measurable_majorant_iteratedFDeriv_randomBall
    B (i := 1) le_rfl (by norm_num) p
  refine ⟨C, hC, fun g hg s t hst htΛ N j k hjk R K hR hK0 hK => ?_⟩
  obtain ⟨H, hHm, hH, hHint⟩ := h (fun a _ => Real.sqrt (g a))
    (fun a a' _ haa' ha' => by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hg a (haa'.trans ha'))
    (eulerGridFrom s t N j k) (pairwise_eulerGridFrom s t N j k)
    (fun u hu => ⟨zero_le, (mem_Icc_of_mem_eulerGridFrom hst hjk hu).2.trans htΛ⟩) R hR hK0 hK
  refine ⟨H, hHm, fun ω => ?_, hHint⟩
  simp only [eulerFwdFrom_eq_flowEuler]
  refine (iSup_mono fun y => le_of_eq ?_).trans (hH ω)
  simp only [← ofReal_norm, norm_iteratedFDeriv_one]

/-- **(2) Second derivative on a random ball**, in the form of `iteratedFDeriv ℝ 2`. Same statement
as `lintegral_sup_fderiv_eulerFwdFrom_randomBall_le` for `sup_{|y| ≤ R} ‖D²Φ(y)‖^p`. -/
theorem IsCompNoise.lintegral_sup_fderiv2_eulerFwdFrom_randomBall_le [IsProbabilityMeasure P]
    (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) (Λ : ℝ≥0) (B : ℝ)
    (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℝ≥0 → ℝ, (∀ u, u ≤ Λ → Real.sqrt (g u) ≤ B) →
      ∀ s t : ℝ≥0, s ≤ t → t ≤ Λ → ∀ N j k : ℕ, j + k ≤ N →
      ∀ (R : Ω → ℝ) {K : ℝ}, Measurable R → 0 ≤ K →
      (∫⁻ ω, ‖R ω‖ₑ ^ (4 * (p + d + 1)) ∂P) ≤ ENNReal.ofReal K →
      ∃ H : Ω → ℝ≥0∞, Measurable H ∧
        (∀ ω, ⨆ y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R ω),
          ‖iteratedFDeriv ℝ 2 (eulerFwdFrom W g s t N j ω k) y‖ₑ ^ p ≤ H ω) ∧
        ∫⁻ ω, H ω ∂P ≤ ENNReal.ofReal (C * (1 + K)) := by
  obtain ⟨C, hC, h⟩ := (hW.isFlowDriverK_forward hd hQ 2 0 Λ).exists_measurable_majorant_iteratedFDeriv_randomBall
    B (i := 2) (by norm_num) le_rfl p
  refine ⟨C, hC, fun g hg s t hst htΛ N j k hjk R K hR hK0 hK => ?_⟩
  obtain ⟨H, hHm, hH, hHint⟩ := h (fun a _ => Real.sqrt (g a))
    (fun a a' _ haa' ha' => by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hg a (haa'.trans ha'))
    (eulerGridFrom s t N j k) (pairwise_eulerGridFrom s t N j k)
    (fun u hu => ⟨zero_le, (mem_Icc_of_mem_eulerGridFrom hst hjk hu).2.trans htΛ⟩) R hR hK0 hK
  exact ⟨H, hHm, fun ω => by simpa only [eulerFwdFrom_eq_flowEuler] using hH ω, hHint⟩

/-- **(4) The Taylor remainder at random points.** -/
theorem IsCompNoise.integral_norm_eulerFwdFrom_taylor_remainder_le [IsProbabilityMeasure P]
    (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) (Λ : ℝ≥0) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℝ≥0 → ℝ, (∀ u, u ≤ Λ → Real.sqrt (g u) ≤ B) →
      ∀ s t : ℝ≥0, s ≤ t → t ≤ Λ → ∀ N j k : ℕ, j + k ≤ N →
      ∀ (Z e : Ω → EuclideanSpace ℝ (Fin d)) {K ε : ℝ}, Measurable Z → Measurable e → 0 ≤ K →
      0 < ε → (∫⁻ ω, ‖Z ω‖ₑ ^ (4 * (d + 3)) ∂P) ≤ ENNReal.ofReal K →
      (∫⁻ ω, ‖e ω‖ₑ ^ (4 * (d + 3)) ∂P) ≤ ENNReal.ofReal K →
      (∫⁻ ω, ‖e ω‖ₑ ^ 4 ∂P) ≤ ENNReal.ofReal (ε ^ 4) →
      Integrable (fun ω => ‖eulerFwdFrom W g s t N j ω k (Z ω + e ω) -
        eulerFwdFrom W g s t N j ω k (Z ω) -
        fderiv ℝ (eulerFwdFrom W g s t N j ω k) (Z ω) (e ω)‖) P ∧
      ∫ ω, ‖eulerFwdFrom W g s t N j ω k (Z ω + e ω) - eulerFwdFrom W g s t N j ω k (Z ω) -
        fderiv ℝ (eulerFwdFrom W g s t N j ω k) (Z ω) (e ω)‖ ∂P ≤ C * (1 + K) * ε ^ 2 := by
  obtain ⟨C, hC, h⟩ := (hW.isFlowDriverK_forward hd hQ 2 0 Λ).exists_integral_norm_taylor_remainder_le
    le_rfl B
  refine ⟨C, hC, fun g hg s t hst htΛ N j k hjk Z e K ε hZ he hK0 hε hKZ hKe hKε => ?_⟩
  simp only [eulerFwdFrom_eq_flowEuler]
  exact h (fun a _ => Real.sqrt (g a))
    (fun a a' _ haa' ha' => by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hg a (haa'.trans ha'))
    (eulerGridFrom s t N j k) (pairwise_eulerGridFrom s t N j k)
    (fun u hu => ⟨zero_le, (mem_Icc_of_mem_eulerGridFrom hst hjk hu).2.trans htΛ⟩) Z e hZ he hK0
    hε hKZ hKe hKε

end MatrixChaos
