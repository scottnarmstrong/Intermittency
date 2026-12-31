module

public import AnomalousScaling.Frozen.Defs.completion
public import QuenchedIntermittency.Ext.UpdB.OrderTilt.ShellBounds
public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.Locality
import AnomalousScaling.Exports.ABKCellP3
import Mathlib.MeasureTheory.Integral.MeanInequalities
import QuenchedIntermittency.Ext.UpdB.OrderTilt.Entropy
import QuenchedIntermittency.Ext.UpdB.OrderTilt.LogMGF

/-! # First moments under the tilted law

Section 11, Steps 6b and 6c, fact (T2) for a variable which reads several shells
(`12-order.tex:286–288, 296`). If the observation of `Y ≥ 0` meets the ball of the tilt in at most
`n` shells of `I`, then `E_K Y ≤ exp (2 n b² K²) (E Y²)^{1/2}`: all other shells have their law
under the model.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling QuenchedIntermittency.OrderTilt
open scoped ENNReal

namespace QuenchedIntermittency.OrderTiltEvent

variable {d : ℕ} [NeZero d]

/-- The density of the tilt of at most `n` shells has second moment at most `exp (4 n b² K²)`. -/
private theorem exists_lintegral_density_sq_le (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ b : ℝ, 0 < b ∧ ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar →
      ∀ (r : ℕ) (x₀ : Vec d) (I : Finset ℤ) (K : ℝ) (n : ℕ), I.card ≤ n →
      ∃ D : (ℤ → ShellField d) → ℝ≥0∞, Measurable D ∧
        shellTilt M cstar r x₀ I K = M.P.toMeasure.withDensity D ∧
        ∫⁻ ω, D ω ^ (2 : ℝ) ∂M.P.toMeasure ≤ ENNReal.ofReal (Real.exp (4 * n * b ^ 2 * K ^ 2)) := by
  obtain ⟨b, hb, h⟩ := exists_shellStrain_law d cstar hcstar
  refine ⟨b, hb, fun M γ hM r x₀ I K n hn ↦ ?_⟩
  let L (t : ℝ) := cgf (truncatedStrain cstar r) (ShellField.zeroShellLaw M.P).toMeasure t
  let S (t : ℝ) (ω : ℤ → ShellField d) := ∑ k ∈ I, (t * shellStrain cstar M.gamma r x₀ k (ω k) - L t)
  have hS (t : ℝ) : Measurable fun ω ↦ ENNReal.ofReal (Real.exp (S t ω)) :=
    (Finset.measurable_sum I fun k _ ↦ (((measurable_shellStrain cstar M.gamma r x₀ k).comp
      (measurable_pi_apply k)).const_mul t).sub_const _).exp.ennreal_ofReal
  refine ⟨_, hS K, shellTilt_eq_withDensity cstar hcstar M hM r x₀ I K, ?_⟩
  have hprob : IsProbabilityMeasure (M.P.toMeasure.map fun ω : ℤ → ShellField d ↦ ω 0) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2 inferInstance
  obtain ⟨hψ, hs, hL⟩ := h M γ hM r x₀ 0
  have hX := (measurable_shellStrain cstar M.gamma r x₀ 0).aemeasurable
    (μ := M.P.toMeasure.map fun ω : ℤ → ShellField d ↦ ω 0)
  have hL2 : L (2 * K) ≤ 4 * (b ^ 2 * K ^ 2) := by
    have h1 := cgf_le_sq_mul_sq hs hb hψ (2 * K)
    rw [hL] at h1
    exact h1.trans_eq (by ring)
  have hL0 : 0 ≤ L K := by
    have h1 : ∫ j, shellStrain cstar M.gamma r x₀ 0 j ∂(M.P.toMeasure.map fun ω ↦ ω 0) = 0 := by
      have h2 := hs.integral_eq
      rw [integral_neg] at h2
      linarith only [h2]
    have h3 := one_le_mgf ((memLp_two_of_psi2Norm hX hb.le hψ).1.integrable one_le_two) h1
      (integrable_exp_mul_of_psi2Norm hX hb.le hψ K)
    exact (Real.log_nonneg h3).trans_eq (hL K)
  have h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (S (2 * K) ω)) ∂M.P.toMeasure = 1 := by
    have h2 := shellTilt_eq_withDensity cstar hcstar M hM r x₀ I (2 * K)
    have h3 := (shellTilt_spec cstar hcstar M hM r x₀ I (2 * K)).1.measure_univ
    rwa [h2, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h3
  have hle (ω : ℤ → ShellField d) : ENNReal.ofReal (Real.exp (S K ω)) ^ (2 : ℝ) ≤
      ENNReal.ofReal (Real.exp (4 * n * b ^ 2 * K ^ 2)) *
        ENNReal.ofReal (Real.exp (S (2 * K) ω)) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_mul, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h4 : S (2 * K) ω = S K ω * 2 + I.card * (2 * L K - L (2 * K)) := by
      simp only [S, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_assoc,
        ← Finset.mul_sum]
      ring
    have h5 : (I.card : ℝ) * (L (2 * K) - 2 * L K) ≤ n * (4 * (b ^ 2 * K ^ 2)) :=
      (mul_le_mul_of_nonneg_left (by linarith only [hL2, hL0]) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) (by positivity))
    linarith only [h4, h5]
  calc _ ≤ _ := lintegral_mono hle
    _ = _ := by rw [lintegral_const_mul _ (hS _), h1, mul_one]

/-- (T2) for a variable reading several shells: if, for all but `n` shells of `I`, the observation is
at distance `√d 3^k` from the ball of the tilt, then `E_K Y ≤ exp (2 n b² K²) (E Y²)^{1/2}`, with `b`
depending only on `d` and `c*`. -/
theorem exists_lintegral_shellTilt_le (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ b : ℝ, 0 < b ∧ ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar →
      ∀ (r : ℕ) (x₀ : Vec d) (I : Finset ℤ) (K : ℝ) (I' : Finset ℤ) (n : ℕ), I' ⊆ I → I'.card ≤ n →
      ∀ A : ℤ → Set (Vec d), (∀ k, MeasurableSet (A k)) →
      (∀ k ∈ I, k ∉ I' → ∀ x ∈ A k, ∀ y ∈ euclideanBall x₀ ((3 : ℝ) ^ (k + r)),
        Real.sqrt d * 3 ^ k ≤ vecNorm (x - y)) →
      ∀ Y : (ℤ → ShellField d) → ℝ≥0∞, Measurable Y →
        Measurable[completion M.P.toMeasure (shellObs A)] Y →
        ∫⁻ ω, Y ω ∂shellTilt M cstar r x₀ I K ≤
          ENNReal.ofReal (Real.exp (2 * n * b ^ 2 * K ^ 2)) *
            (∫⁻ ω, Y ω ^ (2 : ℝ) ∂M.P.toMeasure) ^ (1 / 2 : ℝ) := by
  obtain ⟨b, hb, h⟩ := exists_lintegral_density_sq_le d cstar hcstar
  refine ⟨b, hb, fun M γ hM r x₀ I K I' n hII hn A hA hI Y hY hYo ↦ ?_⟩
  obtain ⟨D, hD, hQ, hD2⟩ := h M γ hM r x₀ I' K n hn
  have hmap : (shellTilt M cstar r x₀ I K).map Y = (shellTilt M cstar r x₀ I' K).map Y :=
    Measure.ext fun S hS ↦ by
      rw [Measure.map_apply hY hS, Measure.map_apply hY hS]
      exact shellTilt_apply_eq cstar hcstar M hM r x₀ hII K hA hI (hYo hS)
  have h1 : ∫⁻ ω, Y ω ∂shellTilt M cstar r x₀ I K = ∫⁻ ω, Y ω ∂shellTilt M cstar r x₀ I' K := by
    have h2 := congrArg (fun μ : Measure ℝ≥0∞ ↦ ∫⁻ z, z ∂μ) hmap
    simpa only [lintegral_map measurable_id' hY] using h2
  rw [h1, hQ, lintegral_withDensity_eq_lintegral_mul _ hD hY]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two hD.aemeasurable
    hY.aemeasurable).trans (mul_le_mul_left ?_ _)
  refine (ENNReal.rpow_le_rpow hD2 (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
  congr 2
  ring

end QuenchedIntermittency.OrderTiltEvent
