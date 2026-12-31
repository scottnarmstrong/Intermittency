module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Covariance convergence for the finite samples of the tree driver -/

public section

open MeasureTheory Filter Set Topology

namespace MatrixChaos.Tree

/-- The integrated covariance of a driver stopped at time `c`. -/
theorem integral_covDensity_step {t c : ℝ} (ht₀ : 0 ≤ t) (hc : 0 ≤ c) (a : ℝ) :
    (∫ r in (0 : ℝ)..t, if r < c then a else 0) = min t c * a := by
  classical
  calc
    _ = ∫ r in (0 : ℝ)..t, (Iic (min t c)).indicator (fun _ => a) r := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [volume.ae_ne c] with r hr hrt
      have hrt' : r ≤ t := (uIoc_of_le ht₀ ▸ hrt : r ∈ Ioc (0 : ℝ) t).2
      simp only [indicator, mem_Iic, le_min_iff, hrt', true_and]
      by_cases h : r ≤ c
      · simp only [ite_eq_left h, ite_eq_left (lt_of_le_of_ne h hr)]
      · have hn : ¬r < c := fun hlt => h hlt.le
        simp only [ite_eq_right h, ite_eq_right hn]
    _ = _ := by
      change (∫ r in (0 : ℝ)..t, {x | x ≤ min t c}.indicator (fun _ => a) r) = _
      rw [intervalIntegral.integral_indicator ⟨le_min ht₀ hc, min_le_left _ _⟩,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- An almost-everywhere limit of bounded covariance densities gives convergence of their
integrals at every sampling time. -/
theorem tendsto_integral_covDensity {T t c C : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ T) (hc : 0 ≤ c)
    (a : ℝ) (s : ℝ → ℝ → ℝ)
    (hm : ∀ γ ∈ Ioc (0 : ℝ) 1, Measurable (s γ))
    (hb : ∀ γ ∈ Ioc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) T, |s γ r| ≤ C)
    (hl : ∀ᵐ r ∂volume, r ∈ Icc (0 : ℝ) T →
      Tendsto (fun γ => s γ r) (𝓝[>] 0) (𝓝 (if r < c then a else 0))) :
    Tendsto (fun γ => ∫ r in (0 : ℝ)..t, s γ r) (𝓝[>] 0) (𝓝 (min t c * a)) := by
  have he : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ ∈ Ioc (0 : ℝ) 1 :=
    (nhdsGT_basis_Ioc (0 : ℝ)).mem_of_mem zero_lt_one
  have hsub : uIoc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := by
    rw [uIoc_of_le ht₀]
    exact fun _ h => ⟨h.1.le, h.2.trans ht⟩
  have hd := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := s) (μ := volume) (a := 0) (b := t) (fun _ => C)
    (he.mono fun γ hγ => (hm γ hγ).aestronglyMeasurable)
    (he.mono fun γ hγ => .of_forall fun r hr => hb γ hγ r (hsub hr))
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => C) volume 0 t)
    (hl.mono fun r hr hrt => hr (hsub hrt))
  simpa only [integral_covDensity_step ht₀ hc] using hd

end MatrixChaos.Tree
