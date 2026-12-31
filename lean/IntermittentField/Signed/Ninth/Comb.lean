module

public import IntermittentField.Inviscid.Negative.Reg.Carrier

/-!
# Finite combinations in the Bessel carrier

`ivreg_hasSobolevNormLE_lin` closes `HasSobolevNormLE` under two-term combinations; this file adds
monotonicity in the bound and finite sums (`Σ_k c_k f_k` has bound `Σ_k |c_k| B_k`).
-/

public section

open MeasureTheory Homogenization SpontaneousStochasticity TemperedDistribution

namespace IntermittentField

variable {d : ℕ}

/-- The bound of a `HasSobolevNormLE` may be increased. -/
theorem cnlim_hasSobolevNormLE_mono {s C C' : ℝ} {f : Vec d → ℝ} (h : HasSobolevNormLE s f C)
    (hC : C ≤ C') : HasSobolevNormLE s f C' := by
  obtain ⟨u, v, hu, hv, hn⟩ := h
  exact ⟨u, v, hu, hv, hn.trans hC⟩

/-- Finite combinations in the Bessel carrier. -/
theorem cnlim_hasSobolevNormLE_sum {s : ℝ} {ι : Type*} (t : Finset ι) (c : ι → ℝ) (f : ι → Vec d → ℝ)
    (B : ι → ℝ) (h : ∀ k ∈ t, HasSobolevNormLE s (f k) (B k)) :
    HasSobolevNormLE s (fun y ↦ ∑ k ∈ t, c k * f k y) (∑ k ∈ t, |c k| * B k) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨0, 0, ?_, ?_, by simp⟩
    · filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))] with x hx
      simp
    · change besselPotential (EuclideanSpace ℝ (Fin d)) ℂ s
        (Lp.toTemperedDistributionCLM (E := EuclideanSpace ℝ (Fin d)) ℂ volume 2 0) =
        Lp.toTemperedDistributionCLM (E := EuclideanSpace ℝ (Fin d)) ℂ volume 2 0
      rw [map_zero, map_zero]
  | insert a t ha ih =>
    have h1 := ivreg_hasSobolevNormLE_lin (c a) 1 (h a (Finset.mem_insert_self a t))
      (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))
    simp only [Finset.sum_insert ha, one_mul, abs_one] at h1 ⊢
    exact h1

end IntermittentField
