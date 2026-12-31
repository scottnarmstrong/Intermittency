module

public import IntermittentField.Inviscid.Balance.Flux.Pairing
import IntermittentField.Inviscid.Negative.Reg.Carrier
import SpontaneousStochasticity.Fractional.BesselNorm

/-!
# Quantitative facts on the Bessel carrier (Lemma 7.3)

`sections/07-inviscid.tex:187-199`. `H^t ⊆ H^s` for `s ≤ t` with the same constant
(`ivflux_hasSobolevNormLE_mono`), finite sums (`ivflux_hasSobolevNormLE_sum`) and `L² ⊆ H^{s}` for `s ≤ 0`
(`ivflux_hasSobolevNormLE_of_memLp`).
-/

public section

open MeasureTheory Homogenization SpontaneousStochasticity SpontaneousStochasticity.Fractional
open TemperedDistribution FourierTransform

namespace IntermittentField

variable {d : ℕ}

/-- **Monotonicity in the order, with the same constant**: `‖f‖_{H^s} ≤ ‖f‖_{H^t}` for `s ≤ t`. -/
theorem ivflux_hasSobolevNormLE_mono {s t C : ℝ} {f : Vec d → ℝ} (hst : s ≤ t)
    (h : HasSobolevNormLE t f C) : HasSobolevNormLE s f C := by
  obtain ⟨u, v, hu, hv, hn⟩ := h
  have hC : 0 ≤ C := (norm_nonneg _).trans hn
  have key := (exists_besselPotential_eq_lp_norm_le_iff t u hC).1 ⟨v, hv, hn⟩
  have hle : (∫⁻ x, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ s) * ‖(𝓕 u) x‖ₑ ^ (2 : ℕ) ∂volume) ≤
      ∫⁻ x, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ t) * ‖(𝓕 u) x‖ₑ ^ (2 : ℕ) ∂volume := by
    refine lintegral_mono fun x ↦ ?_
    have hx : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hx hst)) _
  obtain ⟨v', hv', hn'⟩ := (exists_besselPotential_eq_lp_norm_le_iff s u hC).2 (hle.trans key)
  exact ⟨u, v', hu, hv', hn'⟩

/-- Finite sums in the Bessel carrier. -/
theorem ivflux_hasSobolevNormLE_sum {ι : Type*} {s : ℝ} (S : Finset ι) {f : ι → Vec d → ℝ} {C : ι → ℝ}
    (h : ∀ i ∈ S, HasSobolevNormLE s (f i) (C i)) :
    HasSobolevNormLE s (fun x ↦ ∑ i ∈ S, f i x) (∑ i ∈ S, C i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, 0, ?_, ?_, by simp⟩
    · filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))] with x hx
      simp
    · change besselPotential (EuclideanSpace ℝ (Fin d)) ℂ s
        (Lp.toTemperedDistributionCLM ℂ volume 2 0) = Lp.toTemperedDistributionCLM ℂ volume 2 0
      rw [map_zero, map_zero]
  | insert a S ha ih =>
    have := ivreg_hasSobolevNormLE_lin 1 1 (h a (Finset.mem_insert_self _ _))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using this

/-- `L²(ℝ^d) ⊆ H^{s}` for `s ≤ 0`. -/
theorem ivflux_hasSobolevNormLE_of_memLp {s : ℝ} (hs : s ≤ 0) {f : Vec d → ℝ} (hf : MemLp f 2 volume) :
    ∃ C, HasSobolevNormLE s f C := by
  have h1 : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ (f (WithLp.ofLp x) : ℂ)) 2 volume :=
    (hf.comp_measurePreserving (PiLp.volume_preserving_ofLp (Fin d))).ofReal
  refine ⟨_, ivflux_hasSobolevNormLE_mono hs (t := 0) ⟨h1.toLp _, h1.toLp _, h1.coeFn_toLp, ?_, le_rfl⟩⟩
  rw [besselPotential_zero]
  rfl
end IntermittentField
