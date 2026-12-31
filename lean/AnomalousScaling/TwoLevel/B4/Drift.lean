module

public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.Prelim.Compare.OffGrid

/-!
# Fractional forcing from the drift size

The scaled Hölder bound from 09:226 controls the fractional part of the
drift contribution in 09:564. The ratio of the two comparison diffusivities
is left explicit.
-/

public section

open Homogenization
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

/-- On the cube of scale `j`, the drift size controls the fractional forcing
normalized at the comparison diffusivity `σ`. -/
theorem exists_twoRem_drift_forcing_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : ℝ}, s ∈ Set.Ioc 0 (1 / 4) →
      ∀ (σbar : ℤ → ℝ) (x : Vec d) (j : ℤ) (g : Vec d → Vec d) {σ : ℝ},
        0 < σ → 0 < σbar j →
        ENNReal.ofReal (FirstOrder.foForcing σ s x j g) ≤
          ENNReal.ofReal (C * (σbar j / σ)) * sizeDelta σbar j (cube x j) g := by
  obtain ⟨C, hC, h⟩ := fracSeminorm_le_holderHalfSeminorm d
  refine ⟨C, hC, ?_⟩
  intro s hs σbar x j g σ hσ hσj
  let Q := cube x j
  have hf := h s hs 1 (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) x j g
  rw [compare_rotCube_one] at hf
  have hscale : 0 < (σbar j)⁻¹ * (3 : ℝ) ^ ((j : ℝ) / 2) := by positivity
  have ha : 0 < C * (σbar j / σ) := by positivity
  by_cases hfin : holderHalfSeminorm Q g = ∞
  · rw [sizeDelta, hfin, ENNReal.mul_top (ENNReal.ofReal_pos.2 hscale).ne',
      ENNReal.mul_top (ENNReal.ofReal_pos.2 ha).ne']
    exact le_top
  · have hft := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hf
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hft
    have hc : 0 ≤ σ⁻¹ * (3 : ℝ) ^ (s * (j : ℝ)) := by positivity
    have he : σ⁻¹ * (3 : ℝ) ^ (s * (j : ℝ)) * (C * (3 : ℝ) ^ ((1 / 2 - s) * (j : ℝ))) =
        (C * (σbar j / σ)) * ((σbar j)⁻¹ * (3 : ℝ) ^ ((j : ℝ) / 2)) := by
      calc
        _ = (C * σ⁻¹) * ((3 : ℝ) ^ (s * (j : ℝ)) * (3 : ℝ) ^ ((1 / 2 - s) * (j : ℝ))) := by ring
        _ = (C * σ⁻¹) * (3 : ℝ) ^ ((j : ℝ) / 2) := by
          rw [← Real.rpow_add three_pos]
          congr 1
          ring_nf
        _ = _ := by field_simp [hσj.ne']
    calc
      _ ≤ ENNReal.ofReal ((C * (σbar j / σ)) * ((σbar j)⁻¹ * (3 : ℝ) ^ ((j : ℝ) / 2)) *
          (holderHalfSeminorm Q g).toReal) := by
        apply ENNReal.ofReal_le_ofReal
        simpa only [FirstOrder.foForcing, ← mul_assoc, he] using
          mul_le_mul_of_nonneg_left hft hc
      _ = _ := by
        rw [sizeDelta, ENNReal.ofReal_mul (mul_nonneg ha.le hscale.le),
          ENNReal.ofReal_toReal hfin, ENNReal.ofReal_mul ha.le, mul_assoc]

end AnomalousScaling.TwoLevel
