module

public import SpontaneousStochasticity.PairingScaling.Normalize
public import SpontaneousStochasticity.Gauge.Cutoff
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The unnormalized pairing on one interior cell -/

public section

namespace SpontaneousStochasticity.Bilinear

open Algsuperdiff.Section3 Algsuperdiff.Section4.Support Homogenization MeasureTheory Pairing PairingScaling
open scoped ENNReal

/-- Multiply the normalized cutoff estimate by the volume of the inner
cube to obtain the cell estimate of sections/06-rate.tex:379–383. The
actual scaled test size may be bounded by the partition constant. -/
theorem bilinear_cell_pairing {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (Creg : ℝ) (hβ₀ : 0 ≤ Creg * Real.sqrt γ)
    (hβ : Creg * Real.sqrt γ < 1 / 2) (ν : {v : ℝ // 0 < v})
    (n : ℤ) (z : Vec d) (j : OmegaReg d γ) :
    let U := openCube z ((3 : ℝ) ^ (n + 1))
    let Q := openCube z ((3 : ℝ) ^ n)
    let β := Creg * Real.sqrt γ
    let s := (effectiveDiffusivity P hP n ν).1
    let hg : 0 < γ := by obtain ⟨hp, _, _, _, _, _⟩ := hP; exact hp.gamma_pos
    let κ := Cutoff.cutoff n (Gauge.cutoffSampleOfOmegaReg hg j)
    ∀ (u v : H1Function U) (F G : Vec d → Vec d) (χ : Vec d → ℝ),
      ContinuousOn u.toFun (closure U) → ContinuousOn v.toFun (closure U) →
      ContinuousOn F (closure U) → ContinuousOn G (closure U) →
      IsDivFormWeakSolutionOn (fun x => ν.1 • (1 : Mat d) + κ x) U u F →
      IsDivFormWeakSolutionOn (fun x => ν.1 • (1 : Mat d) + -κ x) U v G →
      ContDiff ℝ 1 χ → HasCompactSupport χ → tsupport χ ⊆ Q →
      holderPairNorm n β s U u.toFun F < ⊤ → holderPairNorm n β s U v.toFun G < ⊤ →
      |ν.1 * ∫ x in Q, χ x * vecDot (u.grad x) (v.grad x)| ≤
        (pairingTestSize n χ).toReal * (volume Q).toReal * s *
          (localPairingRandomScore hP Creg n ν z j.1).toReal *
          (holderPairNorm n β s U u.toFun F).toReal *
          (holderPairNorm n β s U v.toFun G).toReal := by
  intro U Q β s hg κ u v F G χ hu hv hF hG huf hvg hχ hc hsub hnF hnG
  have h := abs_cutoff_pairing_le hP Creg hβ₀ hβ ν n z j u v F G χ
    hu hv hF hG huf hvg hχ hc hsub hnF hnG
  let V := (volume Q).toReal
  have hr : 0 < (3 : ℝ) ^ n := zpow_pos (by norm_num) _
  have hV : 0 < V := by
    change 0 < (volume (openCube z ((3 : ℝ) ^ n))).toReal
    rw [Classical.volume_openCube_side z hr, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
    exact pow_pos hr _
  have hscale := mul_le_mul_of_nonneg_left h hV.le
  change V * |ν.1 * V⁻¹ * ∫ x in Q, χ x * vecDot (u.grad x) (v.grad x)| ≤ _ at hscale
  have he (b : ℝ) : V * |ν.1 * V⁻¹ * b| = |ν.1 * b| := by
    calc
      _ = |V * (ν.1 * V⁻¹ * b)| := by
        simpa only [abs_of_pos hV] using (abs_mul V (ν.1 * V⁻¹ * b)).symm
      _ = _ := by congr 1; field_simp
  rw [he] at hscale
  exact hscale.trans_eq (by ring)

end SpontaneousStochasticity.Bilinear
