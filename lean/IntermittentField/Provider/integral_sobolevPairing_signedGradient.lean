module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import MatrixChaos.Frozen.Defs.testMatrix
public import IntermittentField.Frozen.Defs.signedGradientPairing
public import IntermittentField.Frozen.Defs.sobolevPairing
import IntermittentField.Frozen.integral_inviscidCellMatrix
import IntermittentField.Frozen.sobolevPairing_eq
import IntermittentField.Signed.Mean.Limit

/-! Proof of the theorem `IntermittentField.integral_sobolevPairing_signedGradient`
(`sections/01-statements.tex:186`, `sections/07-inviscid.tex:183-184`), from
`Signed/Mean/Limit.lean`: almost surely `⟨𝟙_D J⁰₀, 𝟙_{A_*} E_{ik}⟩ = |A_*| 𝔹^{(0,0)}_{A_*}`, whose
mean is `|A_*| b_γ I`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

theorem integral_sobolevPairing_signedGradient (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ b : ℝ, (∀ i j : Fin d,
        ∫ ω, inviscidCellMatrix 0 0 (-2) ω i j ∂M.P.toMeasure = b * (1 : Mat d) i j) ∧
      ∀ s : ℝ, γ / 2 < s → s < 1 / 2 →
        let P : (ℤ → ShellField d) → Fin d → Fin d → ℝ := fun ω i k ↦
          sobolevPairing s (fun Φ ↦ signedGradientPairing ω (MatrixChaos.testMatrix Φ))
            (fun x ↦ (WithLp.ofLp ⁻¹' cube (0 : Vec d) (-2)).indicator
              (fun _ ↦ Matrix.single i k (1 : ℝ)) x)
        (∀ᵐ ω ∂M.P.toMeasure, ∀ i k, IsSobolevPairing s
          (fun Φ ↦ signedGradientPairing ω (MatrixChaos.testMatrix Φ))
          (fun x ↦ (WithLp.ofLp ⁻¹' cube (0 : Vec d) (-2)).indicator
            (fun _ ↦ Matrix.single i k (1 : ℝ)) x) (P ω i k)) ∧
        ∀ i k, Integrable (fun ω ↦ P ω i k) M.P.toMeasure ∧
          ∫ ω, b⁻¹ * P ω i k ∂M.P.toMeasure =
            (volume (cube (0 : Vec d) (-2))).toReal * (1 : Mat d) i k := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, γ₁, hC, hγ₁, hmean⟩ := IntermittentField.integral_inviscidCellMatrix d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, hae⟩ := IntermittentField.sgmean_ae d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle M hM hrot ↦ ?_⟩
  obtain ⟨h4, hb⟩ := hmean γ hγ (hle.trans (min_le_left _ _))
  obtain ⟨b, hb1, hbi⟩ := hb M hM hrot
  have hb0 : b ≠ 0 := by
    have := (abs_le.1 (hb1.trans h4)).1
    intro h; rw [h] at this; norm_num at this
  refine ⟨b, fun i j ↦ (hbi i j).2, fun s hs hs' ↦ ?_⟩
  have hA := hae γ hγ (hle.trans (min_le_right _ _)) M hM hrot s hs hs'
  have hP : ∀ᵐ ω ∂M.P.toMeasure, ∀ i k, sobolevPairing s
      (fun Φ ↦ signedGradientPairing ω (MatrixChaos.testMatrix Φ))
      (fun x ↦ (WithLp.ofLp ⁻¹' cube (0 : Vec d) (-2)).indicator
        (fun _ ↦ Matrix.single i k (1 : ℝ)) x) =
      (volume (cube (0 : Vec d) (-2))).toReal * inviscidCellMatrix 0 0 (-2) ω i k := by
    filter_upwards [hA] with ω hω i k
    exact IntermittentField.sobolevPairing_eq (hω i k)
  refine ⟨?_, fun i k ↦ ⟨?_, ?_⟩⟩
  · filter_upwards [hA, hP] with ω hω hω' i k
    rw [hω' i k]; exact hω i k
  · exact ((hbi i k).1.const_mul _).congr (by filter_upwards [hP] with ω hω; exact (hω i k).symm)
  · have e : ∫ ω, b⁻¹ * sobolevPairing s
        (fun Φ ↦ signedGradientPairing ω (MatrixChaos.testMatrix Φ))
        (fun x ↦ (WithLp.ofLp ⁻¹' cube (0 : Vec d) (-2)).indicator
          (fun _ ↦ Matrix.single i k (1 : ℝ)) x) ∂M.P.toMeasure =
        ∫ ω, b⁻¹ * ((volume (cube (0 : Vec d) (-2))).toReal * inviscidCellMatrix 0 0 (-2) ω i k)
          ∂M.P.toMeasure :=
      integral_congr_ae (by filter_upwards [hP] with ω hω; rw [hω i k])
    rw [e, integral_const_mul, integral_const_mul, (hbi i k).2]
    field_simp

end

end IntermittentField.Provider
