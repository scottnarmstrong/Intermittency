module

public import SpontaneousStochasticity.Omit.ComparisonOscillation
public import SpontaneousStochasticity.Omit.HessianWidth
public import SpontaneousStochasticity.Compare.Corrector
import SpontaneousStochasticity.Compare.InterfaceGeometry
import SpontaneousStochasticity.Compare.InterfaceEquation
import SpontaneousStochasticity.Compare.InterfaceGradient

/-! # The oscillation and locality of the signed comparison slopes -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad
open Homogenization.Book.Ch02
open Interfaces.Compare Interfaces.Omit Compare Algsuperdiff.Section4.Support
open scoped ENNReal

/-- Both comparison gradients have the upper-band locality, uniform
order-64 bounds, and the prescribed large-window order-32 oscillation
of size `ε² γ³`. -/
theorem exists_omission_comparison_at_width (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d) (hcstar : 0 < cstar)
    (ψ : ℝ → ℝ) (hψ : IsComparisonBump ψ) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      ∀ (γ c1 Chom eps : ℝ), 0 < γ → γ ≤ γ₀ → eps ∈ Set.Ioc 0 (1 / 2) →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m : ℤ),
        let h₀ := omissionLowerWidth d Chom eps γ
        let h := Blocks.blockWidth c1 γ
        let n₂ := m + omissionFirstWidth Chom eps + ⌈Real.log γ⁻¹ / Real.log 3⌉
        IsComparisonBlock γ c1 h₀ →
        ∀ (e : Vec d), ‖HilbertVec.ofVec e‖ = 1 → ∀ adjoint : Bool,
        ∀ (φ : ℝ → ℝ) (_hext : ∀ t ≥ 0, φ t = ψ t) (hc : Continuous φ)
          (hp : ∀ t ≥ 0, φ t ∈ Set.Icc (0 : ℝ) 1) (hz : ∀ t ≥ 1, φ t = 0),
        let s : ℝ := if adjoint then -1 else 1
        let F := comparisonCorrector hP ν m h h₀ hd hc hp hz s (by cases adjoint <;> simp [s]) e
        let Q := openCube (0 : Vec d) ((3 : ℝ) ^ (n₂ + 2))
        MemLp (F : ShellSequence d → HilbertVec d) 64 P.toMeasure ∧
        eLpNorm F 64 P.toMeasure ≤ ENNReal.ofReal (1 / 3) ∧
        (∃ f, @Measurable _ _ (comparisonUpperSigma d m h h₀) _ f ∧
          f =ᵐ[P.toMeasure] fun ω => HilbertVec.ofVec e + F ω) ∧
        ∃ V : ShellSequence d → ℝ, MemLp V 32 P.toMeasure ∧
          eLpNorm V 32 P.toMeasure ≤ ENNReal.ofReal (C * eps ^ 2 * γ ^ 3) ∧
          ∀ᵐ ω ∂P.toMeasure, normalizedL2On Q (fun x =>
            ‖shellRealization F ω x - omissionBoxAverage hP (n₂ + 2) F ω‖) ≤ V ω := by
  obtain ⟨A, g, hA, hg, hg32, HA⟩ := comparisonFieldIIStmt_holds ψ hψ d cstar hd hcstar
  obtain ⟨B, hB, HB⟩ := exists_omission_comparison_oscillation d
  refine ⟨B * A, g, mul_pos hB hA, hg, hg32, ?_⟩
  intro γ c1 Chom eps hγ hsmall heps P hP ν m h₀ h n₂ hblock e he adjoint φ hext hc hp hz s F Q
  have hs : |s| = 1 := by cases adjoint <;> simp [s]
  have hF := comparisonCorrector_isShellStationaryGradient hP ν m h h₀ hd hc hp hz s hs e
  have hclip := clippedComparisonSkew_eq_clippedUpperBlock hP ν m h h₀ hd hext
  have Hprops := HA γ c1 hγ hsmall P hP ν m h₀ hblock
  dsimp only at Hprops
  rw [hclip] at Hprops
  have hF' : IsShellStationaryGradient P
      (fun ω => (effectiveDiffusivity P hP m ν : ℝ) • (1 : Mat d) +
        (effectiveDiffusivity P hP m ν : ℝ) • comparisonOrient adjoint
          (clippedUpperBlock P hP ν m h h₀ hd φ ω 0)) e F := by
    simpa only [comparisonOrient_clippedUpperBlock, smul_smul] using hF
  obtain ⟨h64, hn, ⟨J, hJ, hweak, hJp, hJn⟩, ⟨f, hf, heq, _⟩⟩ := Hprops e he adjoint F hF'
  have h32 : MemLp (fun ω => matrixFrobeniusNorm (J ω)) (ENNReal.ofReal 32) P.toMeasure := by
    rwa [ENNReal.ofReal_ofNat]
  obtain ⟨V, hV, hVn, hVpoint⟩ := HB hP (n₂ + 2) F hJ hweak (by norm_num : (2 : ℝ) ≤ 32) h32
  rw [ENNReal.ofReal_ofNat] at hV hVn
  refine ⟨h64, hn, ⟨f, hf, heq⟩, V, hV, hVn.trans ?_, hVpoint⟩
  have hscale := omission_hessian_width d hd Chom heps hγ (hsmall.trans (hg32.trans (by norm_num))) m
  refine (mul_le_mul' le_rfl hJn).trans ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hB.le (by positivity))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (B * A) * ((3 : ℝ) ^ (n₂ + 2 - m - h₀) * Real.sqrt γ) := by
      rw [show (n₂ + 2 - m - h₀ : ℤ) = (n₂ + 2) + -(m + h₀) by omega,
        zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0) (n₂ + 2) (-(m + h₀))]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hscale (mul_nonneg hB.le hA.le)).trans_eq (by ring)

end SpontaneousStochasticity.Omit
