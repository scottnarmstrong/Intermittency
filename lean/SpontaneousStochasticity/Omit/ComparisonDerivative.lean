module

public import SpontaneousStochasticity.Contract.ComparisonFlux
public import SpontaneousStochasticity.Compare.Corrector
import SpontaneousStochasticity.Compare.InterfaceGeometry
import SpontaneousStochasticity.Compare.InterfaceFields
import SpontaneousStochasticity.Gain.Derivative
import SpontaneousStochasticity.Blocksetup.ContractionGain
import SpontaneousStochasticity.Diffstat.Gradients

/-! # The mixed comparison gradient equals the comparison derivative -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad Diffstat CoarseObservables
open Interfaces.Compare Interfaces.Omit Interfaces.Gain Compare
open scoped InnerProductSpace

/-- At the reference diffusivity the two canonical comparison gradients
give the derivative of the actual clipped coefficient law. -/
theorem omission_comparison_derivative {d : ℕ} {γ cstar c1 : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (hd : 2 ≤ d) (ψ φ : ℝ → ℝ)
    (hψ : IsComparisonBump ψ) (hext : ∀ t ≥ 0, φ t = ψ t)
    (hc : Continuous φ) (hp : ∀ t ≥ 0, φ t ∈ Set.Icc (0 : ℝ) 1) (hz : ∀ t ≥ 1, φ t = 0)
    (ν : {v : ℝ // 0 < v}) (m h₀ : ℤ) (hb : IsComparisonBlock γ c1 h₀)
    (e : Vec d) (he : ‖HilbertVec.ofVec e‖ = 1)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hk : Blocks.IsStationarySkewField P κ ρ) (hκ : isOmissionComparisonSkew P hP ψ hd ν m (Blocks.blockWidth c1 γ) h₀ κ) :
    let h := Blocks.blockWidth c1 γ
    let σ : ℝ := effectiveDiffusivity P hP m ν
    let S := fun s => shellEffectiveConductivity (shellSkewCoeffLaw P s hk)
    let Ft := comparisonCorrector hP ν m h h₀ hd hc hp hz 1 (by simp) e
    let Ht := comparisonCorrector hP ν m h h₀ hd hc hp hz (-1) (by simp) e
    deriv S σ = ⟪stationaryFullGradient P e Ft, stationaryFullGradient P e Ht⟫_ℝ := by
  intro h σ S Ft Ht
  let B := clippedComparisonSkew hd ψ (Blocks.normalizedUpperBlock P hP ν m h h₀)
  let C := clippedUpperBlock P hP ν m h h₀ hd φ
  have hB : B = C := clippedComparisonSkew_eq_clippedUpperBlock hP ν m h h₀ hd hext
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  have hκ' : ∀ ω x, κ ω x = σ • C ω x := by
    intro ω x
    exact (hκ ω x).trans (congrArg (fun D => σ • D ω x) hB)
  obtain ⟨F, hF, _, hFder⟩ :=
    Contract.contraction_comparison_flux_family hP hd ψ hψ ν m h h₀ e he hk hκ
  let H (s : ℝ) : ShellGradientL2 P :=
    if hs : 0 < s then stationaryCorrection hP (stationarySkewField_neg hk) ⟨s, hs⟩ e else 0
  have hH : isComparisonGradientFamily P σ B e true H := by
    intro s hs
    have Hs := stationaryCorrection_spec hP (stationarySkewField_neg hk) ⟨s, hs⟩ e
    rw [show H s = stationaryCorrection hP (stationarySkewField_neg hk) ⟨s, hs⟩ e from dite_eq_left hs]
    have heq : (fun ω => comparisonOrient true (Interfaces.Compare.comparisonCoefficient s σ B ω 0)) =
        fun ω => s • (1 : Mat d) + -κ ω 0 := by
      funext ω
      change (s • (1 : Mat d) + σ • B ω 0).transpose = _
      rw [← hκ ω 0, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hk.2.2.1]
    exact heq.symm ▸ Hs
  have hclip : clippedComparisonSkew (cutoffABKModel P hP ν).shellPrefix.dimension ψ
      (Blocks.normalizedUpperBlock P hP ν m h h₀) = B := rfl
  have hder := Gain.comparisonDerivativeStmt_cond comparisonFieldPropertiesStmt_holds
    d γ cstar c1 P hP ν m h₀ hb ψ hψ
  dsimp only at hder
  rw [hclip] at hder
  have hdS := (hder e he F H hF hH).2 σ hσ
  have hBκ : (fun ω => σ • B ω 0) = fun ω => κ ω 0 :=
    funext fun ω => (hκ ω 0).symm
  have hCκ : (fun ω => (effectiveDiffusivity P hP m ν : ℝ) • C ω 0) = fun ω => κ ω 0 :=
    funext fun ω => (hκ' ω 0).symm
  have hCκ' (ω : ShellSequence d) :
      (effectiveDiffusivity P hP m ν : ℝ) • clippedUpperBlock P hP ν m h h₀ hd φ ω 0 = κ ω 0 :=
    congrFun hCκ ω
  have heF : F σ = Ft := by
    have H₁ := hF σ hσ
    change IsShellStationaryGradient P (fun ω => σ • (1 : Mat d) + (fun x => σ • B x 0) ω) e (F σ) at H₁
    rw [hBκ] at H₁
    have H₂ := comparisonCorrector_isShellStationaryGradient hP ν m h h₀ hd hc hp hz 1 (by simp) e
    dsimp only at H₂
    simp only [mul_one, hCκ'] at H₂
    exact (existsUnique_stationaryCorrection hP hk (effectiveDiffusivity P hP m ν) e).unique H₁ H₂
  have heH : H σ = Ht := by
    have H₁ := hH σ hσ
    change IsShellStationaryGradient P
      (fun ω => (σ • (1 : Mat d) + (fun x => σ • B x 0) ω).transpose) e (H σ) at H₁
    rw [hBκ] at H₁
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hk.2.2.1] at H₁
    have H₂ := comparisonCorrector_isShellStationaryGradient hP ν m h h₀ hd hc hp hz (-1) (by simp) e
    dsimp only at H₂
    simp only [mul_neg, mul_one, neg_smul, hCκ'] at H₂
    exact (existsUnique_stationaryCorrection hP (stationarySkewField_neg hk)
      (effectiveDiffusivity P hP m ν) e).unique H₁ H₂
  rw [← hFder, hdS.deriv, heF, heH, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_stationaryFullGradient_apply e Ft, ae_stationaryFullGradient_apply e Ht]
    with ω h₁ h₂
  rw [h₁, h₂]

end SpontaneousStochasticity.Omit
