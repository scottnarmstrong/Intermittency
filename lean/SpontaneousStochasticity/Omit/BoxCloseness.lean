module

public import SpontaneousStochasticity.Omit.ResidualLoad
public import SpontaneousStochasticity.Omit.FluxProjection
public import SpontaneousStochasticity.Compare.Corrector
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # The stationary comparison inverse on an omission box -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02
open MeasureTheory Compare Grad Diffstat EuclideanProjection
open scoped ENNReal InnerProductSpace

/-- The order-eight box gradient estimate and the identity of the two
normalized fluxes, from sections/05-contraction.tex:228–231. The right
side contains the actual centered residual and clipping error of the
forward field. -/
theorem omission_box_closeness {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d gamma cstar P) (ν : {v : ℝ // 0 < v}) (m h h₀ n : ℤ)
    (e : Vec d) (F J : ShellGradientL2 P)
    (hF : F ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩)
    (hJ : J ∈ (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmoduleᗮ)
    (hd : 2 ≤ d) {ψ : ℝ → ℝ} (hcont : Continuous ψ)
    (hψ : ∀ t ≥ 0, ψ t ∈ Set.Icc (0 : ℝ) 1) (hzero : ∀ t ≥ 1, ψ t = 0) :
    let G := fun ω => HilbertVec.ofVec e + omissionBoxAverage hP n F ω
    let B := Blocks.normalizedUpperBlock P hP ν m h h₀
    let Bt := clippedUpperBlock P hP ν m h h₀ hd ψ
    let Y := fun ω => matrixFrobeniusNorm (Bt ω 0 - B ω 0)
    let R := omissionBoxResidual hP ν m h h₀ n e F J
    MemLp R 8 P.toMeasure → MemLp Y 16 P.toMeasure → MemLp G 16 P.toMeasure →
    let σ := (effectiveDiffusivity P hP m ν : ℝ)
    let K := clippedUpperBlockOperator hP ν m h h₀ hd hcont hψ hzero
    let Ft := comparisonCorrector hP ν m h h₀ hd hcont hψ hzero 1 (by simp) e
    let α := stationaryFullGradient P e (omissionBoxAverage hP n F)
    let αt := stationaryFullGradient P e Ft
    let H := σ⁻¹ • omissionBoxAverage hP n J - (α + shellBoundedCoefficientOperator K α)
    let V := omissionBoxAverage hP n F - Ft
    let M := eLpNorm R 8 P.toMeasure + eLpNorm Y 16 P.toMeasure * eLpNorm G 16 P.toMeasure
    MemLp (⇑H) 8 P.toMeasure ∧ eLpNorm (⇑H) 8 P.toMeasure ≤ M ∧
      MemLp (⇑V) 8 P.toMeasure ∧ eLpNorm (⇑V) 8 P.toMeasure ≤
        ENNReal.ofReal ((4 / 3) * ‖euclideanGradientProjection64 hd‖) * M ∧
      σ⁻¹ • omissionBoxAverage hP n J - (αt + shellBoundedCoefficientOperator K αt) =
        V + shellBoundedCoefficientOperator K V + H := by
  intro G B Bt Y R hR hY hG σ K Ft α αt H V M
  let op := shellBoundedCoefficientOperator K
  let W := fun ω => HilbertVec.applyMat (B ω 0 - Bt ω 0) (G ω)
  let Φ := σ⁻¹ • omissionBoxAverage hP n J
  let S := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule
  have ha : (α : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] G :=
    ae_stationaryFullGradient_apply e _
  have hK := ae_clippedUpperBlockOperator hP ν m h h₀ hd hcont hψ hzero
  have hHae : (H : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] R + W := by
    filter_upwards [Lp.coeFn_sub Φ (α + op α),
      Lp.coeFn_smul σ⁻¹ (omissionBoxAverage hP n J), Lp.coeFn_add α (op α),
      ae_shellBoundedCoefficientOperator_apply K α, ha, hK] with ω h₁ h₂ h₃ h₄ h₅ h₆
    change (Φ - (α + op α) : ShellGradientL2 P) ω = _
    rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, h₃, Pi.add_apply, h₄, h₅, h₆]
    change σ⁻¹ • omissionBoxAverage hP n J ω -
      (G ω + matToHilbertOperator d (Bt ω 0) (G ω)) =
        (σ⁻¹ • omissionBoxAverage hP n J ω - matToHilbertOperator d (B ω 0) (G ω) - G ω) +
          matToHilbertOperator d (B ω 0 - Bt ω 0) (G ω)
    rw [map_sub, sub_apply]
    abel
  obtain ⟨hLoad, hnorm, _, _⟩ := omission_comparison_load_moment hP ν m h h₀ n e F J hd hcont hR hY hG
  have hHL : MemLp (⇑H) 8 P.toMeasure := hLoad.ae_eq hHae.symm
  have hHnorm : eLpNorm (⇑H) 8 P.toMeasure ≤ M := (eLpNorm_congr_ae hHae).le.trans hnorm
  have hFtr := comparisonCorrector_spec hP ν m h h₀ hd hcont hψ hzero 1 (by simp) e
  have havg : omissionBoxAverage hP n F ∈ S := (omissionBoxAverage_preserves hP n F).1 hF
  have hΦ : Φ ∈ Sᗮ := Sᗮ.smul_mem σ⁻¹ ((omissionBoxAverage_preserves hP n J).2 hJ)
  let ec := Lp.const (p := 2) P.toMeasure (HilbertVec.ofVec e)
  have hec : ec ∈ Sᗮ := omission_constant_orthogonal hP (HilbertVec.ofVec e) _ (Lp.coeFn_const _ _ _)
  have ht : Ft + op Ft + op ec ∈ Sᗮ := by
    have hh := hFtr.2
    simpa only [one_smul, comparisonCorrectorLoad] using hh
  have hid : Φ - (αt + op αt) = V + op V + H := by
    change Φ - ((ec + Ft) + op (ec + Ft)) =
      (omissionBoxAverage hP n F - Ft) + op (omissionBoxAverage hP n F - Ft) +
        (Φ - ((ec + omissionBoxAverage hP n F) + op (ec + omissionBoxAverage hP n F)))
    rw [map_sub, map_add, map_add]
    abel
  have hΦt : αt + op αt ∈ Sᗮ := by
    have heq : αt + op αt = ec + (Ft + op Ft + op ec) := by
      change ec + Ft + op (ec + Ft) = _
      rw [map_add]
      abel
    rw [heq]
    exact Sᗮ.add_mem hec ht
  have hV : IsComparisonSolution K 1 H V := by
    refine ⟨S.sub_mem havg hFtr.1, ?_⟩
    rw [one_smul, ← hid]
    exact Sᗮ.sub_mem hΦ hΦt
  obtain ⟨hVL, hvnorm⟩ := omission_comparison_solution_moment hP ν m h h₀ hd
    hcont hψ hzero 1 (by simp) H V hHL hV
  refine ⟨hHL, hHnorm, hVL, ?_, hid⟩
  rw [← ofReal_lpNorm hVL]
  have h := ENNReal.ofReal_le_ofReal hvnorm
  rw [ENNReal.ofReal_mul (by positivity), ofReal_lpNorm hHL] at h
  exact h.trans (mul_le_mul_right hHnorm _)

end SpontaneousStochasticity.Omit
