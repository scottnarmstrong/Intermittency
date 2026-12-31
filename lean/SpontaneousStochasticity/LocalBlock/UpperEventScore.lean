module

public import SpontaneousStochasticity.LocalBlock.TopUpperEvent
public import SpontaneousStochasticity.LocalBlock.CrudeScore
import SpontaneousStochasticity.LocalBlock.UpperContribution
import SpontaneousStochasticity.Composite.ScalarComparison
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # The negligible upper-shell contribution of the top score -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization Pairing
open scoped ENNReal

/-- On one common upper event the derivative tests hold at every
specified interior parent, with a uniform crude bound at all fine
windows. Its complement contributes the Gaussian error in
sections/05-contraction.tex:466. -/
theorem localBlock_upperEventScore (d : ℕ) (hd : 2 ≤ d) (cstar δ : ℝ)
    (hcs : 0 < cstar) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (k k1 k2 : ℤ)
    (hk : 0 ≤ k) (hk1 : 0 ≤ k1) (hk2 : 3 ≤ k2) :
    ∃ γ₀ A C c : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < A ∧ 0 < C ∧ 0 < c ∧
      ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
      ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (Creg : ℝ) (m h : ℤ), 4 * (k + k1 + k2) ≤ h →
      (h : ℝ) ≤ (Real.sqrt γ)⁻¹ →
      let β := Creg * Real.sqrt γ
      0 ≤ β → β ≤ 1 / 4 → β + γ ≤ 1 →
      (3 : ℝ) ^ (β * (h : ℝ)) ≤ 2 →
      ∀ (T : Finset (Vec d)), (∀ z ∈ T, z ∈ openCube 0 ((3 : ℝ) ^ (m + h))) →
      ∃ E : Set (ShellSequence d),
        @MeasurableSet _ (Shell.upperSigma m) E ∧
        (∀ ω ∈ E, ∀ z ∈ T,
          Blocks.blockDerivativeSize (m + k + k1 + k2 + 3) z
            (Blocks.normalizedUpperBlock P hP ν m h 0 ω) ≤ δ) ∧
        (∀ ω ∈ E, ∀ y, openCube y ((3 : ℝ) ^ (m + 1)) ⊆ openCube 0 ((3 : ℝ) ^ (m + h + 1)) →
          Blocks.blockDerivativeSize (m + 1) y (Blocks.normalizedUpperBlock P hP ν m h 0 ω) ≤ 2 * δ) ∧
        (∀ ω : OmegaReg d γ, ω.1 ∈ E →
          localPairingRandomScore hP Creg (m + h) ν 0 ω.1 ≤
            ENNReal.ofReal (A * localBlock_scoreAverage hP Creg m ν (localBlock_crudeCenters d m h) ω.1)) ∧
        (∫⁻ ω, (Eᶜ.indicator (localPairingRandomScore hP Creg (m + h) ν 0) ω) ^ (4 : ℕ)
          ∂P.toMeasure) ^ (1 / 4 : ℝ) ≤
          ENNReal.ofReal (C * Real.exp (-c / γ)) * localPairingFourthMoment hP Creg m ν := by
  obtain ⟨Cg, Ag, hCg, hAg, hcrude⟩ := localBlock_crudeScore_le d hd
  obtain ⟨gU, K, c, hgU, hgU₁, hK, hc, hU⟩ :=
    localBlock_topUpperEvent d hd cstar 16 δ hcs (by norm_num) hδ k k1 k2 hk hk1 hk2
  obtain ⟨gS, hgS, _, hσ⟩ := Composite.cutoff_effectiveDiffusivity_comparison d cstar hcs
  let A := Ag * (3 + Cg) ^ 2
  let C := Ag * (3 + Cg * K) ^ 2 * Real.exp (1 / 8)
  refine ⟨min gU gS, A, C, c / 8, lt_min hgU hgS, (min_le_left _ _).trans hgU₁,
    by dsimp only [A]; positivity, by dsimp only [C]; positivity, by positivity, ?_⟩
  intro γ hγ hsmall P hP ν Creg m h hh hcap β hβ hβ₁ hβγ hscale T hT
  have hh₀ : 0 ≤ h := by omega
  have hhp : 1 ≤ h := by omega
  have hcast : ((h.toNat : ℕ) : ℤ) = h := Int.toNat_of_nonneg hh₀
  obtain ⟨hS₁, hS₂⟩ := hσ γ hγ (hsmall.trans (min_le_right _ _)) P hP m ν h.toNat
  rw [hcast] at hS₁ hS₂
  rw [← Int.cast_natCast, hcast] at hS₂
  obtain ⟨E, X, hE, hXm, hXn, htail, hX₀, hXδ, hEδ, hwindow⟩ :=
    hU hγ (hsmall.trans (min_le_left _ _)) hP ν m h hh hcap T hT
  let Y := localBlock_scoreAverage hP Creg m ν (localBlock_crudeCenters d m h)
  let F := localPairingRandomScore hP Creg (m + h) ν 0
  have hY₀ (ω : ShellSequence d) : 0 ≤ Y ω := by
    unfold Y localBlock_scoreAverage
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  have hY := localBlock_scoreAverage_measurable hP Creg hβ (hβ₁.trans_lt (by norm_num)) m ν
    (localBlock_crudeCenters d m h) Set.univ (fun _ _ => Set.subset_univ _)
  have hYnorm := localBlock_scoreAverage_eLpNorm hP Creg hβ (hβ₁.trans_lt (by norm_num)) m ν
    (localBlock_crudeCenters d m h)
  have hcScore (ω : OmegaReg d γ) : F ω.1 ≤ ENNReal.ofReal (Ag * (3 + Cg * X ω.1) ^ 2 * Y ω.1) :=
    hcrude hP hγ ν Creg m h hhp ω hβ hβ₁ hβγ hscale hS₁ hS₂ (X ω.1) (hwindow ω.1)
  refine ⟨E, hE, hEδ, ?_, ?_, ?_⟩
  · intro ω hω y hy
    exact (hwindow ω y hy).trans (mul_le_mul_of_nonneg_left (hXδ ω hω) (by norm_num))
  · intro ω hω
    refine (hcScore ω).trans (ENNReal.ofReal_le_ofReal ?_)
    have hx : X ω.1 ≤ 1 := (hXδ ω.1 hω).trans hδ₁
    have hl : 3 + Cg * X ω.1 ≤ 3 + Cg := by
      simpa only [mul_one] using add_le_add (le_refl (3 : ℝ)) (mul_le_mul_of_nonneg_left hx hCg.le)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by have := hX₀ ω.1; positivity) hl 2) hAg.le) (hY₀ ω.1)
  · have hfull : ∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d γ :=
      (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).2 (Model.omegaReg_measure_eq_one P hP)
    have hF : ∀ᵐ ω ∂P.toMeasure, ω ∈ Eᶜ → F ω ≤ ENNReal.ofReal (Ag * (3 + Cg * X ω) ^ 2 * Y ω) :=
      hfull.mono fun ω hω _ => hcScore ⟨ω, hω⟩
    have h := localBlock_upperContribution hP m Eᶜ X Y F Ag Cg K c hAg.le hCg.le hK.le
      hX₀ hY₀ hE.compl hXm hY (by simpa only [ENNReal.ofReal_ofNat] using hXn) htail hF
    refine h.trans ?_
    have he : -c / (8 * γ) = -(c / 8) / γ := by field_simp
    rw [he]
    exact mul_le_mul_right hYnorm _

end SpontaneousStochasticity.LocalBlock
