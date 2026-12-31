module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.maximalHistory
public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.firstVariation
public import AZCondensed.Frozen.Defs.harmonicCubeGrad


/-! Assembly of the two band-row estimates with a common scalar bias. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

/-- Proposition 8.4. The signed first variation estimate and the scalar bias gap, using the
signed-mean and bias-gap results as inputs. -/
theorem band_row_of_inputs (d : ℕ) (hd : 2 ≤ d)
    (signed_mean :
      ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
      ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
      ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
      ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ b : ℤ → ℝ,
      (∀ (j : ℤ) (ξ : Vec d),
        Integrable (fun ω ↦ volumeAverageVec (cube 0 (j - 2)) (harmonicCubeGrad M 0 j ω ξ))
          M.P.toMeasure ∧
        (∫ ω, volumeAverageVec (cube 0 (j - 2)) (harmonicCubeGrad M 0 j ω ξ) ∂M.P.toMeasure) =
          (1 + b j) • ξ) ∧
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
      ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
      ∀ k : ℕ, 3 * J ≤ k →
      let h := blockLength γ
      let S := fun j ↦ observationMoment M n e' obs p j 0
      maximalHistory S n g₀ h (k - 1) →
      let m := ladderScale g₀ h k
      let L := m - h
      let L' := m - ((J : ℤ) + 1) * h
      Integrable (firstVariationIntegrand M n e' obs p m L L') M.P.toMeasure ∧
      |firstVariation M n e' obs p m L L' -
          p * (b m - b L) * (S L').toReal| ≤ C * p ^ 2 * γ * (S L').toReal)
    (bias_gap :
      ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
      ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
      ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
      ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ b : ℤ → ℝ,
      (∀ (j : ℤ) (ξ : Vec d),
        Integrable (fun ω ↦ volumeAverageVec (cube 0 (j - 2)) (harmonicCubeGrad M 0 j ω ξ))
          M.P.toMeasure ∧
        (∫ ω, volumeAverageVec (cube 0 (j - 2)) (harmonicCubeGrad M 0 j ω ξ) ∂M.P.toMeasure) =
          (1 + b j) • ξ) ∧
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
      ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
      ∀ k : ℕ, 3 * J ≤ k →
      let h := blockLength γ
      let S := fun j ↦ observationMoment M n e' obs p j 0
      maximalHistory S n g₀ h (k - 1) →
      let m := ladderScale g₀ h k
      let L := m - h
      |b m - b L| ≤ C * Real.sqrt (γ / h)) :
    ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∃ b : ℤ → ℝ,
    (∀ (j : ℤ) (ξ : Vec d),
      Integrable (fun ω ↦ volumeAverageVec (cube 0 (j - 2)) (harmonicCubeGrad M 0 j ω ξ))
        M.P.toMeasure ∧
      (∫ ω, volumeAverageVec (cube 0 (j - 2)) (harmonicCubeGrad M 0 j ω ξ) ∂M.P.toMeasure) =
        (1 + b j) • ξ) ∧
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ k : ℕ, 3 * J ≤ k →
    let h := blockLength γ
    let S := fun j ↦ observationMoment M n e' obs p j 0
    maximalHistory S n g₀ h (k - 1) →
    let m := ladderScale g₀ h k
    let L := m - h
    let L' := m - ((J : ℤ) + 1) * h
    Integrable (firstVariationIntegrand M n e' obs p m L L') M.P.toMeasure ∧
    |firstVariation M n e' obs p m L L' -
        p * (b m - b L) * (S L').toReal| ≤ C * p ^ 2 * γ * (S L').toReal ∧
    |b m - b L| ≤ C * Real.sqrt (γ / h) := by
  obtain ⟨J₁, hJ₁, H₁⟩ := signed_mean
  obtain ⟨J₂, hJ₂, H₂⟩ := bias_gap
  refine ⟨max J₁ J₂, hJ₁.trans (le_max_left _ _), ?_⟩
  intro J hJ cstar hcstar
  obtain ⟨C₀₁, hC₀₁, C₁, γ₁, hC₁, hγ₁, hγ₁', H₁⟩ :=
    H₁ J ((le_max_left _ _).trans hJ) cstar hcstar
  obtain ⟨C₀₂, hC₀₂, C₂, γ₂, hC₂, hγ₂, hγ₂', H₂⟩ :=
    H₂ J ((le_max_right _ _).trans hJ) cstar hcstar
  have hc₁ : 0 < C₀₁ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 256)
    ((le_max_left _ _).trans hC₀₁)
  have hc₂ : 0 < C₀₂ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 256)
    ((le_max_left _ _).trans hC₀₂)
  have hmin : min γ₁ γ₂ ≤ (max C₀₁ C₀₂)⁻¹ := by
    rcases le_total C₀₁ C₀₂ with h | h
    · rw [max_eq_right h]
      exact (min_le_right _ _).trans hγ₂'
    · rw [max_eq_left h]
      exact (min_le_left _ _).trans hγ₁'
  refine ⟨max C₀₁ C₀₂, hC₀₁.trans (le_max_left _ _), max C₁ C₂,
    min γ₁ γ₂, hC₁.trans (le_max_left _ _), lt_min hγ₁ hγ₂, hmin, ?_⟩
  intro γ hγ hγle M hM hR
  obtain ⟨b₁, hb₁, H₁⟩ := H₁ γ hγ (hγle.trans (min_le_left _ _)) M hM hR
  obtain ⟨b₂, hb₂, H₂⟩ := H₂ γ hγ (hγle.trans (min_le_right _ _)) M hM hR
  have hb : b₁ = b₂ := by
    funext j
    let e : Vec d := fun _ ↦ 1
    have he := (hb₁ j e).2.symm.trans (hb₂ j e).2
    have hi := congrFun he (⟨0, by omega⟩ : Fin d)
    change (1 + b₁ j) * 1 = (1 + b₂ j) * 1 at hi
    linarith only [hi]
  refine ⟨b₁, hb₁, ?_⟩
  intro p hp hpr n e' he' obs g₀ hg₀ hg₁ k hk
  dsimp only
  intro hhist
  have hp₁ := hpr.trans (inv_anti₀ hc₁ (le_max_left C₀₁ C₀₂))
  have hp₂ := hpr.trans (inv_anti₀ hc₂ (le_max_right C₀₁ C₀₂))
  obtain ⟨hI, hS⟩ := H₁ p hp hp₁ n e' he' obs g₀ hg₀ hg₁ k hk hhist
  have hB := H₂ p hp hp₂ n e' he' obs g₀ hg₀ hg₁ k hk hhist
  rw [← hb] at hB
  refine ⟨hI, hS.trans ?_, hB.trans ?_⟩
  · gcongr
    exact le_max_left _ _
  · gcongr
    exact le_max_right _ _

end

end AZCondensed
