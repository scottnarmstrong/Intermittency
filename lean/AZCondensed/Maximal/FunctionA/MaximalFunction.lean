module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.maximalAverage
public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.maximalHistory
public import Algsuperdiff.Section4.Support.Events
import AZCondensed.Maximal.FunctionA.FiniteMaximum
import AZCondensed.Maximal.FunctionA.Translation

/-! # Assembly of the spatial maximal moment from the absorption and weighted steps -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Pointwise

namespace AZCondensed

/-- Proposition 6.3. The unweighted estimate and the two weighted inequalities under the history
condition, with a common constant. -/
theorem maximal_function_of_inputs (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (measurable_maximalAverage :
      ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n m : ℤ), n + 2 ≤ m → ∀ (p : ℝ), 2 ≤ p →
      p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ (obs : Observation d n) (z : Fin d → ℤ),
      let y := triadicLatticePoint (m - 2) z
      let m' : MeasurableSpace (ℤ → ShellField d) :=
        (⨆ k ≤ m, ⨆ x ∈ cube y m, MeasurableSpace.comap
          (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance) ⊔
        MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}
      @Measurable _ _ m' _ (maximalAverage M n e' obs p m z))
    (e_max_base_point :
      let observationAverage (n : ℤ) (e' : Vec d) (obs : Observation d n)
          (p : ℝ) (y : Vec d) (j : ℤ) (u : Vec d → ℝ) (du : Vec d → Vec d) : ℝ :=
        latticeAverage y n (j - 2) (fun x ↦ |observationValue n e' obs x u du| ^ p)
      ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ (j : ℤ) (a : Fin d → ℤ),
        let z : Vec d := (3 : ℝ) ^ (j - 2) • fun l ↦ (a l : ℝ)
        let W := cube z j
        ∃ D : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure → ℝ,
          Measurable D ∧
          (∫⁻ ω, (ENNReal.ofReal (D ω)) ^ (1 / (C * Real.sqrt γ))
            ∂M.P.toMeasure.completion) ≤ 2 ∧
          ∀ᵐ ω ∂M.P.toMeasure.completion,
            1 ≤ D ω ∧
            ∀ (n : ℤ), n + 2 ≤ j →
            ∀ (p : ℝ), 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
            ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
            let B := ⨆ (u : H1Function W) (g : VectorL2 W)
                (_ : IsNormalizedPair M j W (coeffField M.nu j ω) u g),
                ⨆ x : {x // x ∈ cellIndex d n (j - 2)},
                  (ENNReal.ofReal (observationAverage n e' obs p
                    (z + (3 : ℝ) ^ n • fun l ↦ (x.1 l : ℝ)) (n + 2)
                    (shrinkingAverageLimit u) u.grad)) ^ (1 / p)
            maximalAverage M n e' obs p j a ω ≤ B ∧
              B ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - n))) *
                ENNReal.ofReal (D ω))
    (p_maximal_function_expectation_sum :
      ∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ δ →
        ∀ p : ℝ, 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
        ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
        ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 → ∀ k : ℕ,
          let h := blockLength γ
          let g := ladderScale g₀ h
          let R := maximalAverage M n e' obs p
          let S := fun a ↦ observationMoment M n e' obs p (g a) 0
          let μ := M.P.toMeasure.completion
          let A := max 1 (⨆ a : Fin (k + 1), (∫⁻ ω, (R (g a) 0 ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p)))
          let B := max 1 (⨆ a : Fin (k + 1), (S a) ^ (1 / p))
          ∀ b : Fin (k + 1), 1 < A →
            A = (∫⁻ ω, (R (g b) 0 ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) →
            A ^ (2 * p) ≤ ENNReal.ofReal (C ^ p) * A ^ p *
              (B + ENNReal.ofReal ((3 : ℝ) ^ (-(h : ℝ) / 4)) * A) ^ p *
              (∑ a ∈ Finset.range (b : ℕ), ENNReal.ofReal ((3 : ℝ) ^
                (-(d : ℝ) * (((b : ℕ) : ℝ) - a - 1) * (h : ℝ) +
                  C * p * Real.sqrt γ * (((b : ℕ) : ℝ) - a) * (h : ℝ)))) +
              ENNReal.ofReal (C ^ p * (3 : ℝ) ^
                (-(d : ℝ) * (b : ℕ) * h + C * p * Real.sqrt γ * (((b : ℕ) : ℝ) + 1) * (h : ℝ))))
    (p_maximal_function_absorption :
      ∀ (C : ℝ), 1 ≤ C →
    ∃ K γ₀ : ℝ, 1 ≤ K ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ p : ℝ, 0 < γ → γ ≤ γ₀ → 2 ≤ p →
    p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
    ∀ (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n)
      (g₀ : ℤ) (k : ℕ),
    let h := blockLength γ
    let g := ladderScale g₀ h
    let R := maximalAverage M n e' obs p
    let S := fun a ↦ observationMoment M n e' obs p (g a) 0
    let μ := M.P.toMeasure.completion
    let M₀ := ⨆ a : Fin (k + 1), (∫⁻ ω, (R (g a) 0 ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p))
    let A := max 1 M₀
    let B := max 1 (⨆ a : Fin (k + 1), (S a) ^ (1 / p))
    A < ⊤ ∧ (1 < A → ∃ b : Fin (k + 1),
      A = (∫⁻ ω, (R (g b) 0 ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p))) →
    (∀ b : Fin (k + 1), 1 < A →
      A = (∫⁻ ω, (R (g b) 0 ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) →
      A ^ (2 * p) ≤ ENNReal.ofReal (C ^ p) * A ^ p *
        (B + ENNReal.ofReal ((3 : ℝ) ^ (-(h : ℝ) / 4)) * A) ^ p *
        (∑ a ∈ Finset.range (b : ℕ), ENNReal.ofReal ((3 : ℝ) ^
          (-(d : ℝ) * (((b : ℕ) : ℝ) - a - 1) * (h : ℝ) +
            C * p * Real.sqrt γ * (((b : ℕ) : ℝ) - a) * (h : ℝ)))) +
        ENNReal.ofReal (C ^ p * (3 : ℝ) ^
          (-(d : ℝ) * (b : ℕ) * h + C * p * Real.sqrt γ * (((b : ℕ) : ℝ) + 1) * (h : ℝ)))) →
    A ≤ ENNReal.ofReal K * B ∧ M₀ ≤ ENNReal.ofReal K * B)
    (p_maximal_function_weighted :
      ∀ (C : ℝ), 1 ≤ C →
    ∀ (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n)
    (p : ℝ), 2 ≤ p → ∀ (g₀ h : ℤ) (k : ℕ),
    let Ω := NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure
    let μ := M.P.toMeasure.completion
    let g := ladderScale g₀ h
    let R := maximalAverage M n e' obs p
    let S := fun j ↦ observationMoment M n e' obs p j 0
    let B := max 1 (⨆ a : Fin (k + 1), (S (g a)) ^ (1 / p))
    (⨆ a : Fin (k + 1), (∫⁻ ω, (R (g a) 0 ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p))) ≤
      ENNReal.ofReal C * B →
    (∀ y : Fin d → ℤ, (∫⁻ ω, (R (g k) y ω) ^ (2 * p) ∂μ) =
      ∫⁻ ω, (R (g k) 0 ω) ^ (2 * p) ∂μ) →
    maximalHistory S n g₀ h k →
    ∀ (y : Fin d → ℤ) (X : Ω → ℝ), AEMeasurable X μ →
    (∀ᵐ ω ∂μ, 0 ≤ X ω) → AEMeasurable (fun ω : Ω ↦ R (g k) y ω) μ →
      (∫⁻ ω, (ENNReal.ofReal (X ω) * R (g k) y ω) ^ p ∂μ) ^ (1 / p) ≤
        (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) *
          (∫⁻ ω, (R (g k) y ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ∧
      (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) *
          (∫⁻ ω, (R (g k) y ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ≤
        ENNReal.ofReal (4 * C) * (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) *
          (S (g k)) ^ (1 / p)) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ≤ (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
      p * Real.sqrt γ ≤ (blockLength γ : ℝ) ^ (-(1 / 2 : ℝ)) →
      Real.sqrt (p * γ) ≤ (γ / blockLength γ) ^ (1 / 4 : ℝ) →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 →
    ∀ obs : Observation d n,
    ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ k : ℕ,
      let g := ladderScale g₀ (blockLength γ)
      let S := fun m ↦ observationMoment M n e' obs p m 0
      let R := maximalAverage M n e' obs p
      let μ := M.P.toMeasure.completion
      (∀ (m : ℤ) (y : Fin d → ℤ), n + 2 ≤ m → AEMeasurable (R m y) μ) ∧
      (⨆ a : Fin (k + 1), (∫⁻ ω, (R (g a) 0 ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p))) ≤
        ENNReal.ofReal C * max 1 (⨆ a : Fin (k + 1), (S (g a)) ^ (1 / p)) ∧
      (maximalHistory S n g₀ (blockLength γ) k →
        ∀ (y : Fin d → ℤ) (X : (ℤ → ShellField d) → ℝ), AEMeasurable X μ →
          (∀ᵐ ω ∂μ, 0 ≤ X ω) →
          (∫⁻ ω, (ENNReal.ofReal (X ω) * R (g k) y ω) ^ p ∂μ) ^ (1 / p) ≤
            (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) *
              (∫⁻ ω, (R (g k) y ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ∧
          (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) *
              (∫⁻ ω, (R (g k) y ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ≤
            ENNReal.ofReal C * (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) *
              (S (g k)) ^ (1 / p)) := by
  obtain ⟨C, δ, hC, hδ, hPair⟩ := p_maximal_function_expectation_sum
  obtain ⟨K, δ₁, hK, hδ₁, hδ₁', hAbs⟩ := p_maximal_function_absorption C hC
  obtain ⟨δ₂, hδ₂, _, hFinite⟩ := Maximal.finite_maximal_ladder_of_inputs d hd cstar hcstar e_max_base_point
  let γ₀ := min δ (min δ₁ δ₂)
  refine ⟨4 * K, γ₀, by linarith, by positivity,
    (min_le_right _ _).trans ((min_le_left _ _).trans hδ₁'), ?_⟩
  intro γ hγ hsmall p hp hpr _ _ M hM hR n e' he' obs g₀ hg₀ hg₀' k g S R μ
  rw [← neg_div] at hpr
  have hfin := hFinite γ hγ (hsmall.trans ((min_le_right _ _).trans (min_le_right _ _)))
    M hM hR n p hp hpr e' he' obs g₀ hg₀ hg₀' k
  have hsum := hPair γ hγ (hsmall.trans (min_le_left _ _)) p hp hpr M hM hR n e' he' obs g₀ hg₀ hg₀' k
  have hmax := (hAbs γ p hγ (hsmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
    hp hpr M n e' obs g₀ k hfin hsum).2
  have hRmeas : ∀ (m : ℤ) (y : Fin d → ℤ), n + 2 ≤ m → AEMeasurable (R m y) μ := by
    intro m y hm
    have hmeas := measurable_maximalAverage M γ cstar hM hR n m hm p hp hpr e' he' obs y
    have hle : (inferInstance : MeasurableSpace (ℤ → ShellField d)) ≤
        inferInstanceAs (MeasurableSpace (NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure)) :=
      fun _ hs ↦ hs.nullMeasurableSet
    exact (hmeas.mono (sup_le (iSup_le fun l ↦ iSup_le fun _ ↦ iSup_le fun x ↦ iSup_le fun _ ↦
      ((ShellField.measurable_eval x).comp (measurable_pi_apply l)).comap_le.trans hle)
      (MeasurableSpace.generateFrom_le fun _ hs ↦ NullMeasurableSet.of_null hs)) le_rfl).aemeasurable
  refine ⟨hRmeas, hmax.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl), ?_⟩
  intro hist y X hX hn
  have hk : n + 2 ≤ g k := hg₀.trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (Int.ceil_nonneg (by positivity))))
  exact p_maximal_function_weighted K hK M n e' obs p hp g₀ (blockLength γ) k hmax
    (fun z ↦ Maximal.maximal_average_lintegral_translate M n e' obs p (2 * p) (g k) z)
    hist y X hX hn (hRmeas (g k) y hk)

end AZCondensed
