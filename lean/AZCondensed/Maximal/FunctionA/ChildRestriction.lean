module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.maximalAverage
public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import AZCondensed.Frozen.Defs.affineSlope
public import AZCondensed.Frozen.Defs.ladderScale
public import Algsuperdiff.Section4.Support.Events
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewDivergence
public import Mathlib.MeasureTheory.Measure.NullMeasurable
import AZCondensed.Maximal.FunctionA.Translation

/-! # Restriction to a child on the ladder -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay DivergenceFormProcess.Decay
open scoped ENNReal Pointwise

namespace AZCondensed.Maximal

/-- Proposition 6.3 (child application). The translated child moment is bounded by the ladder
maximum, and one restriction witness at order 8p gives all the restriction estimates. -/
theorem child_restriction_at_ladder_of_inputs (d : ℕ) (cstar : ℝ)
    (exists_restriction_affine_approximation :
      let restrictionForcing (M : ABKModel d) (i j : ℤ) (V : Set (Vec d))
          (ω : ℤ → ShellField d) (u : Vec d → ℝ) (g : Vec d → Vec d) : Vec d → Vec d :=
        fun x ↦ g x + (u x - volumeAverage V u) •
          skewFieldDiv (fun x ↦ coeffField M.nu j ω x - coeffField M.nu i ω x) x
      ∃ C > 0, ∀ A : ℝ, 1 ≤ A →
        ∃ γ₀ > 0, ∀ (γ : ℝ) (M : ABKModel d),
        IsShellModel M γ cstar → IsRotationInvariant M → 0 < γ → γ ≤ γ₀ →
        ∀ (p : ℝ), 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
        ∀ (q : ℝ), 1 ≤ q → q ≤ A * p →
        ∀ (y z : Vec d) (j i : ℤ), z ∈ cube y (j - 2) →
        blockLength γ ≤ j - i →
        let W := cube y j
        let V := cube z i
        ∃ D : (ℤ → ShellField d) → ℝ,
          Measurable D ∧ (∀ᵐ ω ∂M.P.toMeasure, 1 ≤ D ω) ∧
          (∫⁻ ω, ENNReal.ofReal (D ω) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
            ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - i))) ∧
          ∀ᵐ ω ∂M.P.toMeasure, ∀ (u : H1Function W) (g : VectorL2 W),
            IsNormalizedPair M j W (coeffField M.nu j ω) u g →
            let ξ := affineSlope z i u.toFun
            let v := harmonicCubeFun M z i ω ξ
            let g' := restrictionForcing M i j V ω u.toFun g
            sizeDelta M i V (g' - (g : Vec d → Vec d)) ≤
              ENNReal.ofReal (Real.sqrt (q * γ) * D ω) ∧
            Book.Ch02.vecNorm ξ ≤ D ω ∧
            ENNReal.ofReal (oscillationScaled i V (u.toFun - v)) + sizeDelta M i V g' ≤
              ENNReal.ofReal (((3 : ℝ) ^ (-((j : ℝ) - i) / 4) + Real.sqrt (q * γ)) * D ω)) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (p : ℝ), 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
      ∀ (g₀ : ℤ), n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
      ∀ (k : ℕ),
      let g := ladderScale g₀ (blockLength γ)
      let μ := M.P.toMeasure.completion
      let R := maximalAverage M n e' obs p
      let A := max 1 (⨆ c : Fin (k + 1), (∫⁻ ω, R (g c) 0 ω ^ (2 * p) ∂μ) ^ (1 / (2 * p)))
      1 < A → ∀ (b : Fin (k + 1)),
      A = (∫⁻ ω, R (g b) 0 ω ^ (2 * p) ∂μ) ^ (1 / (2 * p)) →
      ∀ (a : Fin (k + 1)), a < b → ∀ (z : Fin d → ℤ),
      z ∈ cellIndex d (g a - 2) (g b - 2) →
      let y := triadicLatticePoint (g a - 2) z
      let W := cube (0 : Vec d) (g b)
      let V := cube y (g a)
      let q := 8 * p
      (∫⁻ ω, R (g a) z ω ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ≤ A ∧
      blockLength γ ≤ g b - g a ∧
      ∃ D : (ℤ → ShellField d) → ℝ,
        Measurable D ∧ (∀ᵐ ω ∂M.P.toMeasure, 1 ≤ D ω) ∧
        (∫⁻ ω, ENNReal.ofReal (D ω) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((g b : ℝ) - g a))) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∀ (u : H1Function W) (f : VectorL2 W),
          IsNormalizedPair M (g b) W (coeffField M.nu (g b) ω) u f →
          let ξ := affineSlope y (g a) u.toFun
          let v := harmonicCubeFun M y (g a) ω ξ
          let f' := fun x ↦ f x + (u x - volumeAverage V u.toFun) •
            skewFieldDiv (fun x ↦ coeffField M.nu (g b) ω x - coeffField M.nu (g a) ω x) x
          sizeDelta M (g a) V (f' - (f : Vec d → Vec d)) ≤
            ENNReal.ofReal (Real.sqrt (q * γ) * D ω) ∧
          Book.Ch02.vecNorm ξ ≤ D ω ∧
          ENNReal.ofReal (oscillationScaled (g a) V (u.toFun - v)) + sizeDelta M (g a) V f' ≤
            ENNReal.ofReal (((3 : ℝ) ^ (-((g b : ℝ) - g a) / 4) + Real.sqrt (q * γ)) * D ω) := by
  obtain ⟨C, hC, hrest⟩ := exists_restriction_affine_approximation
  obtain ⟨δ, hδ, hrest⟩ := hrest 8 (by norm_num)
  refine ⟨C, min δ (1 / 4), hC, by positivity, min_le_right _ _, ?_⟩
  intro γ hγ hsmall M hM hR n p hp hpr e' he' obs g₀ hg₀ hg₀' k g μ R A hA b hb a hab z hz y W V q
  have hh : 0 ≤ blockLength γ := Int.ceil_nonneg (by positivity)
  have hab' : (a.val : ℤ) + 1 ≤ b.val := by exact_mod_cast (show a.val + 1 ≤ b.val from hab)
  have hdiff : 1 ≤ (b.val : ℤ) - a.val := by omega
  have hgap : blockLength γ ≤ g b - g a := by
    change blockLength γ ≤ g₀ + (b.val : ℤ) * blockLength γ - (g₀ + (a.val : ℤ) * blockLength γ)
    have hmul := mul_le_mul_of_nonneg_right hdiff hh
    rw [one_mul, sub_mul] at hmul
    omega
  have hy : y ∈ cube (0 : Vec d) (g b - 2) := by
    rw [cube, zero_vadd]
    exact hz
  refine ⟨?_, hgap, hrest γ M hM hR hγ (hsmall.trans (min_le_left _ _)) p hp hpr q
    (by dsimp [q]; linarith) le_rfl 0 y (g b) (g a) hy hgap⟩
  dsimp only [μ, R]
  rw [maximal_average_lintegral_translate]
  exact (le_iSup (fun c : Fin (k + 1) ↦
    (∫⁻ ω, R (g c) 0 ω ^ (2 * p) ∂μ) ^ (1 / (2 * p))) a).trans (le_max_right _ _)

end AZCondensed.Maximal
