module

public import AZCondensed.Local.Localized.Oscillation
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue
public import Mathlib.MeasureTheory.Measure.NullMeasurable
import AZCondensed.Local.Localized.Moment
import AZCondensed.Local.Localized.Representative
import AZCondensed.Local.Localized.WitnessLaw

/-! # Localized regularity with one witness for all normalized solutions. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed

/-- Proposition 5.1. The common solution-independent witness has a uniform moment and controls both
the scaled oscillation and the point differences of every normalized pair. -/
theorem localized_regularity_of_inputs
    (sigmaBar_approximation : ∀ (d : ℕ) (_hd : 2 ≤ d),
    ∃ J : ℕ, 64 ≤ J ∧
    ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m : ℤ,
      |1 - Real.sqrt (M.nu ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (m : ℝ))) /
        sigmaBar M m| ≤ C * Real.sqrt γ * |Real.log γ| ∧
      C * Real.sqrt γ * |Real.log γ| ≤ 1 / 4 ∧
      (sigmaBar M m)⁻¹ * (3 : ℝ) ^ (γ * (m : ℝ)) ≤
        (5 / 4 : ℝ) * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ)
    (sizeDelta_le_of_cube_subset : ∀ (d : ℕ) (_hd : 2 ≤ d),
    ∃ J : ℕ, 64 ≤ J ∧
    ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z y : Vec d) (k j : ℤ) (g : Vec d → Vec d),
      cube z k ⊆ cube y j →
      sizeDelta M k (cube z k) g ≤
        ENNReal.ofReal ((3 : ℝ) ^ (-((j - k : ℤ) : ℝ) / 2) *
          (sigmaBar M j / sigmaBar M k)) * sizeDelta M j (cube y j) g ∧
      ENNReal.ofReal ((3 : ℝ) ^ (-((j - k : ℤ) : ℝ) / 2) *
          (sigmaBar M j / sigmaBar M k)) * sizeDelta M j (cube y j) g ≤
        ENNReal.ofReal (2 * (3 : ℝ) ^ (-(1 / 2 - γ) * ((j - k : ℤ) : ℝ))) *
          sizeDelta M j (cube y j) g)
    (oscillation_iteration_le : ∀ (d : ℕ) [NeZero d],
    ∃ C : ℝ, 0 < C ∧
    ∀ (M : ABKModel d) (cstar Cscalar : ℝ), 0 < cstar → 0 < Cscalar →
    (∀ j : ℤ,
      |1 - Real.sqrt (M.nu ^ 2 + cstar * M.gamma⁻¹ * (3 : ℝ) ^ (2 * M.gamma * (j : ℝ))) /
        sigmaBar M j| ≤ Cscalar * Real.sqrt M.gamma * |Real.log M.gamma| ∧
      Cscalar * Real.sqrt M.gamma * |Real.log M.gamma| ≤ 1 / 4 ∧
      (sigmaBar M j)⁻¹ * (3 : ℝ) ^ (M.gamma * (j : ℝ)) ≤
        (5 / 4 : ℝ) * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt M.gamma) →
    ∀ (x : Vec d) (b L : ℤ), b ≤ L → ∀ ω : ℤ → ShellField d,
    ∀ (u : H1Function (cube x b)) (g : VectorL2 (cube x b)),
    IsDivFormWeakSolutionOn (coeffField M.nu L ω) (cube x b) u g →
    normalizedSize M b (cube x b) u g < ⊤ →
    ∀ i : ℤ, i ≤ b →
    let eps := fun j ↦ min 1 (homogenizationError x j (1 / 16)
      (fun y ↦ coeffField M.nu L ω y - coarseShellAverage x j L ω) (sigmaBar M j))
    oscillationScaled i (cube x i) u.toFun ≤
      C * (normalizedSize M b (cube x b) u g).toReal *
        Real.exp (C * ∑ j ∈ Finset.Ioc i b, eps j))
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (K : ℤ),
    let W := cube z (K + 1)
    ∃ D : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure → ℝ,
      Measurable D ∧
      (∫⁻ ω, (ENNReal.ofReal (D ω)) ^ (1 / (C * Real.sqrt γ)) ∂M.P.toMeasure.completion) ≤ 2 ∧
      ∀ᵐ ω ∂M.P.toMeasure.completion,
        1 ≤ D ω ∧
        ∀ L : ℤ, K ≤ L →
        ∀ (u : H1Function W) (g : VectorL2 W),
          IsNormalizedPair M (K + 1) W (coeffField M.nu L ω) u g →
          let uCont := shrinkingAverageLimit u.toFun
          ContinuousOn uCont W ∧ uCont =ᵐ[volume.restrict W] u.toFun ∧
          ∀ x ∈ cube z K, ∀ y ∈ cube z K, ∀ i : ℤ, i ≤ K →
            oscillationScaled i (cube x i) u.toFun ≤
              C * (3 : ℝ) ^ (C * Real.sqrt γ * ((K : ℝ) - i)) * D ω ∧
            (‖x - y‖ ≤ (3 : ℝ) ^ i →
              (3 : ℝ) ^ (-(i : ℝ) / 2) * |uCont x - uCont y| ≤
                C * ‖x - y‖ ^ (1 / 2 : ℝ) *
                  (3 : ℝ) ^ (C * Real.sqrt γ * ((K : ℝ) - i)) * D ω) := by
  obtain ⟨a₀, δm, ha₀, hδm, hmoment⟩ := Local.exists_localizedWitness_moment d hcstar.1
  obtain ⟨a₁, δo, ha₁, hδo, hδo', hosc⟩ := Local.exists_localizedWitness_oscillation_of_inputs
    sigmaBar_approximation sizeDelta_le_of_cube_subset oscillation_iteration_le d hd cstar hcstar
  obtain ⟨a₂, _, hpoint⟩ := Local.exists_localizedWitness_point_of_inputs
    sigmaBar_approximation sizeDelta_le_of_cube_subset oscillation_iteration_le d hd cstar hcstar
  let a := max a₀ (max a₁ a₂)
  have ha : 0 < a := ha₀.trans_le (le_max_left _ _)
  obtain ⟨B, _, hosc⟩ := hosc a ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨Q, δp, _, hδp, _, hpoint⟩ := hpoint a ((le_max_right _ _).trans (le_max_right _ _))
  let C := max (a ^ 2) (max B Q)
  have hC : 0 < C := (sq_pos_of_pos ha).trans_le (le_max_left _ _)
  have hcB : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hcQ : Q ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  let γ₀ := min δm (min δo δp)
  refine ⟨C, γ₀, hC, lt_min hδm (lt_min hδo hδp),
    ((min_le_right δm _).trans (min_le_left δo δp)).trans hδo', ?_⟩
  intro γ hγ hsmall M hM hR z K W
  have hm := hmoment a (le_max_left _ _) γ M hM hγ (hsmall.trans (min_le_left δm _)) z K
  have hδo'' := hsmall.trans ((min_le_right δm _).trans (min_le_left δo δp))
  have hδp' := hsmall.trans ((min_le_right δm _).trans (min_le_right δo δp))
  have hsmallExp : 1 / (C * Real.sqrt γ) ≤ 1 / (a ^ 2 * Real.sqrt γ) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right
      (le_max_left (a ^ 2) (max B Q)) (Real.sqrt_nonneg _))
  obtain ⟨D, hDm, hDm₀, hD⟩ := Local.localizedWitness_on_completion M z K a γ ha.le
    (by positivity) hsmallExp hm
  refine ⟨D, hDm, hDm₀, ?_⟩
  filter_upwards [hD] with ω hω
  obtain ⟨hD1, hgood, hfin, heq⟩ := hω
  refine ⟨hD1, ?_⟩
  intro L hL u g hnorm uCont
  obtain ⟨huC, huA⟩ := Local.localized_normalizedPair_representative hd M z (K + 1) L
    ⟨ω, hgood⟩ u g hnorm
  refine ⟨huC, huA, ?_⟩
  intro x hx y hy i hi
  have hD0 := zero_le_one.trans hD1
  have hpow {A : ℝ} (hA : A ≤ C) : (3 : ℝ) ^ (A * Real.sqrt γ * ((K : ℝ) - i)) ≤
      (3 : ℝ) ^ (C * Real.sqrt γ * ((K : ℝ) - i)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg _))
      (sub_nonneg.2 (by exact_mod_cast hi))
  refine ⟨?_, ?_⟩
  · have h := hosc γ hγ hδo'' M hM hR z K ⟨ω, hgood⟩ L hL u g hnorm x hx i hi
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity), ← heq] at h
    refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul hcB (hpow hcB) (by positivity) hC.le) hD0
  · intro hxy
    have h := hpoint γ hγ hδp' M hM hR z K ⟨ω, hgood⟩ L hL u g hnorm x hx y hy i hi hxy
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity), ← heq] at h
    refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_right hcQ (by positivity)) (hpow hcQ) (by positivity) (by positivity)) hD0

end AZCondensed
