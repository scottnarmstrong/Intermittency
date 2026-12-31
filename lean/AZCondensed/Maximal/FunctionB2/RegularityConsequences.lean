module

public import AZCondensed.Maximal.FunctionB.ForcedMomentAssembly
public import AZCondensed.Defs.Interface.ObservationAverage
public import AZCondensed.Frozen.Defs.maximalAverage
public import AZCondensed.Frozen.Defs.ladderScale
public import Algsuperdiff.Section4.Support.Events
import AZCondensed.Maximal.FunctionB.ForcedPointwise
import AZCondensed.Maximal.FunctionB.ObservationPairs
import AZCondensed.Maximal.Recursion.BasePoint
import AZCondensed.Local.Localized.Regularity
import AZCondensed.Local.OneCube.Caccioppoli
import AZCondensed.Homogenization.Inputs.Diffusivity
import AZCondensed.Model.Obs2.Observations
import AZCondensed.Prelim.Cubes.Geometry
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Localized regularity applied to the nearby pairs and the interior forced gradient. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal BigOperators

namespace AZCondensed.Maximal

/-- Proposition 6.3 (pair decomposition). For a normalized solution pair, the squared observation
average is bounded by the sum of separated child products and the contribution from nearby fine
cells. -/
theorem ladder_observation_sq_le_separated_sum_of_inputs (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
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
        Real.exp (C * ∑ j ∈ Finset.Ioc i b, eps j)) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (p : ℝ), 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
      ∀ (g₀ : ℤ), n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
      ∀ b : ℕ,
      let g := ladderScale g₀ (blockLength γ)
      ∃ D : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure → ℝ,
        Measurable D ∧
        (∫⁻ ω, (ENNReal.ofReal (D ω)) ^ (1 / (C * Real.sqrt γ)) ∂M.P.toMeasure.completion) ≤ 2 ∧
        ∀ᵐ ω ∂M.P.toMeasure.completion,
          1 ≤ D ω ∧
          ∀ (u : H1Function (cube (0 : Vec d) (g b))) (G : VectorL2 (cube (0 : Vec d) (g b))),
          IsNormalizedPair M (g b) (cube (0 : Vec d) (g b)) (coeffField M.nu (g b) ω) u G →
          let f : Vec d → ℝ := fun x ↦ |observationValue n e' obs x (shrinkingAverageLimit u) u.grad| ^ p
          latticeAverage 0 n (g b - 2) f ^ 2 ≤
            (∑ a ∈ Finset.range b, (3 : ℝ) ^ (-2 * (d : ℤ) * (g b - g a)) *
              ∑ᶠ q ∈ {q : (Fin d → ℤ) × (Fin d → ℤ) |
                q.1 ∈ cellIndex d (g a - 2) (g b - 2) ∧
                q.2 ∈ cellIndex d (g a - 2) (g b - 2) ∧
                (1 + Real.sqrt d) * (3 : ℝ) ^ g a ≤
                  ‖triadicLatticePoint (g a - 2) q.1 - triadicLatticePoint (g a - 2) q.2‖ ∧
                ‖triadicLatticePoint (g a - 2) q.1 - triadicLatticePoint (g a - 2) q.2‖ ≤
                  (3 + Real.sqrt d) * (3 : ℝ) ^ g (a + 1)},
                latticeAverage (triadicLatticePoint (g a - 2) q.1) n (g a - 2) f *
                  latticeAverage (triadicLatticePoint (g a - 2) q.2) n (g a - 2) f) +
            C ^ p * (3 : ℝ) ^ (-(d : ℝ) * b * blockLength γ +
              C * p * Real.sqrt γ * ((g b : ℝ) - n)) * D ω ^ (2 * p) := by
  let : NeZero d := ⟨by omega⟩
  have hreg := localized_regularity_of_inputs sigmaBar_approximation sizeDelta_le_of_cube_subset
    oscillation_iteration_le
  refine observation_average_sq_le_pair_sum_of_inputs d hd cstar hcstar
    (exists_maximal_base_bound_of_inputs d hd cstar hcstar hreg ?_)
  obtain ⟨C, hC, _, _, hobs⟩ := Model.observations.{0} d hd
  refine ⟨C, hC, ?_⟩
  intro n m z y e' hm hz hy hyz he r υ hr hr' hυ u hu
  let K := Metric.closedBall y (5 / 6 * (3 : ℝ) ^ n)
  have heq : observationNeighborhood y n = K := by
    ext x
    change (∀ i, |x i - y i| ≤ 5 * (3 : ℝ) ^ n / 6) ↔ x ∈ K
    rw [show 5 * (3 : ℝ) ^ n / 6 = 5 / 6 * (3 : ℝ) ^ n by ring]
    change _ ↔ dist x y ≤ _
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    simp only [Pi.sub_apply, Real.norm_eq_abs]
  have hK := (hobs n m z y e' υ r hm hz hy hyz he hr hr' hυ).1
  have hsub : cube z (m - 1) ⊆ cube z m := by
    rw [Prelim.cube_subset_cube_iff (by omega : m - 1 ≤ m), sub_self, norm_zero, mul_zero, sub_nonneg]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hb : Bornology.IsBounded (u.toFun '' K) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (hu.mono (hK.trans hsub))).isBounded
  dsimp only
  rw [heq, ← Real.diam_eq hb]
  exact (hobs n m z y e' υ r hm hz hy hyz he hr hr' hυ).2.1 u hu

/-- Section 7 (forced pointwise). The interior gradient energy is bounded by the local coefficient
error,
the localized regularity witness and the outer normalized size. -/
theorem interior_forced_gradient_le_outer_size_of_inputs (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    (J : ℕ) (hJ : 64 ≤ J) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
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
        Real.exp (C * ∑ j ∈ Finset.Ioc i b, eps j)) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z₀ : Vec d) (m₀ : ℤ),
    let W := cube z₀ m₀
    ∃ D : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure → ℝ, Measurable D ∧
      (∫⁻ ω, (ENNReal.ofReal (D ω)) ^ (1 / (C * Real.sqrt γ)) ∂M.P.toMeasure.completion) ≤ 2 ∧
      ∀ᵐ ω ∂M.P.toMeasure.completion, 1 ≤ D ω ∧
      ∀ (x : Vec d) (j : ℤ), x ∈ cube z₀ (m₀ - 2) →
      3 ≤ m₀ - j → ((m₀ - j : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
      ∀ (u : H1Function W) (G : VectorL2 W),
      IsDivFormWeakSolutionOn (coeffField M.nu m₀ ω) W u G →
      ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M j) *
        vectorNormalizedL2On (cube x j) u.grad) ≤
        ENNReal.ofReal (C * (1 + homogenizationError x (j + 2) (1 / 16)
          (fun y ↦ coeffField M.nu m₀ ω y - coarseShellAverage x (j + 2) m₀ ω)
          (sigmaBar M (j + 2))) ^ 4 * D ω) * normalizedSize M m₀ W u G := by
  refine local_forced_gradient_le_outer_size_of_inputs d hd J hJ cstar hcstar
    (forced_caccioppoli_on_cube d) (sigmaBar_scale_bounds d hd) (sizeDelta_le_of_cube_subset d) ?_
  obtain ⟨K, δ, hK, hδ, _, hreg⟩ := localized_regularity_of_inputs
    sigmaBar_approximation sizeDelta_le_of_cube_subset oscillation_iteration_le d hd cstar hcstar
  refine ⟨K, δ, hK, hδ, ?_⟩
  intro γ hγ hsmall M hM hR z m
  obtain ⟨D, hDm, hm, hD⟩ := hreg γ hγ hsmall M hM hR z m
  refine ⟨D, hDm, hm, ?_⟩
  filter_upwards [hD] with ω hω
  refine ⟨hω.1, ?_⟩
  intro L hL u G hu x hx i hi
  exact ((hω.2 L hL u G hu).2.2 x hx x hx i hi).1

/-- Equation (7.3). The interior gradient has moments of orders `4q/3` and `q` bounded by the
order-`2q` moment of the normalized size. -/
theorem interior_forced_gradient_moments_le_of_inputs (d : ℕ) [NeZero d] (hd : 2 ≤ d) (J : ℕ) (hJ : 64 ≤ J) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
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
    (e_errors_normalized : ∀ (d : ℕ) (_hd : 2 ≤ d),
    ∃ J : ℕ, 64 ≤ J ∧
    ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m L : ℤ) (q : ℝ), 1 ≤ q → q ≤ 3 * γ⁻¹ →
      AEMeasurable (fun ω ↦ homogenizationError z m (1 / 16)
        (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
        (sigmaBar M (min m L))) M.P.toMeasure ∧
      (∫⁻ ω, (ENNReal.ofReal
        (homogenizationError z m (1 / 16)
          (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
          (sigmaBar M (min m L)))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
        ENNReal.ofReal (C * Real.sqrt (q * γ) *
          ((3 : ℝ) ^ (-((max (m - L) 0 : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ))) :
      ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
      ∀ A : ℝ, 1 ≤ A →
      ∃ K δ : ℝ, 1 ≤ K ∧ 0 < δ ∧ δ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ δ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z₀ x : Vec d) (m₀ j : ℤ), x ∈ cube z₀ (m₀ - 2) →
      3 ≤ m₀ - j → ((m₀ - j : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
      ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
      let Ω := NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure
      let μ := M.P.toMeasure.completion
      let W := cube z₀ m₀
      ∀ (u : Ω → H1Function W) (G : Ω → VectorL2 W),
      let U := fun ω ↦ ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M j) *
        vectorNormalizedL2On (cube x j) (u ω).grad)
      let N := fun ω ↦ normalizedSize M m₀ W (u ω) (G ω)
      AEMeasurable U μ → AEMeasurable N μ →
      (∀ᵐ ω ∂μ, IsDivFormWeakSolutionOn (coeffField M.nu m₀ ω) W (u ω) (G ω)) →
      lintegralRootMoment μ (4 * q / 3) U ≤ ENNReal.ofReal K * lintegralRootMoment μ (2 * q) N ∧
      lintegralRootMoment μ q U ≤ ENNReal.ofReal K * lintegralRootMoment μ (2 * q) N := by
  exact local_forced_gradient_moments_le_of_inputs d hd J hJ cstar hcstar
    (e_errors_normalized d)
    (interior_forced_gradient_le_outer_size_of_inputs d hd J hJ cstar hcstar oscillation_iteration_le)

end AZCondensed.Maximal
