module

public import LagrangianIntermittency.PathWings.Tilt.Cube
import LagrangianIntermittency.PathWings.Joint.Assembly

/-! # The increment and maximal increment wings at fixed unit slopes

The same tilt argument proves both cases, using the corresponding moment of the increment
or its maximum and the fixed-slope lower bound of Corollary 3.3(b). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology AnomalousScaling IntermittentField
  MarkovProcess SpontaneousStochasticity Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace LagrangianIntermittency.PathWings

noncomputable section

/-- The two parts of Theorem 3.11 for the increment (`star = false`) and its maximum
(`star = true`), conditional on the fixed unit-slope lower bound. -/
theorem ljwing_lag_wings_of_axis_lower (star : Bool) (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1)
    (hlower :
    ∃ csharp c C : ℝ, 0 < csharp ∧ csharp ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧
    ∀ R : ℝ, ∃ γR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γR →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      let H := height M.nu γ cstar m n
      let Ep := C / blockLength κ γ * growthExponent d p * heightError R H
      let s : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p))
      ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
          s * lagStructureFn M hd hγ p m n ξ ∧
        ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
          s * lagDissipationFn M hd hγ p m n ξ) :
    (∃ cflat : ℝ, 0 < cflat ∧ cflat ≤ 1 ∧ ∀ R : ℝ, ∃ γR CR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧ 0 ≤ CR ∧
      ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γR → ∀ p : ℝ, 2 ≤ p →
      p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ M : ℕ → ABKModel d, (∀ N, IsShellModel (M N) γ cstar) →
      (∀ N, IsRotationInvariant (M N)) → (∀ N, (M N).P = (M 0).P) →
      ∀ m n : ℕ → ℤ, (∀ N, n N + 2 ≤ m N) →
      (∀ N, molecularRatio (M N).nu γ cstar (n N + 2) ≤ R) →
      Tendsto (fun N ↦ height (M N).nu γ cstar (m N) (n N)) atTop atTop →
      ∀ (π : Measure (Vec d)) [IsProbabilityMeasure π], ljwing_IsSlopeLawOn (fun ξ ↦ Book.Ch02.vecNorm ξ = 1) π →
        let H : ℕ → ℝ := fun N ↦ height (M N).nu γ cstar (m N) (n N)
        let x : ℝ := (d / (2 * (d + 2))) + (1 / (d + 2)) * p
        let I : ℝ := (x - (d / (2 * (d + 2)))) ^ 2 / (2 * (1 / (d + 2)))
        let F : ℕ → (ℤ → ShellField d) × Vec d → ℝ≥0∞ := fun N ↦
          (bif star then ljwing_Zmax else ljwing_Zinc) hd hγ (M N) (m N) (n N) (Real.exp (x * H N))
        let Pr : ℕ → ℝ≥0∞ := fun N ↦ ∫⁻ q, F N q ∂((M N).P.toMeasure.prod π)
        (∀ N, AEMeasurable (F N) ((M N).P.toMeasure.prod π)) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ENNReal.ofReal (Real.exp
          (H N * (-I * (1 + CR / Real.sqrt (blockLength κ γ)) - ε))) ≤ Pr N) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, Pr N ≤ ENNReal.ofReal (Real.exp
          (H N * (-I * (1 - CR / blockLength κ γ) + ε))))) ∧
    ∀ (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32), Tendsto γ atTop (𝓝 0) →
      ∀ M : ℕ → ABKModel d, (∀ N, IsShellModel (M N) (γ N) cstar) →
      (∀ N, IsRotationInvariant (M N)) → ∀ m n : ℕ → ℤ, (∀ N, n N + 2 ≤ m N) →
      (∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) →
      Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop atTop →
      ∀ (π : Measure (Vec d)) [IsProbabilityMeasure π], ljwing_IsSlopeLawOn (fun ξ ↦ Book.Ch02.vecNorm ξ = 1) π →
      ∀ y : ℝ, (d / (2 * (d + 2))) + (1 / (d + 2)) * 2 ≤ y →
        let H : ℕ → ℝ := fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)
        let I : ℝ := (y - (d / (2 * (d + 2)))) ^ 2 / (2 * (1 / (d + 2)))
        let F : ℕ → (ℤ → ShellField d) × Vec d → ℝ≥0∞ := fun N ↦
          (bif star then ljwing_Zmax else ljwing_Zinc) hd (hγ N) (M N) (m N) (n N) (Real.exp (y * H N))
        let Pr : ℕ → ℝ≥0∞ := fun N ↦ ∫⁻ q, F N q ∂((M N).P.toMeasure.prod π)
        (∀ N, AEMeasurable (F N) ((M N).P.toMeasure.prod π)) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
          ENNReal.ofReal (Real.exp (H N * (-I - ε))) ≤ Pr N) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
          Pr N ≤ ENNReal.ofReal (Real.exp (H N * (-I + ε)))) := by
  have : NeZero d := ⟨by omega⟩
  have hc := ljwing_hcube_on hd hcstar.1 hκ.1
    (Obs := bif star then ljwing_obsMax else ljwing_obsInc)
    (fun M m n ↦ by
      cases star
      · exact ljwing_measurable_obsInc M m n
      · exact ljwing_measurable_obsMax M m n)
    (by positivity) two_pos
    (ljwing_sim_lag_of_axis_lower star d hd cstar hcstar κ hκ (fun _ hξ ↦ hξ) hlower)
  exact ljwing_paths_on hd hc (by positivity) two_pos hκ.1
    (Z := fun _ hγ ↦ (bif star then ljwing_Zmax else ljwing_Zinc) hd hγ)
    (fun _ hγ M hM ↦ by
      cases star
      · exact ljwing_measurable_Zinc hd hγ M hM hcstar.1
      · exact ljwing_measurable_Zmax hd hγ M hM hcstar.1)
    (fun _ hγ π M m n e ↦ by
      cases star
      · exact ljwing_Q_inc hd hγ π M m n e
      · exact ljwing_Q_max hd hγ π M m n e)

end

end LagrangianIntermittency.PathWings
