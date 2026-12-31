module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.dissipationMoment
public import IntermittentField.Frozen.Defs.sphereProb
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
import ScalarMultifractal.Pressure.Energy.Average
import ScalarMultifractal.Pressure.Energy.Sphere

/-!
# The clauses of Theorem 3.6(a) on the measurability and the finiteness of the energy

The text of the clauses of `pressure_fixed_intensity` on `E_N(p/2)` for the trace, for every direction and for the random
direction (`sections/02-results.tex:78-88`; proof `sections/06-pressure.tex:140`).
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace ScalarMultifractal.Pressure.EnergyLimit

/-- **Theorem 3.6(a), measurability and finiteness of the annealed energy.** For every energy measure, `p ∈ [p₀, P]` and
`N ≥ 2`, `E_N(p/2)` is a.e. measurable with finite mean for the trace and for every direction, and jointly in the
direction and the shells; the sphere integrals are finite on every cell, and both iterated integrals are `𝒟_{p/2}(N)`. -/
theorem exists_energy_measurable_finite (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ p0 P : ℝ, ∀ hp0 : 1 < p0,
        ∀ p (hp : p ∈ Set.Icc p0 P),
          let hq : 0 < p / 2 := by linarith [hp.1]
          let Ftr : ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun N ω ↦
            cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (μ ω Q))) (p / 2) hq 0 (-2)
              (-((N : ℤ) + 2)) (by omega)
          let Fdir : Vec d → ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun ξ N ω ↦
            cellDensityAvg (fun Q ↦ ENNReal.ofReal (vecDot ξ (matVecMul (μ ω Q) ξ))) (p / 2) hq 0
              (-2) (-((N : ℤ) + 2)) (by omega)
          let Fsph : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × (ℤ → ShellField d) →
              ℝ≥0∞ := fun N x ↦ Fdir (WithLp.ofLp (x.1 : EuclideanSpace ℝ (Fin d))) N x.2
          (∀ N : ℕ, AEMeasurable (Ftr N) M.P.toMeasure ∧ ∫⁻ ω, Ftr N ω ∂M.P.toMeasure < ⊤) ∧
          (∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → ∀ N : ℕ,
            AEMeasurable (Fdir ξ N) M.P.toMeasure ∧ ∫⁻ ω, Fdir ξ N ω ∂M.P.toMeasure < ⊤) ∧
          (∀ N : ℕ, AEMeasurable (Fsph N) ((sphereProb d).prod M.P.toMeasure) ∧
            ∫⁻ x, Fsph N x ∂(sphereProb d).prod M.P.toMeasure < ⊤ ∧
            (∀ᵐ ω ∂M.P.toMeasure,
              ∀ Q ∈ cubeCells (d := d) 0 (-2) (-((N : ℤ) + 2)) (by omega),
                Integrable (fun e : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
                  let ξ := WithLp.ofLp (e : EuclideanSpace ℝ (Fin d))
                  vecDot ξ (matVecMul ((volume Q).toReal⁻¹ • μ ω Q) ξ) ^ (p / 2))
                  (sphereProb d)) ∧
            ∫⁻ e, ∫⁻ ω, Fsph N (e, ω) ∂M.P.toMeasure ∂sphereProb d =
              dissipationMoment M μ (p / 2) ((N : ℤ) + 2) (by omega) ∧
            ∫⁻ ω, ∫⁻ e, Fsph N (e, ω) ∂sphereProb d ∂M.P.toMeasure =
              dissipationMoment M μ (p / 2) ((N : ℤ) + 2) (by omega)) := by
  obtain ⟨γ₁, h₁, H₁⟩ := Energy.exists_lintegral_cellDensityAvg_le d hd cstar hcstar
  obtain ⟨γ₂, h₂, H₂⟩ := Energy.exists_sphere_energy d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min h₁ h₂, fun γ hγ hle M hM hrot μ hμ p0 P hp0 p hp ↦ ?_⟩
  intro hq Ftr Fdir Fsph
  obtain ⟨B, hB, H₁⟩ := H₁ γ hγ (hle.trans (min_le_left _ _)) (p / 2) hq
  have key (s) (N : ℕ) := H₁ M hM hrot μ hμ s (-((N : ℤ) + 2)) (by omega)
  have hfin (N : ℕ) := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := (((3 : ℝ) ^ (-((N : ℤ) + 2))) ^ d)⁻¹ ^ (p / 2))) hB
  exact ⟨fun N ↦ ⟨(key none N).1.aemeasurable, (key none N).2.trans_lt (hfin N)⟩,
    fun ξ hξ N ↦ ⟨(key (some ⟨ξ, hξ⟩) N).1.aemeasurable, (key (some ⟨ξ, hξ⟩) N).2.trans_lt (hfin N)⟩,
    fun N ↦ H₂ γ hγ (hle.trans (min_le_right _ _)) M hM hrot μ hμ (p / 2) hq ((N : ℤ) + 2) (by omega)⟩

end ScalarMultifractal.Pressure.EnergyLimit
