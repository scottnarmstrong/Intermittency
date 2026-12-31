module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.dissipationMoment
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.sphereProb
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import MatrixChaos.Frozen.Defs.partitionExponent
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Frozen.Defs.cubeCells
public import ScalarMultifractal.Frozen.Defs.traceMeasure
public import ScalarMultifractal.Frozen.cubeCells_measurableSet
public import ScalarMultifractal.Frozen.cubeCells_nonempty
import QuenchedIntermittency.Ext.Good.Subquadratic
import ScalarMultifractal.Pressure.Main

/-! # The pressure at a fixed intensity (Theorem 3.6)

Source: `sections/02-results.tex:78-88`, proof in `sections/06-pressure.tex:128-169`. The theorem is proved in `Pressure/`
from the lower bound of Lemma 6.6(b) at the orders `1 < p < 2`, which is *Quenched intermittency*'s
`QuenchedIntermittency.qgood_lower_bound_interior_lt_two`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal.Provider

noncomputable section

/-- **Theorem 3.6 (the pressure at a fixed intensity).** The statement and its conventions are those of
`ScalarMultifractal.pressure_fixed_intensity`. -/
theorem pressure_fixed_intensity (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ p0 P : ℝ, ∀ hp0 : 1 < p0, p0 < 2 → 2 < P → ∃ γ0 C : ℝ, 0 < γ0 ∧ 0 < C ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      let h : ℝ := blockLength κ γ
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc p0 P, IsInviscidExponent M p (ξe p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
        (∀ p ∈ Set.Icc p0 P, ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ (N : ℤ) (hN : 2 ≤ N),
          AEMeasurable (fun ω ↦ ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p)) M.P.toMeasure ∧
          0 < inviscidStructureFn M e' p N hN ∧ inviscidStructureFn M e' p N hN < ⊤) ∧
        (∀ p ∈ Set.Icc p0 P, ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e' p (k + 2) (by omega)).toReal /
            ((k : ℝ) + 2)) atTop (𝓝 (ξe p))) ∧
        ConvexOn ℝ (Set.Icc p0 P) ξe ∧
        (∀ p ∈ Set.Icc p0 P, |ξe p - γ * growthExponent d p| ≤ C * γ / h) ∧
        (∀ q ∈ Set.Icc (p0 / 2) (P / 2), IsDissipationExponent M q (ξe (2 * q) - γ * q) ∧
          ∀ x : ℝ, IsDissipationExponent M q x → x = ξe (2 * q) - γ * q) ∧
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        (∀ p (hp : p ∈ Set.Icc p0 P),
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
              dissipationMoment M μ (p / 2) ((N : ℤ) + 2) (by omega)) ∧
          Tendsto (fun N : ℕ ↦ ENNReal.log (∫⁻ ω, Ftr N ω ∂M.P.toMeasure) *
              ((((N : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop
            (𝓝 ((ξe p - γ * (p / 2) : ℝ) : EReal)) ∧
          ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
            Tendsto (fun N : ℕ ↦ ENNReal.log (∫⁻ ω, Fdir ξ N ω ∂M.P.toMeasure) *
                ((((N : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop
              (𝓝 ((ξe p - γ * (p / 2) : ℝ) : EReal))) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          (∀ p (hp : p ∈ Set.Icc p0 P), ∀ (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1),
            0 < slopeEnergyMeasure ξ (μ ω) (cube 0 (-2)) →
            Tendsto (fun N : ℕ ↦ partitionExponent (slopeEnergyMeasure ξ (μ ω)) (p / 2)
                (cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega)) (N + 2) (by omega)
                (by linarith [hp.1] : (0 : ℝ) < p / 2).ne'
                (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop
              (𝓝 (((d : ℝ) * (p / 2 - 1) - (ξe p - γ * (p / 2)) : ℝ) : EReal)) ∧
            Tendsto (fun N : ℕ ↦ ENNReal.log (ENNReal.ofReal
                (inviscidSpatialAvg p 0 (-((N : ℤ) + 2)) (by omega) ξ ω)) *
                ((((N : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop (𝓝 (ξe p : EReal))) ∧
          (∀ p (hp : p ∈ Set.Icc p0 P), 0 < traceMeasure (μ ω) hA (cube 0 (-2)) →
            Tendsto (fun N : ℕ ↦ partitionExponent (traceMeasure (μ ω) hA) (p / 2)
                (cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega)) (N + 2) (by omega)
                (by linarith [hp.1] : (0 : ℝ) < p / 2).ne'
                (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop
              (𝓝 (((d : ℝ) * (p / 2 - 1) - (ξe p - γ * (p / 2)) : ℝ) : EReal))) ∧
          ∀ (j : ℕ) (z : Fin d → ℤ) (_hj : 2 ≤ j),
            cube (latticePt (-(j : ℤ)) z) (-(j : ℤ)) ⊆ cube 0 (-2) →
            (∀ p (hp : p ∈ Set.Icc p0 P), ∀ (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1),
              0 < slopeEnergyMeasure ξ (μ ω) (cube (latticePt (-(j : ℤ)) z) (-(j : ℤ))) →
              Tendsto (fun N : ℕ ↦ partitionExponent (slopeEnergyMeasure ξ (μ ω)) (p / 2)
                  (cubeCells z (-(j : ℤ)) (-((j : ℤ) + N)) (by omega)) (j + N) (by omega)
                  (by linarith [hp.1] : (0 : ℝ) < p / 2).ne'
                  (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop
                (𝓝 (((d : ℝ) * (p / 2 - 1) - (ξe p - γ * (p / 2)) : ℝ) : EReal)) ∧
              Tendsto (fun N : ℕ ↦ ENNReal.log (ENNReal.ofReal
                  (cellAvg (cellIndex d (-((j : ℤ) + N)) (-(j : ℤ))) fun y ↦
                    Book.Ch02.vecNorm (matVecMul (inviscidCellMatrix 0
                      (latticePt (-(j : ℤ)) z + latticePt (-((j : ℤ) + N)) y)
                      (-((j : ℤ) + N)) ω) ξ) ^ p)) *
                  ((((j : ℝ) + N) * Real.log 3)⁻¹ : ℝ)) atTop (𝓝 (ξe p : EReal))) ∧
            ∀ p (hp : p ∈ Set.Icc p0 P),
              0 < traceMeasure (μ ω) hA (cube (latticePt (-(j : ℤ)) z) (-(j : ℤ))) →
              Tendsto (fun N : ℕ ↦ partitionExponent (traceMeasure (μ ω) hA) (p / 2)
                  (cubeCells z (-(j : ℤ)) (-((j : ℤ) + N)) (by omega)) (j + N) (by omega)
                  (by linarith [hp.1] : (0 : ℝ) < p / 2).ne'
                  (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop
                (𝓝 (((d : ℝ) * (p / 2 - 1) - (ξe p - γ * (p / 2)) : ℝ) : EReal)) := by
  refine Pressure.pressure_fixed_intensity_of_window d hd cstar hcstar κ hκ ?_
  obtain ⟨C₆, c₀, Cα, C₁, C, k₀, Δ, -, hc₀, hc₀₁, hCα, hC₁, hC, hk₀, hΔ, H⟩ :=
    qgood_lower_bound_interior_lt_two d hd cstar hcstar κ hκ
  refine ⟨C₆, c₀, Cα, C₁, C, k₀, Δ, hc₀, hc₀₁, hCα, hC₁, hC, hk₀, hΔ, fun Cmol hCmol ↦ ?_⟩
  obtain ⟨c, γs, hc, hγs, H⟩ := H Cmol hCmol
  exact ⟨c, γs, hc, hγs, fun γ hγ M hM hrot e' he p hp hp₂ ↦ H γ hγ.1 hγ.2 M hM hrot e' he p hp.le hp₂⟩

end

end ScalarMultifractal.Provider
