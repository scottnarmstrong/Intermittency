module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Frozen.cube_isDomain
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.sphereProb
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.pathDissipation
public import LagrangianIntermittency.Frozen.Defs.startAverage
import LagrangianIntermittency.PathWings.Joint.Assembly

/-! Proof of `LagrangianIntermittency.wings_fixed_pathDissipation` (Theorem 3.11(a),
`sections/01-statements.tex:255-258`, `sections/04:98-111`): `ljwing_paths` (a) for the observable
``Z = A_{τ_n}/(2τ_nσ̄_m)`` with the tilt bounds `ljwing_hcube_diss`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Provider

noncomputable section

open scoped Classical in
/-- Theorem 3.11(a) (`01-statements.tex:255–258`) for `Z = A_{τ_n}/(2τ_nσ̄_m)`. -/
theorem wings_fixed_pathDissipation (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cflat : ℝ, 0 < cflat ∧ cflat ≤ 1 ∧ ∀ R : ℝ, ∃ γR CR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧ 0 ≤ CR ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γR →
    ∀ p : ℝ, 1 ≤ p → p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ M : ℕ → ABKModel d, (∀ N, IsShellModel (M N) γ cstar) → (∀ N, IsRotationInvariant (M N)) →
    (∀ N, (M N).P = (M 0).P) → ∀ m n : ℕ → ℤ, (∀ N, n N + 2 ≤ m N) →
    (∀ N, molecularRatio (M N).nu γ cstar (n N + 2) ≤ R) →
    Tendsto (fun N ↦ height (M N).nu γ cstar (m N) (n N)) atTop atTop →
    ∀ (π : Measure (Vec d)) [IsProbabilityMeasure π],
    (π = (sphereProb d).map (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) ∨
      ∃ i : Fin d, π = Measure.dirac (Pi.single i 1) ∨ π = Measure.dirac (-Pi.single i 1)) →
      haveI : NeZero d := ⟨by omega⟩
      let H : ℕ → ℝ := fun N ↦ height (M N).nu γ cstar (m N) (n N)
      let b : ℝ := 1 / (d + 2)
      let x : ℝ := 2 * b * (2 * p - 1)
      let I : ℝ := (x + 2 * b) ^ 2 / (8 * b)
      let Z : ℕ → (ℤ → ShellField d) × Vec d → ℝ≥0∞ := fun N q ↦
        startAverage (cutoffDiffusion hd hγ ⟨(M N).nu, (M N).nu_pos⟩ (m N) q.1)
          (cube 0 (m N - 2)) fun w ↦
            if ENNReal.ofReal (Real.exp (x * H N)) ≤
                pathDissipation (cube 0 (m N)) (M N).nu
                  (solutionGrad (cube 0 (m N)) (cube_isDomain 0 (m N)) (coeffField (M N).nu (m N) q.1)
                    (coeffField_isUniformlyElliptic (M N).nu_pos (m N) q.1 (cube_isDomain 0 (m N)).2.1)
                    q.2 0) (diffusiveTime (M N) (n N)).toNNReal w /
                  ENNReal.ofReal (2 * diffusiveTime (M N) (n N) * sigmaBar (M N) (m N))
            then 1 else 0
      let Pr : ℕ → ℝ≥0∞ := fun N ↦ ∫⁻ q, Z N q ∂((M N).P.toMeasure.prod π)
      (∀ N, AEMeasurable (Z N) ((M N).P.toMeasure.prod π)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
        ENNReal.ofReal (Real.exp (H N * (-I * (1 + CR / Real.sqrt (blockLength κ γ)) - ε))) ≤
          Pr N) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
        Pr N ≤ ENNReal.ofReal (Real.exp (H N * (-I * (1 - CR / blockLength κ γ) + ε)))) :=
  by
  have : NeZero d := ⟨by omega⟩
  have ex (b p : ℝ) : 2 * b * (2 * p - 1) = -(2 * b) + 4 * b * p := by ring
  have eI (b x : ℝ) : (x + 2 * b) ^ 2 / (8 * b) = (x - -(2 * b)) ^ 2 / (2 * (4 * b)) := by
    ring
  dsimp only
  simp only [ex, eI]
  exact (PathWings.ljwing_paths hd (PathWings.ljwing_hcube_diss hd cstar hcstar κ hκ)
    (by positivity) one_pos hκ.1
    (Z := fun _ hγ M m n e ↦ PathWings.ljwing_Zdiss hd hγ M m n e)
    (fun _ hγ M hM m n e ↦ PathWings.ljwing_measurable_Zdiss hd hγ M hM hcstar.1 m n e)
    (fun _ hγ π M m n e ↦ PathWings.ljwing_Q_diss hd hγ π M m n e)).1

end

end LagrangianIntermittency.Provider
