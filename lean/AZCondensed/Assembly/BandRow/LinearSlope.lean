module

public import AZCondensed.Frozen.Defs.twoLevelSigmaLin
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.cellIndex
public import Algsuperdiff.Section4.Support.Events
import AZCondensed.Slopes.Conditional2.Shells
import AZCondensed.Assembly.TwoLevel.FreshShells
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The centred linear slope expansion at the cell indices of the band row. -/

public section

open MeasureTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (triadicLatticePoint)
open scoped ENNReal Pointwise Matrix.Norms.L2Operator

namespace AZCondensed.Assembly
noncomputable section

local instance bandRowMatrixContinuousENorm {d : ℕ} : ContinuousENorm (Mat d) :=
  SeminormedAddGroup.toContinuousENorm

/-- The operator and entrywise norms give the same Bochner integral on a finite matrix. -/
theorem band_row_integral_opNorm_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (f : Ω → Mat d) :
    (∫ ω, f ω ∂μ) = @integral Ω (Mat d) Matrix.normedAddCommGroup Matrix.normedSpace _ μ f :=
  @ContinuousLinearEquiv.integral_comp_comm Ω (Mat d) (Mat d) _ μ ℝ _
    Matrix.normedAddCommGroup Matrix.normedSpace Matrix.instL2OpNormedAddCommGroup
    Matrix.instL2OpNormedSpace Matrix.instL2OpNormedSpace Matrix.normedSpace
    (ContinuousLinearEquiv.refl ℝ (Mat d)) f

/-- Integrability is the same for the entrywise and operator norms on a finite matrix. -/
theorem band_row_integrable_opNorm {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {f : Ω → Mat d}
    (hf : @Integrable (Mat d) instTopologicalSpaceMatrix instContinuousENormMatrix Ω _ f μ) :
    Integrable f μ :=
  (@ContinuousLinearEquiv.integrable_comp_iff Ω _ μ (Mat d) (Mat d)
    Matrix.instL2OpNormedAddCommGroup Matrix.normedAddCommGroup ℝ ℝ _
    _ Matrix.instL2OpNormedSpace Matrix.normedSpace _ _ _ _ _ _ f
    (ContinuousLinearEquiv.refl ℝ (Mat d))).2 hf

/-- The shell expansion and moment bound used in the covariance estimate. -/
theorem band_row_linear_slope (d J : ℕ) (hd : 2 ≤ d) (hJ : 64 ≤ J)
    (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧
      0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n m L c : ℤ, n + 2 ≤ c → blockLength γ ≤ m - L →
      (J : ℤ) * blockLength γ ≤ L - c → m - c ≤ 3 * (J : ℤ) * blockLength γ →
      ∀ a ∈ cellIndex d (L - 2) (m - 2), ∀ b ∈ cellIndex d (c - 2) (L - 2),
      let z := triadicLatticePoint (L - 2) a
      let z' := z + triadicLatticePoint (c - 2) b
      ∃ G : ℤ → ShellField d → Mat d,
      (∀ ω, twoLevelSigmaLin M m L c z z' ω = ∑ r ∈ Finset.Ioc c m, G r (ω r)) ∧
      (∀ r ∈ Finset.Ioc c m, Measurable (G r) ∧ (∫ ω, G r (ω r) ∂M.P.toMeasure) = 0) ∧
      ∀ q : ℝ, 1 ≤ q →
        (∀ r ∈ Finset.Ioc c m, MemLp (fun ω ↦ G r (ω r)) (ENNReal.ofReal q) M.P.toMeasure) ∧
        ∑ r ∈ Finset.Ioc c m, eLpNorm (fun ω ↦ G r (ω r)) (ENNReal.ofReal q) M.P.toMeasure ≤
          ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, C₀, hC₀, γ₀, hγ₀, hγ₀', H⟩ :=
    Slopes.linearSlope_shell_moments_of_inputs
      TwoLevel.fresh_tensor_eq_sum_one_shell_tensor hd J hJ cstar hcstar
  refine ⟨C₀, C, γ₀, hC₀, hC, hγ₀, hγ₀', ?_⟩
  intro γ hγ hsmall p hp hrange M hM hR n m L c _ hML hLc hmc a ha b hb z z'
  have hz : z ∈ cube 0 (m - 2) := by
    rw [cube, zero_vadd]
    exact ha
  have hz' : z' ∈ cube z (L - 2) := Set.mem_vadd_set.2 ⟨_, hb, rfl⟩
  obtain ⟨heq, hcenter, hbound⟩ :=
    H γ hγ hsmall p hp hrange M hM hR m L c hML hLc hmc z z' hz hz'
  refine ⟨_, heq, fun r hr ↦ ⟨(hcenter r hr).1, ?_⟩, ?_⟩
  · rw [band_row_integral_opNorm_eq]
    exact (hcenter r hr).2.2
  intro q hq
  have hnorm (r : ℤ) (hr : r ∈ Finset.Ioc c m) :
      eLpNorm (fun ω : ℤ → ShellField d ↦
        matrixOperatorNorm (Slopes.linearSlopeShell M m L c z z' r (ω r))) (ENNReal.ofReal q)
        M.P.toMeasure =
      eLpNorm (fun ω : ℤ → ShellField d ↦ Slopes.linearSlopeShell M m L c z z' r (ω r))
        (ENNReal.ofReal q) M.P.toMeasure := by
    rw [show (fun ω : ℤ → ShellField d ↦
        matrixOperatorNorm (Slopes.linearSlopeShell M m L c z z' r (ω r))) =
      (fun ω ↦ ‖Slopes.linearSlopeShell M m L c z z' r (ω r)‖) from
        funext fun _ ↦ matrixOperatorNorm_eq_l2_opNorm _]
    exact eLpNorm_norm _ ((hcenter r hr).1.comp
      (ShellField.measurable_shellCoordinate r)).aestronglyMeasurable
  have hs := hbound q hq
  rw [Finset.sum_congr rfl hnorm] at hs
  refine ⟨fun r hr ↦ ?_, hs⟩
  exact (Finset.single_le_sum (f := fun r ↦
      eLpNorm (fun ω : ℤ → ShellField d ↦ Slopes.linearSlopeShell M m L c z z' r (ω r))
        (ENNReal.ofReal q) M.P.toMeasure) (fun _ _ ↦ bot_le) hr).trans_lt
      (hs.trans_lt ENNReal.ofReal_lt_top)

end

end AZCondensed.Assembly
