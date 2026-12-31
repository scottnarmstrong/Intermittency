module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import SpontaneousStochasticity.Shell.Actions
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
import IntermittentField.Frozen.isEnergyMeasure_ae_eq
import IntermittentField.Inviscid.MeasureExists.Scale
import IntermittentField.Inviscid.MeasureExists.Zero

/-! Proof of `IntermittentField.exists_isEnergyMeasure` (Theorem 3.1(d), `01-statements.tex:192`, Definition
3.2, `01-statements.tex:208`): the energy measure at scale `0` is `Mg|_D` (`ivmex_exists_zero`), the one at
scale `m` is its pushforward by `x ↦ 3^m x` times `3^{dm}` composed with `T_m` (`ivmex_scale`), and the
scaling identity follows from the a.s. uniqueness of energy measures (`isEnergyMeasure_ae_eq`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

theorem exists_isEnergyMeasure (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      (∀ m : ℤ, ∃ μ, IsEnergyMeasure M m μ) ∧
      ∀ (μ₀ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)), IsEnergyMeasure M 0 μ₀ →
      ∀ (m : ℤ) (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)), IsEnergyMeasure M m μ →
        ∀ᵐ ω ∂M.P.toMeasure, ∀ E : Set (Vec d), MeasurableSet E → E ⊆ closure (cube 0 0) →
          μ ω ((3 : ℝ) ^ m • E) =
            (3 : ℝ) ^ ((d : ℤ) * m) • μ₀ (SpontaneousStochasticity.Shell.dilate γ m ω) E := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, hex⟩ := IntermittentField.ivmex_exists_zero d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot ↦ ?_⟩
  obtain ⟨μ₁, h₁, -⟩ := hex γ hγ hle M hM hrot
  refine ⟨fun m ↦ ⟨_, IntermittentField.ivmex_scale M hM hcstar.1 hγ h₁ m⟩, fun μ₀ h₀ m μ hμ ↦ ?_⟩
  filter_upwards [IntermittentField.isEnergyMeasure_ae_eq M m hμ
    (IntermittentField.ivmex_scale M hM hcstar.1 hγ h₀ m)] with ω hω E hE _
  have hr : 0 < (3 : ℝ) ^ m := zpow_pos (by norm_num) m
  rw [hω]
  show (3 : ℝ) ^ ((d : ℤ) * m) • ((μ₀ (SpontaneousStochasticity.Shell.dilate γ m ω)).map
    (fun x : Vec d ↦ (3 : ℝ) ^ m • x)) ((3 : ℝ) ^ m • E) = _
  rw [VectorMeasure.map_apply _ (measurable_const_smul _) (hE.const_smul₀ _), Set.preimage_smul₀ hr.ne',
    inv_smul_smul₀ hr.ne']

end

end IntermittentField.Provider
