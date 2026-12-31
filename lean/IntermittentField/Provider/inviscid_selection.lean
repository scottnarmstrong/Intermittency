module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import IntermittentField.Frozen.Defs.inviscidSolution
import IntermittentField.Inviscid.Limit.Bounds
import IntermittentField.Inviscid.Limit.Solution

/-! Proof of the theorem `IntermittentField.inviscid_selection` (`sections/01-statements.tex:172-177`): (e.A.pair) and
(e.A.osc) at every `m` are `ivlim_pair_all`, `ivlim_osc_all`; the limit, its Hölder continuity and its linearity are
`ivlim_ae_inviscidSolution` (`Inviscid/Limit/`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

theorem inviscid_selection (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∃ α κ₀ κ' C : ℝ, (3 / 4 ≤ α ∧ α < 1) ∧ (0 < κ₀ ∧ κ₀ < 1) ∧ (0 < κ' ∧ κ' < 1) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ s₀ : ℤ → ℝ, (∀ m, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m) (comap Subtype.val (𝓝[>] 0))
          (𝓝 (s₀ m))) →
      let u : {v : ℝ // 0 < v} → ℤ → Vec d → (ℤ → ShellField d) → Vec d → ℝ := fun ν m ξ ω ↦
        TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m) (coeffField ν.1 m ω)
          (coeffField_isUniformlyElliptic ν.2 m ω (cube_isDomain 0 m).2.1) ξ 0
      (∀ (m : ℤ) (ξ : Vec d) (μ ν : {v : ℝ // 0 < v}), μ.1 ≤ ν.1 → ν.1 ≤ s₀ m →
        ∫⁻ ω, eLpNorm (fun x ↦ u ν m ξ ω x - u μ m ξ ω x) ⊤ (volume.restrict (cube 0 m))
          ∂M.P.toMeasure ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ m * Book.Ch02.vecNorm ξ * (ν.1 / s₀ m) ^ κ₀)) ∧
      (∀ (m : ℤ) (ξ : Vec d) (ν : {v : ℝ // 0 < v}), ν.1 ≤ s₀ m → ∀ p : ℝ, 1 ≤ p →
        (∫⁻ ω, (⨆ (t : {v : ℝ // 0 < v}) (t' : {v : ℝ // 0 < v}) (_ : t.1 ≤ ν.1 ∧ t'.1 ≤ ν.1),
          eLpNorm (fun x ↦ u t m ξ ω x - u t' m ξ ω x) ⊤ (volume.restrict (cube 0 m))) ^ p
            ∂M.P.toMeasure) ^ (1 / p) ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ m * Book.Ch02.vecNorm ξ * (ν.1 / s₀ m) ^ (κ' / p))) ∧
      (∀ᵐ ω ∂M.P.toMeasure, ∀ (m : ℤ) (ξ : Vec d),
        IsInviscidLimit m ξ ω (inviscidSolution m ξ ω) ∧
        ∃ K : ℝ, ∀ x ∈ closure (cube 0 m), ∀ y ∈ closure (cube 0 m),
          |inviscidSolution m ξ ω x - inviscidSolution m ξ ω y| ≤ K * ‖x - y‖ ^ α) ∧
      (∀ᵐ ω ∂M.P.toMeasure, ∀ (m : ℤ) (a b : ℝ) (ξ η : Vec d),
        inviscidSolution m (a • ξ + b • η) ω =
          a • inviscidSolution m ξ ω + b • inviscidSolution m η ω) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ1, hγ1, hpair⟩ := IntermittentField.ivlim_pair_all d hd cstar hcstar.1
  obtain ⟨γ2, hγ2, hosc⟩ := IntermittentField.ivlim_osc_all d hd cstar hcstar.1
  obtain ⟨γ3, hγ3, hsol⟩ := IntermittentField.ivlim_ae_inviscidSolution d hd cstar hcstar.1
  refine ⟨min γ1 (min γ2 γ3), lt_min hγ1 (lt_min hγ2 hγ3), fun γ hγ hle ↦ ?_⟩
  obtain ⟨κ₀, C₁, hκ₀, hpr⟩ := hpair γ hγ (hle.trans (min_le_left _ _))
  obtain ⟨κ', C₂, hκ', hos⟩ := hosc γ hγ ((hle.trans (min_le_right _ _)).trans (min_le_left _ _))
  obtain ⟨α, hα, hsolγ⟩ := hsol γ hγ ((hle.trans (min_le_right _ _)).trans (min_le_right _ _))
  refine ⟨α, κ₀, κ', max C₁ C₂, hα, hκ₀, hκ', fun M hM hrot s₀ hs ↦ ?_⟩
  intro u
  refine ⟨fun m ξ μ ν hμν hνs ↦ (hpr M hM hrot s₀ hs m ξ μ ν hμν hνs).trans ?_,
    fun m ξ ν hνs p hp ↦ (hos M hM hrot s₀ hs m ξ ν hνs p hp).trans ?_,
    (hsolγ M hM hrot).1, (hsolγ M hM hrot).2⟩
  · have hC : C₁ ≤ max C₁ C₂ := le_max_left _ _
    have h1 := Book.Ch02.vecNorm_nonneg ξ
    have h2 : 0 ≤ (ν.1 / s₀ m) ^ κ₀ := Real.rpow_nonneg (div_nonneg ν.2.le (ν.2.le.trans hνs)) _
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
  · have hC : C₂ ≤ max C₁ C₂ := le_max_right _ _
    have h1 := Book.Ch02.vecNorm_nonneg ξ
    have h2 : 0 ≤ (ν.1 / s₀ m) ^ (κ' / p) := Real.rpow_nonneg (div_nonneg ν.2.le (ν.2.le.trans hνs)) _
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr

end

end IntermittentField.Provider
