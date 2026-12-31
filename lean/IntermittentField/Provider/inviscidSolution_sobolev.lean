module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import SpontaneousStochasticity.Frozen.Defs.MemLocalSobolev
public import IntermittentField.Frozen.Defs.inviscidSolution
public import IntermittentField.Frozen.inviscidSolution_scaling
import IntermittentField.Inviscid.Sobolev.Hr.Main
import IntermittentField.Inviscid.Sobolev.Crit.Main
import IntermittentField.Inviscid.Sobolev.Crit.Event
import IntermittentField.Inviscid.Sobolev.Energy.Zero

/-! Proof of the theorem `IntermittentField.inviscidSolution_sobolev` (`sections/01-statements.tex:186-189`):
the `H^r(□_m)` clause is `ivsob_Hr`; the non-membership clause is `ivsob_not_memLocal` at every `m`, with its
energy hypothesis supplied by `ivsob_energy_zero` (`sections/07-inviscid.tex:238-246`), on the almost sure
event of `ivsob_event_ae` and the scaling identity of `inviscidSolution_scaling`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

theorem inviscidSolution_sobolev (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (m : ℤ) (ξ : Vec d),
        (∀ r : ℝ, r < 1 - γ / 2 → ∃ (f : Vec d → ℝ) (C : ℝ),
          SpontaneousStochasticity.HasSobolevNormLE r f C ∧
          f =ᵐ[volume.restrict (cube 0 m)] inviscidSolution m ξ ω) ∧
        ∀ V : TopologicalSpace.Opens (Vec d), (V : Set (Vec d)) ⊆ cube 0 m →
          IsConnected (V : Set (Vec d)) →
          (¬ ∃ a : ℝ, ∀ x ∈ (V : Set (Vec d)), inviscidSolution m ξ ω x = a) →
          ¬ SpontaneousStochasticity.MemLocalSobolev (1 - γ / 2) V (inviscidSolution m ξ ω) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, h₁, hH⟩ := IntermittentField.ivsob_Hr d hd cstar hcstar
  obtain ⟨γ₂, h₂, h₂', hE⟩ := IntermittentField.ivsob_event_ae d hd cstar hcstar
  obtain ⟨γ₃, h₃, hS⟩ := IntermittentField.inviscidSolution_scaling d hd cstar hcstar
  refine ⟨min (min γ₁ γ₂) γ₃, lt_min (lt_min h₁ h₂) h₃, fun γ hγ hle M hM hrot ↦ ?_⟩
  have l1 : γ ≤ γ₁ := (hle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have l2 : γ ≤ γ₂ := (hle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have l3 : γ ≤ γ₃ := hle.trans (min_le_right _ _)
  obtain ⟨hMγ, -⟩ := id hM
  subst hMγ
  obtain ⟨σ₀, hσ, hEv⟩ := hE _ hγ l2 M hM hrot
  obtain ⟨-, hSc⟩ := hS _ hγ l3 M hM hrot
  filter_upwards [hH _ hγ l1 M hM hrot, hEv, hSc] with ω h1 h2 h3 m ξ
  refine ⟨h1 m ξ, fun V hVD hVc hnc ↦ ?_⟩
  have hγ' : 0 < M.gamma ∧ M.gamma ≤ 1 / 32 := ⟨hγ, l2.trans h₂'⟩
  have hsc : ∀ ξ' : Vec d, ∀ y ∈ closure (cube (0 : Vec d) 0),
      ((3 : ℝ) ^ m)⁻¹ * inviscidSolution (0 + m) ξ' ω ((3 : ℝ) ^ m • y) =
        inviscidSolution 0 ξ' (SpontaneousStochasticity.Shell.dilate M.gamma m ω) y :=
    fun ξ' y hy ↦ h3 0 m ξ' y hy
  exact IntermittentField.ivsob_not_memLocal M hγ' σ₀ hσ
    (fun ω' hω' ξ' hu' V' hV' hmem χ hχ hc hs ↦
      IntermittentField.ivsob_energy_zero M hγ' σ₀ hω' hu' V' hV' hmem hχ hc hs)
    m (h2 m).1 (h2 m).2 hsc ξ V hVD hVc hnc

end

end IntermittentField.Provider
