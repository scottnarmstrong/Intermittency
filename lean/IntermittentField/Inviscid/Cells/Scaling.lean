module

public import IntermittentField.Inviscid.Limit.Scale
public import IntermittentField.Frozen.Defs.inviscidSolution
import IntermittentField.Inviscid.Limit.Solution
import IntermittentField.Frozen.inviscidSolution_eq

/-!
# Exact self-similarity of the inviscid solution (07:302-307, (e.A.scaling))

`T_k` preserves the law, and almost surely `3^{-k} u⁰_{m+k}[ξ](3^k y; ω) = u⁰_m[ξ](y; T_k ω)`. By the uniqueness of the
inviscid limit and `ivlim_isInviscidLimit_scale`, almost surely `u⁰_j[ξ](x; ω) = 3^j u⁰_0[ξ](3^{-j} x; T_j ω)` for every
`j`, and `T_m T_k = T_{m+k}` (`Shell.dilate_dilate`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 DivergenceFormProcess.Form SpontaneousStochasticity

namespace IntermittentField

theorem ivcells_scaling (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      (∀ k : ℤ, MeasurePreserving (SpontaneousStochasticity.Shell.dilate γ k) M.P.toMeasure
        M.P.toMeasure) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (m k : ℤ) (ξ : Vec d), ∀ y ∈ closure (cube 0 m),
        ((3 : ℝ) ^ k)⁻¹ * inviscidSolution (m + k) ξ ω ((3 : ℝ) ^ k • y) =
          inviscidSolution m ξ (SpontaneousStochasticity.Shell.dilate γ k ω) y := by
  obtain ⟨γ1, hγ1, hinvs⟩ := ivlim_ae_inviscidSolution d hd cstar hcstar.1
  refine ⟨γ1, hγ1, fun γ hγ hle M hM hrot ↦ ?_⟩
  obtain ⟨α, -, hα⟩ := hinvs γ hγ hle
  have hae_inv := (hα M hM hrot).1
  have hP := ivbridge_shellLaw M hM hcstar.1
  have hprop := ivbridge_regEvent_properties M hM hcstar.1
  have hreg : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ ivbridge_regEvent M := by
    rw [ae_iff]; exact (prob_compl_eq_zero_iff hprop.1).2 hprop.2.1
  have hM' := hM
  obtain ⟨rfl, -, -⟩ := hM'
  refine ⟨fun k ↦ Shell.measurePreserving_dilate hP k, ?_⟩
  have h0 : ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, IsInviscidLimit 0 ξ ω (inviscidSolution 0 ξ ω) :=
    hae_inv.mono fun ω h ξ ↦ (h 0 ξ).1
  have hdil : ∀ j : ℤ, ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d,
      IsInviscidLimit 0 ξ (Shell.dilate M.gamma j ω) (inviscidSolution 0 ξ (Shell.dilate M.gamma j ω)) :=
    fun j ↦ (Shell.measurePreserving_dilate hP j).quasiMeasurePreserving.ae h0
  filter_upwards [hreg, ae_all_iff.2 hdil] with ω hω hd' m k ξ y _
  have key : ∀ (j : ℤ) (ω' : ℤ → ShellField d), ω' ∈ ivbridge_regEvent M →
      IsInviscidLimit 0 ξ (Shell.dilate M.gamma j ω') (inviscidSolution 0 ξ (Shell.dilate M.gamma j ω')) →
      ∀ x : Vec d, inviscidSolution j ξ ω' x =
        (3 : ℝ) ^ j * inviscidSolution 0 ξ (Shell.dilate M.gamma j ω') ((3 : ℝ) ^ (-j) • x) :=
    fun j ω' h1 h2 x ↦ congrFun (inviscidSolution_eq (ivlim_isInviscidLimit_scale M hγ h1 j h2)) x
  have hcomp : Shell.dilate M.gamma m (Shell.dilate M.gamma k ω) = Shell.dilate M.gamma (m + k) ω :=
    Shell.dilate_dilate _ _ _ _
  rw [key (m + k) ω hω (hd' (m + k) ξ),
    key m (Shell.dilate M.gamma k ω) ((hprop.2.2 k ω).2 hω) (hcomp ▸ hd' (m + k) ξ), hcomp]
  have e1 : (3 : ℝ) ^ (-(m + k)) • (3 : ℝ) ^ k • y = (3 : ℝ) ^ (-m) • y := by
    rw [smul_smul, ← zpow_add₀ (by norm_num)]
    congr 2
    ring
  have e2 : ((3 : ℝ) ^ k)⁻¹ * (3 : ℝ) ^ (m + k) = (3 : ℝ) ^ m := by
    rw [← zpow_neg, ← zpow_add₀ (by norm_num)]
    congr 1
    ring
  rw [e1, ← mul_assoc, e2]

end IntermittentField
