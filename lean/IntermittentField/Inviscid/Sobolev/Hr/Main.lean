module

public import IntermittentField.Frozen.inviscidSolution_scaling
public import SpontaneousStochasticity.Frozen.Defs.HasSobolevNormLE
import IntermittentField.Inviscid.Negative.Reg.Main
import IntermittentField.Inviscid.Negative.Reg.Carrier
import IntermittentField.Inviscid.Limit.Scale
import IntermittentField.Inviscid.Scaling.Average
import IntermittentField.Inviscid.Sobolev.Hr.Bessel

/-!
# `u⁰_m[ξ] ∈ H^r(□_m)` for every `m`: the first clause of `inviscidSolution_sobolev`

`sections/01-statements.tex:186-188`, `07:181-182`. The case `m = 0` is `ivneg_mem_Hr`; the case `m` follows
from exact self-similarity (e.A.scaling) `u⁰_m[ξ](x; ω) = 3^m u⁰_0[ξ](3^{-m} x; T_m ω)`
(`inviscidSolution_scaling`), the `T_m`-invariance of ℙ (a countable intersection over `m`) and the dilation
invariance of the Bessel carrier (`ivsob_hasSobolevNormLE_dilate`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Pointwise

namespace IntermittentField

/-- **`u⁰_m[ξ] ∈ H^r(□_m)` for all `m`, `ξ` and `r < 1 - γ/2`**, almost surely: the first clause of
`inviscidSolution_sobolev` (`01-statements.tex:186-188`). -/
theorem ivsob_Hr (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (m : ℤ) (ξ : Vec d), ∀ r : ℝ, r < 1 - γ / 2 → ∃ (f : Vec d → ℝ) (C : ℝ),
        SpontaneousStochasticity.HasSobolevNormLE r f C ∧
        f =ᵐ[volume.restrict (cube 0 m)] inviscidSolution m ξ ω := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, h₁, hH⟩ := ivneg_mem_Hr d hd cstar hcstar
  obtain ⟨γ₂, h₂, hS⟩ := inviscidSolution_scaling d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min h₁ h₂, fun γ hγ hle M hM hrot ↦ ?_⟩
  obtain ⟨hT, hSc⟩ := hS γ hγ (hle.trans (min_le_right _ _)) M hM hrot
  have hH0 := hH γ hγ (hle.trans (min_le_left _ _)) M hM hrot
  have hm (m : ℤ) : ∀ᵐ ω ∂M.P.toMeasure, ∀ (ξ : Vec d), ∀ r : ℝ, r < 1 - γ / 2 → ∃ (f : Vec d → ℝ) (C : ℝ),
      SpontaneousStochasticity.HasSobolevNormLE r f C ∧
      f =ᵐ[volume.restrict (cube 0 0)]
        inviscidSolution 0 ξ (SpontaneousStochasticity.Shell.dilate γ m ω) :=
    (hT m).quasiMeasurePreserving.ae hH0
  filter_upwards [hSc, ae_all_iff.2 hm] with ω hω hωm m ξ r hr
  obtain ⟨f, C, hf, hfe⟩ := hωm m ξ r hr
  have hp : (0 : ℝ) < (3 : ℝ) ^ (-m) := zpow_pos (by norm_num) _
  obtain ⟨C', hC'⟩ := ivsob_hasSobolevNormLE_dilate hp hf
  have hlin := ivreg_hasSobolevNormLE_lin ((3 : ℝ) ^ m) 0 hC' hC'
  refine ⟨_, _, hlin, ?_⟩
  have hq := ivscale_quasiMeasurePreserving (d := d) hp (cube 0 m)
  rw [ivlim_cube_smul] at hq
  have h3 : (3 : ℝ) ^ m * (3 : ℝ) ^ (-m) = 1 := by
    rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
  filter_upwards [hq.ae hfe, ae_restrict_mem (cube_isDomain (0 : Vec d) m).1.measurableSet] with x hx hxm
  have hy : (3 : ℝ) ^ (-m) • x ∈ closure (cube (0 : Vec d) 0) := by
    rw [← ivlim_cube_smul m]
    exact subset_closure ⟨x, hxm, rfl⟩
  have := hω 0 m ξ _ hy
  rw [zero_add, smul_smul, h3, one_smul] at this
  simp only [zero_mul, add_zero]
  rw [hx]
  have h4 : (3 : ℝ) ^ m * ((3 : ℝ) ^ m)⁻¹ = 1 := mul_inv_cancel₀ (zpow_pos (by norm_num) m).ne'
  rw [← this, ← mul_assoc, h4, one_mul]

end IntermittentField
