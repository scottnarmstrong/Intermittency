module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import AZCondensed.Frozen.Defs.freshPairMatrix
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
import AZCondensed.Assembly.BandRow.ComparisonInputs
import AZCondensed.Assembly.Startup.FreshTensor
import AZCondensed.Fresh.AppShell.FreshIncrement
import AZCondensed.Local.Chain.Comparison
import AZCondensed.Local.Chain.Energy
import AZCondensed.Local.FreshSum.Oscillation
import AZCondensed.Local.Response.Response
import AZCondensed.Prelim.LocalCube.Parameters

/-! Local response with affine loading at the fresh coarse slope. -/

public section

open MeasureTheory Homogenization Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

namespace AZCondensed

/-- Lemma 7.2.
The local response at the fresh coarse slope has scaled oscillation moment of order √(q γ). -/
theorem local_response_moment_le (d : ℕ) (hd : 2 ≤ d) (J : ℕ) (hJ : 64 ≤ J)
    (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n m : ℤ) (g : ℕ), n + 2 ≤ m - (g : ℤ) →
    (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ z : Vec d, z ∈ cube 0 (m - 2) →
    (∃ k : Fin d → ℤ, z = fun i ↦ (3 : ℝ) ^ (m - (g : ℤ) - 2) * k i) →
    ∀ e : Vec d, vecNorm e = 1 → ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
    let L : ℤ := m - g
    (∫⁻ ω, (ENNReal.ofReal (oscillationScaled L (cube z L)
      (fun y ↦ harmonicCubeFun M 0 m ω e y - vecDot (matVecMul (freshPairMatrix M 0 z m L ω) e) y))) ^ q
      ∂M.P.toMeasure) ^ (1 / q) ≤ ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨K, _, hK, _⟩ := Prelim.exists_homogenization_scale_separation d
  -- The weighted fresh-shell estimate needs scale separation. Its conclusion
  -- applies on every gap in the original range because J ≤ J'.
  let J' := max J K
  have hJJ' : J ≤ J' := le_max_left _ _
  have hJ' := hJ.trans hJJ'
  have hsep : Provider.MultiscaleEstimate.homogenizationStepConst d ≤
      (J' : ℝ) / (2 * Real.log 3) :=
    hK.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_right J K)) (by positivity))
  have hfresh := Local.weighted_fresh_oscillation_uniform_le_of_inputs d J' cstar
    (Local.e_local_fresh_comparison d J' cstar hd hJ' hsep hcstar)
    (Local.e_local_energy_osc d J' cstar hd hJ' hcstar) hd hcstar hJ'
  obtain ⟨C₀, hC₀, H⟩ := Local.Response.local_response_moment_le_of_inputs d hd J' hJ' cstar hcstar
    (Assembly.band_row_affine_oscillation d J' hd hJ' cstar hcstar) hfresh
    (eLpNorm_fresh_tensor_sub_le_of_inputs Assembly.startup_freshTensor_eq_sum_oneShellTensor cstar hcstar)
  have hJJreal : (J : ℝ) ≤ (J' : ℝ) := Nat.cast_le.mpr hJJ'
  have hJJint : (J : ℤ) ≤ (J' : ℤ) := by exact_mod_cast hJJ'
  refine ⟨C₀, (max_le_max le_rfl (mul_le_mul_of_nonneg_left hJJreal (by norm_num))).trans hC₀, ?_⟩
  intro A hA
  obtain ⟨C, γ₀, hC, hγ₀, hγ₀C₀, H⟩ := H A hA
  refine ⟨C, γ₀, hC, hγ₀, hγ₀C₀, ?_⟩
  intro γ hγ hγsmall p hp hpγ M hs hr n m g hn hg
  have hblock : 0 ≤ blockLength γ := Int.ceil_nonneg (by positivity)
  have hgap := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hJJint (by norm_num : (0 : ℤ) ≤ 3)) hblock
  exact H γ hγ hγsmall p hp hpγ M hs hr n m g hn (hg.trans hgap)

end AZCondensed
