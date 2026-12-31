module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Zero.Comparison.EnergyScale
import IntermittentField.Genealogy.Translated.Polar
import IntermittentField.Inviscid.Limit.Scale
import IntermittentField.Frozen.exists_isEnergyMeasure
import IntermittentField.Frozen.isEnergyMeasure_properties
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.Block.Block.Matrix
import AnomalousScaling.Model.Core.Facts

/-! # The energy tensor converges to the energy measure of a cell (09:1)

For a cell `Q ⊆ □_m`, `𝕐_Q^{(m,ν)} → |Q|⁻¹ 𝓜_{γ,m}(Q)` in `L^p(ℙ)` as `ν ↓ 0`. The convergence at the
outer scale `0` is `isEnergyMeasure_properties`; the outer scale `m` reduces to it by the scaling
of `exists_isEnergyMeasure` and `ivscale_energyTensor`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling SpontaneousStochasticity
  Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling.TwoLevel
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The energy-tensor error of a cell of `□_m` is measurable in the shells. -/
theorem zcomp_measurable_errY [NeZero d] (M : ABKModel d) (m : ℤ)
    (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (hμ : ∀ E : Set (Vec d), MeasurableSet E → Measurable fun ω ↦ μ ω E)
    (s : ℤ × (Fin d → ℤ)) (hQ : cube (latticePt s.1 s.2) s.1 ⊆ cube 0 m) (ν : {v : ℝ // 0 < v}) :
    Measurable (zcomp_errY M m μ s ν) := by
  refine ShellField.continuous_matrixOperatorNorm.measurable.comp ?_
  refine measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun b ↦ ?_
  have h1 := gncells_measurable_energyTensor { M with nu := ν.1, nu_pos := ν.2 } m s.1
    (latticePt s.1 s.2) hQ a b
  have h2 := (measurable_pi_iff.1 (measurable_pi_iff.1 (hμ _ (AnomalousScaling.measurableSet_cube (latticePt s.1 s.2) s.1)) a) b)
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact h1.sub (h2.const_mul _)

/-- The error at scale `0`, in terms of the unnormalized average of `isEnergyMeasure_properties`:
`‖(ν/σ̄_0) ∫_Q Jᵀ J − μ(Q)‖ = |Q| ‖𝕐_Q − |Q|⁻¹ μ(Q)‖`. -/
private theorem norm_eq_volume_mul_errY [NeZero d] (M : ABKModel d) (μ : (ℤ → ShellField d) →
    VectorMeasure (Vec d) (Mat d)) (c : Vec d) (n : ℤ) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) :
    matrixOperatorNorm ((ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0) •
        (Matrix.of fun a b ↦ ∫ x in Metric.ball c ((3 : ℝ) ^ n / 2),
          ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) a b) -
        μ ω (Metric.ball c ((3 : ℝ) ^ n / 2))) =
      (volume (cube c n)).toReal *
        matrixOperatorNorm (energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0 (cube c n) ω -
          (volume (cube c n)).toReal⁻¹ • μ ω (cube c n)) := by
  have hV : 0 < (volume (cube c n)).toReal := by rw [chain_volume_cube]; positivity
  rw [← zcomp_cube_eq_ball, ← abs_of_pos hV, ← AnomalousScaling.Block.blk_matrixOperatorNorm_smul, abs_of_pos hV]
  congr 1
  ext a b
  simp only [energyTensor, volumeAverageMat, volumeAverage, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.of_apply]
  field_simp

/-- **The energy tensor converges to the energy measure** (09:1): for a cell `Q = cube (3^n y) n` of
`□_m` and every `p > 0`, `E ‖𝕐_Q^{(m,ν)} − |Q|⁻¹ 𝓜(Q)‖^p → 0` as `ν ↓ 0`. -/
theorem zcomp_tendsto_errY (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (m : ℤ) (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)), IsEnergyMeasure M m μ →
      ∀ (n : ℤ) (y : Fin d → ℤ), cube (latticePt n y) n ⊆ cube 0 m → ∀ p : ℝ, 0 < p →
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦
          ∫⁻ ω, ENNReal.ofReal (zcomp_errY M m μ (n, y) ν ω ^ p) ∂M.P.toMeasure)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, H₁⟩ := IntermittentField.exists_isEnergyMeasure d hd cstar hcstar
  obtain ⟨C, γ₂, -, hγ₂, H₂⟩ := IntermittentField.isEnergyMeasure_properties d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle M hM hrot m μ hμ n y hQ p hp ↦ ?_⟩
  have hc : 0 < cstar := hcstar.1
  obtain ⟨hex, hsc⟩ := H₁ γ hγ (hle.trans (min_le_left _ _)) M hM hrot
  obtain ⟨μ₀, hμ₀⟩ := hex 0
  have hscale := hsc μ₀ hμ₀ m μ hμ
  have hprop := (H₂ γ hγ (hle.trans (min_le_right _ _)) M hM hrot μ₀ hμ₀).2.1
  have hsub : cube (latticePt (n - m) y) (n - m) ⊆ cube 0 0 := by
    simpa only [zcomp_latticePt] using zcomp_cube_sub hQ
  have hshell := ivbridge_shellLaw M hM hc
  have hmp := Shell.measurePreserving_dilate hshell m
  have hmeasG : ∀ ν', Measurable (zcomp_errY M 0 μ₀ (n - m, y) ν') := fun ν' ↦
    zcomp_measurable_errY M 0 μ₀ hμ₀.2.1 (n - m, y) hsub ν'
  have hV' : 0 < (volume (cube (latticePt (n - m) y) (n - m))).toReal := by
    rw [chain_volume_cube]; positivity
  have hG : Tendsto (fun ν' : {v : ℝ // 0 < v} ↦
      ∫⁻ ω, ENNReal.ofReal (zcomp_errY M 0 μ₀ (n - m, y) ν' ω ^ p) ∂M.P.toMeasure)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
    have h1 := (hprop (latticePt (n - m) y) ((3 : ℝ) ^ (n - m) / 2) (by positivity)
      (by rw [← zcomp_cube_eq_ball]; exact hsub.trans subset_closure)).1 p hp
    set V' := (volume (cube (latticePt (n - m) y) (n - m))).toReal with hV'def
    have h2 : ∀ ν' : {v : ℝ // 0 < v}, ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm
        ((ν'.1 / sigmaBar { M with nu := ν'.1, nu_pos := ν'.2 } 0) • (Matrix.of fun a b ↦
          ∫ x in Metric.ball (latticePt (n - m) y) ((3 : ℝ) ^ (n - m) / 2),
            ((gradMatrix ν'.2 0 ω x).transpose * gradMatrix ν'.2 0 ω x) a b) -
          μ₀ ω (Metric.ball (latticePt (n - m) y) ((3 : ℝ) ^ (n - m) / 2))) ^ p) ∂M.P.toMeasure =
        ENNReal.ofReal (V' ^ p) *
          ∫⁻ ω, ENNReal.ofReal (zcomp_errY M 0 μ₀ (n - m, y) ν' ω ^ p) ∂M.P.toMeasure := by
      intro ν'
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun ω ↦ ?_
      rw [norm_eq_volume_mul_errY]
      change ENNReal.ofReal ((V' * zcomp_errY M 0 μ₀ (n - m, y) ν' ω) ^ p) = _
      rw [Real.mul_rpow hV'.le (zcomp_errY_nonneg M 0 μ₀ (n - m, y) ν' ω),
        ENNReal.ofReal_mul (by positivity)]
    simp only [h2] at h1
    have hne : ENNReal.ofReal (V' ^ p) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have := ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.inv_ne_top.2 hne))
    simpa only [← mul_assoc, ENNReal.inv_mul_cancel hne ENNReal.ofReal_ne_top, one_mul, mul_zero]
      using this
  have hreg := ivbridge_regEvent_properties M hM hc
  have hae : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ ivbridge_regEvent M := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hreg.1).2 hreg.2.1
  refine (hG.comp (ivlim_tendsto_viscosity γ m)).congr fun ν ↦ ?_
  simp only [Function.comp]
  rw [← hmp.lintegral_comp (f := fun ω ↦ ENNReal.ofReal
    (zcomp_errY M 0 μ₀ (n - m, y) (ivscale_viscosity γ m ν) ω ^ p))
    ((hmeasG _).pow_const p).ennreal_ofReal]
  refine lintegral_congr_ae ?_
  filter_upwards [hae, hscale] with ω hω hsω
  rw [zcomp_errY_scale M hM hc hγ hω m μ μ₀ (hsω) n y hQ ν]

end IntermittentField
