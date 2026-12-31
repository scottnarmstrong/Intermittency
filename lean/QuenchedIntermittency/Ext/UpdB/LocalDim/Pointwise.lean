module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import QuenchedIntermittency.Frozen.Defs.lowerOscillationOrder
public import QuenchedIntermittency.Frozen.Defs.roughestExponent
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import QuenchedIntermittency.Frozen.Defs.upperOscillationOrder
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Exponents.Oscillation.Limit.Meas
import IntermittentField.Exponents.Second.Pass2.Integrate
import IntermittentField.Exponents.Projections.Face
import QuenchedIntermittency.Ext.Upd.Roughest.HolderForward
import QuenchedIntermittency.Ext.Upd.Roughest.HolderReverse
import QuenchedIntermittency.Ext.UpdB.LocalDim.Balls
import QuenchedIntermittency.Ext.UpdB.LocalDim.Identity

/-! # Local dimensions of the slope energy (Theorem 3.17, part (a) and the bound of Step 4)

The ball inequalities of Step 2 give the identities (e.l.identity) at every point of `D`, and the Hölder
regularity below the roughest-cell exponent gives the lower bound on `A_*` (`sections/11-large.tex:55-57`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- The lower oscillation order on `A_*` is at least the roughest-cell exponent (`11-large.tex:57`). -/
private theorem qidim_roughest_le_order [NeZero d] {ξ : Vec d} (hξ : Book.Ch02.vecNorm ξ = 1)
    {ω : ℤ → ShellField d}
    (hlin : inviscidSolution 0 ξ ω = fun x ↦ ∑ i, ξ i * inviscidSolution 0 (Pi.single i 1) ω x)
    {α₀ : ℝ} (hα₀ : 0 < α₀) {K₀ : ℝ≥0}
    (hhol : HolderOnWith K₀ α₀.toNNReal (inviscidSolution 0 ξ ω) (closure (cube 0 (-2))))
    {x : Vec d} (hx : x ∈ cube (0 : Vec d) (-2)) (hx₀ : x ∈ cube (0 : Vec d) 0)
    (hu : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      MemLp (inviscidSolution 0 ξ ω) 2 (volume.restrict (Metric.ball x r))) :
    roughestExponent ξ hξ ω ≤ lowerOscillationOrder ξ hξ ω x hx₀ hu := by
  have hcont := continuous_inviscidSolution 0 ξ ω
  have hS : closure (cube (0 : Vec d) (-2)) ∈ 𝓝 x :=
    mem_of_superset ((cube_isDomain (0 : Vec d) (-2)).1.mem_nhds hx) subset_closure
  refine EReal.ge_of_forall_gt_iff_ge.1 fun q hq ↦ ?_
  rcases le_or_gt q 0 with hq₀ | hq₀
  · refine le_trans (EReal.coe_le_coe_iff.2 (hq₀.trans hα₀.le))
      (qidim_le_order_of_holder hcont hS (K := K₀) hα₀ fun z hz ↦ ?_)
    have h := hhol.dist_le hz (subset_closure hx)
    rwa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hα₀.le] at h
  · obtain ⟨K, -, hK⟩ := qirough_holder_of_lt_exponent hξ hlin hq₀ hq
    exact qidim_le_order_of_holder hcont hS hq₀ fun z hz ↦ hK z hz x (subset_closure hx)

/-- Theorem 3.17(a) and the lower bound in (b), on one almost sure event for all slopes and points. -/
theorem qidim_localDim_pointwise (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1),
        (∀ (x : Vec d) (hx : x ∈ cube (0 : Vec d) 0),
          ∃ hu : ∀ᶠ r in 𝓝[>] (0 : ℝ),
              MemLp (inviscidSolution 0 ξ ω) 2 (volume.restrict (Metric.ball x r)),
            MatrixChaos.lowerLocalDim (slopeEnergyMeasure ξ (μ ω)) x =
              (((d : ℝ) + γ - 2 : ℝ) : EReal) + 2 * lowerOscillationOrder ξ hξ ω x hx hu ∧
            MatrixChaos.upperLocalDim (slopeEnergyMeasure ξ (μ ω)) x =
              (((d : ℝ) + γ - 2 : ℝ) : EReal) + 2 * upperOscillationOrder ξ hξ ω x hx hu) ∧
        ∀ x ∈ cube (0 : Vec d) (-2),
          (((d : ℝ) + γ - 2 : ℝ) : EReal) + 2 * roughestExponent ξ hξ ω ≤
            MatrixChaos.lowerLocalDim (slopeEnergyMeasure ξ (μ ω)) x := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, C, hγ₁, hC, H₁⟩ := energyMeasure_ball_oscillation d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, H₂⟩ := qidim_energyMeasure_regular d hd cstar hcstar
  obtain ⟨γ₃, _, hγ₃, -, H₃⟩ := qirough_regular_ae d hd cstar hcstar.1
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min hγ₁ (lt_min hγ₂ hγ₃), fun γ hγ hle M hM hrot μ hμ ↦ ?_⟩
  simp only [le_min_iff] at hle
  filter_upwards [H₁ γ hγ hle.1 M hM hrot μ hμ, H₂ γ hγ hle.2.1 M hM hrot μ hμ,
    H₃ γ hγ hle.2.2 M hM hrot] with ω h₁ ⟨hpsd, _⟩ h₃ ξ hξ
  have hm (x : Vec d) (r : ℝ) : slopeEnergyMeasure ξ (μ ω) (Metric.ball x r) =
      ENNReal.ofReal (vecDot ξ (matVecMul (μ ω (Metric.ball x r)) ξ)) :=
    qidim_slopeEnergyMeasure_apply hpsd ξ measurableSet_ball
  have hA (x : Vec d) (hx : x ∈ cube (0 : Vec d) 0) :
      ∃ hu : ∀ᶠ r in 𝓝[>] (0 : ℝ),
          MemLp (inviscidSolution 0 ξ ω) 2 (volume.restrict (Metric.ball x r)),
        MatrixChaos.lowerLocalDim (slopeEnergyMeasure ξ (μ ω)) x =
          (((d : ℝ) + γ - 2 : ℝ) : EReal) + 2 * lowerOscillationOrder ξ hξ ω x hx hu ∧
        MatrixChaos.upperLocalDim (slopeEnergyMeasure ξ (μ ω)) x =
          (((d : ℝ) + γ - 2 : ℝ) : EReal) + 2 * upperOscillationOrder ξ hξ ω x hx hu := by
    refine ⟨Eventually.of_forall fun r ↦ exosc_memLp_of_continuous measurableSet_ball
      Metric.isBounded_ball (continuous_inviscidSolution 0 ξ ω), ?_⟩
    refine qidim_dim_eq_order (C := C) (O := fun r ↦ normalizedL2On (Metric.ball x r) fun z ↦
      inviscidSolution 0 ξ ω z - volumeAverage (Metric.ball x r) (inviscidSolution 0 ξ ω))
      (fun r ↦ normalizedL2On_nonneg _ _) ?_
    filter_upwards [h₁ ξ hξ x hx, self_mem_nhdsWithin,
      Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with r hr (hr₀ : 0 < r) hr₁
    have hj : (0 : ℝ) ≤ ((⌈Real.logb 3 r⁻¹⌉ : ℤ) : ℝ) :=
      (Real.logb_nonneg (by norm_num) ((one_le_inv₀ hr₀).2 hr₁.2.le)).trans (Int.le_ceil _)
    rw [hm, hm, ← ENNReal.ofReal_mul (by positivity),
      show -((d : ℝ) + γ - 2) = 2 - (d : ℝ) - γ by ring]
    exact ⟨ENNReal.ofReal_le_ofReal hr.2.2.1, ENNReal.ofReal_le_ofReal hr.2.2.2⟩
  refine ⟨hA, fun x hx ↦ ?_⟩
  have hx₀ : x ∈ cube (0 : Vec d) 0 := TwoLevel.chainA_cube_subset _ (by norm_num) hx
  obtain ⟨hu, hlow, -⟩ := hA x hx₀
  obtain ⟨hlin, -, -, α₀, hα₀, -, K₀, hK₀⟩ := h₃ ξ hξ
  rw [hlow]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (qidim_roughest_le_order hξ hlin hα₀ hK₀ hx hx₀ hu) (by norm_num))

end

end QuenchedIntermittency
