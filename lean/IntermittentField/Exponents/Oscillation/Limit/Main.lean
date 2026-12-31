module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.solutionFun
public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Frozen.Defs.inviscidSolution
import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import IntermittentField.Exponents.Oscillation.Limit.Conv
import IntermittentField.Exponents.Oscillation.Limit.Meas
import IntermittentField.Exponents.Oscillation.Window
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Inviscid.Limit.Solution

/-!
# Lemma 8.5, last sentence (08:180): the `ν ↓ 0` limit of `(e.ex.oscsum)`

"The sum is the limit as `ν ↓ 0` of that for `u^ν_0[ξ]`": for `z ∈ 3^{-J}ℤ^d` with `U_z ⊆ D` (`exosc_sum_limit_cube`;
`exosc_sum_limit` is the case `U_z ⊆ ½D`), weights
`w_z ≥ 0` and a unit vector `ξ`, `∑_z w_z 𝔼[M(U_z; u^ν_0[ξ])^p] → ∑_z w_z 𝔼[M(U_z; u⁰_0[ξ])^p]`
(the expectation of the sum, in `ℝ≥0∞`). Almost surely `u^ν_0[ξ] → u⁰_0[ξ]` uniformly (Theorem 3.1(a)),
`M(U; ·)` is Lipschitz for the sup norm, and `M(U_z; u^ν_0[ξ]) ≤ 3^{-l}√d` by the maximum principle, so
bounded convergence applies.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- The `ν ↓ 0` limit of the oscillation sums over cubes `U_z ⊆ D = □_0`. -/
theorem exosc_sum_limit_cube (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 0 ≤ p → ∀ (j₀ : ℕ) (ξ : Vec d), ∀ (J : ℤ) (Z : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℝ),
        (∀ m ∈ Z, 0 ≤ w m ∧
          cube (latticePt (-J) m) ((j₀ : ℤ) - J) ⊆ cube 0 0) →
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦
          ∫⁻ ω, ENNReal.ofReal (∑ m ∈ Z, w m * cubeOscillation (cube (latticePt (-J) m) ((j₀ : ℤ) - J))
            ((j₀ : ℤ) - J) (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
              (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0) ^ p) ∂M.P.toMeasure)
          (comap Subtype.val (𝓝[>] 0))
          (𝓝 (∫⁻ ω, ENNReal.ofReal (∑ m ∈ Z, w m * cubeOscillation
            (cube (latticePt (-J) m) ((j₀ : ℤ) - J)) ((j₀ : ℤ) - J) (inviscidSolution 0 ξ ω) ^ p)
            ∂M.P.toMeasure)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, H⟩ := ivlim_ae_inviscidSolution d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot p hp j₀ ξ J Z w hZ ↦ ?_⟩
  obtain ⟨α, -, H'⟩ := H γ hγ hle
  set μ := M.P.toMeasure with hμ
  set l : ℤ := (j₀ : ℤ) - J with hl
  set U : (Fin d → ℤ) → Set (Vec d) := fun m ↦ cube (latticePt (-J) m) l with hU
  set fν : {v : ℝ // 0 < v} → (ℤ → ShellField d) → Vec d → ℝ := fun ν ω ↦
    TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
      (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0 with hfν
  have hdom : ∀ m, IsOpen (U m) ∧ Bornology.IsBounded (U m) ∧ (U m).Nonempty := fun m ↦ cube_isDomain _ _
  have hsub : ∀ m ∈ Z, U m ⊆ cube (0 : Vec d) 0 := fun m hm ↦ (hZ m hm).2
  have hfin : ∀ m, volume (U m) ≠ ⊤ := fun m ↦ (hdom m).2.1.measure_lt_top.ne
  have hpos : ∀ m, 0 < (volume (U m)).toReal := fun m ↦
    ENNReal.toReal_pos ((hdom m).1.measure_pos volume (hdom m).2.2).ne' (hfin m)
  have hmem : ∀ m ∈ Z, ∀ ν ω, MemLp (fν ν ω) 2 (volume.restrict (U m)) := fun m hm ν ω ↦ by
    have hℓ : Continuous fun x : Vec d ↦ vecDot ξ x := by unfold vecDot; fun_prop
    exact (exosc_memLp_of_continuous (measurableSet_cube _ _) (hdom m).2.1 hℓ).add
      ((Lp.memLp (DivergenceFormProcess.Form.ZeroTraceSobolev.toL2 (solutionZeroTrace (cube 0 0)
        (cube_isDomain 0 0) (coeffField ν.1 0 ω)
        (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0))).mono_measure
          (Measure.restrict_mono_set _ (hsub m hm)))
  set B : ℝ := ∑ m ∈ Z, w m * (((3 : ℝ) ^ (-l)) * (Real.sqrt d * vecNorm ξ)) ^ p with hB
  have hbd : ∀ (m : Fin d → ℤ), m ∈ Z → ∀ ν ω, 0 ≤ cubeOscillation (U m) l (fν ν ω) ∧
      cubeOscillation (U m) l (fν ν ω) ≤ (3 : ℝ) ^ (-l) * (Real.sqrt d * vecNorm ξ) := fun m hm ν ω ↦
    ⟨mul_nonneg (zpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _),
      exosc_osc_le (hdom m) (hsub m hm) (Filter.EventuallyEq.refl _ _)⟩
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ ENNReal.ofReal B)
    (Eventually.of_forall fun ν ↦ ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun m hm ↦
      measurable_const.mul ((exosc_measurable_oscillation (measurableSet_cube _ _) (hdom m).2.1 (hpos m)
        (hsub m hm) ξ l ν).pow_const p))) (Eventually.of_forall fun ν ↦ Eventually.of_forall fun ω ↦
    ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hbd m hm ν ω).1 (hbd m hm ν ω).2 hp) (hZ m hm).1))
    (by simp) ?_
  filter_upwards [(H' M hM hrot).1] with ω hω
  obtain ⟨hc, -, hlim⟩ := (hω 0 ξ).1
  refine (ENNReal.tendsto_ofReal ?_)
  refine tendsto_finsetSum _ fun m hm ↦ ?_
  refine (Tendsto.const_mul _ ?_)
  refine (Tendsto.rpow_const ?_ (Or.inr hp))
  exact exosc_tendsto_oscillation (measurableSet_cube _ _) (hpos m) (hfin m) (hsub m hm) l (hmem m hm · ω)
    (exosc_memLp_of_continuous (measurableSet_cube _ _) (hdom m).2.1 hc) hlim

theorem exosc_sum_limit (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 0 ≤ p → ∀ (j₀ : ℕ) (ξ : Vec d), ∀ (J : ℤ) (Z : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℝ),
        (∀ m ∈ Z, 0 ≤ w m ∧
          cube (latticePt (-J) m) ((j₀ : ℤ) - J) ⊆ Metric.ball (0 : Vec d) (1 / 4)) →
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦
          ∫⁻ ω, ENNReal.ofReal (∑ m ∈ Z, w m * cubeOscillation (cube (latticePt (-J) m) ((j₀ : ℤ) - J))
            ((j₀ : ℤ) - J) (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
              (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0) ^ p) ∂M.P.toMeasure)
          (comap Subtype.val (𝓝[>] 0))
          (𝓝 (∫⁻ ω, ENNReal.ofReal (∑ m ∈ Z, w m * cubeOscillation
            (cube (latticePt (-J) m) ((j₀ : ℤ) - J)) ((j₀ : ℤ) - J) (inviscidSolution 0 ξ ω) ^ p)
            ∂M.P.toMeasure)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, H⟩ := exosc_sum_limit_cube d hd cstar hcstar
  have hball : Metric.ball (0 : Vec d) (1 / 4) ⊆ cube 0 0 := fun x hx ↦ by
    rw [mem_cube_iff_norm_sub_lt, sub_zero, zpow_zero]
    have := mem_ball_zero_iff.1 hx
    linarith
  exact ⟨γA, hγA, fun γ hγ hle M hM hrot p hp j₀ ξ J Z w hZ ↦
    H γ hγ hle M hM hrot p hp j₀ ξ J Z w fun m hm ↦ ⟨(hZ m hm).1, (hZ m hm).2.trans hball⟩⟩

end IntermittentField
