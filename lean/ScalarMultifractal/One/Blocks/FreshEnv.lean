module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import AnomalousScaling.Prelim.Pullback.Environment
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import SpontaneousStochasticity.Shell.Actions
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Inviscid.Bridge.Diffusivity
import IntermittentField.Exponents.Dimension.Cells
import ScalarMultifractal.One.Blocks.Local

/-! # The environment of a window (Section 14.1, Step 2b)

Source: `sections/14b-one.tex:56-60`. For the window `W = x + □_w` the environment `ω^{(W)}` is the
translate of `ω` by `x` read at the scale `w`. It has the law of `ω`, and `M_W = 𝓜(ω^{(W)})` is
`𝓕_{≤w}(W̄)`-measurable. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal

namespace ScalarMultifractal.One.Blocks

variable {d : ℕ}

/-- `ω^{(W)}` for the window `W = x + □_w`. -/
@[expose] noncomputable def freshEnv (γ : ℝ) (x : Vec d) (w : ℤ) (ω : ℤ → ShellField d) :
    ℤ → ShellField d :=
  Shell.dilate γ w (envPull 1 x ω)

theorem freshEnv_apply (γ : ℝ) (x : Vec d) (w : ℤ) (ω : ℤ → ShellField d) (k : ℤ) (y : Vec d) :
    freshEnv γ x w ω k y = (3 : ℝ) ^ (-γ * (w : ℝ)) • ω (k + w) (x + (3 : ℝ) ^ w • y) := by
  rw [freshEnv, Shell.dilate_apply]
  refine congrArg _ ?_
  change shellPull 1 x (ω (k + w)) _ = _
  rw [shellPull_apply, add_comm x]
  change matTranspose (1 : Mat d) * ω (k + w) (matVecMul 1 _) * 1 = _
  rw [show matVecMul (1 : Mat d) ((3 : ℝ) ^ w • y + x) = _ from Matrix.one_mulVec _, Matrix.mul_one,
    show matTranspose (1 : Mat d) = 1 from Matrix.transpose_one, Matrix.one_mul]

theorem measurable_freshEnv (γ : ℝ) (x : Vec d) (w : ℤ) : Measurable (freshEnv (d := d) γ x w) :=
  (Shell.measurable_dilate γ w).comp (measurable_envPull 1 x)

/-- `ω^{(W)}` has the law of `ω`. -/
theorem measurePreserving_freshEnv {γ cstar : ℝ} (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hrot : IsRotationInvariant M) (x : Vec d) (w : ℤ) :
    MeasurePreserving (freshEnv γ x w) M.P.toMeasure M.P.toMeasure :=
  (Shell.measurePreserving_dilate (ivbridge_shellLaw M hM hc) w).comp
    ⟨measurable_envPull 1 x, map_envPull M hrot (one_mem _) x⟩

/-- `ω^{(W)}` in the shells `k ≤ 0` on `D̄` reads `ω` in the shells `k ≤ w` on `W̄`. -/
theorem measurable_freshEnv_sigmaLE {γ cstar : ℝ} (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hrot : IsRotationInvariant M) (x : Vec d) (w : ℤ) :
    Measurable[sigmaLE M w (closure (cube x w)), sigmaLE M 0 (closure (cube 0 0))]
      (freshEnv γ x w) := by
  refine measurable_iff_comap_le.2 ?_
  rw [sigmaLE, completion, MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup]
  refine sup_le ?_ ?_
  · simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    refine iSup₂_le fun k hk ↦ iSup₂_le fun y hy ↦ ?_
    have hy' : x + (3 : ℝ) ^ w • y ∈ closure (cube x w) := by
      have h3 : (0 : ℝ) < 3 ^ w := by positivity
      rw [Dimension.closure_cube_eq, mem_closedBall_iff_norm] at hy ⊢
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h3.le]
      rw [sub_zero, zpow_zero] at hy
      linarith only [mul_le_mul_of_nonneg_left hy h3.le]
    have he : (fun ω : ℤ → ShellField d ↦ ω k y) ∘ freshEnv γ x w =
        (fun A : Mat d ↦ (3 : ℝ) ^ (-γ * (w : ℝ)) • A) ∘ fun ω ↦ ω (k + w) (x + (3 : ℝ) ^ w • y) :=
      funext fun ω ↦ freshEnv_apply γ x w ω k y
    rw [he, ← MeasurableSpace.comap_comp]
    refine le_trans (MeasurableSpace.comap_mono ?_) (le_sup_of_le_left
      (le_iSup₂_of_le (k + w) (by lia) (le_iSup₂_of_le _ hy' le_rfl)))
    exact (measurable_const_smul ((3 : ℝ) ^ (-γ * (w : ℝ))) : Measurable fun A : Fin d → Fin d → ℝ ↦ _).comap_le
  · rw [MeasurableSpace.comap_generateFrom]
    refine le_sup_of_le_right (MeasurableSpace.generateFrom_mono ?_)
    rintro _ ⟨s, hs, rfl⟩
    exact (measurePreserving_freshEnv M hM hc hrot x w).quasiMeasurePreserving.preimage_null hs

/-- **`M_W(E)` is `𝓕_{≤w}(W̄)`-measurable.** -/
theorem measurable_freshMeasure {γ cstar : ℝ} (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hrot : IsRotationInvariant M)
    {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)} (hμ : IsEnergyMeasure M 0 μ)
    (x : Vec d) (w : ℤ) {E : Set (Vec d)} (hE : MeasurableSet E) :
    Measurable[sigmaLE M w (closure (cube x w))] fun ω ↦ μ (freshEnv γ x w ω) E :=
  (measurable_sigmaLE_energyMeasure M hμ hE).comp (measurable_freshEnv_sigmaLE M hM hc hrot x w)

end ScalarMultifractal.One.Blocks
