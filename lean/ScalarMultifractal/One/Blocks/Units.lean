module

public import IntermittentField.Inviscid.Measure.Interior.Quad
public import IntermittentField.Inviscid.MeasureProps.Props.Basic
public import IntermittentField.Inviscid.Scaling.Viscosity
public import ScalarMultifractal.One.Blocks.FreshEnv
import AnomalousScaling.Fresh.Inner.Dilation
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Inviscid.Bridge.Diffusivity
import IntermittentField.Inviscid.Measure.Assembly.Polar
import IntermittentField.Inviscid.MeasureExists.Scale
import IntermittentField.Inviscid.MeasureProps.Props.Approx
import IntermittentField.Inviscid.Scaling.Coefficient
import IntermittentField.Inviscid.Uniqueness.Viscous
import AnomalousScaling.Prelim.CountGeo.Paths
import ScalarMultifractal.Dimension.Local.Setting.Objects

/-! # The units of a window, (e.one0.units) (Section 14.1, Step 2b)

For the window `W = x + □_w`, `Ψ_W(z) = x + 3^w z` and `ν' = 3^{-γw} ν`, the energy density of
`F(W, ζ, 0; 𝐚_w)` is `|W| σ̄_w(ν) (Ψ_W)_* (ζ · M^ν_W ζ)`, where `M^ν_W` is the viscous measure of the unit
cube with the viscosity `ν'` in the environment `ω^{(W)}`; and `M^ν_W → M_W = 𝓜(ω^{(W)})`. Both are
stated for the integrals of continuous functions. -/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Fresh IntermittentField SpontaneousStochasticity
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace ScalarMultifractal.One.Blocks

variable {d : ℕ}

/-- The gradient on the window, in the coordinates of the window. -/
private theorem solutionGrad_window [NeZero d] (M : ABKModel d) (x : Vec d) (w : ℤ)
    {ω : ℤ → ShellField d} (hω : envPull 1 x ω ∈ ivbridge_regEvent M) (ν : {v : ℝ // 0 < v}) (ζ : Vec d) :
    ∀ᵐ z ∂volume.restrict (cube (0 : Vec d) 0),
      ivbalGrad (ivscale_viscosity M.gamma w ν) (freshEnv M.gamma x w ω) ζ z =
        solutionGrad (cube x w) (cube_isDomain x w) (coeffField ν.1 w ω)
          (coeffField_isUniformlyElliptic ν.2 w ω (cube_isDomain x w).2.1) ζ 0 (x + (3 : ℝ) ^ w • z) := by
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hone (u : Vec d) : matVecMul (1 : Mat d) u = u := Matrix.one_mulVec u
  have hT : matTranspose (1 : Mat d) = 1 := Matrix.transpose_one
  have hr : 0 < (3 : ℝ) ^ w := by positivity
  have hV := cube_zero_eq_preimage_rotCube h1 x w
  have hUc := isOpenBoundedConvexDomain_rotCube h1 x w
  rw [compare_rotCube_one] at hV hUc
  have hC := cube_isDomain (0 : Vec d) w
  have ha := coeffField_isUniformlyElliptic ν.2 w ω (cube_isDomain x w).2.1
  have hb := coeffField_isUniformlyElliptic ν.2 w (envPull 1 x ω) hC.2.1
  have hzero : ∀ᵐ y ∂volume.restrict (cube (0 : Vec d) w), (0 : VectorL2 (cube (0 : Vec d) w)) y =
      rigidPullVec 1 x (0 : VectorL2 (cube x w)) y := by
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict (cube (0 : Vec d) w)),
      (measurePreserving_cubeMotion h1 x hV).quasiMeasurePreserving.ae
        (Lp.coeFn_zero (Vec d) 2 (volume.restrict (cube x w)))] with y h2 h3
    rw [h2, rigidPullVec, h3]
    exact (Matrix.mulVec_zero (matTranspose (1 : Mat d))).symm
  have hcube : cube (0 : Vec d) w = (3 : ℝ) ^ w • cube 0 0 := by
    simpa using zero_cube_dilation (d := d) 0 w
  have hcoeff := rigidPull_coeffField h1 x ν.1 w ω
  have h2 : ∀ᵐ y ∂volume.restrict (cube (0 : Vec d) w),
      solutionGrad (cube 0 w) hC (coeffField ν.1 w (envPull 1 x ω)) hb ζ 0 y =
        solutionGrad (cube x w) (cube_isDomain x w) (coeffField ν.1 w ω) ha ζ 0 (y + x) := by
    have key (a : CoeffField d) (hab : rigidPull 1 x (coeffField ν.1 w ω) = a)
        (ha' : IsUniformlyElliptic (cube (0 : Vec d) w) a) : ∀ᵐ y ∂volume.restrict (cube (0 : Vec d) w),
          solutionGrad (cube 0 w) hC a ha' ζ 0 y =
            solutionGrad (cube x w) (cube_isDomain x w) (coeffField ν.1 w ω) ha ζ 0 (y + x) := by
      subst hab
      simpa only [hT, hone] using (solution_rigidPull h1 x hUc (isOpenBoundedConvexDomain_cube_zero w)
        hV (cube_isDomain x w) hC ha ha' ζ 0 0 hzero).2
    exact key _ hcoeff hb
  have h3 := inner_solutionGrad_dilation hr hcube (isOpenBoundedConvexDomain_cube_zero 0)
    (isOpenBoundedConvexDomain_cube_zero w) (cube_isDomain 0 0) hC hb
    (coeffField_isUniformlyElliptic (ivscale_viscosity M.gamma w ν).2 0 (freshEnv M.gamma x w ω)
      (cube_isDomain 0 0).2.1) (fun y ↦ by
        have h := ivscale_coeffField M M.shellPrefix.gamma_pos hω 0 w ν y
        rwa [zero_add] at h) ζ
  rw [ae_restrict_iff' hC.1.measurableSet] at h2
  have h4 := (Measure.quasiMeasurePreserving_smul (volume : Measure (Vec d)) hr.ne').ae h2
  filter_upwards [h3, ae_restrict_of_ae h4, ae_restrict_mem (cube_isDomain (0 : Vec d) 0).1.measurableSet]
    with z h5 h6 hz
  rw [add_comm x]
  exact h5.trans (h6 (hcube ▸ Set.smul_mem_smul_set hz))

/-- **(e.one0.units).** -/
theorem ae_window_units {γ cstar : ℝ} (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hrot : IsRotationInvariant M) (x : Vec d) (w : ℤ) :
    haveI := neZero_of_model M
    ∀ᵐ ω ∂M.P.toMeasure, ∀ (ν : {v : ℝ // 0 < v}) (χ : Vec d → ℝ), Continuous χ → ∀ ζ : Vec d,
      ν.1 * ∫ y in cube x w, χ ((3 : ℝ) ^ (-w) • (y - x)) * vecNormSq
          (solutionGrad (cube x w) (cube_isDomain x w) (coeffField ν.1 w ω)
            (coeffField_isUniformlyElliptic ν.2 w ω (cube_isDomain x w).2.1) ζ 0 y) =
        sigmaBar { M with nu := ν.1, nu_pos := ν.2 } w * (volume (cube x w)).toReal *
          vecDot ζ (matVecMul (ivmeasC_A M (ivscale_viscosity γ w ν) (freshEnv γ x w ω) χ) ζ) := by
  have := neZero_of_model M
  obtain ⟨hregm, hreg1, -⟩ := ivbridge_regEvent_properties M hM hc
  have hreg : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ ivbridge_regEvent M := by
    rw [ae_iff]; exact (prob_compl_eq_zero_iff hregm).2 hreg1
  obtain rfl : M.gamma = γ := hM.1
  filter_upwards [(MeasurePreserving.mk (measurable_envPull 1 x)
    (map_envPull M hrot (one_mem _) x)).quasiMeasurePreserving.ae hreg] with ω hω ν χ hχ ζ
  have hr : 0 < (3 : ℝ) ^ w := by positivity
  have hcube : cube (0 : Vec d) w = (3 : ℝ) ^ w • cube 0 0 := by
    simpa using zero_cube_dilation (d := d) 0 w
  have hpre : (fun y ↦ x + y) ⁻¹' cube x w = cube 0 w := by
    ext y
    simp only [Set.mem_preimage, mem_cube_iff_norm_sub_lt, add_sub_cancel_left, sub_zero]
  have hratio := ivscale_molecularRatio M hM hc 0 w ν
  rw [zero_add] at hratio
  have hσ := (Annealed.sigmaBar { M with nu := ν.1, nu_pos := ν.2 } w).2
  rw [ivmeasC_quad M _ _ hχ, ivmeasB_integral_q, ← ivmeasA_cube_zero, TwoLevel.chain_volume_cube]
  set G := solutionGrad (cube x w) (cube_isDomain x w) (coeffField ν.1 w ω)
    (coeffField_isUniformlyElliptic ν.2 w ω (cube_isDomain x w).2.1) ζ 0
  have hchange : ∫ y in cube x w, χ ((3 : ℝ) ^ (-w) • (y - x)) * vecNormSq (G y) =
      ((3 : ℝ) ^ w) ^ d * ∫ z in cube (0 : Vec d) 0, χ z * vecNormSq (G (x + (3 : ℝ) ^ w • z)) := by
    have h1 := (measurePreserving_add_left (volume : Measure (Vec d)) x).setIntegral_preimage_emb
      (measurableEmbedding_addLeft x) (fun y ↦ χ ((3 : ℝ) ^ (-w) • (y - x)) * vecNormSq (G y)) (cube x w)
    rw [← h1, hpre, hcube]
    have h2 := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Vec d))
      (fun y ↦ χ ((3 : ℝ) ^ (-w) • (x + y - x)) * vecNormSq (G (x + y))) (cube 0 0) hr
    rw [Module.finrank_pi, Fintype.card_fin, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (by positivity)] at h2
    rw [← h2]
    refine congrArg _ (integral_congr_ae (.of_forall fun z ↦ ?_))
    simp only [add_sub_cancel_left, smul_smul, ← zpow_add₀ (three_ne_zero (α := ℝ)), neg_add_cancel,
      zpow_zero, one_smul]
  have hint : ∫ z in cube (0 : Vec d) 0, ivmeasB_f M (ivscale_viscosity M.gamma w ν)
      (freshEnv M.gamma x w ω) ζ z * χ z = ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } w *
        ∫ z in cube (0 : Vec d) 0, χ z * vecNormSq (G (x + (3 : ℝ) ^ w • z)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((solutionGrad_window M x w hω ν ζ).mono fun z hz ↦ ?_)
    change _ / _ * vecNormSq _ * _ = _
    rw [hz, ← hratio]
    ring
  have key {σ : ℝ} (hσ : 0 < σ) (a b n : ℝ) : n * (a * b) = σ * a * (n / σ * b) := by field_simp
  rw [hchange, hint]
  exact key hσ _ _ _

/-- The error of the viscous integrals of one function is measurable. -/
theorem measurable_viscous_error [NeZero d] (M : ABKModel d)
    {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)} (hμ : IsEnergyMeasure M 0 μ)
    (ν : {v : ℝ // 0 < v}) {χ : Vec d → ℝ} (hχ : Continuous χ) :
    Measurable fun ω ↦ ENNReal.ofReal (ivprop_S (ivmeasC_A M ν ω χ - ∫ᵛ z, χ z ∂•μ ω)) := by
  refine Measurable.ennreal_ofReal (Finset.measurable_sum _ fun a _ ↦
    Finset.measurable_sum _ fun b _ ↦ Measurable.abs (Measurable.sub ?_
      ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp (ivprop_measurable_Z M hμ hχ)))))
  simp only [ivmeasC_A_apply]
  exact (ivuniq_measurable_energyIntegral ν.2 0 hχ a b).const_mul _

/-- **`M^ν_W → M_W`** as `ν ↓ 0`, in `L^p` against continuous functions. The sum `ivprop_S` of the absolute values
of the entries bounds the operator norm. -/
theorem tendsto_window_measure [NeZero d] {γ cstar : ℝ} (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hrot : IsRotationInvariant M)
    {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)} (hμ : IsEnergyMeasure M 0 μ)
    (x : Vec d) (w : ℤ) {χ : Vec d → ℝ} (hχ : Continuous χ) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ENNReal.ofReal (ivprop_S
        (ivmeasC_A M (ivscale_viscosity γ w ν) (freshEnv γ x w ω) χ -
          ∫ᵛ z, χ z ∂•μ (freshEnv γ x w ω))) ^ p ∂M.P.toMeasure)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 0) :=
  ((ivprop_conv M hμ hχ hp).comp (ivlim_tendsto_viscosity γ w)).congr fun ν ↦
    ((measurePreserving_freshEnv M hM hc hrot x w).lintegral_comp
      ((measurable_viscous_error M hμ (ivscale_viscosity γ w ν) hχ).pow_const p)).symm

end ScalarMultifractal.One.Blocks
