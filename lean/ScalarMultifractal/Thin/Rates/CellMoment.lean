module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import ScalarMultifractal.Frozen.Defs.energyCellMass
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.Root.ExpA.Far
import AnomalousScaling.TwoLevel.A2.ChildPointwise
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.ShellBand
import IntermittentField.Equipartition.EnergyMean
import IntermittentField.Equipartition.Measurable
import IntermittentField.Exponents.Oscillation.Limit.Main
import IntermittentField.Exponents.Projections.Coefficients
import IntermittentField.Exponents.Second.Det
import IntermittentField.Frozen.cubeError_moment_le
import IntermittentField.Inviscid.Limit.Dict
import ScalarMultifractal.Pressure.Energy.Compare

/-! # The gradient and the oscillation of one cell against its energy (Theorem 3.14, Step 2)

Source: `sections/09-thin.tex`, proof of Theorem 3.14, Step 2. With the exponents `1 + ς` and `(1 + ς)/ς` in Hölder's
inequality, `𝔼 |𝔹_Q ξ|^{2q} ≤ C 3^{γNq} (𝔼 (μ_ξ(Q)/|Q|)^{q(1+ς)})^{1/(1+ς)}` for the cells of scale `-N`, and the same
bound holds for the normalized oscillation on `9Q`. The constant does not depend on `γ` and `N`: the moments of the
errors are bounded uniformly in small `γ`. -/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Pressure.Energy
open scoped ENNReal

namespace ScalarMultifractal.Thin.Rates

variable {d : ℕ}

/-- The moments of the errors are bounded uniformly in small `γ`. -/
private theorem exists_error_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) {r : ℝ}
    (hr : 1 ≤ r) :
    ∃ (B : ℝ≥0∞) (γ₀ : ℝ), B ≠ ⊤ ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ (x : Vec d) (l : ℤ), l ≤ 0 →
      AEMeasurable (fun ω ↦ ENNReal.ofReal (1 + cubeError M 0 x l (1 / 32) ω)) M.P.toMeasure ∧
      ∫⁻ ω, ENNReal.ofReal (1 + cubeError M 0 x l (1 / 32) ω) ^ r ∂M.P.toMeasure ≤ B := by
  obtain ⟨C, c, γ₀, hC, hc0, hγ₀, H⟩ := cubeError_moment_le d hd cstar hc (5 / 6) (by norm_num)
  have hr0 : 0 < r := one_pos.trans_le hr
  refine ⟨2 ^ (r - 1) * (1 + ENNReal.ofReal (C * Real.sqrt c) ^ r), min γ₀ (c / r), ?_, by positivity,
    fun γ hγ hle M hM hR x l hl ↦ ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofReal_ne_top⟩)
  have h1 : r * γ ≤ c := by
    have := hle.trans (min_le_right _ _)
    rw [le_div_iff₀ hr0] at this
    linarith only [this]
  have h2 := (H γ hγ (hle.trans (min_le_left _ _)) M hM hR 0 x l hl r hr (by
    rwa [le_div_iff₀ hγ])).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) (zero_le_one.trans hC)))
  have hm := (aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2)).aemeasurable
  have := neZero_of_model M
  have he (ω : ℤ → ShellField d) : 0 ≤ cubeError M 0 x l (1 / 32) ω := homogErrorS_nonneg (by norm_num) _ _ _ _ _
  refine ⟨(hm.const_add 1).ennreal_ofReal, ?_⟩
  have h3 : ∫⁻ ω, ENNReal.ofReal (cubeError M 0 x l (1 / 32) ω) ^ r ∂M.P.toMeasure ≤
      ENNReal.ofReal (C * Real.sqrt c) ^ r := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hr0) ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
      ENNReal.toReal_ofReal hr0.le] at h2
    have h4 := ENNReal.rpow_le_rpow h2 hr0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one] at h4
    refine le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_)) h4
    rw [Real.enorm_of_nonneg (he ω)]
  calc _ ≤ ∫⁻ ω, 2 ^ (r - 1) * (1 + ENNReal.ofReal (cubeError M 0 x l (1 / 32) ω) ^ r) ∂M.P.toMeasure := by
        refine lintegral_mono fun ω ↦ ?_
        rw [ENNReal.ofReal_add zero_le_one (he ω), ENNReal.ofReal_one]
        exact (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hr).trans_eq (by rw [ENNReal.one_rpow])
    _ = 2 ^ (r - 1) * (1 + ∫⁻ ω, ENNReal.ofReal (cubeError M 0 x l (1 / 32) ω) ^ r ∂M.P.toMeasure) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top),
          lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ _ := by gcongr

/-- Hölder's inequality for a random variable bounded by `K Z² y`. -/
private theorem lintegral_rpow_holder {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Z y : Ω → ℝ≥0∞}
    (hZ : AEMeasurable Z P) (hy : AEMeasurable y P) {K : ℝ≥0∞} (hK : K ≠ ⊤) (h : ∀ ω, X ω ≤ K * (Z ω ^ (2 : ℝ) * y ω))
    {q ς : ℝ} (hq : 0 < q) (hς : 0 < ς) :
    ∫⁻ ω, X ω ^ q ∂P ≤ K ^ q * ((∫⁻ ω, Z ω ^ (2 * q * ((1 + ς) / ς)) ∂P) ^ (ς / (1 + ς)) *
      (∫⁻ ω, y ω ^ (q * (1 + ς)) ∂P) ^ (1 / (1 + ς))) := by
  have h1 : ((1 + ς) / ς).HolderConjugate (1 + ς) := by
    refine Real.holderConjugate_iff.2 ⟨by rw [lt_div_iff₀ hς]; linarith, ?_⟩
    field_simp
    ring
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq P h1 (hZ.pow_const (2 * q)) (hy.pow_const q)
  simp only [← ENNReal.rpow_mul, Pi.mul_apply, one_div_div] at h2
  refine le_trans ?_ (mul_le_mul' le_rfl h2)
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le hK)]
  refine lintegral_mono fun ω ↦ (ENNReal.rpow_le_rpow (h ω) hq.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul]

/-- **The two pathwise bounds** at positive viscosity, with `Z = 1 + e(c + □_i; 0)`. -/
private theorem exists_pathwise (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (ξ c : Vec d) (i : ℤ), i ≤ 0 →
      cube c i ⊆ cube 0 0 →
      let Y := vecDot ξ (matVecMul (energyTensor M 0 (cube c i) ω) ξ)
      sigmaBar M i * vecNormSq (matVecMul (cubeMatrix M.nu_pos 0 0 (cube c i) ω) ξ) ≤
        C * (1 + cubeError M 0 c i (1 / 32) ω) ^ 2 * (sigmaBar M 0 * Y) ∧
      sigmaBar M i * cubeOscillation (cube c i) i (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0)
        (coeffField M.nu 0 ω) (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0) ^ 2 ≤
        C * (1 + cubeError M 0 c i (1 / 32) ω) ^ 2 * (sigmaBar M 0 * Y) := by
  obtain ⟨C, hC, H⟩ := exproj_osc (d := d)
  rw [show rotCube (1 : Mat d) = cube from funext₂ compare_rotCube_one] at H
  refine ⟨C + 2, by positivity, ?_⟩
  intro M ω ξ c i hi hQ Y
  have hσ0 : 0 < sigmaBar M 0 := (Annealed.sigmaBar M 0).2
  have hY : 0 ≤ Y := equi_energy_nonneg M 0 i c ξ hQ ω
  have hH : exjH ω c i = Root.rootCutoffShift M.nu 1 c i 0 ω := by
    rw [Root.rootCutoffShift, ite_eq_left hi, exjH]
    congr 1
    funext z
    rw [TwoLevel.coeffField_eq_add_shellBand M.nu ω i 0 z, add_sub_cancel_left]
  have hZ : 1 + homogErrorS (1 / 32) 1 c i (fun y ↦ coeffField M.nu 0 ω y - exjH ω c i) (sigmaBar M i) ≤
      1 + cubeError M 0 c i (1 / 32) ω := by rw [hH]; rfl
  have h0 : 0 ≤ (1 + cubeError M 0 c i (1 / 32) ω) ^ 2 * (sigmaBar M 0 * Y) := by positivity
  constructor
  · refine (extwo_mean_det M ω ξ hQ hZ).trans ?_
    linarith only [mul_nonneg hC.le h0]
  · have hr := extwo_restrict M ω ξ hQ
    rw [compare_rotCube_one] at hr
    obtain ⟨u, hu, hgr, hfun⟩ := hr
    have h := H c i (coeffField M.nu 0 ω) (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain c i).2.1)
      M.nu M.nu_pos (.of_forall fun p ↦ FirstOrder.osa_symmPart_coeffField M.nu 0 ω p) _ (exjH_skew ω c i)
      (sigmaBar M i) _ (Annealed.sigmaBar M i).2 hZ u hu
    rw [TwoLevel.twoLevel_cubeOscillation_congr i hfun, ← (extwo_cell_data M ω ξ hQ hgr).2] at h
    refine h.trans ?_
    linarith only [h0]

/-- **One cell at zero viscosity.** -/
theorem exists_cell_upper (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) {q ς : ℝ}
    (hq : 0 < q) (hς : 0 < ς) (hr : 1 ≤ 2 * q * ((1 + ς) / ς)) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ (C : ℝ≥0∞) (γ₀ : ℝ), C ≠ ⊤ ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (ξ : {ξ : Vec d // vecNorm ξ = 1}) (N : ℕ), 2 ≤ N → ∀ y : Fin d → ℤ,
      cube (latticePt (-(N : ℤ)) y) (2 - (N : ℤ)) ⊆ cube 0 0 →
      ∫⁻ ω, ENNReal.ofReal (vecNormSq (matVecMul (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ξ.1)) ^ q
          ∂M.P.toMeasure ≤ C * ENNReal.ofReal ((3 : ℝ) ^ (γ * N * q)) *
        (∫⁻ ω, (energyCellMass (some ξ) (μ ω) (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) /
          volume (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))) ^ (q * (1 + ς)) ∂M.P.toMeasure) ^ (1 / (1 + ς)) ∧
      ∫⁻ ω, ENNReal.ofReal (cubeOscillation (cube (latticePt (-(N : ℤ)) y) (2 - (N : ℤ))) (2 - (N : ℤ))
          (inviscidSolution 0 ξ.1 ω)) ^ (2 * q) ∂M.P.toMeasure ≤ C * ENNReal.ofReal ((3 : ℝ) ^ (γ * N * q)) *
        (∫⁻ ω, (energyCellMass (some ξ) (μ ω) (cube (latticePt (-(N : ℤ)) y) (2 - (N : ℤ))) /
          volume (cube (latticePt (-(N : ℤ)) y) (2 - (N : ℤ)))) ^ (q * (1 + ς)) ∂M.P.toMeasure) ^ (1 / (1 + ς)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C₀, hC₀, HP⟩ := exists_pathwise d
  obtain ⟨B, γ₁, hB, hγ₁, HB⟩ := exists_error_moment d hd cstar hc hr
  obtain ⟨_, _, hdiff⟩ := Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨γ₂, hγ₂, hdiff⟩ := hdiff cstar hc.1
  obtain ⟨γ₃, hγ₃, HE⟩ := exists_energy_moment_compare d hd cstar hc
  obtain ⟨γ₄, hγ₄, HG⟩ := exists_gradient_moment_compare d hd cstar hc
  obtain ⟨γ₅, hγ₅, HO⟩ := exosc_sum_limit_cube d hd cstar hc.1
  have hς1 : 0 < 1 + ς := by positivity
  have hQ0 : 0 < q * (1 + ς) := by positivity
  set θ : ℝ := 1 / (1 + ς) with hθ
  have hθ0 : 0 < θ := by positivity
  set A : ℝ≥0∞ := ENNReal.ofReal (2 * C₀) ^ q * B ^ (ς / (1 + ς)) with hA
  have hA1 : A ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hB)
  have h2top (s : ℝ) (hs : 0 ≤ s) : (2 : ℝ≥0∞) ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs ENNReal.ofNat_ne_top
  refine ⟨2 ^ (2 * q) * (A * (2 ^ (q * (1 + ς))) ^ θ), min (min γ₁ γ₂) (min γ₃ (min γ₄ γ₅)),
    ENNReal.mul_ne_top (h2top _ (by positivity)) (ENNReal.mul_ne_top hA1
      (ENNReal.rpow_ne_top_of_nonneg hθ0.le (h2top _ hQ0.le))), by
      have := hγ₂.1
      positivity, ?_⟩
  intro γ hγ hle M hM hR μ hμ ξ N hN y hy9
  have g1 : γ ≤ γ₁ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have g2 : γ ≤ γ₂ := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have g3 : γ ≤ γ₃ := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have g4 : γ ≤ γ₄ := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have g5 : γ ≤ γ₅ := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hy1 : cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ⊆ cube 0 0 :=
    (TwoLevel.chainA_cube_subset _ (by omega)).trans hy9
  set c := latticePt (-(N : ℤ)) y with hcdef
  set T : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (γ * N * q)) with hT
  -- one cube at positive viscosity
  have key (ν : {v : ℝ // 0 < v}) (i : ℤ) (hiN : -(N : ℤ) ≤ i) (hi : i ≤ 0) (hsub : cube c i ⊆ cube 0 0)
      {X : (ℤ → ShellField d) → ℝ}
      (hX : ∀ ω, sigmaBar { M with nu := ν.1, nu_pos := ν.2 } i * X ω ≤
        C₀ * (1 + cubeError { M with nu := ν.1, nu_pos := ν.2 } 0 c i (1 / 32) ω) ^ 2 *
          (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 * vecDot ξ.1 (matVecMul
            (energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0 (cube c i) ω) ξ.1))) :
      ∫⁻ ω, ENNReal.ofReal (X ω) ^ q ∂M.P.toMeasure ≤ A * T * (∫⁻ ω, ENNReal.ofReal (vecDot ξ.1 (matVecMul
        (energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0 (cube c i) ω) ξ.1) ^ (q * (1 + ς))) ∂M.P.toMeasure) ^ θ := by
    set M' : ABKModel d := { M with nu := ν.1, nu_pos := ν.2 } with hM'
    have hM1 : IsShellModel M' γ cstar := hM
    have hR1 : IsRotationInvariant M' := hR
    obtain ⟨hZm, hZ⟩ := HB γ hγ g1 M' hM1 hR1 c i hi
    have hσ0 : 0 < sigmaBar M' 0 := (Annealed.sigmaBar M' 0).2
    have hσ : 0 < sigmaBar M' i := (Annealed.sigmaBar M' i).2
    have hY (ω : ℤ → ShellField d) : 0 ≤ vecDot ξ.1 (matVecMul (energyTensor M' 0 (cube c i) ω) ξ.1) :=
      equi_energy_nonneg M' 0 i c ξ.1 hsub ω
    have he (ω : ℤ → ShellField d) : 0 ≤ cubeError M' 0 c i (1 / 32) ω :=
      homogErrorS_nonneg (by norm_num) _ _ _ _ _
    have hratio : sigmaBar M' 0 ≤ 2 * (3 : ℝ) ^ (γ * N) * sigmaBar M' i := by
      refine ((hdiff γ M' hM1).2 g2 i 0 hi).2.1.trans (mul_le_mul_of_nonneg_right ?_ hσ.le)
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left ?_ hγ.le)) zero_le_two
      have : (-(N : ℝ)) ≤ (i : ℝ) := by exact_mod_cast hiN
      push_cast
      linarith only [this]
    have hpt (ω : ℤ → ShellField d) : ENNReal.ofReal (X ω) ≤ ENNReal.ofReal (2 * C₀ * (3 : ℝ) ^ (γ * N)) *
        (ENNReal.ofReal (1 + cubeError M' 0 c i (1 / 32) ω) ^ (2 : ℝ) *
          ENNReal.ofReal (vecDot ξ.1 (matVecMul (energyTensor M' 0 (cube c i) ω) ξ.1))) := by
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by linarith only [he ω]), ← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left ((hX ω).trans ?_) hσ)
      have h1 := mul_le_mul_of_nonneg_right hratio
        (mul_nonneg (mul_nonneg hC₀.le (sq_nonneg (1 + cubeError M' 0 c i (1 / 32) ω))) (hY ω))
      linarith only [h1]
    have h1 := lintegral_rpow_holder (P := M.P.toMeasure) hZm
      (equi_measurable_energyTensor M' 0 i c ξ.1 hsub).ennreal_ofReal.aemeasurable ENNReal.ofReal_ne_top hpt hq hς
    refine h1.trans ?_
    have h2 : ENNReal.ofReal (2 * C₀ * (3 : ℝ) ^ (γ * N)) ^ q = ENNReal.ofReal (2 * C₀) ^ q * T := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hq.le, hT,
        ENNReal.ofReal_rpow_of_nonneg (x := (3 : ℝ) ^ (γ * N)) (by positivity) hq.le, ← Real.rpow_mul (by norm_num)]
    have h3 : ∫⁻ ω, ENNReal.ofReal (vecDot ξ.1 (matVecMul (energyTensor M' 0 (cube c i) ω) ξ.1)) ^ (q * (1 + ς))
        ∂M.P.toMeasure = ∫⁻ ω, ENNReal.ofReal (vecDot ξ.1 (matVecMul
          (energyTensor M' 0 (cube c i) ω) ξ.1) ^ (q * (1 + ς))) ∂M.P.toMeasure :=
      lintegral_congr fun ω ↦ ENNReal.ofReal_rpow_of_nonneg (hY ω) hQ0.le
    rw [h2, h3]
    calc _ ≤ ENNReal.ofReal (2 * C₀) ^ q * T * (B ^ (ς / (1 + ς)) * (∫⁻ ω, ENNReal.ofReal (vecDot ξ.1 (matVecMul
          (energyTensor M' 0 (cube c i) ω) ξ.1) ^ (q * (1 + ς))) ∂M.P.toMeasure) ^ θ) := by
          gcongr
      _ = _ := by rw [hA]; ring
  have hAT : A * T ≠ ⊤ := ENNReal.mul_ne_top hA1 ENNReal.ofReal_ne_top
  -- the energies at zero viscosity
  have pass {i : ℤ} (hsub : cube c i ⊆ cube 0 0) {F G e' : {v : ℝ // 0 < v} → ℝ≥0∞} {x : ℝ≥0∞}
      (hF : ∀ ν, F ν ≤ A * T * (∫⁻ ω, ENNReal.ofReal (vecDot ξ.1 (matVecMul
        (energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0 (cube c i) ω) ξ.1) ^ (q * (1 + ς))) ∂M.P.toMeasure) ^ θ)
      (hG : Tendsto G (comap Subtype.val (𝓝[>] 0)) (𝓝 x)) (he' : Tendsto e' (comap Subtype.val (𝓝[>] 0)) (𝓝 0))
      (hGF : ∀ ν, G ν ≤ F ν + e' ν) :
      x ≤ A * T * (2 ^ (q * (1 + ς)) * ∫⁻ ω, (energyCellMass (some ξ) (μ ω) (cube c i) /
        volume (cube c i)) ^ (q * (1 + ς)) ∂M.P.toMeasure) ^ θ := by
    obtain ⟨e, he, He⟩ := HE γ hγ g3 M hM hR μ hμ ξ c i hsub (q * (1 + ς)) hQ0
    have : (comap Subtype.val (𝓝[>] (0 : ℝ)) : Filter {v : ℝ // 0 < v}).NeBot := ivlim_neBot
    have h1 := he.const_add (∫⁻ ω, (energyCellMass (some ξ) (μ ω) (cube c i) /
      volume (cube c i)) ^ (q * (1 + ς)) ∂M.P.toMeasure)
    rw [add_zero] at h1
    have h2 := (ENNReal.Tendsto.const_mul (a := A * T) ((ENNReal.Tendsto.const_mul (a := 2 ^ (q * (1 + ς))) h1
      (Or.inr (h2top _ hQ0.le))).ennrpow_const θ) (Or.inr hAT)).add he'
    rw [add_zero] at h2
    refine le_of_tendsto_of_tendsto' hG h2 fun ν ↦ (hGF ν).trans (add_le_add ((hF ν).trans ?_) le_rfl)
    gcongr
    exact (He ν).2
  have hfin (b : ℝ≥0∞) : 2 ^ (2 * q) * (A * T * (2 ^ (q * (1 + ς)) * b) ^ θ) =
      2 ^ (2 * q) * (A * (2 ^ (q * (1 + ς))) ^ θ) * T * b ^ θ := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0.le]
    ring
  have hone : (1 : ℝ≥0∞) ≤ 2 ^ (2 * q) := ENNReal.one_le_rpow (one_le_two) (by positivity)
  constructor
  · -- the gradient
    obtain ⟨e, he, He⟩ := HG γ hγ g4 M hM hR ξ.1 ξ.2 (-(N : ℤ)) y hy1 (2 * q) (by positivity)
    have hsq (B' : Mat d) : ENNReal.ofReal (vecNormSq (matVecMul B' ξ.1)) ^ q =
        ENNReal.ofReal (vecNorm (matVecMul B' ξ.1) ^ (2 * q)) := by
      rw [← vecNorm_sq_eq_vecNormSq, ← Real.rpow_natCast, ENNReal.ofReal_rpow_of_nonneg
        (Real.rpow_nonneg (vecNorm_nonneg _) _) hq.le, ← Real.rpow_mul (vecNorm_nonneg _)]
      norm_num
    simp only [hsq]
    rw [← hfin]
    have h1 : (∫⁻ ω, ENNReal.ofReal (vecNorm (matVecMul (inviscidCellMatrix 0 c (-(N : ℤ)) ω) ξ.1) ^ (2 * q))
        ∂M.P.toMeasure) / (2 : ℝ≥0∞) ^ (2 * q) ≤ A * T * (2 ^ (q * (1 + ς)) * ∫⁻ ω, (energyCellMass (some ξ) (μ ω)
          (cube c (-(N : ℤ))) / volume (cube c (-(N : ℤ)))) ^ (q * (1 + ς)) ∂M.P.toMeasure) ^ θ := by
      refine pass hy1 (F := fun ν ↦ ∫⁻ ω, ENNReal.ofReal (vecNorm (matVecMul (cubeMatrix ν.2 0 0
        (cube c (-(N : ℤ))) ω) ξ.1) ^ (2 * q)) ∂M.P.toMeasure) (fun ν ↦ ?_) tendsto_const_nhds he fun ν ↦ ?_
      · simp only [← hsq]
        exact key ν _ le_rfl (by omega) hy1 fun ω ↦ (HP { M with nu := ν.1, nu_pos := ν.2 } ω ξ.1 c _ (by omega) hy1).1
      · exact ENNReal.div_le_of_le_mul' (He ν)
    rwa [ENNReal.div_le_iff_le_mul (Or.inl (one_pos.trans_le hone).ne') (Or.inl (h2top _ (by positivity))),
      mul_comm (A * T * _)] at h1
  · -- the oscillation
    have hi : -(N : ℤ) ≤ 2 - (N : ℤ) := by omega
    have hosc (Q : Set (Vec d)) (i : ℤ) (u : Vec d → ℝ) : 0 ≤ cubeOscillation Q i u :=
      mul_nonneg (by positivity) (Algsuperdiff.Section4.Support.normalizedL2On_nonneg _ _)
    have h1 := HO γ hγ g5 M hM hR (2 * q) (by positivity) 2 ξ.1 N {y} (fun _ ↦ 1) (by
      intro m hm
      rw [Finset.mem_singleton.1 hm]
      exact ⟨zero_le_one, hy9⟩)
    simp only [Finset.sum_singleton, one_mul] at h1
    have h2 := pass hy9 (F := fun ν ↦ ∫⁻ ω, ENNReal.ofReal (cubeOscillation (cube c (2 - (N : ℤ))) (2 - (N : ℤ))
        (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
          (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ.1 0) ^ (2 * q)) ∂M.P.toMeasure)
      (fun ν ↦ ?_) h1 (tendsto_const_nhds (x := (0 : ℝ≥0∞))) (fun ν ↦ (add_zero _).symm.le)
    · rw [← hfin]
      refine le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_)) (h2.trans (le_mul_of_one_le_left' hone))
      exact ENNReal.ofReal_rpow_of_nonneg (hosc _ _ _) (by positivity)
    · refine le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_)) (key ν _ hi (by omega) hy9
        fun ω ↦ (HP { M with nu := ν.1, nu_pos := ν.2 } ω ξ.1 c _ (by omega) hy9).2)
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) hq.le, ← Real.rpow_natCast, ← Real.rpow_mul (hosc _ _ _)]
      norm_num

end ScalarMultifractal.Thin.Rates
