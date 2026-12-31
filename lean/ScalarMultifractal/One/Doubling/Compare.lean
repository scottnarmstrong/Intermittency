module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.cubeError
public import IntermittentField.Frozen.Defs.energyTensor
public import ScalarMultifractal.Dimension.Local.Setting.Objects
public import ScalarMultifractal.Levels.Parent.Viscous
public import ScalarMultifractal.One.Doubling.Replaced
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.A2.ParentReadout
import IntermittentField.Exponents.Projections.Coefficients
import IntermittentField.Exponents.Second.Sol
import ScalarMultifractal.Dimension.Local.Setting.Geometry
import ScalarMultifractal.Dimension.Local.Solution

/-! # The energy of a doubling cell and that of its copy (Section 14.1, Step 6d)

Source: `sections/14b-one.tex:185-203`. For a cell `I = x + □_l` with the error tests, the density
condition on a cube `U ⊇ x + □_{l+2+b}` and a copy `η` on the window `W = x + □_{l+2}`, the energy on
`I`, weighted with a continuous function `0 ≤ χ ≤ 1`, is at most the energy of `I` times
`K T + δ`, where `T` is the weighted energy of the copy in the units of the window. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.TwoLevel IntermittentField
open ScalarMultifractal.ExceptionalLeaves
open ScalarMultifractal.Dimension.Local (upperShellSize upperShellSize_nonneg)

namespace ScalarMultifractal.One.Doubling

/-- **One solution.** `D ≥ 1` depends on `d` and `c_*`. -/
private theorem exists_solution_energy_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcs : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ (εs C' D γ₀ : ℝ), 0 < εs ∧ 0 < C' ∧ 1 ≤ D ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
    ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
    ∀ (b : ℕ) (l : ℤ), l ≤ -2 - b → ∀ (x : Vec d) (ε₂ : ℝ), ε₂ ∈ Set.Ioc 0 εs → C' * b * ε₂ ≤ 1 →
    ∀ (ω η : ℤ → ShellField d),
    (∀ r ∈ Finset.Icc (l + 2) (l + 2 + b), cubeError M 0 x r (1 / 32) ω ≤ ε₂) →
    cubeError M (l + 2) x (l + 2) (1 / 32) ω ≤ ε₂ →
    ∀ B : ℝ, 0 ≤ B → IsReplaced M B x (l + 2) ω η →
    ∀ χ : Vec d → ℝ, Continuous χ → (∀ y, χ y ∈ Set.Icc 0 1) →
    ∀ T : ℝ, 0 ≤ T → (∀ ζ : Vec d, ∫ y in cube x (l + 2), χ y * affineEnergy M x (l + 2) ζ η y ≤
      sigmaBar M (l + 2) * (volume (cube x (l + 2))).toReal * (vecNorm ζ ^ 2 * T)) →
    ∀ w : H1Function (cube x (l + 2 + b)),
    IsDivFormWeakSolutionOn (coeffField M.nu 0 ω).toFun (cube x (l + 2 + b)) w 0 →
    ∫ y in cube x l, χ y * (M.nu * vecNormSq (w.grad y)) ≤ D * (volume (cube x l)).toReal *
      (T + ((3 : ℝ) ^ (-((b : ℝ) / 2)) + ε₂ ^ 2) + γ * upperShellSize γ x l ω ^ 2 * 3 ^ (d * b) + B) *
        volumeAverage (cube x (l + 2 + b)) fun y ↦ M.nu * vecNormSq (w.grad y) := by
  obtain ⟨_, εs, C', Cch, -, hεs, hC', hCch, H⟩ := Dimension.Local.exists_localComparison_solution d hd
  obtain ⟨Cc, γ₀, hCc, hγ₀, H⟩ := H cstar hcs
  refine ⟨εs, 2 * C' * Cch, 4 * 3 ^ (d * 2) * Cc ^ 3, γ₀, hεs.1, by positivity, ?_, hγ₀, ?_⟩
  · have h1 : (1 : ℝ) ≤ 3 ^ (d * 2) := one_le_pow₀ (by norm_num)
    have h2 := one_le_pow₀ hCc (n := 3)
    nlinarith
  intro γ M hM hγ b l hl x ε₂ hε hCε ω η hT hT' B hB hrep χ hχ hχ01 T hT0 hunit w hw
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hWV : cube x (l + 2) ⊆ cube x (l + 2 + b) := chainA_cube_subset x (by lia)
  have hIW : cube x l ⊆ cube x (l + 2) := chainA_cube_subset x (by lia)
  obtain ⟨c, hc⟩ := affineMinimizer_toLp (cube_isDomain x (l + 2))
    (w.restrict (cube_isDomain x (l + 2)).1 hWV).memL2
  obtain ⟨h₁, h₂, -, h₄⟩ := H γ M hM hγ b l hl x ε₂ hε hCε ω hT hT' w hw c _ hc
  have hr := h₂ (l + 2) (Finset.mem_Icc.2 ⟨le_rfl, by lia⟩)
  set ζ := affineSlope (cube x (l + 2)) _ _
  set N := cubeOscillation (cube x (l + 2 + b)) (l + 2 + b) w.toFun
  set E := volumeAverage (cube x (l + 2 + b)) fun y ↦ M.nu * vecNormSq (w.grad y) with hE
  set σ := sigmaBar M (l + 2)
  have hσ : 0 < σ := (Annealed.sigmaBar M (l + 2)).2
  have hnn (F : Vec d → Vec d) (y : Vec d) : 0 ≤ M.nu * vecNormSq (F y) :=
    mul_nonneg M.nu_pos.le (vecNormSq_nonneg _)
  have hE0 : 0 ≤ E := compare_average_nonneg (hnn _)
  have hCc0 : 0 < Cc := one_pos.trans_le hCc
  have hwint : IntegrableOn (fun y ↦ M.nu * vecNormSq (w.grad y)) (cube x (l + 2 + b)) :=
    (compare_integrable_vecNormSq w.grad_memVectorL2).const_mul _
  -- the slope
  have hosc : 0 ≤ cubeOscillation (cube x (l + 2)) (l + 2) w.toFun :=
    mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  have hζ : σ * vecNorm ζ ^ 2 ≤ Cc ^ 3 * E := by
    have h1 : vecNorm ζ ≤ Cc * N := by linarith
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (vecNorm_nonneg ζ) h1 2) hσ.le
    have h3 := mul_le_mul_of_nonneg_left h₁ (sq_nonneg Cc)
    calc _ ≤ σ * (Cc * N) ^ 2 := h2
      _ = Cc ^ 2 * (σ * N ^ 2) := by ring
      _ ≤ Cc ^ 2 * (Cc * E) := h3
      _ = _ := by ring
  -- the remainder
  have hW : volumeAverage (cube x (l + 2)) (fun y ↦ M.nu * vecNormSq (w.grad y)) ≤ 3 ^ (d * b) * E :=
    Dimension.Local.volumeAverage_cube_le_add_nat x (l + 2) b (hnn _) hwint
  have hvI : 0 < (volume (cube x l)).toReal := by rw [chain_volume_cube]; positivity
  have hvW : (volume (cube x (l + 2))).toReal = 3 ^ (d * 2) * (volume (cube x l)).toReal :=
    Dimension.Local.volume_cube_add_nat x x l 2
  set v := (volume (cube x l)).toReal
  set Z := upperShellSize γ x l ω
  obtain ⟨F, -, hF, -, -⟩ := exists_twoLevel_affine_h1 (compare_cube_domain x (l + 2)).1
    (cube_isDomain x (l + 2)) (coeffField M.nu (l + 2) ω)
    (coeffField_isUniformlyElliptic M.nu_pos (l + 2) ω (cube_isDomain x (l + 2)).2.1) ζ
  have hGF : IntegrableOn (fun y ↦ M.nu * vecNormSq (w.grad y - solutionGrad (cube x (l + 2))
      (cube_isDomain x (l + 2)) (coeffField M.nu (l + 2) ω)
      (coeffField_isUniformlyElliptic M.nu_pos (l + 2) ω (cube_isDomain x (l + 2)).2.1) ζ 0 y))
      (cube x l) := by
    have h1 := (w.restrict (cube_isDomain x (l + 2)).1 hWV).grad_memVectorL2
    have h2 := F.grad_memVectorL2.ae_eq hF
    exact ((compare_integrable_vecNormSq (h1.sub h2)).mono_set hIW).const_mul _
  have h₅ := replaced_energy_le hrep (cube_isDomain x l).1.measurableSet hIW hχ hχ01 ζ
    (hwint.mono_set (hIW.trans hWV)) hGF
  rw [volumeAverage, inv_mul_le_iff₀ hvI] at h₄
  have h₆ := hunit ζ
  rw [hvW] at h₅ h₆
  have h₇ := mul_le_mul_of_nonneg_left hW (show 0 ≤ Cc * γ * Z ^ 2 by positivity)
  have hP : (1 : ℝ) ≤ 3 ^ (d * 2) := one_le_pow₀ (by norm_num)
  set P : ℝ := 3 ^ (d * 2)
  set κ := (3 : ℝ) ^ (-((b : ℝ) / 2)) + ε₂ ^ 2 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set q : ℝ := γ * Z ^ 2 * 3 ^ (d * b) with hq
  have hq0 : 0 ≤ q := by positivity
  have h₈ := h₄.trans (mul_le_mul_of_nonneg_left (add_le_add_right h₇ _) hvI.le)
  have hD : Cc ≤ P * Cc ^ 3 :=
    (le_self_pow₀ hCc three_ne_zero).trans (le_mul_of_one_le_left (by positivity) hP)
  have h₉ : v * (Cc * κ * E + Cc * γ * Z ^ 2 * (3 ^ (d * b) * E)) ≤ P * Cc ^ 3 * (v * ((κ + q) * E)) :=
    calc _ = Cc * (v * ((κ + q) * E)) := by rw [hq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hD (by positivity)
  have e1 := mul_le_mul_of_nonneg_left hζ (show 0 ≤ P * v * T by positivity)
  have e2 := mul_le_mul_of_nonneg_left hζ (show 0 ≤ P * v * B by positivity)
  have e3 : 0 ≤ P * v * T * (Cc ^ 3 * E) := by positivity
  linarith

/-- The choice of `b`, `ε₂` and `B`. -/
private theorem exists_parameters {εs C θ : ℝ} (hεs : 0 < εs) (hC : 0 < C) (hθ : 0 < θ) (b₀ : ℕ) :
    ∃ (b : ℕ) (ε₂ : ℝ), b₀ ≤ b ∧ ε₂ ∈ Set.Ioc 0 εs ∧ C * b * ε₂ ≤ 1 ∧
      (3 : ℝ) ^ (-((b : ℝ) / 2)) + ε₂ ^ 2 ≤ θ := by
  have hlim : Filter.Tendsto (fun b : ℕ ↦ (3 : ℝ) ^ (-((b : ℝ) / 2))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_atBot_of_base_gt_one 3 (by norm_num)).comp
      (Filter.tendsto_neg_atTop_atBot.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num : (0 : ℝ) < 2)))
  obtain ⟨b, hb, hb₀⟩ := ((hlim.eventually (gt_mem_nhds (half_pos hθ))).and
    (Filter.eventually_ge_atTop b₀)).exists
  have h1 : 0 < min (min εs 1) (min (θ / 2) (1 / (C * (b + 1)))) := by positivity
  set ε₂ := min (min εs 1) (min (θ / 2) (1 / (C * (b + 1))))
  have h2 : ε₂ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : ε₂ ≤ θ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : ε₂ ≤ 1 / (C * (b + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨b, ε₂, hb₀, ⟨h1, (min_le_left _ _).trans (min_le_left _ _)⟩, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)] at h4
    nlinarith
  · nlinarith

/-- **(e.one3.star), the upper bound.** The constant `C` depends on `d` and `c_*`, then `B` depends
also on the density constant `A₀`, on `g` and on `δ`, then `b ≥ b₀` and `ε₂` also on `b₀`, and `γ₀` also on
the bound `t` of the upper shells. The energy on `I = x + □_l` weighted with `χ` is at most
`σ̄_0 |I| tr 𝕐_I (C A₀ 3^{dg} T + δ)`. -/
theorem exists_doubling_energy_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcs : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A₀ δ : ℝ) (g : ℕ), 0 < A₀ → 0 < δ →
    ∃ B : ℝ, 0 < B ∧ ∀ b₀ : ℕ, ∃ (b : ℕ) (ε₂ : ℝ), b₀ ≤ b ∧ 0 < ε₂ ∧ ∀ t : ℝ, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
    ∀ l : ℤ, l ≤ -2 - b → ∀ (x z : Vec d) (ω η : ℤ → ShellField d),
    cube x (l + 2 + b) ⊆ cube z (l + 2 + b + g) → cube z (l + 2 + b + g) ⊆ cube 0 0 →
    (∀ r ∈ Finset.Icc (l + 2) (l + 2 + b), cubeError M 0 x r (1 / 32) ω ≤ ε₂) →
    cubeError M (l + 2) x (l + 2) (1 / 32) ω ≤ ε₂ → upperShellSize γ x l ω ≤ t →
    Matrix.trace (energyTensor M 0 (cube z (l + 2 + b + g)) ω) ≤
      2 * A₀ * Matrix.trace (energyTensor M 0 (cube x l) ω) →
    IsReplaced M B x (l + 2) ω η →
    ∀ χ : Vec d → ℝ, Continuous χ → (∀ y, χ y ∈ Set.Icc 0 1) →
    ∀ T : ℝ, 0 ≤ T → (∀ ζ : Vec d, ∫ y in cube x (l + 2), χ y * affineEnergy M x (l + 2) ζ η y ≤
      sigmaBar M (l + 2) * (volume (cube x (l + 2))).toReal * (vecNorm ζ ^ 2 * T)) →
    ∑ a, ∫ y in cube x l, χ y * Levels.Parent.energyDensity M ω (Pi.single a 1) y ≤
      sigmaBar M 0 * ((volume (cube x l)).toReal * Matrix.trace (energyTensor M 0 (cube x l) ω)) *
        (C * A₀ * 3 ^ (d * g) * T + δ) := by
  obtain ⟨εs, C', D, γ₁, hεs, hC', hD, hγ₁, H⟩ := exists_solution_energy_le d hd cstar hcs
  have hD0 : 0 < D := one_pos.trans_le hD
  refine ⟨2 * D, by positivity, fun A₀ δ g hA₀ hδ ↦ ?_⟩
  set K : ℝ := 2 * D * A₀ * 3 ^ (d * g) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨δ / K / 3, by positivity, fun b₀ ↦ ?_⟩
  obtain ⟨b, ε₂, hb, hε, hCε, hκ⟩ := exists_parameters hεs hC' (show 0 < δ / K / 3 by positivity) b₀
  refine ⟨b, ε₂, hb, hε.1, fun t ↦ ?_⟩
  refine ⟨min γ₁ (δ / K / 3 / (t ^ 2 * 3 ^ (d * b) + 1)), ⟨lt_min hγ₁.1 (by positivity),
    (min_le_left _ _).trans hγ₁.2⟩, ?_⟩
  intro γ M hM hγ l hl x z ω η hVU hU hT hT' hZ hdens hrep χ hχ hχ01 T hT0 hunit
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hσ : 0 < sigmaBar M 0 := (Annealed.sigmaBar M 0).2
  let G (a : Fin d) : Vec d → Vec d := solutionGrad (cube 0 0) (cube_isDomain 0 0)
    (coeffField M.nu 0 ω) (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1)
    (Pi.single a 1) 0
  have hnn (F : Vec d → Vec d) (y : Vec d) : 0 ≤ M.nu * vecNormSq (F y) :=
    mul_nonneg M.nu_pos.le (vecNormSq_nonneg _)
  have htr (S : Set (Vec d)) : sigmaBar M 0 * Matrix.trace (energyTensor M 0 S ω) =
      ∑ a, volumeAverage S fun y ↦ M.nu * vecNormSq (G a y) := by
    rw [← Dimension.Local.windowEnergyTensor_zero, Dimension.Local.trace_windowEnergyTensor,
      mul_inv_cancel_left₀ hσ.ne']
  have hV := hVU.trans hU
  have hIV : cube x l ⊆ cube x (l + 2 + b) := chainA_cube_subset x (by lia)
  set v := (volume (cube x l)).toReal
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  set q : ℝ := γ * upperShellSize γ x l ω ^ 2 * 3 ^ (d * b)
  have hq : q ≤ δ / K / 3 := by
    have h1 : γ * (t ^ 2 * 3 ^ (d * b) + 1) ≤ δ / K / 3 :=
      (le_div_iff₀ (by positivity)).1 (hγ.trans (min_le_right _ _))
    have h2 := pow_le_pow_left₀ (upperShellSize_nonneg γ x l ω) hZ 2
    calc γ * upperShellSize γ x l ω ^ 2 * 3 ^ (d * b) ≤ γ * t ^ 2 * 3 ^ (d * b) := by gcongr
      _ ≤ _ := by linarith
  set κ := (3 : ℝ) ^ (-((b : ℝ) / 2)) + ε₂ ^ 2
  have hone (a : Fin d) : ∫ y in cube x l, χ y * Levels.Parent.energyDensity M ω (Pi.single a 1) y ≤
      D * v * (T + δ / K) * (3 ^ (d * g) *
        volumeAverage (cube z (l + 2 + b + g)) fun y ↦ M.nu * vecNormSq (G a y)) := by
    obtain ⟨u, hu, -, hgr⟩ := extwo_solution (coeffField M.nu 0 ω)
      (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) (Pi.single a 1)
    have h1 := H γ M hM (hγ.trans (min_le_left _ _)) b l hl x ε₂ hε hCε ω η hT hT' _ (by positivity)
      hrep χ hχ hχ01 T hT0 hunit (u.restrict (cube_isDomain x _).1 hV)
      (Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict
        (cube_isDomain x _).1 hV hu)
    have h2 : ∫ y in cube x l, χ y * (M.nu * vecNormSq (u.grad y)) =
        ∫ y in cube x l, χ y * Levels.Parent.energyDensity M ω (Pi.single a 1) y := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (hIV.trans hV) hgr] with y hy
      rw [hy, Levels.Parent.energyDensity]
    have hvol := Dimension.Local.volume_cube_add_nat z x (l + 2 + b) g
    have hvpos : 0 < (volume (cube x (l + 2 + b))).toReal := by rw [chain_volume_cube]; positivity
    have h3 := compare_volumeAverage_le hVU le_rfl hvpos hvol.le le_rfl (by positivity)
      (f := fun y ↦ M.nu * vecNormSq (u.grad y)) (hnn _)
      ((compare_integrable_vecNormSq (u.grad_memVectorL2.mono_measure
        (Measure.restrict_mono hU le_rfl))).const_mul M.nu) (compare_cube_domain z _).2.2.1
    have h4 : volumeAverage (cube z (l + 2 + b + g)) (fun y ↦ M.nu * vecNormSq (u.grad y)) =
        volumeAverage (cube z (l + 2 + b + g)) fun y ↦ M.nu * vecNormSq (G a y) := by
      refine congrArg ((volume (cube z (l + 2 + b + g))).toReal⁻¹ * ·) (integral_congr_ae ?_)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hU hgr] with y hy
      rw [hy]
    rw [h4] at h3
    refine (h2.symm.trans_le h1).trans (mul_le_mul ?_ h3 (compare_average_nonneg (hnn _))
      (by positivity))
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  refine (Finset.sum_le_sum fun a _ ↦ hone a).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← htr]
  calc _ ≤ D * v * (T + δ / K) * (3 ^ (d * g) * (sigmaBar M 0 *
        (2 * A₀ * Matrix.trace (energyTensor M 0 (cube x l) ω)))) := by gcongr
    _ = sigmaBar M 0 * (v * Matrix.trace (energyTensor M 0 (cube x l) ω)) * (K * (T + δ / K)) := by
      rw [hK]; ring
    _ = _ := by rw [mul_add, mul_div_cancel₀ _ hK0.ne']

end ScalarMultifractal.One.Doubling
