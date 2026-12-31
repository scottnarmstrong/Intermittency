module

public import AZCondensed.Local.ShellB.ComparisonData
public import AZCondensed.Maximal.FunctionB.AffineSolution
public import AZCondensed.Maximal.FunctionB.HarmonicReplacement
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.coarseShellAverage
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Model.Law.Completion
import AZCondensed.Local.ShellB.Independence
import AZCondensed.Local.ShellB.ChainMoments
import AZCondensed.LocalStability.Fresh.Weight
import AZCondensed.Maximal.FunctionB.AffineMeasurable
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Weighted comparison for the difference between two solutions on one test cube. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal NNReal

namespace AZCondensed.Local

private theorem fresh_difference_weighted_product (Cζ : ℝ≥0) (hCζ : 1 ≤ Cζ) :
    ∃ C : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] {ζ A B : Ω → ℝ≥0∞},
      AEMeasurable ζ μ → AEMeasurable A μ → AEMeasurable B μ →
      ∀ {q t : ℝ}, 1 ≤ q → q ≤ t →
      (∫⁻ ω, ζ ω ∂μ) = 1 →
      (∫⁻ ω, ζ ω ^ (2 : ℝ) ∂μ) ≤ (Cζ : ℝ≥0∞) ^ t →
      (∫⁻ ω, ζ ω * (A ω * B ω) ^ q ∂μ) ^ (1 / q) ≤
        (C : ℝ≥0∞) * (∫⁻ ω, A ω ^ (4 * t) ∂μ) ^ (1 / (4 * t)) *
          (∫⁻ ω, B ω ^ (4 * t) ∂μ) ^ (1 / (4 * t)) := by
  obtain ⟨D, HD⟩ := LocalStability.exists_weighted_moment_le Cζ hCζ
  refine ⟨D ^ 2, ?_⟩
  intro Ω _ μ _ ζ A B hζ hA hB q t hq hqt hmass hmom
  let ν := μ.withDensity ζ
  have hweighted (Y : Ω → ℝ≥0∞) (hY : AEMeasurable Y μ) (r : ℝ) :
      (∫⁻ ω, ζ ω * Y ω ^ r ∂μ) = ∫⁻ ω, Y ω ^ r ∂ν := by
    simpa only [ν, Pi.mul_apply] using
      (lintegral_withDensity_eq_lintegral_mul₀ hζ (hY.pow_const r)).symm
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    ((hA.mono_ac (withDensity_absolutelyContinuous μ ζ)).pow_const q)
    ((hB.mono_ac (withDensity_absolutelyContinuous μ ζ)).pow_const q)
  simp only [Pi.mul_apply, ← ENNReal.rpow_mul] at hCS
  simp_rw [mul_comm q 2] at hCS
  have h := ENNReal.rpow_le_rpow hCS (show 0 ≤ 1 / q by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, show 1 / 2 * (1 / q) = 1 / (2 * q) by ring] at h
  have heq : (∫⁻ ω, ζ ω * (A ω * B ω) ^ q ∂μ) =
      ∫⁻ ω, A ω ^ q * B ω ^ q ∂ν := by
    rw [hweighted (fun ω ↦ A ω * B ω) (hA.mul hB)]
    congr 1
    funext ω
    exact ENNReal.mul_rpow_of_nonneg _ _ (by linarith)
  rw [← heq, ← hweighted A hA, ← hweighted B hB] at h
  have hfac (Y : Ω → ℝ≥0∞) (hY : AEMeasurable Y μ) :
      (∫⁻ ω, ζ ω * Y ω ^ (2 * q) ∂μ) ^ (1 / (2 * q)) ≤
        (D : ℝ≥0∞) * (∫⁻ ω, Y ω ^ (4 * t) ∂μ) ^ (1 / (4 * t)) := by
    have H := HD μ hζ hY hq hqt (a := 2) (by norm_num) hmass hmom
    norm_num only [show (2 : ℝ) * 2 * t = 4 * t by ring] at H
    exact H.1.trans (H.2.1.trans H.2.2)
  refine h.trans ((mul_le_mul' (hfac A hA) (hfac B hB)).trans_eq ?_)
  rw [ENNReal.coe_pow, pow_two]
  ac_rfl


private theorem fresh_difference_grad_measurable {d : ℕ} (M : ABKModel d) (x : Vec d) (i : ℤ)
    (z : Fin 2 → Vec d) (m : Fin 2 → ℤ) (hS : ∀ a, cube x i ⊆ cube (z a) (m a))
    (η : Fin 2 → (ℤ → ShellField d) → Vec d) (hη : ∀ a, AEMeasurable (η a) M.P.toMeasure) :
    let U := fun a ω ↦ (Maximal.harmonicCubeSobolev M (z a) (m a) ω (η a ω)).restrict
      (Model.cube_isDomain x i).1 (hS a)
    AEMeasurable (fun ω ↦ ENNReal.ofReal
      (vectorNormalizedL2On (cube x i) (U 0 ω - U 1 ω).grad)) M.P.toMeasure := by
  intro U
  let μ := M.P.toMeasure
  let S := cube x i
  have hc := measurePreserving_shellB_completion μ
  have hG (a : Fin 2) : AEStronglyMeasurable (fun ω : NullMeasurableSpace (ℤ → ShellField d) μ ↦
      (U a ω).gradToHilbertVectorL2) μ.completion :=
    (Maximal.affine_cube_quantities_aemeasurable M (z a) (m a) S (Model.cube_isDomain x i).1 (hS a) i
      (η a) ((hη a).comp_quasiMeasurePreserving hc.quasiMeasurePreserving)).2.2.1
  have he (ω : ℤ → ShellField d) :
      vectorNormalizedL2On S (U 0 ω - U 1 ω).grad =
        ‖(U 0 ω).gradToHilbertVectorL2 - (U 1 ω).gradToHilbertVectorL2‖ /
          Real.sqrt (volume S).toReal := by
    refine (vectorNormalizedL2On_eq_toReal_eLpNorm_div (U 0 ω - U 1 ω).grad_memVectorL2).trans ?_
    rw [Lp.norm_def]
    congr 2
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_sub (U 0 ω).gradToHilbertVectorL2 (U 1 ω).gradToHilbertVectorL2,
      (U 0 ω).coeFn_gradToHilbertVectorL2, (U 1 ω).coeFn_gradToHilbertVectorL2] with y h h₀ h₁
    simp only [h, Pi.sub_apply, h₀, h₁, H1Function.sub_grad]
    exact (map_sub (HilbertVec.ofVecL d) _ _)
  change AEMeasurable (fun ω ↦ ENNReal.ofReal (vectorNormalizedL2On S (U 0 ω - U 1 ω).grad)) μ
  simp_rw [he]
  have hm := (((hG 0).sub (hG 1)).norm.aemeasurable.div_const (Real.sqrt (volume S).toReal)).ennreal_ofReal
  exact NullMeasurable.aemeasurable (aemeasurable_iff_measurable.mp hm)

/-- Lemma 7.1 (difference). Apply the leading weighted estimate to the gradient of the difference
and sum the two nonlinear terms in the common tilted law. -/
theorem fresh_weighted_difference_le_of_inputs (d : ℕ) (_hd : 2 ≤ d)
    (e_errors_normalized :
    ∃ J : ℕ, 64 ≤ J ∧
    ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m L : ℤ) (q : ℝ), 1 ≤ q → q ≤ 3 * γ⁻¹ →
      AEMeasurable (fun ω ↦ homogenizationError z m (1 / 16)
        (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
        (sigmaBar M (min m L))) M.P.toMeasure ∧
      (∫⁻ ω, (ENNReal.ofReal
        (homogenizationError z m (1 / 16)
          (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
          (sigmaBar M (min m L)))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
        ENNReal.ofReal (C * Real.sqrt (q * γ) *
          ((3 : ℝ) ^ (-((max (m - L) 0 : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ)))
    (e_local_fresh_difference_defect :
      ∀ J : ℕ, 64 ≤ J →
      ∃ C : ℝ≥0, ∀ (M : ABKModel d) (x : Vec d) (i L : ℤ), L < i →
        ∀ (z : Fin 2 → Vec d) (m : Fin 2 → ℤ), (∀ a, i ≤ m a) →
        ∀ hx : ∀ a, x ∈ cube (z a) (m a - 2),
        ∀ hS : ∀ a, cube x i ⊆ cube (z a) (m a),
        ∀ (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
        ∀ (η : Fin 2 → Vec d) (ξ : Vec d), euclideanNorm ξ = 1 →
        let S := cube x i
        let U := fun a ↦ (Maximal.harmonicCubeSobolev M (z a) (m a) ω (η a)).restrict
          (Model.cube_isDomain x i).1 (hS a)
        ∀ w : Fin 2 → H1Function S,
        (∀ a, (w a).toFun =ᵐ[volume.restrict S]
          shellComparisonRemainder M (z a) (m a) (m a - L).toNat ω (η a) ξ) →
        let E := homogenizationError x i (1 / 16) (coeffField M.nu L ω) (sigmaBar M L)
        let G := vectorNormalizedL2On S (U 0 - U 1).grad
        let F := fun a ↦ ENNReal.ofReal (freshShellDerivativeNorm M (z a) L (m a) ω) *
          ENNReal.ofReal (freshComparisonError M J (z a) x (m a) i L (hx a) ω (η a) ξ) *
          (1 + ENNReal.ofReal (freshComparisonError M J (z a) x (m a) i L (hx a) ω (η a) ξ)) ^ (4 : ℕ) *
          ENNReal.ofReal (freshComparisonGradientSize M (z a) x (m a) i L ω (η a))
        haveI : NeZero d := neZero_of_model M
        ENNReal.ofReal (Maximal.localHarmonicResidual x i (w 0 - w 1)) ≤
          (C : ℝ≥0∞) * ENNReal.ofReal E * ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M L)) *
            ENNReal.ofReal G + C * (F 0 + F 1))
    (e_local_fresh_second : ∀ (J : ℕ), 64 ≤ J → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ (A Cη : ℝ), 1 ≤ A → 0 ≤ Cη → ∀ Cζ : ℝ≥0, 1 ≤ Cζ →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (q t : ℝ), 1 ≤ q → q ≤ t → t ≤ A * p →
    ∀ (z x : Vec d) (m i L : ℤ), 1 ≤ m - L → m - L ≤ 3 * (J : ℤ) * blockLength γ →
      ((3 * (J : ℤ) * blockLength γ : ℤ) : ℝ) ≤ γ ^ (-1 / 2 : ℝ) →
      L < i → i ≤ m → ∀ hx : x ∈ cube z (m - 2), cube x i ⊆ cube z m →
    ∀ (η : (ℤ → ShellField d) → Vec d), AEMeasurable η M.P.toMeasure →
    ∀ ξ : Vec d, euclideanNorm ξ = 1 →
      eLpNorm' (fun ω ↦ ENNReal.ofReal (euclideanNorm (η ω - ξ))) (32 * t) M.P.toMeasure ≤
        ENNReal.ofReal (Cη * Real.sqrt (t * γ * blockLength γ)) →
    ∀ (ζ : (ℤ → ShellField d) → ℝ≥0∞), Measurable[lowerShellSigma M.P.toMeasure L] ζ →
      (∫⁻ ω, ζ ω ∂M.P.toMeasure) = 1 →
      (∫⁻ ω, ζ ω ^ (2 : ℝ) ∂M.P.toMeasure) ≤ (Cζ : ℝ≥0∞) ^ t →
    let K := fun ω ↦ ENNReal.ofReal (freshShellDerivativeNorm M z L m ω)
    let X := fun ω ↦ ENNReal.ofReal (freshComparisonGradientSize M z x m i L ω (η ω))
    let Z := fun ω ↦ ENNReal.ofReal (freshComparisonError M J z x m i L hx ω (η ω) ξ)
    let F := fun ω ↦ K ω * Z ω * (1 + Z ω) ^ (4 : ℕ) * X ω
    AEMeasurable F M.P.toMeasure ∧ eLpNorm' F q
      (M.P.toMeasure.withDensity ζ) ≤ ENNReal.ofReal (C * (blockLength γ : ℝ) ^ 3 * γ * Real.sqrt (t * q))) :
    ∃ J : ℕ, 64 ≤ J ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ (A Cη : ℝ), 1 ≤ A → 0 ≤ Cη → ∀ Cζ : ℝ≥0, 1 ≤ Cζ →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (L : ℤ) (q t : ℝ), 1 ≤ q → q ≤ t → t ≤ A * p →
    ∀ (ζ : (ℤ → ShellField d) → ℝ≥0∞), Measurable[lowerShellSigma M.P.toMeasure L] ζ →
      (∫⁻ ω, ζ ω ∂M.P.toMeasure) = 1 →
      (∫⁻ ω, ζ ω ^ (2 : ℝ) ∂M.P.toMeasure) ≤ (Cζ : ℝ≥0∞) ^ t →
    ∀ (x : Vec d) (i : ℤ), L < i → ∀ (z : Fin 2 → Vec d) (m : Fin 2 → ℤ),
      (∀ a, 1 ≤ m a - L) → (∀ a, m a - L ≤ 3 * (J : ℤ) * blockLength γ) →
      ((3 * (J : ℤ) * blockLength γ : ℤ) : ℝ) ≤ γ ^ (-1 / 2 : ℝ) →
      (∀ a, i ≤ m a) → ∀ _hx : ∀ a, x ∈ cube (z a) (m a - 2),
      ∀ hS : ∀ a, cube x i ⊆ cube (z a) (m a),
    ∀ (η : Fin 2 → (ℤ → ShellField d) → Vec d), (∀ a, AEMeasurable (η a) M.P.toMeasure) →
    ∀ ξ : Vec d, euclideanNorm ξ = 1 →
      (∀ a, eLpNorm' (fun ω ↦ ENNReal.ofReal (euclideanNorm (η a ω - ξ))) (32 * t) M.P.toMeasure ≤
        ENNReal.ofReal (Cη * Real.sqrt (t * γ * blockLength γ))) →
    let S := cube x i
    let U := fun a ω ↦ (Maximal.harmonicCubeSobolev M (z a) (m a) ω (η a ω)).restrict
      (Model.cube_isDomain x i).1 (hS a)
    ∀ w : Fin 2 → (ℤ → ShellField d) → H1Function S,
      (∀ a ω, (w a ω).toFun =ᵐ[volume.restrict S]
        shellComparisonRemainder M (z a) (m a) (m a - L).toNat ω (η a ω) ξ) →
    haveI : NeZero d := neZero_of_model M
    let R := fun ω ↦ ENNReal.ofReal (Maximal.localHarmonicResidual x i (w 0 ω - w 1 ω))
    (∫⁻ ω, ζ ω * R ω ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
      ENNReal.ofReal C * ENNReal.ofReal (Real.sqrt (t * γ) *
        ((3 : ℝ) ^ (-((i - L : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ)) *
        ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M L)) *
        eLpNorm' (fun ω ↦ ENNReal.ofReal (vectorNormalizedL2On S (U 0 ω - U 1 ω).grad))
          (4 * t) M.P.toMeasure +
        ENNReal.ofReal (C * (blockLength γ : ℝ) ^ 3 * γ * Real.sqrt (t * q)) := by
  obtain ⟨J, hJ, Hnorm⟩ := e_errors_normalized
  obtain ⟨B, HB⟩ := e_local_fresh_difference_defect J hJ
  refine ⟨J, hJ, ?_⟩
  intro cstar hcstar hcstar'
  obtain ⟨D₁, δ₁, hD₁, hδ₁, hδ₁', Hnorm⟩ := Hnorm cstar hcstar hcstar'
  obtain ⟨C₀, hC₀, H₂⟩ := e_local_fresh_second J hJ cstar hcstar hcstar'
  refine ⟨C₀, hC₀, ?_⟩
  intro A Cη hA hCη Cζ hCζ
  obtain ⟨D₂, δ₂, hD₂, hδ₂, hδ₂', H₂⟩ := H₂ A Cη hA hCη Cζ hCζ
  obtain ⟨W, HW⟩ := fresh_difference_weighted_product Cζ hCζ
  let γ₀ := min δ₂ (min δ₁ ((4 * A)⁻¹ ^ 2))
  let D := 2 * (((W : ℝ) + 1) * D₁)
  let C := ((B : ℝ) + 1) * (D + 2 * D₂)
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hB₁ : (B : ℝ) * D ≤ C := by
    dsimp [C]
    nlinarith only [hD, hD₂, mul_nonneg (show 0 ≤ (B : ℝ) by positivity) hD₂.le]
  have hB₂ : (B : ℝ) * (2 * D₂) ≤ C := by
    dsimp [C]
    nlinarith only [hD, hD₂, mul_nonneg (show 0 ≤ (B : ℝ) by positivity) hD.le]
  refine ⟨C, γ₀, hC, by dsimp [γ₀]; positivity,
    (min_le_left _ _).trans hδ₂', ?_⟩
  intro γ hγ hγ₀ p hp hph M hM hrot L q t hq hqt htA ζ hζ hmass hmoment
    x i hLi z m hm hgap hshort him hx hS η hη ξ hξ hslope S U w hw R
  let μ := M.P.toMeasure
  let ν := μ.withDensity ζ
  let E := fun ω ↦ ENNReal.ofReal (homogenizationError x i (1 / 16)
    (coeffField M.nu L ω) (sigmaBar M L))
  let G := fun ω ↦ ENNReal.ofReal (vectorNormalizedL2On S (U 0 ω - U 1 ω).grad)
  let F := fun a ω ↦ ENNReal.ofReal (freshShellDerivativeNorm M (z a) L (m a) ω) *
    ENNReal.ofReal (freshComparisonError M J (z a) x (m a) i L (hx a) ω (η a ω) ξ) *
    (1 + ENNReal.ofReal (freshComparisonError M J (z a) x (m a) i L (hx a) ω (η a ω) ξ)) ^ (4 : ℕ) *
    ENNReal.ofReal (freshComparisonGradientSize M (z a) x (m a) i L ω (η a ω))
  let L₀ := ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M L))
  let h := (blockLength γ : ℝ)
  let e := Real.sqrt (t * γ) * ((3 : ℝ) ^ (-((i - L : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ)
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have ht1 := hq.trans hqt
  have hζae := aemeasurable_lowerShell_weight M L hζ
  have hν := withDensity_absolutelyContinuous μ ζ
  have hγ1 := hγ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ4 := hγ1.trans hδ₁'
  have hh : 1 ≤ h := by
    have hlog := Real.logb_neg (by norm_num : (1 : ℝ) < 3) hγ (by linarith : γ < 1)
    dsimp only [h]
    exact_mod_cast (show (1 : ℤ) ≤ blockLength γ from Int.ceil_pos.mpr
      (mul_pos (by norm_num) (abs_pos.mpr hlog.ne)))
  have hpγ : p ^ 2 * γ ≤ 1 :=
    (le_mul_of_one_le_right (by positivity) hh).trans (hph.trans
      (inv_le_one_of_one_le₀ ((by norm_num : (1 : ℝ) ≤ 256).trans ((le_max_left _ _).trans hC₀))))
  have hroot : p * γ ≤ Real.sqrt γ := by
    have hpγ' := mul_le_mul_of_nonneg_right hpγ hγ.le
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hγ.le]
    nlinarith only [hpγ']
  have hγA : Real.sqrt γ ≤ (4 * A)⁻¹ := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (4 * A)⁻¹)]
    exact Real.sqrt_le_sqrt (hγ₀.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have horder : 4 * t ≤ 3 * γ⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hγ]
    calc
      _ ≤ (4 * A) * (p * γ) := by
        have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htA hγ.le)
          (show (0 : ℝ) ≤ 4 by norm_num)
        nlinarith only [h]
      _ ≤ (4 * A) * (4 * A)⁻¹ := mul_le_mul_of_nonneg_left (hroot.trans hγA) (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
      _ ≤ 3 := by norm_num
  have hcenter (ω : ℤ → ShellField d) : coarseShellAverage x i L ω = 0 := by
    ext a b
    simp [coarseShellAverage, min_eq_right hLi.le, Cutoff.finiteShellIncrement, volumeAverageMat, volumeAverage]
  have hc := Hnorm γ hγ hγ1 M hM hrot x i L (4 * t) (by linarith) horder
  simp only [hcenter, sub_zero, min_eq_right hLi.le, max_eq_left (sub_nonneg.mpr hLi.le)] at hc
  have hE : AEMeasurable E μ := hc.1.ennreal_ofReal
  have hG : AEMeasurable G μ := fresh_difference_grad_measurable M x i z m hS η hη
  have hF (a : Fin 2) := H₂ γ hγ (hγ₀.trans (min_le_left _ _)) p hp hph M hM hrot q t hq hqt htA
    (z a) x (m a) i L (hm a) (hgap a) hshort hLi (him a) (hx a) (hS a)
    (η a) (hη a) ξ hξ (hslope a) ζ hζ hmass hmoment
  have hFae (a : Fin 2) : AEMeasurable (F a) μ := (hF a).1
  have hFb (a : Fin 2) : eLpNorm' (F a) q ν ≤ ENNReal.ofReal (D₂ * h ^ 3 * γ * Real.sqrt (t * q)) :=
    (hF a).2
  have hMoment (f : (ℤ → ShellField d) → ℝ≥0∞) (hf : AEMeasurable f μ) :
      eLpNorm' f q ν = (∫⁻ ω, ζ ω * f ω ^ q ∂μ) ^ (1 / q) := by
    simp only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self]
    rw [lintegral_withDensity_eq_lintegral_mul₀ hζae (hf.pow_const q)]
    rfl
  have hcoarse : eLpNorm' (E * G) q ν ≤ ENNReal.ofReal (D * e) * eLpNorm' G (4 * t) μ := by
    rw [hMoment _ (hE.mul hG)]
    have hb := HW μ hζae hE hG hq hqt hmass hmoment
    have hW : (W : ℝ≥0∞) ≤ ENNReal.ofReal ((W : ℝ) + 1) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
    refine hb.trans ((mul_le_mul' (mul_le_mul' hW hc.2) le_rfl).trans_eq ?_)
    rw [show 4 * t * γ = 4 * (t * γ) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt (4 : ℝ) = 2 by rw [← show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sqrt_sq (by norm_num)], ← ENNReal.ofReal_mul (by positivity)]
    simp only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self]
    congr 2
    dsimp [D, e]
    ring
  let f₁ := fun ω ↦ ((B : ℝ≥0∞) * L₀) * (E * G) ω
  let f₂ := fun ω ↦ (B : ℝ≥0∞) * (F 0 + F 1) ω
  have hf₁ := (hE.mul hG).const_mul ((B : ℝ≥0∞) * L₀)
  have hf₂ := ((hFae 0).add (hFae 1)).const_mul (B : ℝ≥0∞)
  have hs : ∀ᵐ ω ∂μ, R ω ≤ f₁ ω + f₂ ω := by
    filter_upwards [Cutoff.ae_lowerTailGood M] with ω hω
    simpa only [R, f₁, f₂, F, E, G, L₀, Pi.mul_apply, Pi.add_apply, mul_assoc, mul_comm, mul_left_comm] using
      HB M x i L hLi z m him hx hS ω hω (fun a ↦ η a ω) ξ hξ (fun a ↦ w a ω) (fun a ↦ hw a ω)
  have hsum : eLpNorm' (F 0 + F 1) q ν ≤
      ENNReal.ofReal (2 * (D₂ * h ^ 3 * γ * Real.sqrt (t * q))) := by
    have hLp := ENNReal.lintegral_Lp_add_le ((hFae 0).mono_ac hν) ((hFae 1).mono_ac hν) hq
    have H : eLpNorm' (F 0 + F 1) q ν ≤ eLpNorm' (F 0) q ν + eLpNorm' (F 1) q ν := by
      simpa only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self] using hLp
    refine H.trans ((add_le_add (hFb 0) (hFb 1)).trans_eq ?_)
    have hh0 : 0 ≤ h := zero_le_one.trans hh
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]
  have hmain : (∫⁻ ω, ζ ω * R ω ^ q ∂μ) ^ (1 / q) ≤ eLpNorm' f₁ q ν + eLpNorm' f₂ q ν := by
    refine le_trans ?_ (show eLpNorm' (f₁ + f₂) q ν ≤ _ from by
      simpa only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self] using
        ENNReal.lintegral_Lp_add_le (hf₁.mono_ac hν) (hf₂.mono_ac hν) hq)
    rw [hMoment _ (hf₁.add hf₂)]
    exact ENNReal.rpow_le_rpow
      (lintegral_mono_ae (hs.mono fun _ h ↦ mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h hq0.le)))
      (by positivity)
  change _ ≤ ENNReal.ofReal C * ENNReal.ofReal e * L₀ * eLpNorm' G (4 * t) μ +
    ENNReal.ofReal (C * h ^ 3 * γ * Real.sqrt (t * q))
  refine hmain.trans (add_le_add ?_ ?_)
  · change eLpNorm' (fun ω ↦ ((B : ℝ≥0∞) * L₀) * (E * G) ω) q ν ≤ _
    rw [eLpNorm'_ennreal_const_mul ((hE.mul hG).mono_ac hν) _ hq0]
    refine (mul_le_mul' le_rfl hcoarse).trans ?_
    rw [ENNReal.ofReal_mul hD.le, ← show ENNReal.ofReal (B : ℝ) = (B : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal]
    calc
      _ = ENNReal.ofReal (↑B * D) * ENNReal.ofReal e * L₀ * eLpNorm' G (4 * t) μ := by
        rw [ENNReal.ofReal_mul (show 0 ≤ (B : ℝ) by positivity) (q := D)]
        ac_rfl
      _ ≤ _ := mul_le_mul' (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hB₁) le_rfl) le_rfl) le_rfl
  · change eLpNorm' (fun ω ↦ (B : ℝ≥0∞) * (F 0 + F 1) ω) q ν ≤ _
    rw [eLpNorm'_ennreal_const_mul (((hFae 0).add (hFae 1)).mono_ac hν) _ hq0]
    refine (mul_le_mul' le_rfl hsum).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = ((B : ℝ) * (2 * D₂)) * (h ^ 3 * γ * Real.sqrt (t * q)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hB₂ (by have := zero_le_one.trans hh; positivity)).trans_eq (by ring)

end AZCondensed.Local
