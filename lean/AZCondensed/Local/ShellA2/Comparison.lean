module

public import AZCondensed.Local.ShellB.ComparisonData
public import AZCondensed.Maximal.FunctionB.HarmonicReplacement
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Model.Law.Completion
import AZCondensed.Local.ShellB.Independence
import AZCondensed.Local.ShellB.ChainMoments
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The weighted single-solution comparison obtained from the two residual terms. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal NNReal

namespace AZCondensed.Local

variable (d J : ℕ) [NeZero d] (cstar : ℝ)

variable (e_local_fresh_defect :
    ∃ C : ℝ≥0, ∀ (M : ABKModel d) (z x : Vec d) (m i L : ℤ), L < i → i ≤ m →
      ∀ hx : x ∈ cube z (m - 2), cube x i ⊆ cube z m →
      ∀ (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
      ∀ (η ξ : Vec d), euclideanNorm ξ = 1 →
      let S := cube x i
      ∀ w : H1Function S,
      w.toFun =ᵐ[volume.restrict S] shellComparisonRemainder M z m (m - L).toNat ω η ξ →
      let E := homogenizationError x i (1 / 16) (coeffField M.nu L ω) (sigmaBar M L)
      let G := vectorNormalizedL2On S (harmonicCubeGrad M z m ω η)
      let K := freshShellDerivativeNorm M z L m ω
      let Z := freshComparisonError M J z x m i L hx ω η ξ
      let X := freshComparisonGradientSize M z x m i L ω η
      ENNReal.ofReal (Maximal.localHarmonicResidual x i w) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal E * ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M L)) *
          ENNReal.ofReal G +
          C * (ENNReal.ofReal K * ENNReal.ofReal Z * (1 + ENNReal.ofReal Z) ^ (4 : ℕ) *
            ENNReal.ofReal X))

variable (e_local_fresh_first :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A → ∀ Cζ : ℝ≥0, 1 ≤ Cζ →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p : ℝ, 2 ≤ p →
      p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (q t : ℝ), 1 ≤ q → q ≤ t → t ≤ A * p →
    ∀ (z₀ x : Vec d) (m₀ i L : ℤ), L < i → i ≤ m₀ →
    cube x i ⊆ cube z₀ m₀ →
    ∀ (η : (ℤ → ShellField d) → Vec d), AEMeasurable η M.P.toMeasure →
    ∀ (ζ : (ℤ → ShellField d) → ℝ≥0∞), AEMeasurable ζ M.P.toMeasure →
      (∫⁻ ω, ζ ω ∂M.P.toMeasure) = 1 →
      (∫⁻ ω, ζ ω ^ (2 : ℝ) ∂M.P.toMeasure) ≤ (Cζ : ℝ≥0∞) ^ t →
    let E := fun ω ↦ ENNReal.ofReal (homogenizationError x i (1 / 16)
      (coeffField M.nu L ω) (sigmaBar M L))
    let G := fun ω ↦ ENNReal.ofReal (vectorNormalizedL2On (cube x i)
      (harmonicCubeGrad M z₀ m₀ ω (η ω)))
    AEMeasurable (fun ω ↦ E ω * G ω) M.P.toMeasure ∧
    (∫⁻ ω, ζ ω * (E ω * G ω) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
      ENNReal.ofReal (C * Real.sqrt (t * γ) *
        ((3 : ℝ) ^ (-((i - L : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ)) *
      (∫⁻ ω, G ω ^ (4 * t) ∂M.P.toMeasure) ^ (1 / (4 * t)))

variable (e_local_fresh_second :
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
      (M.P.toMeasure.withDensity ζ) ≤ ENNReal.ofReal (C * (blockLength γ : ℝ) ^ 3 * γ * Real.sqrt (t * q)))

include e_local_fresh_defect e_local_fresh_first e_local_fresh_second in
/-- Equation (7.6). The weighted residual is bounded by the leading coarse error times the gradient
moment plus the nonlinear fresh-shell error. -/
theorem fresh_weighted_residual_le_of_inputs :
  ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
  ∀ (A Cη : ℝ), 1 ≤ A → 0 ≤ Cη → ∀ Cζ : ℝ≥0, 1 ≤ Cζ →
  ∃ D γ₀ : ℝ, 0 < D ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
  ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ (L : ℤ) (q t : ℝ), 1 ≤ q → q ≤ t → t ≤ A * p →
  ∀ (ζ : (ℤ → ShellField d) → ℝ≥0∞), Measurable[lowerShellSigma M.P.toMeasure L] ζ →
    (∫⁻ ω, ζ ω ∂M.P.toMeasure) = 1 →
    (∫⁻ ω, ζ ω ^ (2 : ℝ) ∂M.P.toMeasure) ≤ (Cζ : ℝ≥0∞) ^ t →
  ∀ (z x : Vec d) (m i : ℤ), 1 ≤ m - L → m - L ≤ 3 * (J : ℤ) * blockLength γ →
    ((3 * (J : ℤ) * blockLength γ : ℤ) : ℝ) ≤ γ ^ (-1 / 2 : ℝ) →
    L < i → i ≤ m → x ∈ cube z (m - 2) → cube x i ⊆ cube z m →
  ∀ (η : (ℤ → ShellField d) → Vec d), AEMeasurable η M.P.toMeasure →
  ∀ ξ : Vec d, euclideanNorm ξ = 1 →
    (∫⁻ ω, (ENNReal.ofReal (euclideanNorm (η ω - ξ))) ^ (32 * t) ∂M.P.toMeasure) ^
      (1 / (32 * t)) ≤ ENNReal.ofReal (Cη * Real.sqrt (t * γ * blockLength γ)) →
  let S := cube x i
  ∀ w : (ℤ → ShellField d) → H1Function S,
    (∀ ω, (w ω).toFun =ᵐ[volume.restrict S] shellComparisonRemainder M z m (m - L).toNat ω (η ω) ξ) →
  let R := fun ω ↦ ENNReal.ofReal (Maximal.localHarmonicResidual x i (w ω))
  (∫⁻ ω, ζ ω * R ω ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
    ENNReal.ofReal D * ENNReal.ofReal (Real.sqrt (t * γ) *
      ((3 : ℝ) ^ (-((i - L : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ)) *
      ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M L)) *
      eLpNorm' (fun ω ↦ ENNReal.ofReal (vectorNormalizedL2On S (harmonicCubeGrad M z m ω (η ω))))
        (4 * t) M.P.toMeasure +
    ENNReal.ofReal (D * (blockLength γ : ℝ) ^ 3 * γ * Real.sqrt (t * q)) := by
  obtain ⟨B, HB⟩ := e_local_fresh_defect
  obtain ⟨C₁, hC₁, H₁⟩ := e_local_fresh_first
  obtain ⟨C₂, hC₂, H₂⟩ := e_local_fresh_second
  let C₀ := max C₁ C₂
  refine ⟨C₀, hC₁.trans (le_max_left _ _), ?_⟩
  intro A Cη hA hCη Cζ hCζ
  obtain ⟨D₁, δ₁, hD₁, hδ₁, hδ₁', H₁⟩ := H₁ A hA Cζ hCζ
  obtain ⟨D₂, δ₂, hD₂, hδ₂, hδ₂', H₂⟩ := H₂ A Cη hA hCη Cζ hCζ
  let γ₀ := min δ₁ δ₂
  let D : ℝ := ((B : ℝ) + 1) * (D₁ + D₂)
  have hD : 0 < D := by dsimp [D]; positivity
  have hB₁ : (B : ℝ) * D₁ ≤ D := by
    dsimp [D]
    nlinarith only [hD₁, hD₂, mul_nonneg (show 0 ≤ (B : ℝ) by positivity) hD₂.le]
  have hB₂ : (B : ℝ) * D₂ ≤ D := by
    dsimp [D]
    nlinarith only [hD₁, hD₂, mul_nonneg (show 0 ≤ (B : ℝ) by positivity) hD₁.le]
  refine ⟨D, γ₀, hD, lt_min hδ₁ hδ₂, ?_, ?_⟩
  · rcases le_total C₁ C₂ with h | h
    · exact (min_le_right _ _).trans (by simpa only [C₀, max_eq_right h] using hδ₂')
    · exact (min_le_left _ _).trans (by simpa only [C₀, max_eq_left h] using hδ₁')
  intro γ hγ hγ₀ p hp hph M hM hrot L q t hq hqt htA ζ hζ hmass hmoment
    z x m i hm hgap hshort hLi him hx hS η hη ξ hξ hslope S w hw R
  let μ := M.P.toMeasure
  let ν := μ.withDensity ζ
  let E := fun ω ↦ ENNReal.ofReal (homogenizationError x i (1 / 16)
    (coeffField M.nu L ω) (sigmaBar M L))
  let G := fun ω ↦ ENNReal.ofReal (vectorNormalizedL2On S (harmonicCubeGrad M z m ω (η ω)))
  let K := fun ω ↦ ENNReal.ofReal (freshShellDerivativeNorm M z L m ω)
  let Z := fun ω ↦ ENNReal.ofReal (freshComparisonError M J z x m i L hx ω (η ω) ξ)
  let X := fun ω ↦ ENNReal.ofReal (freshComparisonGradientSize M z x m i L ω (η ω))
  let F := fun ω ↦ K ω * Z ω * (1 + Z ω) ^ (4 : ℕ) * X ω
  let L₀ := ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M L))
  let h := (blockLength γ : ℝ)
  let e := Real.sqrt (t * γ) * ((3 : ℝ) ^ (-((i - L : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ)
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hC₁pos : 0 < C₁ := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hC₁)
  have hC₂pos : 0 < C₂ := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hC₂)
  have hζae := aemeasurable_lowerShell_weight M L hζ
  have H := H₁ γ hγ (hγ₀.trans (min_le_left _ _)) p hp
    (hph.trans (inv_anti₀ hC₁pos (le_max_left _ _))) M hM hrot q t hq hqt htA
    z x m i L hLi him hS η hη ζ hζae hmass hmoment
  have H₂ := H₂ γ hγ (hγ₀.trans (min_le_right _ _)) p hp
    (hph.trans (inv_anti₀ hC₂pos (le_max_right _ _))) M hM hrot q t hq hqt htA
    z x m i L hm hgap hshort hLi him hx hS η hη ξ hξ
    (by simpa only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self] using hslope) ζ hζ hmass hmoment
  have hEG : AEMeasurable (E * G) μ := H.1
  have hF : AEMeasurable F μ := H₂.1
  have hν := withDensity_absolutelyContinuous μ ζ
  have hMoment (f : (ℤ → ShellField d) → ℝ≥0∞) (hf : AEMeasurable f μ) :
      eLpNorm' f q ν = (∫⁻ ω, ζ ω * f ω ^ q ∂μ) ^ (1 / q) := by
    simp only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self]
    rw [lintegral_withDensity_eq_lintegral_mul₀ hζae (hf.pow_const q)]
    rfl
  have hcoarse : eLpNorm' (E * G) q ν ≤ ENNReal.ofReal (D₁ * e) * eLpNorm' G (4 * t) μ := by
    rw [hMoment _ hEG]
    simpa only [e, mul_assoc, eLpNorm'_eq_lintegral_enorm, enorm_eq_self, Pi.mul_apply] using H.2
  have hnonlinear : eLpNorm' F q ν ≤ ENNReal.ofReal (D₂ * h ^ 3 * γ * Real.sqrt (t * q)) := H₂.2
  let f₁ := fun ω ↦ ((B : ℝ≥0∞) * L₀) * (E * G) ω
  let f₂ := fun ω ↦ (B : ℝ≥0∞) * F ω
  have hf₁ := (hEG.mono_ac hν).const_mul ((B : ℝ≥0∞) * L₀)
  have hf₂ := (hF.mono_ac hν).const_mul (B : ℝ≥0∞)
  have hs : ∀ᵐ ω ∂μ, R ω ≤ f₁ ω + f₂ ω := by
    filter_upwards [Cutoff.ae_lowerTailGood M] with ω hω
    simpa only [f₁, f₂, F, R, E, G, K, Z, X, L₀, Pi.mul_apply, mul_assoc, mul_comm, mul_left_comm] using
      HB M z x m i L hLi him hx hS ω hω (η ω) ξ hξ (w ω) (hw ω)
  have hfSum : AEMeasurable (f₁ + f₂) μ := (hEG.const_mul _).add (hF.const_mul _)
  have hmain : (∫⁻ ω, ζ ω * R ω ^ q ∂μ) ^ (1 / q) ≤ eLpNorm' f₁ q ν + eLpNorm' f₂ q ν := by
    refine le_trans ?_ (show eLpNorm' (f₁ + f₂) q ν ≤ _ from by
      simpa only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self] using ENNReal.lintegral_Lp_add_le hf₁ hf₂ hq)
    rw [hMoment _ hfSum]
    exact ENNReal.rpow_le_rpow
      (lintegral_mono_ae (hs.mono fun _ h ↦ mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h hq0.le)))
      (by positivity)
  change _ ≤ ENNReal.ofReal D * ENNReal.ofReal e * L₀ * eLpNorm' G (4 * t) μ +
    ENNReal.ofReal (D * h ^ 3 * γ * Real.sqrt (t * q))
  refine hmain.trans (add_le_add ?_ ?_)
  · change eLpNorm' (fun ω ↦ ((B : ℝ≥0∞) * L₀) * (E * G) ω) q ν ≤ _
    rw [eLpNorm'_ennreal_const_mul (hEG.mono_ac hν) _ hq0]
    refine (mul_le_mul' le_rfl hcoarse).trans ?_
    rw [ENNReal.ofReal_mul hD₁.le, ← show ENNReal.ofReal (B : ℝ) = (B : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal]
    calc
      _ = ENNReal.ofReal (↑B * D₁) * ENNReal.ofReal e * L₀ * eLpNorm' G (4 * t) μ := by
        rw [ENNReal.ofReal_mul (show 0 ≤ (B : ℝ) by positivity) (q := D₁)]
        ac_rfl
      _ ≤ _ := mul_le_mul' (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hB₁) le_rfl) le_rfl) le_rfl
  · change eLpNorm' (fun ω ↦ (B : ℝ≥0∞) * F ω) q ν ≤ _
    rw [eLpNorm'_ennreal_const_mul (hF.mono_ac hν) _ hq0]
    refine (mul_le_mul' le_rfl hnonlinear).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hh : 0 ≤ h := by
      dsimp [h]
      exact_mod_cast Int.ceil_nonneg (by positivity : 0 ≤ (3 / 4 : ℝ) * |Real.logb 3 γ|)
    calc
      _ = ((B : ℝ) * D₂) * (h ^ 3 * γ * Real.sqrt (t * q)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hB₂ (by positivity)).trans_eq (by ring)

end AZCondensed.Local
