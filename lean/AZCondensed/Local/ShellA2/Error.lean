module

public import AZCondensed.Local.ShellB.ComparisonData
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Maximal.FunctionB.HarmonicReplacement
public import AZCondensed.Maximal.FunctionB.AffineSolution
import AZCondensed.Local.ShellA2.Replacement
import AZCondensed.Local.ShellA2.Maximum
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicSphereNorm
import AZCondensed.Local.ShellA2.Size
import AZCondensed.Local.ShellA.SlopeMoment
import AZCondensed.Local.ShellB.ChainMoments
import AZCondensed.Maximal.FunctionB.AffineMeasurable
import AZCondensed.Maximal.FunctionB.HarmonicCorrection
import AZCondensed.Prelim.Grid.Partition
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderResidue
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Moments of the two comparison factors. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section3.Provider.Stream
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Local

private theorem fresh_moment_add_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : ℝ} (hr : 1 ≤ r) {F G : Ω → ℝ≥0∞}
    (hF : AEMeasurable F μ) (hG : AEMeasurable G μ) :
    eLpNorm' (F + G) r μ ≤ eLpNorm' F r μ + eLpNorm' G r μ := by
  simpa only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self, Pi.add_apply] using
    ENNReal.lintegral_Lp_add_le hF hG hr

private theorem fresh_ofReal_ciSup {ι : Type*} [Finite ι] (f : ι → ℝ) :
    ENNReal.ofReal (⨆ i, f i) = ⨆ i, ENNReal.ofReal (f i) := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr h =>
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := f)
    exact le_antisymm (hi ▸ le_iSup (fun i ↦ ENNReal.ofReal (f i)) i)
      (iSup_le fun j ↦ ENNReal.ofReal_le_ofReal (le_ciSup (Finite.bddAbove_range _) j))

private theorem fresh_measurable_of_completion {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    {μ : Measure Ω} {f : Ω → X}
    (h : AEMeasurable (show NullMeasurableSpace Ω μ → X from f) μ.completion) :
    AEMeasurable f μ :=
  NullMeasurable.aemeasurable (aemeasurable_iff_measurable.mp h)

/-- Equation (7.10). The auxiliary energy factor is bounded in the moment of order sixteen times the
auxiliary order, and the total error has the fresh-field scale. -/
theorem fresh_comparison_factors_moment_le_of_inputs (d : ℕ) (hd : 2 ≤ d) (J : ℕ) (hJ : 64 ≤ J)
    (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (e_local_energy_osc :
      letI : NeZero d := ⟨by omega⟩
      ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
      ∀ B : ℝ, 1 ≤ B →
      ∃ K D γ₀ : ℝ, 1 ≤ K ∧ 1 ≤ D ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z x : Vec d) (m j : ℤ),
      0 ≤ m - j → ((m - j : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
      ∀ hx : (x ∈ cube z (m - 2) ∧ j < m) ∨ (x = z ∧ j = m),
      ∀ (η : (ℤ → ShellField d) → Vec d), AEMeasurable η M.P.toMeasure →
      ∀ q : ℝ, 1 ≤ q → q ≤ B * p →
      let u := fun ω ↦ Maximal.harmonicCubeSobolev M z m ω (η ω)
      let v := fun ω ↦ (u ω).restrict (Model.cube_isDomain x j).1
        (Maximal.local_cube_subset_of_centre hx)
      let G := fun ω ↦ ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M j) *
        vectorNormalizedL2On (cube x j) (u ω).grad)
      let R := fun ω ↦ ENNReal.ofReal (Maximal.localHarmonicResidual x j (v ω))
      eLpNorm' G q M.P.toMeasure + eLpNorm' R q M.P.toMeasure / ENNReal.ofReal (Real.sqrt (q * γ)) ≤
        ENNReal.ofReal K * eLpNorm' G (4 * q / 3) M.P.toMeasure ∧
      ENNReal.ofReal K * eLpNorm' G (4 * q / 3) M.P.toMeasure ≤
        ENNReal.ofReal D * eLpNorm' (fun ω ↦ ENNReal.ofReal (Book.Ch02.vecNorm (η ω))) (2 * q)
          M.P.toMeasure)
    (e_local_osc_defect :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z₀ x : Vec d) (m₀ j : ℤ), 0 ≤ m₀ - j →
    ((m₀ - j : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
    (x ∈ cube z₀ (m₀ - 2) ∧ j < m₀ ∨ x = z₀ ∧ j = m₀) →
    ∀ (η : (ℤ → ShellField d) → Vec d), AEMeasurable η M.P.toMeasure →
    ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
      AEMeasurable (fun ω ↦ Algsuperdiff.Section4.Provider.ExcessDecay.oscillationScaled j (cube x j)
        (fun y ↦ harmonicCubeFun M z₀ m₀ ω (η ω) y - vecDot (η ω) y)) M.P.toMeasure ∧
      (∫⁻ ω, (ENNReal.ofReal
        (Algsuperdiff.Section4.Provider.ExcessDecay.oscillationScaled j (cube x j)
          (fun y ↦ harmonicCubeFun M z₀ m₀ ω (η ω) y - vecDot (η ω) y))) ^ q
        ∂M.P.toMeasure) ^ (1 / q) ≤
      ENNReal.ofReal (C * (1 + ((m₀ - j : ℤ) : ℝ)) * Real.sqrt (q * γ)) *
        (∫⁻ ω, ENNReal.ofReal (Book.Ch02.vecNorm (η ω)) ^ (2 * q)
          ∂M.P.toMeasure) ^ (1 / (2 * q))) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ (A Cη : ℝ), 1 ≤ A → 0 ≤ Cη →
  ∃ D γ₀ : ℝ, 0 < D ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
  ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ t : ℝ, 1 ≤ t → t ≤ A * p →
  ∀ (z x : Vec d) (m i L : ℤ), 1 ≤ m - L → m - L ≤ 3 * (J : ℤ) * blockLength γ →
    ((3 * (J : ℤ) * blockLength γ : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
    L < i → i ≤ m → ∀ hx : x ∈ cube z (m - 2), cube x i ⊆ cube z m →
  ∀ (η : (ℤ → ShellField d) → Vec d), AEMeasurable η M.P.toMeasure →
  ∀ ξ : Vec d, euclideanNorm ξ = 1 →
    eLpNorm' (fun ω ↦ ENNReal.ofReal (euclideanNorm (η ω - ξ))) (32 * t) M.P.toMeasure ≤
      ENNReal.ofReal (Cη * Real.sqrt (t * γ * blockLength γ)) →
    let X := fun ω ↦ ENNReal.ofReal (freshComparisonGradientSize M z x m i L ω (η ω))
    let Z := fun ω ↦ ENNReal.ofReal (freshComparisonError M J z x m i L hx ω (η ω) ξ)
    AEMeasurable X M.P.toMeasure ∧ eLpNorm' X (16 * t) M.P.toMeasure ≤ ENNReal.ofReal D ∧
      AEMeasurable Z M.P.toMeasure ∧ eLpNorm' Z (16 * t) M.P.toMeasure ≤
        ENNReal.ofReal (D * (blockLength γ : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (t * γ)) := by
  obtain ⟨a₀, ha₀, Hmax⟩ := local_coarse_maximum_moment_le d hd J hJ cstar hcstar.1 hcstar.2
  obtain ⟨b, b₀, β, hb, hb₀, hβ, hβb, Hsize⟩ :=
    freshShellDerivativeNorm_moment_le d hd J hJ cstar hcstar
  obtain ⟨s₀, hs₀, σ₀, hσ₀, hσs, Hsig⟩ := sigmaBar_comparison_on_local_gap d hd J cstar hcstar
  obtain ⟨c₀, hc₀, Heng⟩ := e_local_energy_osc
  obtain ⟨o₀, ho₀, Hosc⟩ := e_local_osc_defect
  let C₀ : ℝ := max a₀ (max b₀ (max s₀ (max c₀ o₀)))
  have hC₀ : max 256 (3 * (J : ℝ)) ≤ C₀ := ha₀.trans (le_max_left _ _)
  have hCpos : 0 < C₀ :=
    (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hC₀)
  refine ⟨C₀, hC₀, ?_⟩
  intro A Cη hA hCη
  obtain ⟨a, α, ha, hα, hαa, Hmax⟩ := Hmax A hA
  obtain ⟨_K, c, χ, _hK, hc, hχ, hχc, Heng⟩ := Heng (16 * A) (by linarith)
  obtain ⟨o, δ, ho, hδ, hδo, Hosc⟩ := Hosc (16 * A) (by linarith)
  obtain ⟨S, hS, HS⟩ := slope_moment_le A Cη hA hCη
  let γ₀ : ℝ := min C₀⁻¹ (min α (min β (min σ₀ (min χ δ))))
  let D : ℝ := 1 + 2 * c * S + 4 * b + 2 * a + Cη + 4 * (1 + 3 * J) * o * S + 4 * c * S
  refine ⟨D, γ₀, ?_, ?_, min_le_left _ _, ?_⟩
  · dsimp [D]
    positivity
  · dsimp [γ₀]
    positivity
  intro γ hγ hγ₀ p hp hph M hM hrot t ht htA z x m i L hm hgap hshort hLi him hx hsub
    η hη ξ hξ hslope X Z
  let q := freshComparisonWindow z x m i
  let Q := cube q.1 q.2
  let μ := M.P.toMeasure
  let h := (blockLength γ : ℝ)
  let r := 16 * t
  have hr : 1 ≤ r := by dsimp [r]; linarith
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hh : 1 ≤ h := by
    dsimp only [h]
    exact_mod_cast (show 1 ≤ blockLength γ by
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 3 * (J : ℤ) by positivity)
        (show blockLength γ ≤ 0 by omega)
      omega)
  have hh0 : 0 ≤ h := zero_le_one.trans hh
  have hparam {K : ℝ} (hK : max 256 (3 * (J : ℝ)) ≤ K) (hle : K ≤ C₀) :
      p ^ 2 * γ * blockLength γ ≤ K⁻¹ :=
    hph.trans (inv_anti₀ ((by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hK)) hle)
  have ha' := hγ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hb' := hγ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hs' := hγ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hc' := hγ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have ho' := hγ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hqa : L < q.2 ∧ q.2 ≤ m := by dsimp [q, freshComparisonWindow]; split_ifs <;> omega
  have hqscope : (q.1 ∈ cube z (m - 2) ∧ q.2 < m) ∨ (q.1 = z ∧ q.2 = m) := by
    dsimp [q, freshComparisonWindow]
    split_ifs with hi
    · exact Or.inl ⟨hx, by omega⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hqgap : ((m - q.2 : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) := by
    refine le_trans ?_ hshort
    exact_mod_cast (show m - q.2 ≤ 3 * (J : ℤ) * blockLength γ by omega)
  have hqorder : r ≤ (16 * A) * p := by
    dsimp [r]
    linarith only [mul_le_mul_of_nonneg_left htA (show (0 : ℝ) ≤ 16 by norm_num)]
  let norm (v : Vec d) := Book.Ch02.vecNorm v
  have hnorm (v : Vec d) : norm v = euclideanNorm v := by
    dsimp [norm]
    rw [euclideanNorm, ← Book.Ch02.vecNorm_sq_eq_vecNormSq, Real.sqrt_sq (Book.Ch02.vecNorm_nonneg v)]
  let N := fun ω ↦ ENNReal.ofReal (norm (η ω))
  let Y := fun ω ↦ ENNReal.ofReal (euclideanNorm (η ω - ξ))
  have hN : AEMeasurable N μ :=
    ((Provider.Diffusivity.Corrector.continuous_euclideanNorm.measurable.comp_aemeasurable hη).ennreal_ofReal
      ).congr (Filter.Eventually.of_forall fun ω ↦ congrArg ENNReal.ofReal (hnorm (η ω)).symm)
  have hY : AEMeasurable Y μ :=
    (Provider.Diffusivity.Corrector.continuous_euclideanNorm.measurable.comp_aemeasurable
       (hη.sub aemeasurable_const)).ennreal_ofReal
  have hNbound : eLpNorm' N (2 * r) μ ≤ ENNReal.ofReal S := by
    simpa only [r, show (2 : ℝ) * (16 * t) = 32 * t by ring, eLpNorm'_eq_lintegral_enorm,
      enorm_eq_self] using HS μ C₀ γ p t ((le_max_left _ _).trans hC₀) hγ
        (hγ₀.trans (min_le_left _ _)) hp hph ht htA η ξ hη (by rw [← hnorm] at hξ; exact hξ)
        (by
          change (∫⁻ ω, ENNReal.ofReal (norm (η ω - ξ)) ^ (32 * t) ∂μ) ^ (1 / (32 * t)) ≤ _
          simpa only [hnorm, eLpNorm'_eq_lintegral_enorm, enorm_eq_self] using hslope)
  have hYbound : eLpNorm' Y r μ ≤ ENNReal.ofReal (Cη * Real.sqrt (t * γ * h)) :=
    (eLpNorm'_le_eLpNorm'_of_exponent_le hr0 (by dsimp [r]; linarith) μ hY.aestronglyMeasurable
      ).trans hslope
  have hC0s : s₀ ≤ C₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC0c : c₀ ≤ C₀ := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hC0o : o₀ ≤ C₀ := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hσ := (Hsig γ hγ hs' p hp (hparam hs₀ hC0s) M hM hrot L q.2 (by omega)
    (le_trans (sub_le_sub_right hqa.2 L) hgap)).2.1
  let : NeZero d := ⟨by omega⟩
  let U := fun ω ↦ (Maximal.harmonicCubeSobolev M z m ω (η ω)).restrict
    (Model.cube_isDomain q.1 q.2).1 (freshComparisonWindow_subset z x m i hx)
  let G := fun ω ↦ ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M q.2) *
    vectorNormalizedL2On Q (harmonicCubeGrad M z m ω (η ω)))
  let R := fun ω ↦ ENNReal.ofReal (Maximal.localHarmonicResidual q.1 q.2 (U ω))
  let O := fun ω ↦ oscillationScaled q.2 Q (fun y ↦ harmonicCubeFun M z m ω (η ω) y - vecDot (η ω) y)
  have heng := (Heng γ hγ hc' p hp (hparam hc₀ hC0c) M hM hrot z q.1 m q.2
    (by omega) hqgap hqscope η hη r hr hqorder)
  have heng' : eLpNorm' G r μ + eLpNorm' R r μ / ENNReal.ofReal (Real.sqrt (r * γ)) ≤
      ENNReal.ofReal (c * S) := by
    exact heng.1.trans (heng.2.trans ((mul_le_mul' le_rfl hNbound).trans_eq
      (ENNReal.ofReal_mul (by positivity)).symm))
  have hGb : eLpNorm' G r μ ≤ ENNReal.ofReal (c * S) :=
    le_trans le_self_add heng'
  have hRb : eLpNorm' R r μ ≤ ENNReal.ofReal (c * S * Real.sqrt (r * γ)) := by
    have hh := le_trans le_add_self heng'
    have hpos : 0 < Real.sqrt (r * γ) := Real.sqrt_pos.2 (mul_pos hr0 hγ)
    rw [ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top).mp hh
  have hηcomp := hη.comp_quasiMeasurePreserving (measurePreserving_shellB_completion μ).quasiMeasurePreserving
  have hMdata := Maximal.affine_cube_quantities_aemeasurable M z m Q (Model.cube_isDomain q.1 q.2).1
    (freshComparisonWindow_subset z x m i hx) q.2 η hηcomp
  have hGmeas : AEMeasurable G μ :=
    (fresh_measurable_of_completion (μ := μ) hMdata.2.1).const_mul _ |>.ennreal_ofReal
  have hRmeas : AEMeasurable R μ := by
    refine fresh_measurable_of_completion (μ := μ) ?_
    have h := ((Maximal.harmonicCorrectionL2 q.1 q.2).continuous.comp_aestronglyMeasurable
      hMdata.2.2.1).norm.aemeasurable
    refine ((h.const_mul ((3 : ℝ) ^ (-q.2))).div_const (Real.sqrt (volume Q).toReal)
      ).ennreal_ofReal.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact congrArg ENNReal.ofReal (Maximal.localHarmonicResidual_eq_norm_correction q.1 q.2 (U ω)).symm
  have hσL : 0 < sigmaBar M L := (Annealed.sigmaBar M L).2
  have hσq : 0 < sigmaBar M q.2 := (Annealed.sigmaBar M q.2).2
  let k := Real.sqrt (sigmaBar M q.2 / sigmaBar M L)
  have hk : k ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.sqrt_le_sqrt
    exact (div_le_iff₀ hσL).2 (by norm_num; exact hσ)
  have hXeq : X = (fun _ ↦ 1) + fun ω ↦ ENNReal.ofReal k * G ω := by
    funext ω
    have hn := normalizedL2On_nonneg Q (fun y ↦ euclideanNorm (harmonicCubeGrad M z m ω (η ω) y))
    have he : Real.sqrt (M.nu / sigmaBar M L) = k * Real.sqrt (M.nu / sigmaBar M q.2) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp
    unfold X freshComparisonGradientSize
    change ENNReal.ofReal (1 + Real.sqrt (M.nu / sigmaBar M L) *
      vectorNormalizedL2On Q (harmonicCubeGrad M z m ω (η ω))) = _
    rw [he, mul_assoc, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_mul (by positivity)]
    simp only [ENNReal.ofReal_one, Pi.add_apply, G]
  have hXb : eLpNorm' X r μ ≤ ENNReal.ofReal D := by
    rw [hXeq]
    refine (fresh_moment_add_le hr aemeasurable_const (hGmeas.const_mul _)).trans ?_
    rw [eLpNorm'_const_of_isProbabilityMeasure _ hr0, enorm_eq_self,
      eLpNorm'_ennreal_const_mul hGmeas _ hr0]
    refine (add_le_add le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal hk) hGb)).trans ?_
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [D]
    have h₁ : 0 ≤ 4 * b + 2 * a + Cη + 4 * (1 + 3 * (J : ℝ)) * o * S + 4 * c * S := by positivity
    linarith only [h₁]
  let K := fun ω ↦ ENNReal.ofReal (freshShellDerivativeNorm M z L m ω)
  let F (c : Vec d) (j : ℤ) := fun (k : {k // k ∈ cellIndex d L j}) (ω : ℤ → ShellField d) ↦
    homogenizationError (c + (3 : ℝ) ^ L • fun a ↦ (k.1 a : ℝ)) L (1 / (J : ℝ))
      (coeffField M.nu L ω) (sigmaBar M L)
  let P := fun ω ↦ (⨆ k, ENNReal.ofReal (F q.1 q.2 k ω)) ⊔ (⨆ k, ENNReal.ofReal (F x i k ω))
  let O' := fun ω ↦ ENNReal.ofReal (O ω)
  have hK : AEMeasurable K μ := (measurable_freshShellDerivativeNorm M z L m).ennreal_ofReal.aemeasurable
  have hKb : eLpNorm' K r μ ≤ ENNReal.ofReal (b * h ^ (3 / 2 : ℝ) * Real.sqrt (r * γ)) := by
    simpa only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self, K, freshShellDerivativeNorm, h, μ] using
      Hsize γ hγ hb' p hp
        (hparam hb₀ ((le_max_left _ _).trans (le_max_right _ _))) M hM hrot z L m (by omega) hgap r hr
  have hP : AEMeasurable P μ ∧ eLpNorm' P r μ ≤ ENNReal.ofReal (a * Real.sqrt ((t + h) * γ)) := by
    have hm := Hmax γ hγ ha' p hp (hparam ha₀ (le_max_left _ _)) M hM hrot z x m L i hLi him hgap
      hshort t ht htA
    let P₀ (c : Vec d) (k : ℤ) := fun ω ↦
      (⨆ j, ENNReal.ofReal (F c k j ω)) ⊔ (⨆ j, ENNReal.ofReal (F x i j ω))
    have hq₁ : q.1 = if i ≤ m - 2 then x else z := by dsimp [q, freshComparisonWindow]; split_ifs <;> rfl
    have hq₂ : q.2 = if i ≤ m - 2 then i + 1 else m := by dsimp [q, freshComparisonWindow]; split_ifs <;> rfl
    change AEMeasurable (P₀ q.1 q.2) μ ∧ eLpNorm' (P₀ q.1 q.2) r μ ≤ _
    rw [hq₁, hq₂]
    simpa only [P₀, F, μ, r, h, eLpNorm'_eq_lintegral_enorm, enorm_eq_self] using hm
  have hO : AEMeasurable O' μ ∧
      eLpNorm' O' r μ ≤ ENNReal.ofReal (o * (1 + ((m - q.2 : ℤ) : ℝ)) * Real.sqrt (r * γ) * S) := by
    obtain ⟨hmeas, hb⟩ := Hosc γ hγ ho' p hp (hparam ho₀ hC0o) M hM hrot z q.1 m q.2
      (by omega) hqgap hqscope η hη r hr hqorder
    refine ⟨hmeas.ennreal_ofReal, ?_⟩
    have H : eLpNorm' O' r μ ≤ ENNReal.ofReal
        (o * (1 + ((m - q.2 : ℤ) : ℝ)) * Real.sqrt (r * γ)) * eLpNorm' N (2 * r) μ := by
      simpa only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self] using hb
    have hgap0 : 0 ≤ ((m - q.2 : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hqa.2
    rw [ENNReal.ofReal_mul (by positivity)]
    exact H.trans (mul_le_mul' le_rfl hNbound)
  have hRvalue (ω : ℤ → ShellField d) :
      Maximal.localHarmonicResidual q.1 q.2 (U ω) =
        (3 : ℝ) ^ (-q.2) * normalizedL2On Q
          (ZeroTraceSobolev.toL2 (freshComparisonHarmonicDefect M z x m i hx ω (η ω))) := by
    obtain ⟨H, _, hrep, hval, _⟩ := exists_fresh_harmonic_replacement M z x m i hx ω (η ω)
    unfold Maximal.localHarmonicResidual
    apply congrArg ((3 : ℝ) ^ (-q.2) * ·)
    apply Algsuperdiff.Section4.Provider.Schauder.normalizedL2On_congr_ae
    filter_upwards [hrep, hval] with y h₁ h₂
    change (U ω) y - Maximal.localHarmonicReplacement q.1 q.2 (U ω) y = _
    rw [← h₁, h₂]
    ring
  have hZeq : Z = K + P + Y + O' + R := by
    have hf (k : ℤ) (hk : L ≤ k) : (cellIndex d L k).Finite :=
      Set.finite_of_ncard_ne_zero (by rw [Prelim.ncard_cellIndex hk]; positivity)
    let : Finite {j // j ∈ cellIndex d L q.2} := hf q.2 hqa.1.le
    let : Finite {j // j ∈ cellIndex d L i} := hf i hLi.le
    funext ω
    have hk : 0 ≤ freshShellDerivativeNorm M z L m ω := by
      let T := ShellField.translate z (ShellField.sum (Finset.Ioc L m) ω)
      have := Cutoff.localCubeControl_nonneg m T
      have := localCubeDerivNorm_nonneg m T
      have := localCubeSecondDerivNorm_nonneg m T
      change 0 ≤ (sigmaBar M L)⁻¹ * (Cutoff.localCubeControl m T + _ * localCubeDerivNorm m T + _ *
        localCubeSecondDerivNorm m T)
      positivity
    have hp (c : Vec d) (j : ℤ) : 0 ≤ ⨆ k, F c j k ω := Real.iSup_nonneg fun _ ↦ Real.sqrt_nonneg _
    have ho : 0 ≤ O ω := oscillationScaled_nonneg _ _ _
    have hr : 0 ≤ Maximal.localHarmonicResidual q.1 q.2 (U ω) :=
      mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
    change ENNReal.ofReal (freshShellDerivativeNorm M z L m ω +
      max (⨆ k, F q.1 q.2 k ω) (⨆ k, F x i k ω) + euclideanNorm (η ω - ξ) + O ω + _) = _
    have hm : 0 ≤ max (⨆ k, F q.1 q.2 k ω) (⨆ k, F x i k ω) := (hp q.1 q.2).trans (le_max_left _ _)
    have hdiff := euclideanNorm_nonneg (η ω - ξ)
    rw [← hRvalue ω, ENNReal.ofReal_add (by positivity) hr, ENNReal.ofReal_add (by positivity) ho,
      ENNReal.ofReal_add (by positivity) hdiff, ENNReal.ofReal_add hk hm,
      ENNReal.ofReal_max, fresh_ofReal_ciSup, fresh_ofReal_ciSup]
    rfl
  refine ⟨hXeq.symm ▸ (aemeasurable_const.add (hGmeas.const_mul _)), hXb, ?_, ?_⟩
  · rw [hZeq]
    exact (((hK.add hP.1).add hY).add hO.1).add hRmeas
  · rw [hZeq]
    have hgap0 : 0 ≤ ((m - q.2 : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hqa.2
    have hm := (((fresh_moment_add_le hr (((hK.add hP.1).add hY).add hO.1) hRmeas).trans
      (add_le_add (fresh_moment_add_le hr ((hK.add hP.1).add hY) hO.1) le_rfl)).trans
      (add_le_add (add_le_add (fresh_moment_add_le hr (hK.add hP.1) hY) le_rfl) le_rfl)).trans
      (add_le_add (add_le_add (add_le_add (fresh_moment_add_le hr hK hP.1) le_rfl) le_rfl) le_rfl)
    refine hm.trans ((add_le_add (add_le_add (add_le_add (add_le_add hKb hP.2) hYbound)
      hO.2) hRb).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    let T := h ^ (3 / 2 : ℝ) * Real.sqrt (t * γ)
    have hT : 0 ≤ T := by positivity
    have hT' : h * Real.sqrt (t * γ) ≤ T := by
      dsimp [T]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      calc
        h = h ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hh (by norm_num)
    have hT'' : Real.sqrt (t * γ) ≤ T :=
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) hh).trans hT'
    have hrroot : Real.sqrt (r * γ) = 4 * Real.sqrt (t * γ) := by
      rw [show r * γ = 16 * (t * γ) by dsimp [r]; ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), show Real.sqrt (16 : ℝ) = 4 by rw [← show (4 : ℝ) ^ 2 = 16 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hh' : Real.sqrt h ≤ h := by
      calc
        _ = h ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
        _ ≤ h ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hh (by norm_num)
        _ = h := Real.rpow_one h
    have hY' : Real.sqrt (t * γ * h) ≤ T := by
      rw [Real.sqrt_mul (by positivity)]
      exact (mul_le_mul_of_nonneg_left hh' (Real.sqrt_nonneg _)).trans (by rw [mul_comm]; exact hT')
    have hP' : Real.sqrt ((t + h) * γ) ≤ 2 * T := by
      have hth : (t + h) ≤ 4 * h ^ 2 * t := by
        have h1 := mul_le_mul_of_nonneg_left hh ht0.le
        have h2 := mul_le_mul_of_nonneg_left ht (show 0 ≤ h by linarith)
        have h3 := mul_le_mul_of_nonneg_right hh (show 0 ≤ h * t by positivity)
        have h4 : 0 ≤ h ^ 2 * t := by positivity
        nlinarith only [h1, h2, h3, h4]
      refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hth hγ.le)).trans ?_
      rw [show 4 * h ^ 2 * t * γ = (2 * h) ^ 2 * (t * γ) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_left hT' (by norm_num)
    have hg : ((m - q.2 : ℤ) : ℝ) ≤ 3 * (J : ℝ) * h := by
      dsimp only [h]
      exact_mod_cast (show m - q.2 ≤ 3 * (J : ℤ) * blockLength γ by omega)
    have hhg : 1 + ((m - q.2 : ℤ) : ℝ) ≤ (1 + 3 * (J : ℝ)) * h := by
      linarith only [hg, hh]
    rw [hrroot]
    have hb' : b * h ^ (3 / 2 : ℝ) * (4 * Real.sqrt (t * γ)) = (4 * b) * T := by dsimp [T]; ring
    rw [hb']
    have hO' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhg (zero_le_one.trans ho))
      (show 0 ≤ 4 * Real.sqrt (t * γ) * S by positivity)
    have hO'' := mul_le_mul_of_nonneg_left hT'
      (show 0 ≤ 4 * (1 + 3 * (J : ℝ)) * o * S by positivity)
    change _ ≤ D * h ^ (3 / 2 : ℝ) * Real.sqrt (t * γ)
    rw [mul_assoc D]
    change _ ≤ D * T
    dsimp only [D]
    nlinarith only [hT, hO', hO'', mul_le_mul_of_nonneg_left hP' (zero_le_one.trans ha),
      mul_le_mul_of_nonneg_left hY' hCη, mul_le_mul_of_nonneg_left hT''
        (show 0 ≤ 4 * c * S by positivity), show 0 ≤ 2 * c * S * T by positivity]

end AZCondensed.Local
