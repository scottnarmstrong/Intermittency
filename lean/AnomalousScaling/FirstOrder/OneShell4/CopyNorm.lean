module

public import AnomalousScaling.FirstOrder.OneShell3.Probability
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Frozen.Defs.sigmaLE
import AnomalousScaling.Root.Defs.Measurability
import AnomalousScaling.SecondOrder.Slopes.Data

/-!
# Integrating the two copies

A conditional bound on the product law over the lower coordinates yields the
bound for the iterated copy norm under the completed original law.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- Transfer the conditional (L^{16}) estimate for the centred term to the
conditional (L^4) norm of the iterated copy (L^4) norm. -/
theorem oneShell_band_condNorm_of_prod {d : ℕ} (M : ABKModel d) (L' k : ℤ)
    {c : (ℤ → ShellField d) × ShellField d × ShellField d → ℝ≥0∞}
    (hc : Measurable c) {b : ℝ≥0∞} :
    let ν := M.P.toMeasure.map fun ω : ℤ → ShellField d ↦ ω k
    let μ := M.P.toMeasure.prod (ν.prod ν)
    let mΩ : MeasurableSpace ((ℤ → ShellField d) × ShellField d × ShellField d) := inferInstance
    let G := MeasurableSpace.comap
      (fun (p : (ℤ → ShellField d) × ShellField d × ShellField d) (l : Set.Iic L') ↦ p.1 l)
      inferInstance
    (@foCondNorm _ mΩ G μ 16 c ≤ᵐ[μ] fun _ ↦ b) →
    @foCondNorm _ (Root.completedSigma M) (sigmaLE M L' Set.univ) (Root.completedLaw M) 4
        (fun ω ↦ (∫⁻ x, ∫⁻ y, c (ω, x, y) ^ (4 : ℝ) ∂ν ∂ν) ^ (1 / 4 : ℝ))
      ≤ᵐ[Root.completedLaw M] fun _ ↦ b := by
  intro ν μ mΩ G h
  let : MeasurableSpace ((ℤ → ShellField d) × ShellField d × ShellField d) := mΩ
  have hmk : Measurable fun ω : ℤ → ShellField d ↦ ω k := measurable_pi_apply k
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hmk.aemeasurable).2
    inferInstance
  let P := M.P.toMeasure
  let Ω := (ℤ → ShellField d) × ShellField d × ShellField d
  let R := fun (ω : ℤ → ShellField d) (l : Set.Iic L') ↦ ω l
  have hR : Measurable R := Measurable.of_eval fun l ↦ measurable_pi_apply l.1
  have hG : G ≤ mΩ := (hR.comp measurable_fst).comap_le
  let H := fun ω ↦ ∫⁻ x, ∫⁻ y, c (ω, x, y) ^ (4 : ℝ) ∂ν ∂ν
  have hc4 := hc.pow_const (4 : ℝ)
  have hHm : Measurable H := by
    have hm : Measurable fun q : ((ℤ → ShellField d) × ShellField d) × ShellField d ↦
        c (q.1.1, q.1.2, q.2) ^ (4 : ℝ) :=
      hc4.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact (hm.lintegral_prod_right' (ν := ν)).lintegral_prod_right' (ν := ν)
  refine os3_foCondNorm_le (Root.sigmaLE_le_completedSigma M L' Set.univ) (by norm_num)
    fun A hA ↦ ?_
  obtain ⟨A₀, hA₀, hAA⟩ := os3_exists_ae_eq_of_completion (mΩ := MeasurableSpace.pi) (μ := P) hA
  have hlow : MeasurableSet[MeasurableSpace.comap R inferInstance] A₀ := by
    refine (iSup₂_le fun l hl ↦ iSup₂_le fun x _ ↦ ?_ :
      (⨆ l ≤ L', ⨆ x ∈ (Set.univ : Set (Vec d)),
        MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω l x) inferInstance) ≤ _) A₀ hA₀
    exact ((ShellField.measurable_eval x).comp (measurable_pi_apply (⟨l, hl⟩ : Set.Iic L'))
      |>.comp (comap_measurable R)).comap_le
  have hA₀m : MeasurableSet A₀ := hR.comap_le _ hlow
  have hprod : MeasurableSet[G] ((Prod.fst : Ω → ℤ → ShellField d) ⁻¹' A₀) := by
    obtain ⟨B, hB, rfl⟩ := hlow
    exact ⟨B, hB, rfl⟩
  have hBound := os3_eLpNorm_restrict_le hG hc h hprod
  have hp : (Prod.fst : Ω → ℤ → ShellField d) ⁻¹' A₀ = A₀ ×ˢ Set.univ := by
    ext p
    simp
  have hμA : μ ((Prod.fst : Ω → ℤ → ShellField d) ⁻¹' A₀) = P A₀ := by
    rw [hp, Measure.prod_prod, measure_univ, mul_one]
  rw [hμA, hp, ← Measure.prod_restrict, Measure.restrict_univ] at hBound
  have h1 : ∫⁻ ω in A, H ω ∂Root.completedLaw M = ∫⁻ ω in A₀, H ω ∂P := by
    have hAc : A =ᵐ[Root.completedLaw M] A₀ := hAA
    rw [setLIntegral_congr hAc,
      ← @lintegral_indicator _ (Root.completedSigma M) _ _ (Root.pi_le_completedSigma M _ hA₀m),
      AnomalousScaling.SecondOrder.so_lintegral_completedLaw M (hHm.indicator hA₀m).aemeasurable,
      lintegral_indicator hA₀m]
  have h2 : Root.completedLaw M A = P A₀ := measure_congr (μ := P) hAA
  change @lintegral _ (Root.completedSigma M) ((Root.completedLaw M).restrict A)
    (fun ω ↦ (H ω ^ (1 / 4 : ℝ)) ^ (4 : ℝ)) ≤ b ^ (4 : ℝ) * Root.completedLaw M A
  simp only [one_div, ENNReal.rpow_inv_rpow (by norm_num : (4 : ℝ) ≠ 0)]
  rw [h1, h2]
  have h4 := ENNReal.rpow_le_rpow hBound (show (0 : ℝ) ≤ 4 by norm_num)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      hc.aestronglyMeasurable, ENNReal.toReal_ofNat, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    one_div, ENNReal.rpow_inv_rpow (by norm_num), ENNReal.rpow_inv_rpow (by norm_num)] at h4
  simp only [enorm_eq_self] at h4
  rw [lintegral_prod _ hc4.aemeasurable] at h4
  refine le_of_eq_of_le (lintegral_congr fun ω ↦ ?_) h4
  have h5 : Measurable fun q : ShellField d × ShellField d ↦ c (ω, q) ^ (4 : ℝ) :=
    hc4.comp measurable_prodMk_left
  exact (lintegral_prod (μ := ν) (ν := ν) _ h5.aemeasurable).symm

end AnomalousScaling.FirstOrder
