module

public import LagrangianIntermittency.Frozen.cutoffDiffusion_spec
public import LagrangianIntermittency.Frozen.Defs.pathDissipation
public import LagrangianIntermittency.Frozen.Defs.startAverage
import LagrangianIntermittency.Paths.Measurable.Path
import SpontaneousStochasticity.Invariance.ViscousMeasure
import SpontaneousStochasticity.Reversal.Mean
import SpontaneousStochasticity.Tight.DiscountedExit
import SpontaneousStochasticity.Viscous.Assembly.PathLawMeasurable

/-!
# Independence of `A_t` from the representative of the gradient (*Lagrangian intermittency*, Lemma 7.3, 07:78)

For every sample, `∫_S 𝔼^x[A_t^q] dx`, `S ⊆ U`, does not change when the gradient field is changed
on a Lebesgue-null set. On `Ω_♮` the diffusion preserves Lebesgue measure (SS), so for almost every
starting point the path spends zero time in a null set; off `Ω_♮` the path is constant.
-/

public section

open MeasureTheory MarkovProcess SpontaneousStochasticity SpontaneousStochasticity.Viscous
  AnomalousScaling Algsuperdiff.Frozen.Assumptions Homogenization
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Paths

variable {d : ℕ}

/-- A diffusion that preserves Lebesgue measure spends, from almost every starting point, no time
in a Lebesgue-null set. -/
theorem ae_ae_lintegral_indicator_eq_zero {L : Vec d → PathLaw d}
    (hL : Measurable fun x ↦ (L x).toMeasure)
    (hinv : ∀ (t : ℝ≥0) (f : Vec d → ℝ≥0∞), Measurable f →
      (∫⁻ x : Vec d, ∫⁻ w, f (w t) ∂(L x).toMeasure) = ∫⁻ x, f x)
    {N : Set (Vec d)} (hN : MeasurableSet N) (h0 : volume N = 0) (t : ℝ≥0) :
    ∀ᵐ x : Vec d, ∀ᵐ w ∂(L x).toMeasure,
      ∫⁻ s in Set.Ico (0 : ℝ) t, N.indicator 1 (w s.toNNReal) = (0 : ℝ≥0∞) := by
  let κ : ProbabilityTheory.Kernel (Vec d) (ContinuousPath (Vec d)) := ⟨fun x ↦ (L x).toMeasure, hL⟩
  have : ProbabilityTheory.IsMarkovKernel κ := ⟨fun x ↦ (L x).2⟩
  set f : Vec d → ℝ≥0∞ := N.indicator 1 with hf_def
  have hf : Measurable f := measurable_const.indicator hN
  have hF : Measurable fun z : ContinuousPath (Vec d) × ℝ ↦ f (z.1 z.2.toNNReal) :=
    hf.comp (continuous_eval.measurable.comp
      (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd)))
  have hG : Measurable fun w : ContinuousPath (Vec d) ↦
      ∫⁻ s in Set.Ico (0 : ℝ) t, f (w s.toNNReal) :=
    hF.lintegral_prod_right' (ν := volume.restrict (Set.Ico (0 : ℝ) t))
  have hzero : ∫⁻ x, ∫⁻ w, (∫⁻ s in Set.Ico (0 : ℝ) t, f (w s.toNNReal)) ∂κ x = 0 := by
    have hswap : ∀ x, ∫⁻ w, (∫⁻ s in Set.Ico (0 : ℝ) t, f (w s.toNNReal)) ∂κ x =
        ∫⁻ s in Set.Ico (0 : ℝ) t, ∫⁻ w, f (w s.toNNReal) ∂κ x :=
      fun x ↦ lintegral_lintegral_swap hF.aemeasurable
    have hm : Measurable fun z : Vec d × ℝ ↦ ∫⁻ w, f (w z.2.toNNReal) ∂κ z.1 :=
      (hF.comp (measurable_snd.prodMk
        (measurable_snd.comp measurable_fst))).lintegral_kernel_prod_right'
        (κ := κ.comap Prod.fst measurable_fst)
    simp_rw [hswap]
    rw [lintegral_lintegral_swap hm.aemeasurable]
    have hs : ∀ s : ℝ, ∫⁻ x, ∫⁻ w, f (w s.toNNReal) ∂κ x = 0 := fun s ↦ by
      refine (hinv s.toNNReal f hf).trans ?_
      rw [hf_def, lintegral_indicator_one hN, h0]
    simp [hs]
  rw [lintegral_eq_zero_iff (hG.lintegral_kernel (κ := κ))] at hzero
  filter_upwards [hzero] with x hx
  exact (lintegral_eq_zero_iff hG).1 hx

/-- **Lemma 7.3, last assertion**, for any function `Φ` of `A_t`: `∫_S 𝔼^x[Φ(A_t)] dx` for `S ⊆ U`
does not depend on the representative of the gradient field on `U`, for any sample. -/
theorem startAverage_comp_pathDissipation_congr (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (ω : ℤ → ShellField d) {U S : Set (Vec d)} (hU : IsOpen U)
    (hSU : S ⊆ U) (νA : ℝ) {g₁ g₂ : Vec d → Vec d} (h : g₁ =ᵐ[volume.restrict U] g₂) (t : ℝ≥0)
    (Φ : ℝ≥0∞ → ℝ≥0∞) :
    startAverage (cutoffDiffusion hd hγ ν m ω) S (fun w ↦ Φ (pathDissipation U νA g₁ t w)) =
      startAverage (cutoffDiffusion hd hγ ν m ω) S (fun w ↦ Φ (pathDissipation U νA g₂ t w)) := by
  unfold startAverage
  congr 1
  refine lintegral_congr_ae ?_
  have hS : ∀ᵐ x ∂volume.restrict S, g₁ x = g₂ x := ae_restrict_of_ae_restrict_of_subset hSU h
  by_cases hω : ω ∈ OmegaReg d γ
  · set j : OmegaReg d γ := ⟨truncateShells m ω, truncateShells_mem_omegaReg m hω⟩ with hj
    have hlaw : livePathLawFor hd hγ j ν = cutoffDiffusion hd hγ ν m ω :=
      ((cutoffDiffusion_spec hd hγ ν m ω).1 hω).2 _ (livePathLawFor_isViscousPathFamily hd hγ j ν)
    obtain ⟨N, hsub, hN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
    have hmeas : Measurable fun x ↦ (livePathLawFor hd hγ j ν x).toMeasure :=
      (Reversal.measurable_reversal_toMeasure (measurable_uncurry_viscousPathLaw hd hγ ν)).comp
        (measurable_const.prodMk measurable_id : Measurable fun x : Vec d ↦ (j, x))
    have hzero := ae_ae_lintegral_indicator_eq_zero hmeas
      (Invariance.diss_viscous_lebesgue_invariance hd hγ j ν) (hN.inter hU.measurableSet)
      (by rwa [← Measure.restrict_apply hN]) t
    rw [hlaw] at hzero
    filter_upwards [ae_restrict_of_ae hzero] with x hx
    refine lintegral_congr_ae ?_
    filter_upwards [hx] with w hw
    congr 1
    unfold pathDissipation
    refine setLIntegral_congr_fun_ae measurableSet_Ico ?_
    have hT : stoppedTime U t w ≤ t := by
      unfold stoppedTime
      exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top (min_le_left _ _)).trans (by simp)
    have h1 : ∀ᵐ s ∂volume, s ∈ Set.Ico (0 : ℝ) t →
        (N ∩ U).indicator (1 : Vec d → ℝ≥0∞) (w s.toNNReal) = 0 := by
      refine (ae_restrict_iff' measurableSet_Ico).1 ((lintegral_eq_zero_iff ?_).1 hw)
      exact (measurable_const.indicator (hN.inter hU.measurableSet)).comp
        (w.continuous.measurable.comp measurable_real_toNNReal)
    filter_upwards [h1] with s hs hsT
    have hst : s ∈ Set.Ico (0 : ℝ) t := ⟨hsT.1, hsT.2.trans_le (NNReal.coe_le_coe.2 hT)⟩
    have hmem : w s.toNNReal ∈ U := by
      refine ContinuousPath.mem_of_lt_exitTime U w s.toNNReal ?_
      have hlt : s.toNNReal < stoppedTime U t w :=
        (Real.toNNReal_lt_iff_lt_coe hsT.1).2 hsT.2
      refine lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hlt) ?_
      unfold stoppedTime
      exact ENNReal.coe_toNNReal_le_self.trans (min_le_right _ _)
    have hnN : w s.toNNReal ∉ N := fun hn ↦ by
      have := hs hst
      rw [Set.indicator_of_mem (show w s.toNNReal ∈ N ∩ U from ⟨hn, hmem⟩)] at this
      exact one_ne_zero this
    have : g₁ (w s.toNNReal) = g₂ (w s.toNNReal) := by
      by_contra hne
      exact hnN (hsub hne)
    rw [this]
  · filter_upwards [hS] with x hx
    rw [(cutoffDiffusion_spec hd hγ ν m ω).2 hω x]
    change ∫⁻ w, _ ∂Measure.dirac _ = ∫⁻ w, _ ∂Measure.dirac _
    rw [lintegral_dirac, lintegral_dirac]
    simp only [pathDissipation, ContinuousMap.const_apply, hx]

/-- `∫_S 𝔼^x[A_t^q] dx` does not depend on the representative of the gradient field. -/
theorem startAverage_pathDissipation_congr (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (ω : ℤ → ShellField d) {U S : Set (Vec d)} (hU : IsOpen U)
    (hSU : S ⊆ U) (νA : ℝ) {g₁ g₂ : Vec d → Vec d} (h : g₁ =ᵐ[volume.restrict U] g₂) (t : ℝ≥0)
    (q : ℝ) :
    startAverage (cutoffDiffusion hd hγ ν m ω) S (fun w ↦ pathDissipation U νA g₁ t w ^ q) =
      startAverage (cutoffDiffusion hd hγ ν m ω) S (fun w ↦ pathDissipation U νA g₂ t w ^ q) :=
  startAverage_comp_pathDissipation_congr hd hγ ν m ω hU hSU νA h t (· ^ q)

end LagrangianIntermittency.Paths
