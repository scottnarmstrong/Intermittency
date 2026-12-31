module

public import AnomalousScaling.Fresh.Shell.Average
public import AnomalousScaling.Frozen.Defs.sigmaLE
import AnomalousScaling.Fresh.Fresh.SecondMoments
import AnomalousScaling.Prelim.Shell.PointValue
import AnomalousScaling.Weighted.TransferB.Measurability
import Mathlib.Probability.Moments.Variance

/-! # Locality and second moments of the one-shell spatial averages

*The intermittent field*, 06-genealogy.tex:165,186. The localized average is measurable in the shell
restricted to its solution domain. The pointwise AZ second-moment comparison passes to spatial
averages by Jensen's inequality.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Fresh
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace IntermittentField.Variance

variable {d : ℕ} [NeZero d]

private theorem measurable_shellMatrix_restrict (M : ABKModel d) (k : ℤ)
    {U : Set (Vec d)} (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    {x : Vec d} (hx : x ∈ U) (ξ : Vec d) :
    Measurable[sigmaLE M k U] (fun ω : ℤ → ShellField d ↦
      matVecMul (oneShellMatrix hU (ω k) x) ξ) := by
  let Ω := ℤ → ShellField d
  let mΩ : MeasurableSpace Ω := sigmaLE M k U
  let F (ω : Ω) (y : Vec d) : HilbertVec d :=
    HilbertVec.ofVec (matVecMul (ω k y) ξ)
  have hc (ω : Ω) : Continuous (fun y : U ↦ F ω y) :=
    ((HilbertVec.ofVecL d).continuous.comp (continuous_oneShellForcing (ω k) ξ)).comp
      continuous_subtype_val
  have hm (y : U) : Measurable (fun ω ↦ F ω y) := by
    refine (HilbertVec.ofVecL d).continuous.measurable.comp (Measurable.of_eval fun i ↦ ?_)
    exact Finset.measurable_fun_sum _ fun j _ ↦
      (Weighted.measurable_shell_sigmaLE M (k := k) le_rfl y.property i j).mul_const (ξ j)
  have hj : Measurable (fun p : Ω × U ↦ F p.1 p.2) :=
    (measurable_uncurry_of_continuous_of_measurable (u := fun y : U ↦ fun ω ↦ F ω y)
      hc hm).comp measurable_swap
  let e : Ω × U → Ω × Vec d := Prod.map id Subtype.val
  have he : MeasurableEmbedding e :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe hU.1.measurableSet)
  obtain ⟨G, hG, hGe⟩ := he.exists_measurable_extend hj (fun _ ↦ ⟨0⟩)
  refine AnomalousScaling.Prelim.Shell.measurable_solutionGrad_id_continuous_eval hU
    (isUniformlyElliptic_one U) (fun ω y ↦ G (ω, y)) hG
    (fun ω ↦ oneShellForcing hU.2.1 (ω k) ξ) (fun ω ↦ ?_)
    (fun ω y ↦ matVecMul (oneShellMatrix hU (ω k) y) ξ)
    (fun ω ↦ continuousOn_oneShellMatrix_mulVec hU (ω k) ξ)
    (fun ω ↦ ?_) x hx
  swap
  · have hf : hilbertVectorL2ToVectorL2 (oneShellForcing hU.2.1 (ω k) ξ) =ᵐ[volume.restrict U]
        fun y ↦ matVecMul (ω k y) ξ := by
      filter_upwards [coeFn_hilbertVectorL2ToVectorL2 (oneShellForcing hU.2.1 (ω k) ξ),
        coeFn_oneShellForcing hU.2.1 (ω k) ξ] with y h1 h2
      rw [h1, h2, HilbertVec.toVec_ofVec]
    exact (oneShellMatrix_mulVec_ae hU (ω k) ξ).trans
      (solutionGrad_oneShell_ae hU (isUniformlyElliptic_one U) (ω k) ξ _ hf).symm
  filter_upwards [coeFn_oneShellForcing hU.2.1 (ω k) ξ, ae_restrict_mem hU.1.measurableSet]
    with y hy hyU
  exact hy.trans (congrFun hGe (ω, ⟨y, hyU⟩)).symm

/-- A one-shell spatial average over a subset of its solution domain is
measurable in the local shell σ-algebra. -/
theorem measurable_oneShellAverage_sigmaLE (M : ABKModel d) (k : ℤ) {U D : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (hD : MeasurableSet D) (hDU : D ⊆ U) :
    Measurable[sigmaLE M k U] (fun ω : ℤ → ShellField d ↦
      volumeAverageMat D (oneShellMatrix hU (ω k))) := by
  let Ω := ℤ → ShellField d
  let mΩ : MeasurableSpace Ω := sigmaLE M k U
  have : IsFiniteMeasure (volume.comap ((↑) : D → Vec d)) := ⟨by
    rw [comap_subtype_coe_apply hD, Set.image_univ, Subtype.range_coe]
    exact (measure_mono hDU).trans_lt hU.2.1.measure_lt_top⟩
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  let f (y : D) (ω : Ω) := oneShellMatrix hU (ω k) y i j
  have hc (ω : Ω) : Continuous (fun y ↦ f y ω) :=
    (continuousOn_oneShellMatrix_apply hU (ω k) i j).comp_continuous
      continuous_subtype_val fun y ↦ hDU y.property
  have hm (y : D) : Measurable (f y) := by
    simpa only [f, matVecMul, basisVec_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] using
      (measurable_shellMatrix_restrict M k hU (hDU y.property) (basisVec j)).eval (a := i)
  have hj := measurable_uncurry_of_continuous_of_measurable (u := f) hc hm
  have hint := (hj.stronglyMeasurable.integral_prod_left'
    (μ := volume.comap ((↑) : D → Vec d))).measurable.const_mul (volume D).toReal⁻¹
  convert hint using 1
  funext ω
  exact congrArg ((volume D).toReal⁻¹ * ·)
    (integral_subtype_comap hD (fun y ↦ oneShellMatrix hU (ω k) y i j)).symm

private theorem lintegral_entry_average_sub_le (M : ABKModel d) (k : ℤ)
    {U V D : Set (Vec d)} (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (hV : IsOpen V ∧ Bornology.IsBounded V ∧ V.Nonempty) (hD : MeasurableSet D)
    (hDU : D ⊆ U) (hDV : D ⊆ V) (hD0 : 0 < volume D) {b : ℝ≥0∞}
    (hb : ∀ y ∈ D, ∫⁻ ω : ℤ → ShellField d, ENNReal.ofReal
      (matrixOperatorNorm (oneShellMatrix hV (ω k) y - oneShellMatrix hU (ω k) y) ^ 2)
        ∂M.P.toMeasure ≤ b) (i j : Fin d) :
    ∫⁻ ω : ℤ → ShellField d, ENNReal.ofReal
      ((volumeAverageMat D (oneShellMatrix hV (ω k)) -
        volumeAverageMat D (oneShellMatrix hU (ω k))) i j ^ 2) ∂M.P.toMeasure ≤ b := by
  let Ω := ℤ → ShellField d
  let ν₀ := volume.comap ((↑) : D → Vec d)
  let ν : Measure D := (volume D)⁻¹ • ν₀
  have hDfin : volume D ≠ ⊤ :=
    ((measure_mono hDU).trans_lt hU.2.1.measure_lt_top).ne
  have : IsProbabilityMeasure ν := ⟨by
    simp only [ν, ν₀, Measure.smul_apply, smul_eq_mul, comap_subtype_coe_apply hD,
      Set.image_univ, Subtype.range_coe, ENNReal.inv_mul_cancel hD0.ne' hDfin]⟩
  let F (y : D) (ω : Ω) := oneShellMatrix hV (ω k) y i j - oneShellMatrix hU (ω k) y i j
  have hF : Measurable (Function.uncurry F) := by
    refine measurable_uncurry_of_continuous_of_measurable (u := F) (fun ω ↦ ?_) fun y ↦ ?_
    · exact (((continuousOn_oneShellMatrix_apply hV (ω k) i j).mono hDV).sub
        ((continuousOn_oneShellMatrix_apply hU (ω k) i j).mono hDU)).comp_continuous
          continuous_subtype_val fun y ↦ y.property
    · exact (((measurable_oneShellMatrix hV (hDV y.property) i j).sub
        (measurable_oneShellMatrix hU (hDU y.property) i j)).comp (measurable_pi_apply k))
  have hmem {W : Set (Vec d)} (hW : IsOpen W ∧ Bornology.IsBounded W ∧ W.Nonempty)
      (hDW : D ⊆ W) (ω : Ω) :
      MemLp (fun y : D ↦ oneShellMatrix hW (ω k) y i j) 2 ν := by
    have hh := (memLp_oneShellMatrix hW (ω k) i j).mono_measure (Measure.restrict_mono_set _ hDW)
    have hmap := (MeasurableEmbedding.subtype_coe hD).map_comap (μ := volume)
    rw [Subtype.range_coe_subtype] at hmap
    change Measure.map ((↑) : D → Vec d) ν₀ = volume.restrict D at hmap
    rw [← hmap] at hh
    exact ((memLp_map_measure_iff hh.aestronglyMeasurable measurable_subtype_coe.aemeasurable).1
      hh).smul_measure (ENNReal.inv_ne_top.mpr hD0.ne')
  have havg (ω : Ω) {W : Set (Vec d)} (hW : IsOpen W ∧ Bornology.IsBounded W ∧ W.Nonempty) :
      (∫ y : D, oneShellMatrix hW (ω k) y i j ∂ν) =
        volumeAverageMat D (oneShellMatrix hW (ω k)) i j := by
    dsimp only [ν, ν₀]
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    exact congrArg ((volume D).toReal⁻¹ * ·)
      (integral_subtype_comap hD (fun y ↦ oneShellMatrix hW (ω k) y i j))
  calc
    _ ≤ ∫⁻ ω : Ω, ∫⁻ y : D, ENNReal.ofReal (F y ω ^ 2) ∂ν ∂M.P.toMeasure := by
      apply lintegral_mono
      intro ω
      have hh : MemLp (fun y ↦ F y ω) 2 ν := (hmem hV hDV ω).sub (hmem hU hDU ω)
      have hs : (∫ y, F y ω ∂ν) ^ 2 ≤ ∫ y, F y ω ^ 2 ∂ν :=
        sub_nonneg.mp ((variance_eq_sub hh) ▸ variance_nonneg _ _)
      refine (ENNReal.ofReal_le_ofReal ?_).trans
        (ofReal_integral_eq_lintegral_ofReal hh.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)).le
      change ((volumeAverageMat D (oneShellMatrix hV (ω k)) -
          volumeAverageMat D (oneShellMatrix hU (ω k))) i j) ^ 2 ≤ ∫ y, F y ω ^ 2 ∂ν
      rw [show (volumeAverageMat D (oneShellMatrix hV (ω k)) -
          volumeAverageMat D (oneShellMatrix hU (ω k))) i j = ∫ y, F y ω ∂ν from by
        rw [Matrix.sub_apply, ← havg ω hV, ← havg ω hU]
        exact (integral_sub ((hmem hV hDV ω).integrable one_le_two)
          ((hmem hU hDU ω).integrable one_le_two)).symm]
      exact hs
    _ = ∫⁻ y : D, ∫⁻ ω : Ω, ENNReal.ofReal (F y ω ^ 2) ∂M.P.toMeasure ∂ν :=
      lintegral_lintegral_swap ((hF.pow_const 2).ennreal_ofReal.comp measurable_swap).aemeasurable
    _ ≤ ∫⁻ _y : D, b ∂ν := lintegral_mono fun y ↦ (lintegral_mono fun ω ↦
      ENNReal.ofReal_le_ofReal (by
        have hentry : |F y ω| ≤ _ := abs_entry_le_matrixOperatorNorm
          (oneShellMatrix hV (ω k) y - oneShellMatrix hU (ω k) y) i j
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (F y ω)) hentry 2)
        ).trans (hb y y.property)
    _ = b := by rw [lintegral_const, measure_univ, mul_one]

/-- A uniform pointwise second-moment bound on a one-shell localization error
passes to its spatial average, with a dimensional factor for the operator norm. -/
theorem oneShellAverage_sub_secondMoment_le (M : ABKModel d) (k : ℤ)
    {U V D : Set (Vec d)} (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (hV : IsOpen V ∧ Bornology.IsBounded V ∧ V.Nonempty) (hD : MeasurableSet D)
    (hDU : D ⊆ U) (hDV : D ⊆ V) (hD0 : 0 < volume D) {b : ℝ}
    (hb0 : 0 ≤ b)
    (hb : ∀ y ∈ D, ∫⁻ ω : ℤ → ShellField d, ENNReal.ofReal
      (matrixOperatorNorm (oneShellMatrix hV (ω k) y - oneShellMatrix hU (ω k) y) ^ 2)
        ∂M.P.toMeasure ≤ ENNReal.ofReal b) :
    let N := fun ω : ℤ → ShellField d ↦ matrixOperatorNorm
      (volumeAverageMat D (oneShellMatrix hV (ω k)) -
        volumeAverageMat D (oneShellMatrix hU (ω k)))
    MemLp N 2 M.P.toMeasure ∧ ∫ ω, N ω ^ 2 ∂M.P.toMeasure ≤ (d : ℝ) ^ 2 * b := by
  let A (ω : ℤ → ShellField d) := volumeAverageMat D (oneShellMatrix hV (ω k)) -
    volumeAverageMat D (oneShellMatrix hU (ω k))
  have hAm : Measurable A := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    ((measurable_average_oneShellMatrix hV hD hDV hD0 i j).sub
      (measurable_average_oneShellMatrix hU hD hDU hD0 i j)).comp (measurable_pi_apply k)
  have hFrob (ω : ℤ → ShellField d) :
      matrixOperatorNorm (A ω) ^ 2 ≤ ∑ i, ∑ j, (A ω i j) ^ 2 := by
    have h := pow_le_pow_left₀ (matrixOperatorNorm_nonneg (A ω))
      (matrixOperatorNorm_le_matrixFrobeniusNorm (A ω)) 2
    rw [matrixFrobeniusNorm, Real.sq_sqrt (matrixFrobeniusNormSq_nonneg _)] at h
    simpa only [matrixFrobeniusNormSq, pow_two] using h
  have h : ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (A ω) ^ 2) ∂M.P.toMeasure ≤
      ENNReal.ofReal ((d : ℝ) ^ 2 * b) := by
    refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hFrob ω)).trans ?_
    have he (ω : ℤ → ShellField d) :
        ENNReal.ofReal (∑ i, ∑ j, (A ω i j) ^ 2) =
          ∑ i, ∑ j, ENNReal.ofReal ((A ω i j) ^ 2) := by
      calc
        _ = ∑ i : Fin d, ENNReal.ofReal (∑ j : Fin d, A ω i j ^ 2) :=
          ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (A ω i j)
        _ = _ := Finset.sum_congr rfl fun i _ ↦
          ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sq_nonneg (A ω i j)
    have hm (i j : Fin d) : Measurable (fun ω ↦ ENNReal.ofReal ((A ω i j) ^ 2)) :=
      (((hAm.eval (a := i)).eval (a := j)).pow_const 2).ennreal_ofReal
    simp_rw [he, lintegral_finsetSum _ (fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦ hm i j),
      lintegral_finsetSum _ (fun j _ ↦ hm _ j)]
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      lintegral_entry_average_sub_le M k hU hV hD hDU hDV hD0 hb i j).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul, pow_two, mul_assoc]
  have hnon : 0 ≤ (d : ℝ) ^ 2 * b := mul_nonneg (sq_nonneg _) hb0
  have hh := memLp_two_and_integral_sq_le_of_lintegral
    (ShellField.continuous_matrixOperatorNorm.measurable.comp hAm)
    (B := Real.sqrt ((d : ℝ) ^ 2 * b)) (by rwa [Real.sq_sqrt hnon])
  change MemLp (matrixOperatorNorm ∘ A) 2 M.P.toMeasure ∧
    ∫ ω, (matrixOperatorNorm ∘ A) ω ^ 2 ∂M.P.toMeasure ≤ (d : ℝ) ^ 2 * b
  simpa only [Real.sq_sqrt hnon] using hh

end IntermittentField.Variance
