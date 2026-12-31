module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Common.Isonormal.Basic
import MatrixChaos.Common.Kolmogorov.Modification
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Finite families of independent standard Brownian motions

`w_a(t)` is a continuous modification of `W(1_{(0,t]} ⊗ e_a)`, where `W` is the isonormal process on
`L²(ℝ × ι)`. Fourth Gaussian moments give the Kolmogorov criterion. Independence of the motions is
recorded as joint Gaussianity together with their covariance `δ_ab (s ∧ t)`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace MatrixChaos.Brownian

private theorem lintegral_enorm_pow_four_gaussianReal (v : ℝ≥0) :
    ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂gaussianReal 0 v =
      (v : ℝ≥0∞) ^ (2 : ℝ) * ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂gaussianReal 0 1 := by
  have hmap : (gaussianReal 0 1).map ((NNReal.sqrt v : ℝ) * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp
  have hc : ‖(NNReal.sqrt v : ℝ)‖ₑ ^ (4 : ℝ) = (v : ℝ≥0∞) ^ (2 : ℝ) := by
    rw [Real.enorm_of_nonneg (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
      show (4 : ℝ) = (2 : ℕ) * (2 : ℝ) by norm_num, ENNReal.rpow_natCast_mul,
      ← ENNReal.coe_pow, NNReal.sq_sqrt]
  rw [← hmap, lintegral_map (by fun_prop) (by fun_prop)]
  simp_rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
  rw [lintegral_const_mul _ (by fun_prop), hc]

/-- Independent standard Brownian motions with continuous paths, indexed by a finite type: jointly
Gaussian, centred, with covariance `δ_ab (s ∧ t)`. -/
theorem exists_brownian_family (ι : Type) [Finite ι] [DecidableEq ι] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (w : ι → ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ (∀ a t, Measurable (w a t)) ∧
      (∀ a ω, Continuous fun t => w a t ω) ∧
      IsGaussianProcess (fun p : ι × ℝ≥0 => w p.1 p.2) P ∧ (∀ a t, ∫ ω, w a t ω ∂P = 0) ∧
      ∀ a b s t, ∫ ω, w a s ω * w b t ω ∂P = if a = b then ((min s t : ℝ≥0) : ℝ) else 0 := by
  let : MeasurableSpace ι := ⊤
  let μ : Measure (ℝ × ι) := (volume : Measure ℝ).prod Measure.count
  let S (a : ι) (t : ℝ≥0) : Set (ℝ × ι) := Set.Ioc (0 : ℝ) t ×ˢ {a}
  have hS (a t) : MeasurableSet (S a t) := measurableSet_Ioc.prod trivial
  have hfin (a t) : μ (S a t) ≠ ∞ := by
    simp [μ, S, Measure.prod_prod, Measure.count_singleton' (MeasurableSpace.measurableSet_top)]
  let h (a : ι) (t : ℝ≥0) : Lp ℝ 2 μ := indicatorConstLp 2 (hS a t) (hfin a t) 1
  have hinner (a b s t) :
      ⟪h a s, h b t⟫_ℝ = if a = b then ((min s t : ℝ≥0) : ℝ) else 0 := by
    rw [L2.inner_indicatorConstLp_indicatorConstLp (hS a s) (hS b t) (hfin a s) (hfin b t)]
    simp only [S, Set.prod_inter_prod, Set.Ioc_inter_Ioc, max_self, RCLike.inner_apply,
      conj_trivial, mul_one, smul_eq_mul]
    split_ifs with hab
    · subst hab
      rw [Set.inter_self, measureReal_def, Measure.prod_prod,
        Measure.count_singleton' (MeasurableSpace.measurableSet_top), mul_one,
        Real.volume_Ioc, sub_zero, ← NNReal.coe_min, ENNReal.ofReal_coe_nnreal,
        ENNReal.coe_toReal]
    · rw [Set.singleton_inter_eq_empty.2 (by simpa using hab), Set.prod_empty, measureReal_empty]
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨Ω, mΩ, P, W, hP, hWm, hW, hW0, hWc, hWlin⟩ := exists_isonormal (Lp ℝ 2 μ)
  have hWL (k : Lp ℝ 2 μ) : MemLp (W k) 2 P := (hW.hasGaussianLaw_eval k).memLp_two
  have hlaw (k : Lp ℝ 2 μ) : P.map (W k) = gaussianReal 0 (‖k‖₊ ^ 2) := by
    rw [(hW.hasGaussianLaw_eval k).map_eq_gaussianReal, hW0,
      variance_of_integral_eq_zero (hWm k).aemeasurable (hW0 k)]
    congr 1
    simp_rw [sq (W k _)]
    rw [hWc, real_inner_self_eq_norm_sq, Real.toNNReal_pow (norm_nonneg _), norm_toNNReal]
  have hmod (a : ι) : ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Y t)) ∧
      (∀ ω, Continuous fun t => Y t ω) ∧ ∀ t, Y t =ᵐ[P] W (h a t) := by
    refine Kolmogorov.exists_continuous_modification_nnreal (fun t => hWm _) (p := 4) (q := 2)
      (by norm_num) (by norm_num) fun _ =>
      ⟨(∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂gaussianReal 0 1).toNNReal, fun s _ t _ => le_of_eq ?_⟩
    have hC : ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂gaussianReal 0 1 ≠ ∞ := by
      have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 4) (by norm_num) (by norm_num)
        (memLp_id_gaussianReal (μ := 0) (v := 1) 4).eLpNorm_lt_top
      simpa using this.ne
    have hsub : (fun ω => W (h a s) ω - W (h a t) ω) =ᵐ[P] W (h a s - h a t) := by
      have := hWlin (-1) (h a t) (h a s)
      rw [neg_one_smul, neg_add_eq_sub] at this
      filter_upwards [this] with ω hω
      rw [hω]
      ring
    have hnorm : ‖h a s - h a t‖₊ ^ 2 = nndist s t := by
      apply NNReal.eq
      rw [NNReal.coe_pow, coe_nnnorm, coe_nndist, ← real_inner_self_eq_norm_sq,
        inner_sub_left, inner_sub_right, inner_sub_right, hinner, hinner, hinner, hinner]
      simp only [ite_true, min_self, min_comm t s, NNReal.dist_eq, NNReal.coe_min]
      rcases le_total (s : ℝ) t with hst | hst
      · rw [min_eq_left hst, abs_of_nonpos (sub_nonpos.2 hst)]; ring
      · rw [min_eq_right hst, abs_of_nonneg (sub_nonneg.2 hst)]; ring
    calc ∫⁻ ω, ‖W (h a s) ω - W (h a t) ω‖ₑ ^ (4 : ℝ) ∂P
        = ∫⁻ ω, ‖W (h a s - h a t) ω‖ₑ ^ (4 : ℝ) ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hsub] with ω hω
          rw [hω]
      _ = ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂P.map (W (h a s - h a t)) :=
          (lintegral_map (f := fun x : ℝ => ‖x‖ₑ ^ (4 : ℝ)) (by fun_prop) (hWm _)).symm
      _ = _ := by
          rw [hlaw, lintegral_enorm_pow_four_gaussianReal, hnorm, ENNReal.coe_toNNReal hC,
            edist_nndist, mul_comm]
  choose w hwm hwc hw using hmod
  refine ⟨Ω, mΩ, P, w, hP, hwm, hwc, ?_, fun a t => ?_, fun a b s t => ?_⟩
  · exact (hW.comp_right fun p : ι × ℝ≥0 => h p.1 p.2).congr fun p => (hw p.1 p.2).symm
  · rw [integral_congr_ae (hw a t), hW0]
  · rw [← hinner, ← hWc]
    exact integral_congr_ae ((hw a s).mul (hw b t))

end MatrixChaos.Brownian
