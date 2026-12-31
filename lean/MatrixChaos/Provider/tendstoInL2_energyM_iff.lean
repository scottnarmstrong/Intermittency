module

public import MatrixChaos.Frozen.Defs.energyM
public import MatrixChaos.Frozen.Defs.energyExponent
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.TendstoInL2
import MatrixChaos.Common.ContMart.L2.Matrix
import MatrixChaos.Energy.L2.Moments
import MatrixChaos.Energy.L2.Pair
import MatrixChaos.Energy.L2.Singular
import MatrixChaos.Frozen.martingale_energyM
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Kernel.K2
import MatrixChaos.Separable.KernelEst.Integrability

/-! Proof of `MatrixChaos.tendstoInL2_energyM_iff`: `(𝓜_t(A))` is a matrix martingale, so it
converges in `L²` iff its entries are bounded in `L²`; by Tonelli the second moments of the diagonal
entries are double integrals over `A × A` of two-point energy moments. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

theorem tendstoInL2_energyM_iff (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') {A : Set (EuclideanSpace ℝ (Fin d))} (hAm : MeasurableSet A)
    (hAb : Bornology.IsBounded A) (hA0 : 0 < volume A) :
    (∃ L : Ω → Matrix (Fin d) (Fin d) ℝ,
      TendstoInL2 P (fun t : ℝ≥0 => energyM σS2 σΩ2 β E' t (A.indicator 1)) atTop L) ↔
      energyExponent d σS2 β < d := by
  have hk₁ := SatisfiesK2.satisfiesK1 hd hk₀
  have hk₀1 : k₀ 0 = 1 := Kernel.k2_apply_zero hk₀
  have hmart := (martingale_energyM hd hS hΩ hk₁ hk₀1 hX hβ hE' (f := A.indicator 1)
    (measurable_one.indicator hAm)
    ⟨1, fun x => by by_cases h : x ∈ A <;> simp [h]⟩
    (hAb.subset Set.support_indicator_subset)
    (Set.indicator_nonneg fun _ _ => zero_le_one)).1
  have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.2 hAb.measure_lt_top.ne
  have hunit (i : Fin d) : (Pi.single i 1 : Fin d → ℝ) ⬝ᵥ Pi.single i 1 = 1 := by simp
  have hne : ∀ᵐ p ∂(volume.restrict A).prod (volume.restrict A), p.1 ≠ p.2 := by
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
    refine (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).2 (.of_forall fun x => ?_)
    exact (ae_restrict_of_ae (Measure.ae_ne volume x)).mono fun y hy => hy.symm
  constructor
  · -- convergence gives bounded second moments, hence a finite singular integral
    rintro ⟨L, hL⟩
    let i : Fin d := ⟨0, by omega⟩
    obtain ⟨c, hc, hlow⟩ := Energy.energyL2_exists_le_integral_pair hd hS hΩ hβ hk₀ hX (hunit i)
    refine Energy.energyL2_lt_of_lintegral_ne_top (by omega) hA0 one_pos ?_
    let J (t : ℝ≥0) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
      ∫ ω, (Pi.single i 1 ⬝ᵥ (energyDensity σS2 σΩ2 β (fun u ω z => sepChaos hX β u z ω) t ω p.1
          *ᵥ Pi.single i 1)) *
        (Pi.single i 1 ⬝ᵥ (energyDensity σS2 σΩ2 β (fun u ω z => sepChaos hX β u z ω) t ω p.2
          *ᵥ Pi.single i 1)) ∂P
    have hbound (t : ℝ≥0) : ∫⁻ p, ENNReal.ofReal (J t p)
        ∂(volume.restrict A).prod (volume.restrict A) ≤ ENNReal.ofReal (∫ ω, L ω i i ^ 2 ∂P) := by
      obtain ⟨-, hm2, hle⟩ := ContMart.bdd_of_tendstoInL2 hmart hL t i i
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal hle)
      rw [← Energy.energyL2_lintegral_sq hd hS hΩ hk₁ hk₀1 hE' hAb t i,
        ofReal_integral_eq_lintegral_ofReal hm2.integrable_sq (.of_forall fun _ => sq_nonneg _)]
      refine lintegral_mono_ae ?_
      filter_upwards [Energy.energyL2_ae_lintegral_eq hd hS hΩ hk₁ hk₀1 hE' hAm hAb t i] with ω hω
      rw [hω]
      refine (pow_le_pow_left₀ zero_le (Real.ofReal_le_enorm _) 2).trans_eq ?_
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    -- Fatou along the integer times
    have hJm (t : ℝ≥0) : Measurable fun p => ENNReal.ofReal (J t p) :=
      Energy.energyL2_measurable_pair hd hS hΩ hk₁ hk₀1 hE' t i
    have hfatou : ∫⁻ p, liminf (fun n : ℕ => ENNReal.ofReal (J n p)) atTop
          ∂(volume.restrict A).prod (volume.restrict A) ≤
        ENNReal.ofReal (∫ ω, L ω i i ^ 2 ∂P) :=
      (lintegral_liminf_le fun n : ℕ => hJm n).trans
        (liminf_le_of_frequently_le' (Frequently.of_forall fun n : ℕ => hbound n))
    have hS' : MeasurableSet
        {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | ‖p.1 - p.2‖ < 1} :=
      measurableSet_lt (by fun_prop) measurable_const
    have hle : ENNReal.ofReal c *
        ∫⁻ p in {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | ‖p.1 - p.2‖ < 1},
          ENNReal.ofReal (‖p.1 - p.2‖ ^ (-energyExponent d σS2 β))
            ∂(volume.restrict A).prod (volume.restrict A) ≤
        ENNReal.ofReal (∫ ω, L ω i i ^ 2 ∂P) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hS']
      refine le_trans (lintegral_mono_ae ?_) hfatou
      filter_upwards [hne] with p hp
      refine Set.indicator_apply_le' (fun hpr : ‖p.1 - p.2‖ < 1 => ?_) fun _ => zero_le
      rw [← ENNReal.ofReal_mul hc.le]
      refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [hlow p.1 p.2 hp hpr] with n hn
      exact ENNReal.ofReal_le_ofReal hn
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne', top_le_iff] at hle
    exact ENNReal.ofReal_ne_top hle
  · -- for `a_E < d` the second moments are bounded uniformly in time
    intro had
    have hint : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        (min ‖p.1 - p.2‖ 1) ^ (-energyExponent d σS2 β)) (A ×ˢ A) :=
      (Separable.integrableOn_min_norm_sub_rpow_neg (by omega) hAb.isCompact_closure
        had).mono_set (Set.prod_mono subset_closure subset_closure)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint
    set I := ∫⁻ p, ENNReal.ofReal ((min ‖p.1 - p.2‖ 1) ^ (-energyExponent d σS2 β))
      ∂(volume.restrict A).prod (volume.restrict A)
    have hI : I ^ (1 / 2 : ℝ) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) hint.lintegral_lt_top.ne
    let N (t : ℝ≥0) (i : Fin d) (ω : Ω) : ℝ≥0∞ :=
      ∫⁻ x in A, ENNReal.ofReal (energyDensity σS2 σΩ2 β E' t ω x i i)
    have hN (t : ℝ≥0) (i : Fin d) : AEStronglyMeasurable (N t i) P :=
      (Energy.energyL2_measurable_lintegral hE' t i).aestronglyMeasurable
    have hNb (t : ℝ≥0) (i : Fin d) : eLpNorm (N t i) 2 P ≤ I ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hN t i)]
      simp only [ENNReal.toReal_ofNat, enorm_eq_self, ENNReal.rpow_ofNat]
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      simp only [N]
      rw [Energy.energyL2_lintegral_sq hd hS hΩ hk₁ hk₀1 hE' hAb t i]
      refine lintegral_mono_ae (hne.mono fun p hp => ?_)
      exact ENNReal.ofReal_le_ofReal
        (Energy.energyL2_integral_pair_le hd hS hΩ hk₀ hX β t (hunit i) hp)
    have hC : I ^ (1 / 2 : ℝ) + I ^ (1 / 2 : ℝ) ≠ ∞ := ENNReal.add_ne_top.2 ⟨hI, hI⟩
    have hMb (t : ℝ≥0) (i j : Fin d) :
        eLpNorm (fun ω => energyM σS2 σΩ2 β E' t (A.indicator 1) ω i j) 2 P ≤
          I ^ (1 / 2 : ℝ) + I ^ (1 / 2 : ℝ) :=
      (eLpNorm_mono_enorm (g := N t i + N t j) ((hmart i j).integrable t).aestronglyMeasurable
        fun ω => Energy.energyL2_enorm_energyM_le hE' hAm t ω i j).trans
        ((eLpNorm_add_le one_le_two).trans (add_le_add (hNb t i) (hNb t j)))
    have hm (t : ℝ≥0) (i j : Fin d) :
        MemLp (fun ω => energyM σS2 σΩ2 β E' t (A.indicator 1) ω i j) 2 P :=
      (hMb t i j).trans_lt hC.lt_top
    set C := I ^ (1 / 2 : ℝ) + I ^ (1 / 2 : ℝ)
    obtain ⟨L, hL, -⟩ := ContMart.tendstoInL2_of_martingale_bdd hmart hm
      ⟨(C ^ 2).toReal, fun t i j => by
        refine (ENNReal.ofReal_le_iff_le_toReal (ENNReal.pow_ne_top hC)).1 ?_
        refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ zero_le (hMb t i j) 2)
        have h2 := eLpNorm_nnreal_pow_eq_lintegral (μ := P) (p := 2) two_ne_zero
          (hm t i j).aestronglyMeasurable
        simp only [NNReal.coe_ofNat, ENNReal.rpow_ofNat, ENNReal.coe_ofNat] at h2
        rw [h2, ofReal_integral_eq_lintegral_ofReal (hm t i j).integrable_sq
          (.of_forall fun _ => sq_nonneg _)]
        simp only [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]⟩
    exact ⟨L, hL⟩

end MatrixChaos.Provider
