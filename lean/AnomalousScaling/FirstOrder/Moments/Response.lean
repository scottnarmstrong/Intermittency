module

public import AnomalousScaling.Model.Core.Model
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Prelim.Defs.Error
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogModel.ErrorBounds
import AnomalousScaling.Prelim.HomogModel.ResponseTail
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.Pullback.Response
import Algsuperdiff.Section3.Provider.Tail.TailSqrt
import Algsuperdiff.Section4.Provider.BoundsEaL.MomentEngine
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Moments at the matching cutoff, above the cutoff, and of finite maxima

The probabilistic inputs of the proof of Lemma `l.fo.moments`
(`sections/13-first-order.tex:240-252`): a maximum of `M` random variables is estimated in `L^r`
by their norms of order `P ≥ r` with `M ≤ 3^P`; Lemma `l.pre.homog`(b) bounds the moments of
`ℰ_s(x + □_m; a_m, σ̄_m)`; and Lemma `l.pre.homog`(c) with `ε = max{e^{-(k-L)/C_hom}, Cγ}`
bounds the moments of `𝔍(x + □_k; a_L, σ̄_L)`.
-/

public section

open MeasureTheory Homogenization Homogenization.IndependentSums
open Algsuperdiff.Section3 Algsuperdiff.Section4.Provider.BoundsEaL
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- A maximum of at most `3^P` variables in `L^r`, `r ≤ P`. -/
theorem foSup_eLpNorm_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (t : Finset ι) {F : ι → Ω → ℝ≥0∞} (hF : ∀ i ∈ t, Measurable (F i))
    {r P : ℝ} (hr : 0 < r) (hrP : r ≤ P) (hcard : (t.card : ℝ) ≤ (3 : ℝ) ^ P) {K : ℝ≥0∞}
    (hK : ∀ i ∈ t, eLpNorm (F i) (ENNReal.ofReal P) μ ≤ K) :
    eLpNorm (fun ω ↦ t.sup fun i ↦ F i ω) (ENNReal.ofReal r) μ ≤ 3 * K := by
  have hP : 0 < P := hr.trans_le hrP
  have hP0 : ENNReal.ofReal P ≠ 0 := by simpa using hP
  have hsup : Measurable fun ω ↦ t.sup fun i ↦ F i ω := by
    simp only [Finset.sup_eq_iSup]
    exact Measurable.biSup _ t.countable_toSet hF
  have hnorm : ∀ f : Ω → ℝ≥0∞, Measurable f →
      eLpNorm f (ENNReal.ofReal P) μ = (∫⁻ ω, f ω ^ P ∂μ) ^ (1 / P) := fun f hf ↦ by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hP0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal hP.le]
    simp only [enorm_eq_self]
  have hint : ∀ i ∈ t, ∫⁻ ω, F i ω ^ P ∂μ ≤ K ^ P := fun i hi ↦ by
    have h := ENNReal.rpow_le_rpow ((hnorm _ (hF i hi)).symm.trans_le (hK i hi)) hP.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hP.ne', ENNReal.rpow_one] at h
  have hmain : ∫⁻ ω, (t.sup fun i ↦ F i ω) ^ P ∂μ ≤ (t.card : ℝ≥0∞) * K ^ P := by
    calc
      _ ≤ ∫⁻ ω, ∑ i ∈ t, F i ω ^ P ∂μ := by
        refine lintegral_mono fun ω ↦ ?_
        rcases t.eq_empty_or_nonempty with h | h
        · simp [h, ENNReal.zero_rpow_of_pos hP]
        obtain ⟨i, hi, he⟩ := t.exists_mem_eq_sup h fun i ↦ F i ω
        rw [he]
        exact Finset.single_le_sum (f := fun i ↦ F i ω ^ P) (fun _ _ ↦ zero_le) hi
      _ = ∑ i ∈ t, ∫⁻ ω, F i ω ^ P ∂μ := lintegral_finsetSum _ fun i hi ↦ (hF i hi).pow_const _
      _ ≤ _ := by
        rw [← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ hint
  have h3 : (t.card : ℝ≥0∞) ^ (1 / P) ≤ 3 := by
    have h : (t.card : ℝ≥0∞) ≤ (3 : ℝ≥0∞) ^ P := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat 3,
        ENNReal.ofReal_rpow_of_pos three_pos]
      exact ENNReal.ofReal_le_ofReal hcard
    have h' := ENNReal.rpow_le_rpow h (one_div_nonneg.2 hP.le)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hP.ne', ENNReal.rpow_one] at h'
  refine (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hrP)).trans ?_
  rw [hnorm _ hsup]
  refine (ENNReal.rpow_le_rpow hmain (one_div_nonneg.2 hP.le)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hP.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hP.ne', ENNReal.rpow_one]
  exact mul_le_mul' h3 le_rfl

/-- `𝔍(x + □_k; a_L, σ)` is a measurable function of the shells. -/
theorem foMeasurable_coarseJ [NeZero d] (M : ABKModel d) (L : ℤ) (x : Vec d) (k : ℤ) (σ : ℝ) :
    Measurable fun ω ↦ coarseJ (cube x k) (coeffField M.nu L ω).toFun σ :=
  measurable_coarseJ_of M.nu_pos (compare_cube_domain x k).1 (compare_cube_domain x k).2.1
    (fun ω i j ↦ (continuous_coeffField M.nu L ω).matrix_elem i j) (coeffField_add_swap M.nu L)
    (fun y _ i j ↦ (measurable_apply_entry y i j).comp (measurable_coeffField M.nu L)) σ

/-- `ℰ_s(x + □_k; a_L, σ)` is a measurable function of the shells. -/
theorem foMeasurable_homogErrorS [NeZero d] (M : ABKModel d) (L : ℤ) (x : Vec d) (k : ℤ)
    {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    Measurable fun ω ↦ homogErrorS s 1 x k (coeffField M.nu L ω).toFun σ :=
  measurable_homogErrorS_of M.nu_pos (one_mem _) x k
    (fun ω i j ↦ (continuous_coeffField M.nu L ω).matrix_elem i j) (coeffField_add_swap M.nu L)
    (fun _ _ _ y _ i j ↦ (measurable_apply_entry y i j).comp (measurable_coeffField M.nu L))
    (fun ω ↦ coeffField_isUniformlyElliptic M.nu_pos L ω
      (rotCube_isDomain (one_mem _) x k).2.1) hs hσ

/-- **Lemma `l.pre.homog`(b)**: the moments of `ℰ_s` at the matching cutoff. -/
theorem foMatching_eLpNorm_le (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
        ∀ (m : ℤ) (x : Vec d) (s : ℝ), 8 * γ ≤ s → s ≤ 1 → ∀ p : ℝ, 1 ≤ p → p ≤ (C * γ)⁻¹ →
          eLpNorm (fun ω ↦ homogErrorS s 1 x m (coeffField M.nu m ω).toFun (sigmaBar M m))
              (ENNReal.ofReal p) M.P.toMeasure ≤
            ENNReal.ofReal (C * s⁻¹ * Real.sqrt (p * γ)) := by
  obtain ⟨C, γ₀, hC, hγ₀, h⟩ := AnomalousScaling.Prelim.homogErrorS_tail_and_moment d cstar hcstar
  refine ⟨C, γ₀, hC, hγ₀.1, fun γ M hM hrot hγ m x s hs hs1 p hp hpC ↦ ?_⟩
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hs0 : 0 < s := (mul_pos (by norm_num) hγ0).trans_le hs
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hmom := (h γ M hM hrot hγ m s ⟨hs, hs1⟩ 1 (one_mem _) x).2 p hp hpC
  have hσ : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
    (foMeasurable_homogErrorS M m x m hs0 hσ).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  have he : ∀ ω, ‖homogErrorS s 1 x m (coeffField M.nu m ω).toFun (sigmaBar M m)‖ₑ =
      ENNReal.ofReal (homogErrorS s 1 x m (coeffField M.nu m ω).toFun (sigmaBar M m)) :=
    fun ω ↦ Real.enorm_of_nonneg (homogErrorS_nonneg hs0 ..)
  simp only [he]
  refine (ENNReal.rpow_le_rpow hmom (one_div_nonneg.2 hp0.le)).trans_eq ?_
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- Moments of a variable with `X ≤ 𝒪_{Γ_τ}(A)`. -/
private theorem foOrlicz_eLpNorm_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y) {τ A r : ℝ} (hτ : 0 < τ)
    (hA : 0 < A) (hr : 1 ≤ r) (h : IsBigOWith μ (gammaSigma τ) Y A) :
    eLpNorm (fun ω ↦ ENNReal.ofReal (max 0 (Y ω))) (ENNReal.ofReal r) μ ≤
      ENNReal.ofReal (gammaMomentConst τ * r ^ τ⁻¹ * A) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hm : Measurable fun ω ↦ ENNReal.ofReal (max 0 (Y ω)) :=
    (measurable_const.max hY).ennreal_ofReal
  have h' := lintegral_rpow_le_of_isBigOWith_of_ae_le (mu := μ)
    (F := fun ω ↦ ENNReal.ofReal (max 0 (Y ω))) (X := fun ω ↦ max 0 (Y ω)) hτ hA hr
    (fun _ ↦ le_max_left _ _) (measurable_const.max hY).aemeasurable
    (Algsuperdiff.Section3.Provider.Tail.isBigOWith_max_zero hA h)
    (Filter.Eventually.of_forall fun _ ↦ le_rfl) le_rfl
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hr0) ENNReal.ofReal_ne_top
    hm.aestronglyMeasurable, ENNReal.toReal_ofReal hr0.le]
  simp only [enorm_eq_self]
  refine (ENNReal.rpow_le_rpow h' (one_div_nonneg.2 hr0.le)).trans_eq ?_
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
  rfl

/-- **`13:250-251`**: the moments of `𝔍` above the cutoff, from Lemma `l.pre.homog`(c). -/
theorem foResponse_eLpNorm_le (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ Chom₀ : ℝ, 8 ≤ Chom₀ ∧ ∀ Chom : ℝ, Chom₀ ≤ Chom → ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
        ∀ (k L : ℤ) (x : Vec d), Chom < (k : ℝ) - L → ∀ r : ℝ, 1 ≤ r → r ≤ γ⁻¹ →
          eLpNorm (fun ω ↦ ENNReal.ofReal
              (coarseJ (cube x k) (coeffField M.nu L ω).toFun (sigmaBar M L)))
            (ENNReal.ofReal r) M.P.toMeasure ≤
          ENNReal.ofReal (C * γ * r * (Real.exp (-(((k : ℝ) - L) / Chom)) + γ)) := by
  obtain ⟨CJ, Chom₀, γJ, hCJ, hChom₀, hγJ, htail⟩ := AnomalousScaling.Prelim.homog_coarseJ_sup_tail d cstar hcstar
  refine ⟨Chom₀, hChom₀, fun Chom hChom ↦ ?_⟩
  have hCJ0 : 0 < CJ := zero_lt_one.trans_le hCJ
  have hg1 : 0 ≤ gammaMomentConst 1 := (gammaMomentConst_pos one_pos).le
  have hg4 : 0 ≤ gammaMomentConst (1 / 4) := (gammaMomentConst_pos (by norm_num)).le
  set K := gammaMomentConst 1 * CJ + gammaMomentConst (1 / 4) * CJ * (120 * CJ ^ 5) with hK
  refine ⟨(K + 1) * (CJ + 1), min γJ (1 / (2 * CJ)), by positivity,
    lt_min hγJ.1 (by positivity), fun γ M hM hrot hγ k L x hkL r hr hrγ ↦ ?_⟩
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hγJ' := hγ.trans (min_le_left _ _)
  have hγC : CJ * γ ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity)).1 (hγ.trans (min_le_right _ _))
    linarith only [h]
  have hChom8 : 8 ≤ Chom := hChom₀.trans hChom
  have hChom0 : 0 < Chom := by linarith only [hChom8]
  set m := (k : ℝ) - L with hm
  set ε := max (Real.exp (-(m / Chom))) (CJ * γ) with hε
  have hε0 : 0 < ε := lt_max_of_lt_left (Real.exp_pos _)
  have hε2 : ε ≤ 1 / 2 := by
    refine max_le ?_ hγC
    have h1 : 1 ≤ m / Chom := (one_le_div hChom0).2 hkL.le
    refine (Real.exp_le_exp.2 (neg_le_neg h1)).trans ?_
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by linarith only [Real.add_one_le_exp (1 : ℝ)])
  have hγε : γ ≤ ε / CJ := by
    rw [le_div_iff₀ hCJ0, mul_comm]
    exact le_max_right _ _
  have hrot1 : rotCube (1 : Mat d) x k = cube x k := compare_rotCube_one x k
  obtain ⟨Y, Z, hY, hZ, hdom, hYt, hZt⟩ :=
    htail γ M hM hrot hγJ' k ε ⟨hε0, hε2⟩ hγε 1 (one_mem _) x
  have hL : (L : ℝ) ≤ (k : ℝ) - Chom₀ * |Real.log ε| := by
    have hlog : |Real.log ε| ≤ m / Chom := by
      rw [abs_of_nonpos (Real.log_nonpos hε0.le (hε2.trans (by norm_num))), neg_le]
      exact (Real.le_log_iff_exp_le hε0).2 (le_max_left _ _)
    have hm0 : 0 ≤ m := hChom0.le.trans hkL.le
    have h : Chom₀ * |Real.log ε| ≤ m := by
      refine (mul_le_mul hChom hlog (abs_nonneg _) hChom0.le).trans_eq ?_
      rw [mul_div_cancel₀ _ hChom0.ne']
    linarith only [h, hm]
  set e := Real.exp (-1 / (CJ * γ)) with he
  have h1 := foOrlicz_eLpNorm_le hY one_pos (mul_pos (mul_pos hCJ0 hε0) hγ0) hr hYt
  have h2 := foOrlicz_eLpNorm_le (τ := 1 / 4) hZ (by norm_num)
    (mul_pos (mul_pos hCJ0 hε0) (Real.exp_pos (-1 / (CJ * γ)))) hr hZt
  have hsum : eLpNorm (fun ω ↦ ENNReal.ofReal
        (coarseJ (cube x k) (coeffField M.nu L ω).toFun (sigmaBar M L)))
      (ENNReal.ofReal r) M.P.toMeasure ≤
      ENNReal.ofReal (gammaMomentConst 1 * r ^ (1 : ℝ)⁻¹ * (CJ * ε * γ)) +
        ENNReal.ofReal (gammaMomentConst (1 / 4) * r ^ (1 / 4 : ℝ)⁻¹ * (CJ * ε * e)) := by
    refine le_trans ?_ (add_le_add h1 h2)
    refine le_trans ?_ (eLpNorm_add_le (ENNReal.one_le_ofReal.2 hr))
    refine eLpNorm_mono_enorm_ae
      (foMeasurable_coarseJ M L x k _).ennreal_ofReal.aestronglyMeasurable ?_
    filter_upwards [hdom] with ω hω
    simp only [enorm_eq_self, Pi.add_apply]
    have h := hω L hL
    rw [hrot1] at h
    exact (ENNReal.ofReal_le_ofReal (h.trans
      (add_le_add (le_max_right _ _) (le_max_right _ _)))).trans ENNReal.ofReal_add_le
  refine hsum.trans ?_
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hg1 (Real.rpow_nonneg hr0 _))
      (by positivity)) (mul_nonneg (mul_nonneg hg4 (Real.rpow_nonneg hr0 _)) (by positivity))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hr4 : r ^ (1 / 4 : ℝ)⁻¹ = r ^ 4 := by
    rw [show (1 / 4 : ℝ)⁻¹ = (4 : ℕ) by norm_num, Real.rpow_natCast]
  have hexp : r ^ 4 * e ≤ 120 * CJ ^ 5 * γ * r := by
    have h := AnomalousScaling.Prelim.homog_exp_neg_inv_le (a := CJ⁻¹) (inv_pos.2 hCJ0) hγ0 5
    have hee : e = Real.exp (-(CJ⁻¹ * γ⁻¹)) := by
      rw [he, neg_div, one_div, mul_inv]
    rw [← hee, inv_inv] at h
    have h120 : ((5 : ℕ).factorial : ℝ) = 120 := by
      rw [show (5 : ℕ).factorial = 120 from rfl]
      norm_num
    rw [h120] at h
    have h4 : r ^ 4 ≤ γ⁻¹ ^ 4 := pow_le_pow_left₀ hr0 hrγ 4
    refine (mul_le_mul h4 h (Real.exp_pos _).le (by positivity)).trans ?_
    have heq : γ⁻¹ ^ 4 * (120 * (CJ * γ) ^ 5) = 120 * CJ ^ 5 * γ * 1 := by
      field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  have hmain : gammaMomentConst 1 * r ^ (1 : ℝ)⁻¹ * (CJ * ε * γ) +
      gammaMomentConst (1 / 4) * r ^ (1 / 4 : ℝ)⁻¹ * (CJ * ε * e) ≤ K * (γ * r * ε) := by
    rw [inv_one, Real.rpow_one, hr4]
    have h := mul_le_mul_of_nonneg_left hexp
      (show 0 ≤ gammaMomentConst (1 / 4) * CJ * ε by positivity)
    rw [hK]
    linear_combination h
  have hεle : ε ≤ (CJ + 1) * (Real.exp (-(m / Chom)) + γ) := by
    have h0 := (Real.exp_pos (-(m / Chom))).le
    refine max_le ?_ ?_
    · refine (le_add_of_nonneg_right hγ0.le).trans (le_mul_of_one_le_left (by positivity) ?_)
      linarith only [hCJ0]
    · exact mul_le_mul (by linarith only) (le_add_of_nonneg_left h0) hγ0.le (by positivity)
  have hK0 : 0 ≤ K := by positivity
  refine hmain.trans ?_
  refine (mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (mul_le_mul_of_nonneg_left hεle (by positivity)) (by positivity)
    (by positivity : (0 : ℝ) ≤ K + 1)).trans_eq ?_
  ring

end AnomalousScaling.FirstOrder
