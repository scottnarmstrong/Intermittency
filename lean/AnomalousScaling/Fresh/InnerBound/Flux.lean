module

public import AnomalousScaling.Frozen.Defs.cube
public import Homogenization.Geometry.TriadicCube
public import Homogenization.Sobolev.H1.Definitions
import Homogenization.Geometry.OriginCubeBoundaryPush
import Homogenization.Sobolev.W1p.ZeroExtensionGraph
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The mean gradient of a bounded `H¹` function over a subcube

AZ proof of Lemma `l.fr.inner` (`06-fresh.tex:226`): by the divergence theorem, the integral of
`∂ᵢw` over a cube is the difference of the integrals of `w` over its two faces orthogonal to
`eᵢ`, hence is at most `2 sup |w|` times the area of a face. For `w ∈ H¹` there are no traces:
`∂ᵢw` is tested against smooth cutoffs of product form which increase to the indicator of the
cube.
-/

public section

open MeasureTheory Homogenization Filter
open scoped Topology ContDiff

namespace AnomalousScaling

variable {d : ℕ}

/-- A smooth cutoff of `(-h, h)`, with transition layers of width `1/k`, and the integrable
majorant of its derivative, of mass `2`. -/
private theorem frInner_exists_cutoff {h k : ℝ} (hh : 0 < h) (hk : 0 < k) (hhk : 1 ≤ k * h) :
    ∃ η g : ℝ → ℝ, ContDiff ℝ ∞ η ∧ (∀ t, 0 ≤ η t ∧ η t ≤ 1) ∧
      (∀ t, t ∉ Set.Ioo (-h) h → η t = 0) ∧ (∀ t, |t| ≤ h - k⁻¹ → η t = 1) ∧
      (∀ t, |deriv η t| ≤ g t) ∧ Integrable g ∧ ∫ t, g t = 2 := by
  set A : ℝ → ℝ := fun t ↦ Real.smoothTransition (k * (t + h)) with hA
  set B : ℝ → ℝ := fun t ↦ Real.smoothTransition (k * (t - h) + 1) with hB
  have hAc : ContDiff ℝ ∞ A :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const))
  have hBc : ContDiff ℝ ∞ B := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const)
  have hAm : Monotone A := fun s t hst ↦
    Real.smoothTransition.monotone (mul_le_mul_of_nonneg_left (by linarith only [hst]) hk.le)
  have hBm : Monotone B := fun s t hst ↦ Real.smoothTransition.monotone
    (by linarith only [mul_le_mul_of_nonneg_left hst hk.le])
  have hA0 : ∀ t, t ≤ -h → A t = 0 := fun t ht ↦ Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos hk.le (by linarith only [ht]))
  have hA1 : ∀ t, -h + k⁻¹ ≤ t → A t = 1 := fun t ht ↦ by
    refine Real.smoothTransition.one_of_one_le ?_
    have := mul_le_mul_of_nonneg_left (show k⁻¹ ≤ t + h by linarith only [ht]) hk.le
    rwa [mul_inv_cancel₀ hk.ne'] at this
  have hB0 : ∀ t, t ≤ h - k⁻¹ → B t = 0 := fun t ht ↦ by
    refine Real.smoothTransition.zero_of_nonpos ?_
    have := mul_le_mul_of_nonneg_left (show t - h ≤ -k⁻¹ by linarith only [ht]) hk.le
    rw [mul_neg, mul_inv_cancel₀ hk.ne'] at this
    linarith only [this]
  have hB1 : ∀ t, h ≤ t → B t = 1 := fun t ht ↦ Real.smoothTransition.one_of_one_le
    (by linarith only [mul_nonneg hk.le (sub_nonneg.2 ht)])
  have hinv : k⁻¹ ≤ h := (inv_le_iff_one_le_mul₀' hk).2 hhk
  have hbig : h ≤ 2 * k * h * h := by
    linarith only [mul_le_mul_of_nonneg_right hhk hh.le, hh]
  have hfar : B (-h) = 0 := by
    refine Real.smoothTransition.zero_of_nonpos ?_
    linarith only [hhk]
  have hAh : A h = 1 := hA1 h (by linarith only [hinv, hh])
  have hAle : ∀ t, A t ≤ 1 := fun t ↦ Real.smoothTransition.le_one _
  have hBle : ∀ t, B t ≤ 1 := fun t ↦ Real.smoothTransition.le_one _
  have hBnn : ∀ t, 0 ≤ B t := fun t ↦ Real.smoothTransition.nonneg _
  have hBA : ∀ t, B t ≤ A t := fun t ↦ by
    rcases le_total t (h - k⁻¹) with ht | ht
    · rw [hB0 t ht]; exact Real.smoothTransition.nonneg _
    · rw [hA1 t (by linarith only [ht, hinv])]; exact hBle t
  have hAd : ∀ t, 0 ≤ deriv A t := fun t ↦ hAm.deriv_nonneg
  have hBd : ∀ t, 0 ≤ deriv B t := fun t ↦ hBm.deriv_nonneg
  have hsupp : ∀ t, t ∉ Set.Ioc (-h) h → deriv A t + deriv B t = 0 := by
    intro t ht
    have key : ∀ (F : ℝ → ℝ) (c : ℝ) (s : Set ℝ), IsOpen s → t ∈ s → (∀ u ∈ s, F u = c) →
        deriv F t = 0 := fun F c s hs hts hF ↦ by
      have : F =ᶠ[𝓝 t] fun _ ↦ c := eventually_of_mem (hs.mem_nhds hts) hF
      rw [this.deriv_eq, deriv_const]
    rcases not_and_or.1 ht with ht | ht
    · -- on the left both are locally constant, or at the endpoint have a minimum
      have hmin : ∀ F : ℝ → ℝ, (∀ u, 0 ≤ F u) → F t = 0 → deriv F t = 0 := fun F hF h0 ↦
        IsLocalMin.deriv_eq_zero (.of_forall fun u ↦ h0 ▸ hF u)
      rw [hmin A (fun u ↦ Real.smoothTransition.nonneg _) (hA0 t (not_lt.1 ht)),
        hmin B hBnn (le_antisymm (hfar ▸ hBm (not_lt.1 ht)) (hBnn t)), add_zero]
    · have ht' : h < t := not_le.1 ht
      rw [key A 1 (Set.Ioi h) isOpen_Ioi ht' fun u hu ↦
          hA1 u (by linarith only [Set.mem_Ioi.1 hu, hinv, hh]),
        key B 1 (Set.Ioi h) isOpen_Ioi ht' fun u hu ↦ hB1 u (Set.mem_Ioi.1 hu).le, add_zero]
  have hcont : Continuous fun t ↦ deriv A t + deriv B t :=
    (hAc.continuous_deriv (by simp)).add (hBc.continuous_deriv (by simp))
  have hg : Integrable fun t ↦ deriv A t + deriv B t := by
    refine (integrableOn_iff_integrable_of_support_subset (s := Set.Ioc (-h) h) ?_).1
      hcont.integrableOn_Ioc
    exact fun t ht ↦ by_contra fun hn ↦ ht (hsupp t hn)
  refine ⟨fun t ↦ A t - B t, fun t ↦ deriv A t + deriv B t, hAc.sub hBc,
    fun t ↦ ⟨sub_nonneg.2 (hBA t), by linarith only [hAle t, hBnn t]⟩, fun t ht ↦ ?_,
    fun t ht ↦ ?_, fun t ↦ ?_, hg, ?_⟩
  · rcases not_and_or.1 ht with ht | ht
    · have h1 := hA0 t (not_lt.1 ht)
      have h2 := hBA t
      change A t - B t = 0
      linarith only [h1, h2, hBnn t]
    · change A t - B t = 0
      rw [hA1 t (by linarith only [not_lt.1 ht, hinv, hh]), hB1 t (not_lt.1 ht), sub_self]
  · have h' := abs_le.1 ht
    change A t - B t = 1
    rw [hA1 t (by linarith only [h'.1]), hB0 t h'.2, sub_zero]
  · change |deriv (A - B) t| ≤ _
    rw [deriv_sub (hAc.differentiable (by simp)).differentiableAt
      (hBc.differentiable (by simp)).differentiableAt]
    exact abs_le.2 ⟨by linarith only [hAd t], by linarith only [hBd t]⟩
  · have hle : -h ≤ h := by linarith only [hh]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
      ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_add
        ((hAc.continuous_deriv (by simp)).intervalIntegrable _ _)
        ((hBc.continuous_deriv (by simp)).intervalIntegrable _ _),
      intervalIntegral.integral_deriv_eq_sub
        (fun u _ ↦ (hAc.differentiable (by simp)).differentiableAt)
        ((hAc.continuous_deriv (by simp)).intervalIntegrable _ _),
      intervalIntegral.integral_deriv_eq_sub
        (fun u _ ↦ (hBc.differentiable (by simp)).differentiableAt)
        ((hBc.continuous_deriv (by simp)).intervalIntegrable _ _),
      hAh, hA0 (-h) le_rfl, hB1 h le_rfl, hfar]
    norm_num

private theorem frInner_core {U : Set (Vec d)} (hUb : Bornology.IsBounded U)
    (w : H1Function U) {M : ℝ} (hM : 0 ≤ M) (hw : ∀ᵐ y ∂volume.restrict U, |w.toFun y| ≤ M)
    (c : Vec d) (k : ℤ) (hbox : ∀ y : Vec d, (∀ j, |y j - c j| ≤ (3 : ℝ) ^ k / 2) → y ∈ U)
    (i : Fin d) : |∫ y in cube c k, w.grad y i| ≤ 2 * M * ((3 : ℝ) ^ k) ^ (d - 1) := by
  set h : ℝ := (3 : ℝ) ^ k / 2 with hhdef
  have hh : 0 < h := by positivity
  have hmem : ∀ y : Vec d, y ∈ cube c k ↔ ∀ j, y j - c j ∈ Set.Ioo (-h) h := fun y ↦ by
    rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub,
      mem_openCubeSet_originCube_iff]
    refine forall_congr' fun j ↦ ?_
    rw [Set.mem_Ioo, Pi.sub_apply, show -(1 / 2 : ℝ) * 3 ^ k = -h by rw [hhdef]; ring,
      show (1 / 2 : ℝ) * 3 ^ k = h by rw [hhdef]; ring]
  have hsub : cube c k ⊆ U := fun y hy ↦
    hbox y fun j ↦ abs_le.2 (Set.Ioo_subset_Icc_self ((hmem y).1 hy j))
  have hcm : MeasurableSet (cube c k) :=
    ((isOpen_openCubeSet _).vadd c).measurableSet
  have hk : ∀ n : ℕ, 0 < (n : ℝ) + h⁻¹ := fun n ↦ by positivity
  have hkh : ∀ n : ℕ, 1 ≤ ((n : ℝ) + h⁻¹) * h := fun n ↦ by
    rw [add_mul, inv_mul_cancel₀ hh.ne']
    exact le_add_of_nonneg_left (by positivity)
  choose η g hηc hη01 hη0 hη1 hηd hg hgint using fun n ↦ frInner_exists_cutoff hh (hk n) (hkh n)
  set φ : ℕ → Vec d → ℝ := fun n y ↦ ∏ j, η n (y j - c j) with hφ
  have hφc : ∀ n, ContDiff ℝ ∞ (φ n) := fun n ↦
    contDiff_prod fun j _ ↦
    (hηc n).comp ((contDiff_apply ℝ ℝ j).sub contDiff_const)
  set K : Set (Vec d) := Set.pi Set.univ fun j ↦ Set.Icc (c j - h) (c j + h) with hKdef
  have hφsupp : ∀ n, Function.support (φ n) ⊆ K := by
    intro n y hy j _
    have : y j - c j ∈ Set.Ioo (-h) h := by_contra fun hn ↦
      hy (Finset.prod_eq_zero (Finset.mem_univ j) (hη0 n _ hn))
    exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hts : ∀ n, tsupport (φ n) ⊆ K := fun n ↦ closure_minimal (hφsupp n) hK.isClosed
  have htsU : ∀ n, tsupport (φ n) ⊆ U := fun n y hy ↦ hbox y fun j ↦ by
    have := hts n hy j (Set.mem_univ j)
    exact abs_le.2 ⟨by linarith only [this.1], by linarith only [this.2]⟩
  have hbound : ∀ n, |∫ y in U, w.grad y i * φ n y| ≤
      2 * M * ((3 : ℝ) ^ k) ^ (d - 1) := by
    intro n
    have hweak := w.hasWeakGradient i (φ n) (hφc n)
      (HasCompactSupport.of_support_subset_isCompact hK (hφsupp n)) (htsU n)
    rw [← abs_neg, ← hweak]
    set G : Fin d → ℝ → ℝ := Function.update (fun _ ↦ η n) i (g n) with hG
    set H : Fin d → ℝ → ℝ := fun j t ↦ G j (t - c j) with hH
    have hGi : G i = g n := Function.update_self ..
    have hGj : ∀ j ≠ i, G j = η n := fun j hj ↦ Function.update_of_ne hj ..
    have hηint : Integrable (η n) ∧ ∫ t, η n t ≤ (3 : ℝ) ^ k := by
      have h0 : ∀ t, t ∉ Set.Ioo (-h) h → η n t = 0 := hη0 n
      have hint : Integrable (η n) :=
        (hηc n).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.intro isCompact_Icc fun t ht ↦
            h0 t fun hn ↦ ht (Set.Ioo_subset_Icc_self hn))
      refine ⟨hint, ?_⟩
      have hle : ∀ t, η n t ≤ (Set.Ioo (-h) h).indicator (fun _ ↦ (1 : ℝ)) t := fun t ↦ by
        by_cases ht : t ∈ Set.Ioo (-h) h
        · rw [Set.indicator_of_mem ht]; exact (hη01 n t).2
        · rw [Set.indicator_of_notMem ht, h0 t ht]
      refine (integral_mono hint
        ((integrable_indicator_iff measurableSet_Ioo).2
          (integrableOn_const measure_Ioo_lt_top.ne)) hle).trans_eq ?_
      rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le
        (by linarith only [hh]), smul_eq_mul, mul_one, hhdef]
      ring
    have hGint : ∀ j, Integrable (G j) := fun j ↦ by
      by_cases hj : j = i
      · rw [hj, hGi]; exact hg n
      · rw [hGj j hj]; exact hηint.1
    have hGnn : ∀ j t, 0 ≤ G j t := fun j t ↦ by
      by_cases hj : j = i
      · rw [hj, hGi]; exact (abs_nonneg _).trans (hηd n t)
      · rw [hGj j hj]; exact (hη01 n t).1
    have hprod : Integrable (fun y : Vec d ↦ ∏ j, H j (y j)) :=
      Integrable.fintype_prod fun j ↦ (hGint j).comp_sub_right (c j)
    have hderiv : ∀ y, |fderiv ℝ (φ n) y (basisVec i)| ≤ ∏ j, H j (y j) := by
      intro y
      have hline : HasDerivAt (fun t : ℝ ↦ φ n (y + t • basisVec i))
          (fderiv ℝ (φ n) y (basisVec i)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ y + t • basisVec i) (basisVec i) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec i)).const_add y
        have h3 : HasFDerivAt (φ n) (fderiv ℝ (φ n) y) (y + (0 : ℝ) • basisVec i) := by
          rw [zero_smul, add_zero]
          exact ((hφc n).differentiable (by simp) y).hasFDerivAt
        exact h3.comp_hasDerivAt (0 : ℝ) h1
      have hsplit : (fun t : ℝ ↦ φ n (y + t • basisVec i)) =
          fun t ↦ η n (y i - c i + t) * ∏ j ∈ Finset.univ.erase i, η n (y j - c j) := by
        funext t
        change ∏ j, η n ((y + t • basisVec i) j - c j) = _
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        congr 1
        · simp [basisVec, sub_add_eq_add_sub, add_sub_assoc]
        · exact Finset.prod_congr rfl fun j hj ↦ by
            simp [basisVec, Finset.ne_of_mem_erase hj]
      have h2 : HasDerivAt (fun t : ℝ ↦ η n (y i - c i + t))
          (deriv (η n) (y i - c i)) 0 := by
        refine HasDerivAt.comp_const_add (y i - c i) 0 ?_
        rw [add_zero]
        exact ((hηc n).differentiable (by simp) _).hasDerivAt
      rw [hsplit] at hline
      rw [hline.unique (h2.mul_const _), abs_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ (hη01 n _).1)]
      have hHi : H i (y i) = g n (y i - c i) := by simp only [hH, hGi]
      refine mul_le_mul ((hηd n _).trans_eq hHi.symm)
        (le_of_eq (Finset.prod_congr rfl fun j hj ↦ ?_))
        (Finset.prod_nonneg fun j _ ↦ (hη01 n _).1)
        ((abs_nonneg _).trans ((hηd n _).trans_eq hHi.symm))
      show η n (y j - c j) = G j (y j - c j)
      rw [hGj j (Finset.ne_of_mem_erase hj)]
    have hHI : ∀ j, ∫ t, H j t = ∫ t, G j t := fun j ↦ integral_sub_right_eq_self (G j) (c j)
    have hmass : ∫ y : Vec d, ∏ j, H j (y j) ≤ 2 * ((3 : ℝ) ^ k) ^ (d - 1) := by
      rw [integral_fintype_prod_volume_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        hHI i, hGi, hgint n]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      have hcard : (Finset.univ.erase i).card = d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      rw [← hcard, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun j _ ↦ integral_nonneg fun t ↦ hGnn j _) fun j hj ↦ ?_
      rw [hHI j, hGj j (Finset.ne_of_mem_erase hj)]
      exact hηint.2
    calc |∫ y in U, w.toFun y * fderiv ℝ (φ n) y (basisVec i)|
        ≤ ∫ y in U, M * ∏ j, H j (y j) := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le (hprod.restrict.const_mul M) ?_
          filter_upwards [hw] with y hy
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul hy (hderiv y) (abs_nonneg _) hM
      _ ≤ M * (2 * ((3 : ℝ) ^ k) ^ (d - 1)) := by
          rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left (le_trans ?_ hmass) hM
          exact setIntegral_le_integral hprod
            (.of_forall fun y ↦ Finset.prod_nonneg fun j _ ↦ hGnn j _)
      _ = _ := by ring
  have hlim : Tendsto (fun n ↦ ∫ y in U, w.grad y i * φ n y) atTop
      (𝓝 (∫ y in U,
        (cube c k).indicator (fun z ↦ w.grad z i) y)) := by
    have : IsFiniteMeasure (volume.restrict U) :=
      isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
    have hgi : Integrable (fun y ↦ w.grad y i) (volume.restrict U) :=
      (w.gradMemL2 i).integrable one_le_two
    refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖w.grad y i‖)
      (fun n ↦ hgi.aestronglyMeasurable.mul (hφc n).continuous.aestronglyMeasurable)
      hgi.norm (fun n ↦ .of_forall fun y ↦ ?_) (.of_forall fun y ↦ ?_)
    · rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ (hη01 n _).1)]
      exact Finset.prod_le_one₀ (fun j _ ↦ (hη01 n _).1) fun j _ ↦ (hη01 n _).2
    · by_cases hy : y ∈ cube c k
      · rw [Set.indicator_of_mem hy]
        have h1 : ∀ᶠ n : ℕ in atTop, φ n y = 1 := by
          have hj : ∀ j, ∀ᶠ n : ℕ in atTop, η n (y j - c j) = 1 := by
            intro j
            have hyj := (hmem y).1 hy j
            have hgap : 0 < h - |y j - c j| := sub_pos.2 (abs_lt.2 hyj)
            filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (h - |y j - c j|)⁻¹]
              with n hn
            refine hη1 n _ ?_
            have : ((n : ℝ) + h⁻¹)⁻¹ ≤ h - |y j - c j| :=
              inv_le_of_inv_le₀ hgap (hn.trans (le_add_of_nonneg_right (by positivity)))
            linarith only [this]
          filter_upwards [eventually_all.2 hj] with n hn
          exact Finset.prod_eq_one fun j _ ↦ hn j
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [h1] with n hn
        rw [hn, mul_one]
      · rw [Set.indicator_of_notMem hy]
        obtain ⟨j, hj⟩ := not_forall.1 (mt (hmem y).2 hy)
        have h0 : ∀ n, φ n y = 0 := fun n ↦
          Finset.prod_eq_zero (Finset.mem_univ j) (hη0 n _ hj)
        simp only [h0, mul_zero, tendsto_const_nhds]
  rw [setIntegral_indicator hcm, Set.inter_eq_right.2 hsub] at hlim
  exact le_of_tendsto' hlim.abs hbound

/-- **The faces** (`06:226`): if `w ∈ H¹(□_l)` and `|w| ≤ M`, then for every subscale `k < l` the
integral of `∂ᵢw` over `□_k` is at most `2M` times the area `3^{k(d-1)}` of a face. -/
theorem frInner_abs_setIntegral_grad_le {k l : ℤ} (hkl : k < l)
    (w : H1Function (openCubeSet (originCube d l))) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ᵐ y ∂volume.restrict (openCubeSet (originCube d l)), |w.toFun y| ≤ M) (i : Fin d) :
    |∫ y in openCubeSet (originCube d k), w.grad y i| ≤ 2 * M * ((3 : ℝ) ^ k) ^ (d - 1) := by
  have h := frInner_core (isBounded_openCubeSet _) w hM hw 0 k (fun y hy ↦ ?_) i
  · have e : cube 0 k = openCubeSet (originCube d k) := by
      ext y
      simp [cube, Set.mem_vadd_set_iff_neg_vadd_mem]
    rwa [e] at h
  · have hhl : (3 : ℝ) ^ k / 2 < (3 : ℝ) ^ l / 2 :=
      div_lt_div_of_pos_right (zpow_lt_zpow_right₀ (by norm_num) hkl) two_pos
    rw [mem_openCubeSet_originCube_iff]
    intro j
    have := abs_le.1 (hy j)
    rw [Pi.zero_apply, sub_zero] at this
    exact ⟨by linarith only [this.1, hhl], by linarith only [this.2, hhl]⟩

/-- **The faces of an off-centre cell** (`06:226`): if `w ∈ H¹₀(□_l)` and `|w| ≤ M` a.e., then for
every cell `c + □_k ⊆ □_l`, `k ≤ l` (which may touch `∂□_l`), the integral of `∂ᵢw` over the cell is
at most `2M` times the area `3^{k(d-1)}` of a face. The cell lies in the interior of `□_{l+1}`, to
which `w` is extended by zero. -/
theorem frInner_abs_setIntegral_grad_le_cube {k l : ℤ} (hkl : k ≤ l) {c : Vec d}
    (hc : cube c k ⊆ openCubeSet (originCube d l))
    (w : H10Function (openCubeSet (originCube d l))) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ᵐ y ∂volume.restrict (openCubeSet (originCube d l)), |w.toH1Function.toFun y| ≤ M)
    (i : Fin d) :
    |∫ y in cube c k, w.toH1Function.grad y i| ≤ 2 * M * ((3 : ℝ) ^ k) ^ (d - 1) := by
  have hUV : openCubeSet (originCube d l) ⊆ openCubeSet (originCube d (l + 1)) := fun y hy ↦ by
    rw [mem_openCubeSet_originCube_iff] at hy ⊢
    have h : (3 : ℝ) ^ l ≤ 3 ^ (l + 1) := zpow_le_zpow_right₀ (by norm_num) (by lia)
    exact fun j ↦ ⟨by linarith only [(hy j).1, h], by linarith only [(hy j).2, h]⟩
  have hUm := (isOpen_openCubeSet (originCube d l)).measurableSet
  set w' := w.extendByZeroToOpenSuperset hUm (isOpen_openCubeSet _) hUV with hw'
  have hc0 : c ∈ openCubeSet (originCube d l) := by
    refine hc (Set.mem_vadd_set.2 ⟨0, ?_, add_zero c⟩)
    rw [mem_openCubeSet_originCube_iff]
    exact fun j ↦ ⟨by simp; positivity, by simp; positivity⟩
  have hcm : MeasurableSet (cube c k) := ((isOpen_openCubeSet _).vadd c).measurableSet
  have h := frInner_core (isBounded_openCubeSet _) w'.toH1Function hM ?_ c k ?_ i
  · refine (le_of_eq (congrArg abs (setIntegral_congr_fun hcm fun y hy ↦ ?_))).trans h
    change _ = (Set.indicator _ w.toH1Function.grad y) i
    rw [Set.indicator_of_mem (hc hy)]
  · have h1 := (ae_restrict_iff' hUm).1 hw
    refine ae_restrict_of_ae (h1.mono fun y hy ↦ ?_)
    change |Set.indicator _ w.toH1Function.toFun y| ≤ M
    by_cases hyU : y ∈ openCubeSet (originCube d l)
    · rw [Set.indicator_of_mem hyU]; exact hy hyU
    · rw [Set.indicator_of_notMem hyU, abs_zero]; exact hM
  · intro y hy
    have h3 : (3 : ℝ) ^ (l + 1) = 3 ^ l * 3 := zpow_add_one₀ (by norm_num) l
    have hkl' : (3 : ℝ) ^ k ≤ 3 ^ l := zpow_le_zpow_right₀ (by norm_num) hkl
    rw [mem_openCubeSet_originCube_iff] at hc0 ⊢
    intro j
    have h1 := abs_le.1 (hy j)
    have h2 := hc0 j
    have h4 : (0 : ℝ) < 3 ^ l := zpow_pos (by norm_num) l
    exact ⟨by linarith only [h1.1, h1.2, h2.1, h2.2, hkl', h3, h4],
      by linarith only [h1.1, h1.2, h2.1, h2.2, hkl', h3, h4]⟩

end AnomalousScaling
