module

public import AZCondensed.Prelim.Necas.SineBasis
public import Homogenization.Sobolev.H1.BasicLemmas
import Homogenization.Sobolev.Foundations.Cutoff.Profile
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Zero trace of the Dirichlet sine modes

Adapted from `AnomalousScaling/Prelim/Shared/SineH2.lean`. The endpoint cutoffs give smooth
compactly supported approximants that converge in both value and gradient. -/

public section

open MeasureTheory Homogenization Real Set Filter
open scoped ENNReal Topology

namespace AZCondensed.Necas

variable {d : ℕ} {a : Vec d} {L : ℝ}

private noncomputable def cutSine (n : ℕ) (w L t : ℝ) : ℝ :=
  smoothTransitionProfile ((n + 1) * t - 1) * smoothTransitionProfile ((n + 1) * (L - t) - 1) *
    sin (w * t)

private noncomputable def cutSineDeriv (n : ℕ) (w L t : ℝ) : ℝ :=
  (deriv smoothTransitionProfile ((n + 1) * t - 1) * (n + 1) *
        smoothTransitionProfile ((n + 1) * (L - t) - 1) +
      smoothTransitionProfile ((n + 1) * t - 1) *
        (deriv smoothTransitionProfile ((n + 1) * (L - t) - 1) * -(n + 1))) * sin (w * t) +
    smoothTransitionProfile ((n + 1) * t - 1) * smoothTransitionProfile ((n + 1) * (L - t) - 1) *
      (cos (w * t) * w)

private theorem contDiff_cutSine (n : ℕ) (w L : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cutSine n w L) :=
  ((smoothTransitionProfile.smooth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (smoothTransitionProfile.smooth.comp
      ((contDiff_const.mul (contDiff_const.sub contDiff_id)).sub contDiff_const))).mul
    (contDiff_const.mul contDiff_id).sin

private theorem hasDerivAt_cutSine (n : ℕ) (w L t : ℝ) :
    HasDerivAt (cutSine n w L) (cutSineDeriv n w L t) t := by
  have hθ : ∀ s, HasDerivAt smoothTransitionProfile (deriv smoothTransitionProfile s) s :=
    fun s => (smoothTransitionProfile.differentiable s).hasDerivAt
  have h₁ : HasDerivAt (fun t : ℝ => (n + 1) * t - 1) (n + 1) t := by
    simpa using ((hasDerivAt_id t).const_mul ((n : ℝ) + 1)).sub_const 1
  have h₂ : HasDerivAt (fun t : ℝ => (n + 1) * (L - t) - 1) (-(n + 1)) t := by
    simpa using (((hasDerivAt_id t).const_sub L).const_mul ((n : ℝ) + 1)).sub_const 1
  have h₃ : HasDerivAt (fun t : ℝ => w * t) w t := by
    simpa using (hasDerivAt_id t).const_mul w
  exact (((hθ _).comp t h₁).mul ((hθ _).comp t h₂)).mul h₃.sin

private theorem abs_cutSine_le_one (n : ℕ) (w L t : ℝ) : |cutSine n w L t| ≤ 1 := by
  rw [cutSine, abs_mul, abs_mul, abs_of_nonneg (smoothTransitionProfile.nonneg _),
    abs_of_nonneg (smoothTransitionProfile.nonneg _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (abs_sin_le_one _)
  exact (mul_le_of_le_one_left (smoothTransitionProfile.nonneg _)
    (smoothTransitionProfile.le_one _)).trans (smoothTransitionProfile.le_one _)

private theorem mem_Icc_of_cutSine_ne_zero {n : ℕ} {w L t : ℝ} (h : cutSine n w L t ≠ 0) :
    t ∈ Icc (1 / (n + 1) : ℝ) (L - 1 / (n + 1)) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h' := (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 h).1)
  have h₁ : 0 < (n + 1) * t - 1 := not_le.1 fun hc =>
    h'.1 (smoothTransitionProfile.zero_of_nonpos hc)
  have h₂ : 0 < (n + 1) * (L - t) - 1 := not_le.1 fun hc =>
    h'.2 (smoothTransitionProfile.zero_of_nonpos hc)
  constructor
  · rw [div_le_iff₀ hn]
    linarith
  · rw [le_sub_comm, div_le_iff₀ hn]
    linarith

private theorem abs_deriv_transition_mul_le {n : ℕ} {w s v : ℝ} (hw : 0 ≤ w)
    (hv : |v| ≤ w * s) :
    |deriv smoothTransitionProfile ((n + 1) * s - 1) * (n + 1) * v| ≤
      smoothTransitionProfile.derivBound * (2 * w) := by
  have hD := smoothTransitionProfile.derivBound_nonneg
  rcases le_or_gt 1 ((n + 1) * s - 1) with h | h
  · rw [smoothTransitionProfile.deriv_zero_of_one_le h, zero_mul, zero_mul, abs_zero]
    positivity
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [mul_assoc, abs_mul, ← Real.norm_eq_abs]
  refine mul_le_mul (smoothTransitionProfile.norm_deriv_le _) ?_ (abs_nonneg _) hD
  rw [abs_mul, abs_of_pos hn]
  calc (n + 1) * |v| ≤ (n + 1) * (w * s) := mul_le_mul_of_nonneg_left hv hn.le
    _ = w * ((n + 1) * s) := by ring
    _ ≤ w * 2 := mul_le_mul_of_nonneg_left (by linarith) hw
    _ = 2 * w := mul_comm _ _

private theorem abs_cutSineDeriv_le (n k : ℕ) {L t : ℝ} (hL : 0 < L) (ht : t ∈ Ioo 0 L) :
    |cutSineDeriv n ((k + 1) * π / L) L t| ≤
      ((k + 1) * π / L) * (4 * smoothTransitionProfile.derivBound + 1) := by
  set w : ℝ := (k + 1) * π / L with hw
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hs₁ : |sin (w * t)| ≤ w * t :=
    abs_sin_le_abs.trans_eq (abs_of_nonneg (mul_nonneg hw0 ht.1.le))
  have hs₂ : |sin (w * t)| ≤ w * (L - t) := by
    have hwL : w * L = (k + 1 : ℕ) * π := by rw [hw, div_mul_cancel₀ _ hL.ne']; push_cast; ring
    have h : sin (w * t) = -((-1) ^ (k + 1) * sin (w * (L - t))) := by
      rw [← sin_nat_mul_pi_sub, ← hwL]
      congr 1
      ring
    rw [h, abs_neg, abs_mul, abs_neg_one_pow, one_mul]
    exact abs_sin_le_abs.trans_eq (abs_of_nonneg (mul_nonneg hw0 (sub_nonneg.2 ht.2.le)))
  have h₁ := abs_deriv_transition_mul_le (n := n) hw0 hs₁
  have h₂ := abs_deriv_transition_mul_le (n := n) hw0 hs₂
  set θ₁ := smoothTransitionProfile ((n + 1) * t - 1)
  set θ₂ := smoothTransitionProfile ((n + 1) * (L - t) - 1)
  have hθ : ∀ s, |smoothTransitionProfile s| ≤ 1 := fun s =>
    (abs_of_nonneg (smoothTransitionProfile.nonneg s)).trans_le (smoothTransitionProfile.le_one s)
  have h₃ : |θ₁ * θ₂ * (cos (w * t) * w)| ≤ w := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hw0]
    calc |θ₁| * |θ₂| * (|cos (w * t)| * w) ≤ 1 * 1 * (1 * w) := by
          gcongr
          exacts [hθ _, hθ _, abs_cos_le_one _]
      _ = w := by ring
  have hsplit : cutSineDeriv n w L t =
      deriv smoothTransitionProfile ((n + 1) * t - 1) * (n + 1) * sin (w * t) * θ₂ -
        deriv smoothTransitionProfile ((n + 1) * (L - t) - 1) * (n + 1) * sin (w * t) * θ₁ +
      θ₁ * θ₂ * (cos (w * t) * w) := by
    simp only [cutSineDeriv, θ₁, θ₂]
    ring
  have hmul : ∀ u s : ℝ, |u| ≤ smoothTransitionProfile.derivBound * (2 * w) →
      |u * smoothTransitionProfile s| ≤ smoothTransitionProfile.derivBound * (2 * w) := by
    intro u s hu
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hθ s)).trans hu
  rw [hsplit]
  refine ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add (hmul _ _ h₁) (hmul _ _ h₂))) h₃)).trans_eq ?_
  ring

private theorem eventually_cutSine_eq (w : ℝ) {L t : ℝ} (ht : t ∈ Ioo 0 L) :
    ∀ᶠ n : ℕ in atTop, cutSine n w L t = sin (w * t) ∧ cutSineDeriv n w L t = cos (w * t) * w := by
  have h : ∀ s : ℝ, 0 < s → ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ (n + 1) * s - 1 := by
    intro s hs
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 / s)] with n hn
    rw [div_le_iff₀ hs] at hn
    nlinarith
  filter_upwards [h t ht.1, h (L - t) (sub_pos.2 ht.2)] with n h₁ h₂
  simp only [cutSine, cutSineDeriv, smoothTransitionProfile.one_of_one_le h₁,
    smoothTransitionProfile.one_of_one_le h₂, smoothTransitionProfile.deriv_zero_of_one_le h₁,
    smoothTransitionProfile.deriv_zero_of_one_le h₂]
  constructor <;> ring

private theorem tendsto_eLpNorm_sub_of_bounded_eventuallyEq {μ : Measure (Vec d)}
    [IsFiniteMeasure μ] {f : ℕ → Vec d → ℝ} {g : Vec d → ℝ} {C : ℝ}
    (hf : ∀ n, Continuous (f n)) (hg : Continuous g)
    (hb : ∀ n, ∀ᵐ x ∂μ, |f n x - g x| ≤ C)
    (heq : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, f n x = g x) :
    Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2 μ) atTop (𝓝 0) := by
  have h := tendsto_lintegral_of_dominated_convergence (μ := μ)
    (F := fun n x => ‖f n x - g x‖ₑ ^ (2 : ℝ)) (f := fun _ => 0)
    (fun _ => ENNReal.ofReal C ^ (2 : ℝ))
    (fun n => (((hf n).sub hg).measurable.enorm).pow_const _)
    (fun n => (hb n).mono fun x hx => ENNReal.rpow_le_rpow
      (by rw [← ofReal_norm, Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal hx) (by norm_num))
    (by
      rw [lintegral_const]
      exact ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) (measure_ne_top μ _))
    (heq.mono fun x hx => tendsto_nhds_of_eventually_eq (hx.mono fun n hn => by simp [hn]))
  simp only [lintegral_zero] at h
  have h' := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp h
  have he : ∀ n, eLpNorm (fun x => f n x - g x) 2 μ =
      (∫⁻ x, ‖f n x - g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := fun n => by
    change eLpNorm (f n - g) 2 μ = _
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      (((hf n).sub hg).aestronglyMeasurable), ENNReal.toReal_ofNat]
    rfl
  simp only [he]
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1 / 2 : ℝ))] using h' 

/-- A Dirichlet sine mode is a zero-trace Sobolev function with its classical gradient. -/
noncomputable def sineH10 (hL : 0 < L) (k : Fin d → ℕ) :
    H10Function (axisCube a L) := by
  have hB : MeasurableSet (axisCube a L) := (isOpen_axisCube a L).measurableSet
  set χ : ℕ → Vec d → ℝ := fun n x => ∏ i, cutSine n (sineFreq L k i) L (x i - a i) with hχ
  set D : ℕ → Fin d → Vec d → ℝ := fun n j x =>
    cutSineDeriv n (sineFreq L k j) L (x j - a j) *
      ∏ i ∈ Finset.univ.erase j, cutSine n (sineFreq L k i) L (x i - a i) with hD
  have hsm : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (χ n) := fun n =>
    contDiff_prod fun i _ => (contDiff_cutSine _ _ _).comp
      ((contDiff_apply ℝ ℝ i).sub contDiff_const)
  have hderiv : ∀ n j x, fderiv ℝ (χ n) x (basisVec j) = D n j x := by
    intro n j x
    have h : ∀ i, HasFDerivAt (fun y : Vec d => cutSine n (sineFreq L k i) L (y i - a i))
        (cutSineDeriv n (sineFreq L k i) L (x i - a i) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) x := fun i =>
      (hasDerivAt_cutSine _ _ _ _).comp_hasFDerivAt x ((hasFDerivAt_apply i x).sub_const (a i))
    have hP : HasFDerivAt (χ n) _ x := HasFDerivAt.finsetProd (u := Finset.univ) fun i _ => h i
    rw [hP.fderiv, _root_.sum_apply, Finset.sum_eq_single j]
    · simp [hD, basisVec_apply, mul_comm]
    · intro i _ hi
      simp [basisVec_apply, hi]
    · simp
  have hK : ∀ n, tsupport (χ n) ⊆
      univ.pi fun i => Icc (a i + 1 / (n + 1)) (a i + (L - 1 / (n + 1))) := by
    intro n
    refine closure_minimal (fun x hx i _ => ?_) (isClosed_set_pi fun _ _ => isClosed_Icc)
    have h := mem_Icc_of_cutSine_ne_zero (Finset.prod_ne_zero_iff.1 hx i (Finset.mem_univ i))
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hsub : ∀ n, tsupport (χ n) ⊆ axisCube a L := by
    intro n x hx i _
    have h := hK n hx i (mem_univ i)
    have : (0 : ℝ) < 1 / (n + 1) := by positivity
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hcs : ∀ n, HasCompactSupport (χ n) := fun n =>
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset (isClosed_tsupport _) (hK n)
  have hev : ∀ x ∈ axisCube a L, ∀ᶠ n : ℕ in atTop, ∀ i,
      cutSine n (sineFreq L k i) L (x i - a i) = sin (sineFreq L k i * (x i - a i)) ∧
      cutSineDeriv n (sineFreq L k i) L (x i - a i) =
        cos (sineFreq L k i * (x i - a i)) * sineFreq L k i := by
    intro x hx
    rw [eventually_all]
    intro i
    have h := hx i (mem_univ i)
    exact eventually_cutSine_eq _ ⟨by linarith [h.1], by linarith [h.2]⟩
  let g : Vec d → Vec d := fun x j => sineFreq L k j * sineMode a L (Pi.single j 1) k x
  have hg : ∀ j, Continuous fun x => g x j := fun j =>
    continuous_const.mul (contDiff_sineMode a L _ k).continuous
  have hDc : ∀ n j, Continuous (D n j) := by
    intro n j
    simpa only [hderiv] using ((hsm n).continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := basisVec j))
  have hχb : ∀ n x, |χ n x| ≤ 1 := by
    intro n x
    rw [hχ, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => abs_cutSine_le_one _ _ _ _
  have hDb : ∀ n j x, x ∈ axisCube a L → |D n j x| ≤
      sineFreq L k j * (4 * smoothTransitionProfile.derivBound + 1) := by
    intro n j x hx
    have h := hx j (mem_univ j)
    have h1 := abs_cutSineDeriv_le n (k j) hL
      (t := x j - a j) ⟨by linarith [h.1], by linarith [h.2]⟩
    simp only [hD, abs_mul, Finset.abs_prod]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one₀
      (fun _ _ => abs_nonneg _) fun _ _ => abs_cutSine_le_one _ _ _ _)).trans h1
  have hgb : ∀ j x, |g x j| ≤ sineFreq L k j := by
    intro j x
    have hw : 0 ≤ sineFreq L k j := by unfold sineFreq; positivity
    exact (abs_mul _ _).trans_le (by rw [abs_of_nonneg hw]; exact mul_le_of_le_one_right hw (abs_sineMode_le_one a L _ _ _))
  have hχlim : Tendsto (fun n => eLpNorm (fun x => χ n x - sineMode a L 0 k x) 2
      (volume.restrict (axisCube a L))) atTop (𝓝 0) := by
    apply tendsto_eLpNorm_sub_of_bounded_eventuallyEq (C := 2)
      (fun n => (hsm n).continuous) (contDiff_sineMode a L _ k).continuous
    · intro n
      exact ae_of_all _ fun x => (abs_sub _ _).trans (by linarith [hχb n x, abs_sineMode_le_one a L 0 k x])
    · apply ae_restrict_of_forall_mem hB
      intro x hx
      filter_upwards [hev x hx] with n hn
      simp [hχ, sineMode, fun i => (hn i).1]
  have hDlim : ∀ j, Tendsto (fun n => eLpNorm (fun x => D n j x - g x j) 2
      (volume.restrict (axisCube a L))) atTop (𝓝 0) := by
    intro j
    apply tendsto_eLpNorm_sub_of_bounded_eventuallyEq
      (C := sineFreq L k j * (4 * smoothTransitionProfile.derivBound + 1) + sineFreq L k j)
      (fun n => hDc n j) (hg j)
    · intro n
      exact ae_restrict_of_forall_mem hB fun x hx => (abs_sub _ _).trans (add_le_add (hDb n j x hx) (hgb j x))
    · apply ae_restrict_of_forall_mem hB
      intro x hx
      filter_upwards [hev x hx] with n hn
      have hrest : ∏ i ∈ Finset.univ.erase j, cutSine n (sineFreq L k i) L (x i - a i) =
          ∏ i ∈ Finset.univ.erase j,
            sin (sineFreq L k i * (x i - a i) + (Pi.single j 1 : Fin d → ℕ) i * (π / 2)) :=
        Finset.prod_congr rfl fun i hi => by
          simp [(hn i).1, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
      simp only [g, hD, (hn j).2, hrest, sineMode]
      rw [← Finset.mul_prod_erase _ (fun i => sin (sineFreq L k i * (x i - a i) +
        (Pi.single j 1 : Fin d → ℕ) i * (π / 2))) (Finset.mem_univ j), Pi.single_eq_same,
        Nat.cast_one, one_mul, sin_add_pi_div_two]
      ring
  exact {
    toFun := sineMode a L 0 k
    grad := g
    memL2 := memLp_sineMode a L 0 k
    gradMemL2 := fun j => (memLp_sineMode a L _ k).const_mul _
    hasWeakGradient := fun j => by
      simpa only [fderiv_sineMode, zero_add] using
        (HasWeakPartialDerivOn.of_contDiff (U := axisCube a L) (i := j)
          ((contDiff_sineMode a L 0 k).of_le (by simp)))
    approx := χ
    approx_smooth := hsm
    approx_hasCompactSupport := hcs
    approx_support_subset := hsub
    tendsto_approx := hχlim
    tendsto_approx_grad := fun j => by simpa only [hderiv] using hDlim j }

theorem sineH10_toFun (hL : 0 < L) (k : Fin d → ℕ) :
    (sineH10 (a := a) hL k).toFun = sineMode a L 0 k := by
  simp [sineH10]

theorem sineH10_grad (hL : 0 < L) (k : Fin d → ℕ) :
    (sineH10 (a := a) hL k).grad = fun x j => sineFreq L k j * sineMode a L (Pi.single j 1) k x := by
  simp [sineH10]

end AZCondensed.Necas
