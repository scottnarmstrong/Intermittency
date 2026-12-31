module

public import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInterior
import AnomalousScaling.Prelim.Shared.SineBasis
import Homogenization.Sobolev.Foundations.Cutoff.Profile
import Homogenization.Sobolev.Foundations.ZeroTraceAverages
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The `H²` estimate for the Dirichlet Laplacian on a cube, with constant one

AZ §10, "The fresh potential" (`sections/10-block.tex`): for a cube `V` and `f ∈ L²(V)`, the
solution `φ ∈ H¹₀(V)` of `-Δφ = f` satisfies `‖∇²φ‖_{L²(V)} ≤ ‖f‖_{L²(V)}` and `(∇φ)_V = 0`.
The proof expands `φ` in products of sines: the coefficients of `φ` are those of `f` divided by
`|ω|²`, and each second derivative is the series of the differentiated modes.

The Hessian is CoarseGraining's `HasWeakHessianOn` and the size of `∇²φ` is its Frobenius norm.
-/

public section

open MeasureTheory Homogenization Real Set Filter
open scoped InnerProductSpace Topology Pointwise

namespace AnomalousScaling.SineH2

variable {d : ℕ} {a : Vec d} {L : ℝ}

private theorem tendsto_integral_mul_of_tendsto_eLpNorm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → α → ℝ} {F₀ g : α → ℝ} (hF : ∀ n, MemLp (F n) 2 μ)
    (hF₀ : MemLp F₀ 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n => eLpNorm (fun x => F n x - F₀ x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, g x * F n x ∂μ) atTop (𝓝 (∫ x, g x * F₀ x ∂μ)) := by
  have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF F₀ hF₀).2 h
  simpa only [inner_toLp_eq_integral_mul] using
    (tendsto_const_nhds (x := hg.toLp g)).inner (𝕜 := ℝ) hLp

/-! ### A sine cut off near the two endpoints -/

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

/-! ### The coefficients of the solution -/

/-- The weak equation may be tested with the products of sines. -/
private theorem integral_vecDot_grad_sineMode (hL : 0 < L) (φ : H1Function (sineBox a L))
    {f : Vec d → ℝ} (hf : MemScalarL2 (sineBox a L) f)
    (hφ : WeakPoissonEquationOn (sineBox a L) φ f) (k : Fin d → ℕ) :
    ∑ j, sineFreq L k j *
        ∫ x in sineBox a L, sineMode a L (Pi.single j 1) k x * φ.grad x j =
      ∫ x in sineBox a L, sineMode a L 0 k x * f x := by
  have hB : MeasurableSet (sineBox a L) := (isOpen_sineBox a L).measurableSet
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
  have hsub : ∀ n, tsupport (χ n) ⊆ sineBox a L := by
    intro n x hx i _
    have h := hK n hx i (mem_univ i)
    have : (0 : ℝ) < 1 / (n + 1) := by positivity
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hcs : ∀ n, HasCompactSupport (χ n) := fun n =>
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset (isClosed_tsupport _) (hK n)
  have htest : ∀ n, ∑ j, ∫ x in sineBox a L, φ.grad x j * D n j x =
      ∫ x in sineBox a L, f x * χ n x := by
    intro n
    rw [← hφ (χ n) (hsm n) (hcs n) (hsub n), ← integral_finsetSum]
    · simp only [vecDot, euclideanGradient, euclideanCoordDeriv, hderiv]
    · intro j _
      have hc : Continuous (D n j) := by
        have := ((hsm n).continuous_fderiv (by simp)).clm_apply (continuous_const (y := basisVec j))
        simpa only [hderiv] using this
      have hcD : HasCompactSupport (D n j) := by
        simpa only [hderiv] using (hcs n).fderiv_apply (𝕜 := ℝ) (basisVec j)
      exact MemLp.integrable_mul (p := 2) (q := 2) (φ.gradMemL2 j)
        ((hc.memLp_of_hasCompactSupport hcD).restrict _)
  have hev : ∀ x ∈ sineBox a L, ∀ᶠ n : ℕ in atTop, ∀ i,
      cutSine n (sineFreq L k i) L (x i - a i) = sin (sineFreq L k i * (x i - a i)) ∧
      cutSineDeriv n (sineFreq L k i) L (x i - a i) =
        cos (sineFreq L k i * (x i - a i)) * sineFreq L k i := by
    intro x hx
    rw [eventually_all]
    intro i
    have h := hx i (mem_univ i)
    exact eventually_cutSine_eq _ ⟨by linarith [h.1], by linarith [h.2]⟩
  have hlimR : Tendsto (fun n => ∫ x in sineBox a L, f x * χ n x) atTop
      (𝓝 (∫ x in sineBox a L, f x * sineMode a L 0 k x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |f x|)
      (fun n => hf.aestronglyMeasurable.mul (hsm n).continuous.aestronglyMeasurable)
      (hf.integrable one_le_two).abs (fun n => ae_of_all _ fun x => ?_)
      (ae_restrict_of_forall_mem hB fun x hx => tendsto_nhds_of_eventually_eq ?_)
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, hχ, Finset.abs_prod]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => abs_cutSine_le_one _ _ _ _)
    · filter_upwards [hev x hx] with n hn
      simp [hχ, sineMode, fun i => (hn i).1]
  have hlimL : ∀ j, Tendsto (fun n => ∫ x in sineBox a L, φ.grad x j * D n j x) atTop
      (𝓝 (∫ x in sineBox a L, φ.grad x j *
        (sineFreq L k j * sineMode a L (Pi.single j 1) k x))) := by
    intro j
    set C : ℝ := sineFreq L k j * (4 * smoothTransitionProfile.derivBound + 1)
    have hint : Integrable (fun x => φ.grad x j) (volume.restrict (sineBox a L)) :=
      (show MemLp (fun x => φ.grad x j) 2 (volume.restrict (sineBox a L)) from
        φ.gradMemL2 j).integrable one_le_two
    refine tendsto_integral_of_dominated_convergence (fun x => |φ.grad x j| * C)
      (fun n => ?_) (hint.abs.mul_const C) (fun n => ae_restrict_of_forall_mem hB fun x hx => ?_)
      (ae_restrict_of_forall_mem hB fun x hx => tendsto_nhds_of_eventually_eq ?_)
    · have hc : Continuous (D n j) := by
        have := ((hsm n).continuous_fderiv (by simp)).clm_apply (continuous_const (y := basisVec j))
        simpa only [hderiv] using this
      exact hint.aestronglyMeasurable.mul hc.aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h := hx j (mem_univ j)
      have h1 := abs_cutSineDeriv_le n (k j) hL
        (t := x j - a j) ⟨by linarith [h.1], by linarith [h.2]⟩
      simp only [hD, abs_mul, Finset.abs_prod]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one₀
        (fun _ _ => abs_nonneg _) fun _ _ => abs_cutSine_le_one _ _ _ _)).trans h1
    · filter_upwards [hev x hx] with n hn
      have hrest : ∏ i ∈ Finset.univ.erase j, cutSine n (sineFreq L k i) L (x i - a i) =
          ∏ i ∈ Finset.univ.erase j,
            sin (sineFreq L k i * (x i - a i) + (Pi.single j 1 : Fin d → ℕ) i * (π / 2)) :=
        Finset.prod_congr rfl fun i hi => by
          simp [(hn i).1, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
      simp only [hD, (hn j).2, hrest, sineMode]
      rw [← Finset.mul_prod_erase _ (fun i => sin (sineFreq L k i * (x i - a i) +
        (Pi.single j 1 : Fin d → ℕ) i * (π / 2))) (Finset.mem_univ j), Pi.single_eq_same,
        Nat.cast_one, one_mul, sin_add_pi_div_two]
      ring
  have h := tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) => hlimL j
  simp only [htest] at h
  have h' := tendsto_nhds_unique h hlimR
  simp only [mul_comm (sineMode a L 0 k _), ← h']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

/-- For `φ ∈ H¹₀` with `-Δφ = f` the sine coefficients of `f` are `|ω|²` times those of `φ`. -/
private theorem sum_sq_sineFreq_mul_integral_sineMode (hL : 0 < L)
    (φ : H10Function (sineBox a L)) {f : Vec d → ℝ} (hf : MemScalarL2 (sineBox a L) f)
    (hφ : WeakPoissonEquationOn (sineBox a L) φ.toH1Function f) (k : Fin d → ℕ) :
    (∑ j, sineFreq L k j ^ 2) * ∫ x in sineBox a L, sineMode a L 0 k x * φ.toH1Function x =
      ∫ x in sineBox a L, sineMode a L 0 k x * f x := by
  rw [← integral_vecDot_grad_sineMode hL φ.toH1Function hf hφ k, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hmode : ∀ x, sineMode a L (Pi.single j 1 + Pi.single j 1) k x = -sineMode a L 0 k x := by
    intro x
    simp only [sineMode]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← neg_mul]
    congr 1
    · rw [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply, Nat.cast_zero, zero_mul, add_zero,
        ← sin_add_pi]
      congr 1
      push_cast
      ring
    · exact Finset.prod_congr rfl fun i hi => by
        simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
  set G : Vec d → ℝ := sineMode a L (Pi.single j 1) k with hG
  have hGsm : ContDiff ℝ (⊤ : ℕ∞) G := contDiff_sineMode a L _ k
  have hGD : ∀ x, fderiv ℝ G x (basisVec j) = -(sineFreq L k j * sineMode a L 0 k x) := by
    intro x
    rw [hG, fderiv_sineMode, hmode, mul_neg]
  -- integrate by parts against the smooth approximants of `φ`, then pass to the limit
  have happ : ∀ n, ∫ x in sineBox a L, G x * fderiv ℝ (φ.approx n) x (basisVec j) =
      ∫ x in sineBox a L, (sineFreq L k j * sineMode a L 0 k x) * φ.approx n x := by
    intro n
    have h := HasWeakGradientOn.of_contDiff (U := sineBox a L) (hGsm.of_le (by simp)) j
      (φ.approx n) (φ.approx_smooth n) (φ.approx_hasCompactSupport n) (φ.approx_support_subset n)
    rw [h, ← integral_neg]
    simp only [hGD, neg_mul, neg_neg]
  have hGmem : MemLp G 2 (volume.restrict (sineBox a L)) := memLp_sineMode a L _ k
  have hlim₁ := tendsto_integral_mul_of_tendsto_eLpNorm
    (fun n => ((((φ.approx_smooth n).continuous_fderiv (by simp)).clm_apply
      continuous_const).memLp_of_hasCompactSupport
        ((φ.approx_hasCompactSupport n).fderiv_apply (𝕜 := ℝ) (basisVec j))).restrict _)
    (φ.toH1Function.gradMemL2 j) hGmem (φ.tendsto_approx_grad j)
  have hlim₂ := tendsto_integral_mul_of_tendsto_eLpNorm
    (fun n => ((φ.approx_smooth n).continuous.memLp_of_hasCompactSupport
      (φ.approx_hasCompactSupport n)).restrict _)
    φ.toH1Function.memL2 ((memLp_sineMode a L 0 k).const_mul (sineFreq L k j))
    φ.tendsto_approx
  simp only [happ] at hlim₁
  rw [tendsto_nhds_unique hlim₁ hlim₂]
  simp only [mul_assoc, integral_const_mul]
  ring

/-- The weak Hessian of the solution, with the Frobenius estimate, on `∏ᵢ (aᵢ, aᵢ + L)`. -/
private theorem exists_weakHessian_sineBox (hL : 0 < L) (φ : H10Function (sineBox a L))
    {f : Vec d → ℝ} (hf : MemScalarL2 (sineBox a L) f)
    (hφ : WeakPoissonEquationOn (sineBox a L) φ.toH1Function f) :
    ∃ H : HasWeakHessianOn (sineBox a L) φ.toH1Function,
      ∑ i, ∑ j, ‖H.hessCoordToScalarL2 i j‖ ^ 2 ≤ ∫ x in sineBox a L, f x ^ 2 := by
  set b := sineHilbertBasis a L hL with hb
  set F := (show MemLp f 2 (volume.restrict (sineBox a L)) from hf).toLp f with hF
  set Φ := (show MemLp φ.toH1Function.toFun 2 (volume.restrict (sineBox a L)) from
    φ.toH1Function.memL2).toLp _ with hΦ
  set c : (Fin d → ℕ) → ℝ := fun k => ⟪b k, F⟫_ℝ with hc
  set lam : (Fin d → ℕ) → ℝ := fun k => ∑ j, sineFreq L k j ^ 2 with hlam
  have hfreq : ∀ (k : Fin d → ℕ) (i : Fin d), 0 < sineFreq L k i := fun k i => by
    unfold sineFreq
    positivity
  have hcoef : ∀ (k : Fin d → ℕ) (i : Fin d), ⟪b k, Φ⟫_ℝ = c k / lam k := by
    intro k i
    have hlam0 : lam k ≠ 0 := (Finset.sum_pos (fun j _ => pow_pos (hfreq k j) 2)
      ⟨i, Finset.mem_univ i⟩).ne'
    rw [eq_div_iff hlam0, mul_comm]
    simp only [hc, hb, coe_sineHilbertBasis, hF, hΦ, inner_sineLp_toLp]
    rw [mul_left_comm, hlam, sum_sq_sineFreq_mul_integral_sineMode hL φ hf hφ k]
  have hc2 : HasSum (fun k => c k ^ 2) (∫ x in sineBox a L, f x ^ 2) := by
    have h := b.hasSum_inner_mul_inner F F
    rw [hF, inner_toLp_eq_integral_mul] at h
    simp only [← sq] at h
    refine h.congr_fun fun k => ?_
    rw [real_inner_comm, ← sq, hc, hF]
  -- the second derivatives, as series in the differentiated modes
  set m : Fin d → Fin d → (Fin d → ℕ) → ℝ := fun i j k =>
    sineFreq L k i * sineFreq L k j / lam k with hm
  have hmsum : ∀ k, ∑ i, ∑ j, m i j k ^ 2 ≤ 1 := by
    intro k
    have h : ∑ i, ∑ j, m i j k ^ 2 = (lam k / lam k) ^ 2 := by
      simp only [hm, div_pow, mul_pow, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← sq]
    rw [h]
    exact pow_le_one₀ (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (div_self_le_one _)
  have hle : ∀ i j k, (c k * m i j k) ^ 2 ≤ c k ^ 2 := by
    intro i j k
    rw [mul_pow]
    refine mul_le_of_le_one_right (sq_nonneg _) (le_trans ?_ (hmsum k))
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, m i j k ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j => m i j k ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)
  have hsq : ∀ i j, Summable fun k => (c k * m i j k) ^ 2 := fun i j =>
    hc2.summable.of_nonneg_of_le (fun _ => sq_nonneg _) (hle i j)
  have hmem : ∀ i j, Memℓp (fun k => c k * m i j k) 2 := fun i j =>
    memℓp_gen ((hsq i j).congr fun k => by
      rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs])
  set e : Fin d → Fin d → (Fin d → ℕ) → Lp ℝ 2 (volume.restrict (sineBox a L)) :=
    fun i j => sineLp a L (Pi.single i 1 + Pi.single j 1) with he
  have hon : ∀ i j, Orthonormal ℝ (e i j) := fun i j => orthonormal_sineLp a L hL _
  set G : Fin d → Fin d → Lp ℝ 2 (volume.restrict (sineBox a L)) := fun i j =>
    (hon i j).orthogonalFamily.linearIsometry ⟨_, hmem i j⟩ with hG
  have hGsum : ∀ i j, HasSum (fun k => (c k * m i j k) • e i j k) (G i j) := fun i j =>
    (hon i j).orthogonalFamily.hasSum_linearIsometry ⟨_, hmem i j⟩
  have hGnorm : ∀ i j, ‖G i j‖ ^ 2 = ∑' k, (c k * m i j k) ^ 2 := by
    intro i j
    rw [hG, LinearIsometry.norm_map, ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
    exact tsum_congr fun k => by rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hweak : ∀ i j, HasWeakPartialDerivOn (sineBox a L) j
      (fun x => φ.toH1Function.grad x i) (G i j) := by
    intro i j ψ hψ hψc hψs
    -- the derivatives of the test function
    set θ : Vec d → ℝ := fun x => fderiv ℝ ψ x (basisVec j) with hθ
    have hθsm : ContDiff ℝ (⊤ : ℕ∞) θ :=
      (hψ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
    have hθc : HasCompactSupport θ := hψc.fderiv_apply (𝕜 := ℝ) (basisVec j)
    have hθs : tsupport θ ⊆ sineBox a L := (tsupport_fderiv_apply_subset ℝ (basisVec j)).trans hψs
    set θ' : Vec d → ℝ := fun x => fderiv ℝ θ x (basisVec i) with hθ'
    have hθ'mem : MemLp θ' 2 (volume.restrict (sineBox a L)) :=
      (((hθsm.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hθc.fderiv_apply (𝕜 := ℝ) (basisVec i))).restrict _
    have hψmem : MemLp ψ 2 (volume.restrict (sineBox a L)) :=
      (hψ.continuous.memLp_of_hasCompactSupport hψc).restrict _
    have hibp : ∀ k, ∫ x in sineBox a L, sineMode a L 0 k x * θ' x =
        sineFreq L k i * sineFreq L k j *
          ∫ x in sineBox a L, sineMode a L (Pi.single i 1 + Pi.single j 1) k x * ψ x := by
      intro k
      have h₁ := HasWeakGradientOn.of_contDiff (U := sineBox a L)
        ((contDiff_sineMode a L 0 k).of_le (by simp)) i θ hθsm hθc hθs
      have h₂ := HasWeakGradientOn.of_contDiff (U := sineBox a L)
        ((contDiff_sineMode a L (Pi.single i 1) k).of_le (by simp)) j ψ hψ hψc hψs
      simp only [fderiv_sineMode, zero_add, mul_assoc, integral_const_mul] at h₁ h₂
      rw [h₁, h₂]
      ring
    have hco : ∀ k, ⟪Φ, b k⟫_ℝ * ⟪b k, hθ'mem.toLp θ'⟫_ℝ =
        ⟪(c k * m i j k) • e i j k, hψmem.toLp ψ⟫_ℝ := by
      intro k
      rw [real_inner_comm, hcoef k i, real_inner_smul_left]
      simp only [hb, he, coe_sineHilbertBasis, inner_sineLp_toLp, hibp, hm]
      ring
    have hpair : ⟪Φ, hθ'mem.toLp θ'⟫_ℝ = ⟪G i j, hψmem.toLp ψ⟫_ℝ := by
      refine (b.hasSum_inner_mul_inner Φ (hθ'mem.toLp θ')).unique ?_
      refine HasSum.congr_fun ?_ hco
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm (hψmem.toLp ψ)] using
        (hGsum i j).mapL (innerSL ℝ (hψmem.toLp ψ))
    rw [← Lp.toLp_coeFn (G i j) (Lp.memLp _), hΦ, inner_toLp_eq_integral_mul,
      inner_toLp_eq_integral_mul] at hpair
    have h := φ.toH1Function.hasWeakGradient i θ hθsm hθc hθs
    change ∫ x in sineBox a L, φ.toH1Function.grad x i * θ x = _
    rw [← hpair, h, neg_neg]
  refine ⟨⟨fun i j => G i j, fun i j => Lp.memLp _, hweak⟩, ?_⟩
  have hH : ∀ i j, ‖(⟨fun i j => G i j, fun i j => Lp.memLp _, hweak⟩ :
      HasWeakHessianOn (sineBox a L) φ.toH1Function).hessCoordToScalarL2 i j‖ ^ 2 =
        ∑' k, (c k * m i j k) ^ 2 := fun i j => by
    rw [← hGnorm]
    exact congrArg (fun u => ‖u‖ ^ 2) (Lp.toLp_coeFn (G i j) (Lp.memLp _))
  simp only [hH]
  simp only [← Summable.tsum_finsetSum fun j (_ : j ∈ Finset.univ) => hsq _ j]
  rw [← Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => hsq i j, ← hc2.tsum_eq]
  refine Summable.tsum_le_tsum (fun k => ?_)
    (summable_sum fun i _ => summable_sum fun j _ => hsq i j) hc2.summable
  simp only [mul_pow, ← Finset.mul_sum]
  exact mul_le_of_le_one_right (sq_nonneg _) (hmsum k)

/-! ### The estimate on the cubes of AZ -/

/-- AZ §10, "The fresh potential": on a cube `V = x + □_m`, a function `φ ∈ H¹₀(V)` with
`-Δφ = f ∈ L²(V)` weakly has a weak Hessian with `‖∇²φ‖_{L²(V)} ≤ ‖f‖_{L²(V)}` (Frobenius norm),
and `∫_V ∇φ = 0`. -/
theorem sineH2_poisson_cube (x : Vec d) (m : ℤ)
    (φ : H10Function (x +ᵥ openCubeSet (originCube d m))) {f : Vec d → ℝ}
    (hf : MemScalarL2 (x +ᵥ openCubeSet (originCube d m)) f)
    (hφ : WeakPoissonEquationOn (x +ᵥ openCubeSet (originCube d m)) φ.toH1Function f) :
    (∃ H : HasWeakHessianOn (x +ᵥ openCubeSet (originCube d m)) φ.toH1Function,
        ∑ i, ∑ j, ‖H.hessCoordToScalarL2 i j‖ ^ 2 ≤
          ∫ y in x +ᵥ openCubeSet (originCube d m), f y ^ 2) ∧
      ∀ i, ∫ y in x +ᵥ openCubeSet (originCube d m), φ.toH1Function.grad y i = 0 := by
  have hV : x +ᵥ openCubeSet (originCube d m) =
      sineBox (fun i => x i - (3 : ℝ) ^ m / 2) ((3 : ℝ) ^ m) := by
    ext y
    simp only [mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff, sineBox,
      mem_univ_pi, mem_Ioo, vadd_eq_add, Pi.add_apply, Pi.neg_apply]
    exact forall_congr' fun i => by constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  revert φ hf hφ
  rw [hV]
  intro φ hf hφ
  exact ⟨exists_weakHessian_sineBox (by positivity) φ hf hφ,
    fun i => congrFun φ.isPotentialZeroTraceOn.integral_eq_zero i⟩

end AnomalousScaling.SineH2
