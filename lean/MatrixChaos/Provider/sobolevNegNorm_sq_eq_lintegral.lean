module

public import MatrixChaos.Frozen.Defs.testMatrix
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.sobolevNegNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Common.Sobolev.Basic.Test
import MatrixChaos.Common.Sobolev.Bessel.Parseval
import MatrixChaos.Common.Sobolev.Char.Fourier
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! Proof of `MatrixChaos.sobolevNegNorm_sq_eq_lintegral` (`01-statements.tex:12`).

For sharpness of the dual bound, approximate the weighted Fourier data by weighted transforms
of compact Schwartz functions. Taking their real parts preserves the real pairing and contracts
the test norm. The pairings and the squared norms of the complex approximants converge to the
Fourier energy.
-/

public section

open Filter MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap ComplexInnerProductSpace Topology

namespace MatrixChaos.Provider

variable {d : ℕ}

private abbrev Space := EuclideanSpace ℝ (Fin d)

private noncomputable def weightedData (s : ℝ) (g : Space (d := d) → ℝ)
    (ξ : Space (d := d)) : ℂ :=
  sobolevFourierWeight (-s / 2) ξ • 𝓕 (fun x => (g x : ℂ)) ξ

private theorem continuous_weightedData (s : ℝ) {g : Space (d := d) → ℝ}
    (hg : Integrable g) : Continuous (weightedData s g) :=
  (continuous_sobolevFourierWeight _).smul
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hg.ofReal)

private theorem memLp_weightedData {s : ℝ} (hs : 0 < s) {g : Space (d := d) → ℝ}
    (hg1 : Integrable g) (hg2 : MemLp g 2) : MemLp (weightedData s g) 2 := by
  have hm : AEStronglyMeasurable (weightedData s g) volume :=
    (continuous_weightedData s hg1).aestronglyMeasurable
  have hpow (z : ℝ≥0∞) : z ^ (2 : ℝ≥0∞).toReal = z ^ (2 : ℕ) := by
    rw [ENNReal.toReal_ofNat]
    exact ENNReal.rpow_natCast z 2
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hm]
  simp_rw [hpow, weightedData, sobolevFourierWeight_enorm_sq, sobolevFourierWeight,
    (lintegral_weight_fourier_sq_eq_scalar hs hg1 hg2).2]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top

private noncomputable def realTest (f : 𝓢(Space (d := d), ℂ)) (hf : HasCompactSupport f) :
    TestFunction (⊤ : TopologicalSpace.Opens (Space (d := d))) ℝ ⊤ where
  toFun x := (f x).re
  contDiff' := Complex.reCLM.contDiff.comp (f.smooth _)
  hasCompactSupport' := hf.comp_left Complex.zero_re
  tsupport_subset' := Set.subset_univ _

private theorem sobolevNormSq_realTest_le (s : ℝ)
    (f : Fin d → Fin d → 𝓢(Space (d := d), ℂ)) (hf : ∀ i j, HasCompactSupport (f i j)) :
    sobolevNormSq s (fun i j => realTest (f i j) (hf i j)) ≤
      ENNReal.ofReal (∑ i, ∑ j, ‖sobolevWeightedFourierLp (s / 2) (f i j)‖ ^ 2) := by
  let R (i j : Fin d) := (f i j).postcompCLM (Complex.ofRealCLM.comp Complex.reCLM)
  have he (i j : Fin d) : (R i j : Space (d := d) → ℂ) =
      fun x => (realTest (f i j) (hf i j) x : ℂ) := rfl
  have hc (i j : Fin d) :
      Continuous (fun ξ => ‖sobolevFourierWeight (s / 2) ξ • 𝓕 (R i j) ξ‖ₑ ^ 2) :=
    (ENNReal.continuous_pow 2).comp
      (((continuous_sobolevFourierWeight _).smul (𝓕 (R i j)).continuous).enorm)
  have hi (i j : Fin d) :
      ∫⁻ ξ, ‖sobolevFourierWeight (s / 2) ξ • 𝓕 (R i j) ξ‖ₑ ^ 2 =
        ENNReal.ofReal (‖sobolevWeightedFourierLp (s / 2) (R i j)‖ ^ 2) := by
    rw [sobolev_ofReal_norm_sq_eq_lintegral]
    exact lintegral_congr_ae ((sobolevWeightedFourierLp_ae (s / 2) (R i j)).mono
      fun _ h => congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) h.symm)
  unfold sobolevNormSq
  simp only [Finset.mul_sum]
  change (∫⁻ ξ, ∑ i, ∑ j, ENNReal.ofReal (sobolevFourierWeight s ξ) * _) ≤ _
  simp_rw [← he, ← sobolevFourierWeight_enorm_sq, ← SchwartzMap.fourier_coe]
  rw [lintegral_finsetSum _ (fun i _ => (continuous_finsetSum _ fun j _ => hc i j).measurable)]
  simp_rw [lintegral_finsetSum _ (fun j _ => (hc _ j).measurable), hi]
  simp only [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
      (norm_sobolevWeightedFourierLp_re (s / 2) (f i j)) 2)

private theorem inner_weightedData_test (s : ℝ) {g : Space (d := d) → ℝ}
    (hg : Integrable g) (hm : MemLp (weightedData s g) 2) (f : 𝓢(Space (d := d), ℂ)) :
    (⟪hm.toLp (weightedData s g), sobolevWeightedFourierLp (s / 2) f⟫).re =
      ∫ x, (f x).re * g x := by
  have hinner : (∫ ξ, ⟪𝓕 (fun x => (g x : ℂ)) ξ, 𝓕 f ξ⟫) =
      ∫ x, ⟪(g x : ℂ), f x⟫ := by
    have hflip : (innerₗ (Space (d := d))).flip = innerₗ (Space (d := d)) := by
      ext x y
      exact real_inner_comm x y
    have h := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip
      (innerSL ℂ) (L := innerₗ (Space (d := d))) Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ) (E := Space (d := d))) hg.ofReal
      ((𝓕 f).integrable (μ := (volume : Measure (Space (d := d)))))
    rw [hflip] at h
    change (∫ ξ, ⟪𝓕 (fun x => (g x : ℂ)) ξ, 𝓕 f ξ⟫) =
      ∫ x, ⟪(g x : ℂ), 𝓕⁻ (⇑(𝓕 f : 𝓢(Space (d := d), ℂ))) x⟫ at h
    rw [← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq] at h
    exact h
  have hfreq :
      ⟪hm.toLp (weightedData s g), sobolevWeightedFourierLp (s / 2) f⟫ =
        ∫ ξ, ⟪𝓕 (fun x => (g x : ℂ)) ξ, 𝓕 f ξ⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp, sobolevWeightedFourierLp_ae (s / 2) f] with ξ h₁ h₂
    rw [h₁, h₂, weightedData, neg_div, ← SchwartzMap.fourier_coe]
    let z := 𝓕 (fun x => (g x : ℂ)) ξ
    let w := 𝓕 f ξ
    change ⟪sobolevFourierWeight (-(s / 2)) ξ • z, sobolevFourierWeight (s / 2) ξ • w⟫ =
      ⟪z, w⟫
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
      inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc, ← RCLike.ofReal_mul,
      sobolevFourierWeight_neg_mul, RCLike.ofReal_one, one_mul]
  have hi : Integrable (fun x => ⟪(g x : ℂ), f x⟫) := by
    have hmul := hg.ofReal.mul_bdd f.continuous.aestronglyMeasurable
      (.of_forall fun x => f.norm_le_seminorm ℝ x)
    exact hmul.congr (.of_forall fun x => by simp [RCLike.inner_apply, mul_comm])
  rw [hfreq, hinner, ← RCLike.re_eq_complex_re, ← integral_re hi]
  exact integral_congr_ae (.of_forall fun x => by
    simp [RCLike.inner_apply, mul_comm])

private theorem funPairing_smul_test (g : Space (d := d) → Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ) (Φ : Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (Space (d := d))) ℝ ⊤) :
    funPairing (testMatrix (c • Φ)) g = c * funPairing (testMatrix Φ) g := by
  unfold funPairing
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [frob_eq_sum_entries, testMatrix, Matrix.of_apply, Finset.mul_sum,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem funPairing_realTest_eq (s : ℝ)
    {g : Space (d := d) → Matrix (Fin d) (Fin d) ℝ} (hg1 : ∀ i j, Integrable (fun x => g x i j))
    (hm : ∀ i j, MemLp (weightedData s (fun x => g x i j)) 2)
    (f : Fin d → Fin d → 𝓢(Space (d := d), ℂ)) (hf : ∀ i j, HasCompactSupport (f i j)) :
    funPairing (testMatrix (fun i j => realTest (f i j) (hf i j))) g =
      ∑ i, ∑ j, (⟪(hm i j).toLp _, sobolevWeightedFourierLp (s / 2) (f i j)⟫).re := by
  have hi (i j : Fin d) : Integrable (fun x => (f i j x).re * g x i j) := by
    let φ := realTest (f i j) (hf i j)
    have hφ := (φ.continuous.memLp_top_of_hasCompactSupport φ.hasCompactSupport
      (μ := (volume : Measure (Space (d := d)))))
    exact (hg1 i j).mul_of_top_right hφ
  simp_rw [inner_weightedData_test s (hg1 _ _), funPairing, frob_eq_sum_entries,
    testMatrix, Matrix.of_apply]
  change (∫ x, ∑ i, ∑ j, (f i j x).re * g x i j) = _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hi i j

private theorem sobolevNegNorm_fourier_lower {s : ℝ} (hs : 0 < s)
    {g : Space (d := d) → Matrix (Fin d) (Fin d) ℝ}
    (hg1 : ∀ i j, Integrable (fun x => g x i j)) (hg2 : ∀ i j, MemLp (fun x => g x i j) 2) :
    (∫⁻ ξ, ENNReal.ofReal (sobolevFourierWeight (-s) ξ) * ∑ i, ∑ j,
        ‖𝓕 (fun x => (g x i j : ℂ)) ξ‖ₑ ^ 2) ≤
      sobolevNegNorm s (fun Φ => funPairing (testMatrix Φ) g) ^ 2 := by
  let N := sobolevNegNorm s (fun Φ => funPairing (testMatrix Φ) g)
  let hm (i j : Fin d) := memLp_weightedData hs (hg1 i j) (hg2 i j)
  let v (i j : Fin d) := (hm i j).toLp _
  let S := ∑ i, ∑ j, ‖v i j‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmeasure (i j : Fin d) :
      Continuous (fun ξ => ‖weightedData s (fun x => g x i j) ξ‖ₑ ^ 2) :=
    (ENNReal.continuous_pow 2).comp (continuous_weightedData s (hg1 i j)).enorm
  have hS_eq : (∫⁻ ξ, ENNReal.ofReal (sobolevFourierWeight (-s) ξ) * ∑ i, ∑ j,
        ‖𝓕 (fun x => (g x i j : ℂ)) ξ‖ₑ ^ 2) = ENNReal.ofReal S := by
    simp_rw [Finset.mul_sum, ← sobolevFourierWeight_enorm_sq]
    change (∫⁻ ξ, ∑ i, ∑ j, ‖weightedData s (fun x => g x i j) ξ‖ₑ ^ 2) = _
    have hi (i : Fin d) : (∫⁻ ξ, ∑ j, ‖weightedData s (fun x => g x i j) ξ‖ₑ ^ 2) =
        ∑ j, ∫⁻ ξ, ‖weightedData s (fun x => g x i j) ξ‖ₑ ^ 2 :=
      lintegral_finsetSum _ fun j _ => (hmeasure i j).measurable
    have he (i j : Fin d) : (∫⁻ ξ, ‖weightedData s (fun x => g x i j) ξ‖ₑ ^ 2) =
        ENNReal.ofReal (‖v i j‖ ^ 2) := by
      rw [sobolev_ofReal_norm_sq_eq_lintegral]
      exact lintegral_congr_ae ((hm i j).coeFn_toLp.mono
        fun _ h => congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) h.symm)
    rw [lintegral_finsetSum _ (fun i _ => (continuous_finsetSum _ fun j _ => hmeasure i j).measurable)]
    simp only [hi, he, S, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [hS_eq]
  change ENNReal.ofReal S ≤ N ^ 2
  -- Approximate each entry of the Riesz representative in weighted Fourier coordinates.
  have hd (i j : Fin d) :
      ∃ (a : ℕ → 𝓢(Space (d := d), ℂ)), (∀ n, HasCompactSupport (a n)) ∧
        Tendsto (fun n => sobolevWeightedFourierLp (s / 2) (a n)) atTop (𝓝 (v i j)) := by
    obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp
      (sobolev_denseRange_weightedFourierLp (s / 2) (v i j))
    choose a ha using hu
    exact ⟨fun n => (a n).1, fun n => (a n).2, ht.congr (fun n => (ha n).symm)⟩
  choose a ha ht using hd
  let Q n := ∑ i, ∑ j, ‖sobolevWeightedFourierLp (s / 2) (a i j n)‖ ^ 2
  let P n := ∑ i, ∑ j, (⟪v i j, sobolevWeightedFourierLp (s / 2) (a i j n)⟫).re
  have hQ : Tendsto Q atTop (𝓝 S) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (ht i j).norm.pow 2
  have hP : Tendsto P atTop (𝓝 S) := by
    have h (i j : Fin d) :
        Tendsto (fun n => (⟪v i j, sobolevWeightedFourierLp (s / 2) (a i j n)⟫).re)
          atTop (𝓝 (‖v i j‖ ^ 2)) := by
      have hh := Complex.continuous_re.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := v i j)).inner (ht i j) (𝕜 := ℂ))
      have hre : (⟪v i j, v i j⟫ : ℂ).re = ‖v i j‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]
        change ((↑‖v i j‖ : ℂ) ^ 2).re = _
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hre] at hh
      exact hh
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => h i j
  have htest (n : ℕ) : ENNReal.ofReal |P n| ≤ ENNReal.ofReal (Q n) ^ (1 / 2 : ℝ) * N := by
    let Φ (i j : Fin d) := realTest (a i j n) (ha i j n)
    have he : funPairing (testMatrix Φ) g = P n := funPairing_realTest_eq s hg1 hm _ _
    have hn := enorm_le_sobolevNegNorm (s := s)
      (L := fun Ψ => funPairing (testMatrix Ψ) g) (funPairing_smul_test g) Φ
    rw [he, ← ofReal_norm, Real.norm_eq_abs] at hn
    exact hn.trans (mul_le_mul' (ENNReal.rpow_le_rpow
      (sobolevNormSq_realTest_le s _ _) (by norm_num : 0 ≤ (1 / 2 : ℝ))) le_rfl)
  let R := ENNReal.ofReal S ^ (1 / 2 : ℝ)
  have hR : R ^ 2 = ENNReal.ofReal S := by
    dsimp [R]
    rw [← ENNReal.rpow_mul_natCast]
    norm_num
  have hRt : R ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top).ne
  by_cases hN : N = ⊤
  · simp [hN]
  have hl : ENNReal.ofReal S ≤ R * N := by
    have h₁ : Tendsto (fun n => ENNReal.ofReal |P n|) atTop (𝓝 (ENNReal.ofReal S)) := by
      have h := (ENNReal.continuous_ofReal.tendsto |S|).comp hP.abs
      rw [abs_of_nonneg hS] at h
      exact h
    have h₂ : Tendsto (fun n => ENNReal.ofReal (Q n) ^ (1 / 2 : ℝ) * N) atTop (𝓝 (R * N)) :=
      ENNReal.Tendsto.mul_const
        (((ENNReal.continuous_ofReal.tendsto S).comp hQ).ennrpow_const _) (.inr hN)
    exact le_of_tendsto_of_tendsto' h₁ h₂ htest
  by_cases hR0 : R = 0
  · rw [← hR, hR0, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact bot_le
  rw [← hR, pow_two] at hl
  have hRN : R ≤ N := (ENNReal.mul_le_mul_iff_right hR0 hRt).mp hl
  rw [← hR]
  exact pow_le_pow_left' hRN 2

/-- The dual Sobolev norm agrees with the weighted Fourier norm for entrywise `L¹ ∩ L²` fields. -/
theorem sobolevNegNorm_sq_eq_lintegral {s : ℝ} (hs : 0 < s)
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hg1 : ∀ i j, Integrable (fun x => g x i j)) (hg2 : ∀ i j, MemLp (fun x => g x i j) 2) :
    sobolevNegNorm s (fun Φ => funPairing (testMatrix Φ) g) ^ 2 =
      ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-s)) *
        ∑ i, ∑ j, ‖FourierTransform.fourier
          (fun x : EuclideanSpace ℝ (Fin d) => ((g x i j : ℝ) : ℂ)) ξ‖ₑ ^ 2 :=
  le_antisymm (sobolevNegNorm_funPairing_sq_le hs.le hg1 hg2)
    (sobolevNegNorm_fourier_lower hs hg1 hg2)

end MatrixChaos.Provider
