module

public import MatrixChaos.Frozen.Defs.sobolevNegNorm
public import MatrixChaos.Frozen.Defs.testMatrix
public import MatrixChaos.Frozen.Defs.funPairing
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! Weighted Fourier estimates for matrix test functions and their pairing with matrix fields. -/

public section

open MeasureTheory FourierTransform
open scoped ENNReal NNReal SchwartzMap

namespace MatrixChaos

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

@[expose] noncomputable def testSchwartz
    (φ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.contDiff)

theorem testSchwartz_coe
    (φ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    (testSchwartz φ : EuclideanSpace ℝ (Fin d) → ℂ) = fun x => (φ x : ℂ) := rfl

private noncomputable def frequencyBase (x : Space d) : ℝ :=
  1 + 4 * Real.pi ^ 2 * ‖x‖ ^ 2

private theorem frequencyBase_pos (x : Space d) : 0 < frequencyBase x := by
  unfold frequencyBase
  positivity

private theorem frequencyWeight_temperate (r : ℝ) :
    (fun x : Space d => frequencyBase x ^ r).HasTemperateGrowth := by
  have h := (Function.hasTemperateGrowth_one_add_norm_sq_rpow (Space d) r).comp
    (show (fun x : Space d => (2 * Real.pi) • x).HasTemperateGrowth by fun_prop)
  convert h using 1
  funext x
  dsimp [frequencyBase]
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  congr 1
  ring

private noncomputable def weightedFourier (d : ℕ) (s : ℝ) :
    𝓢(Space d, ℂ) →L[ℝ] 𝓢(Space d, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : Space d => frequencyBase x ^ (s / 2)) ∘L
    SchwartzMap.fourierTransformCLM ℝ

private theorem weightedFourier_enorm_sq (s : ℝ) (f : 𝓢(Space d, ℂ)) (ξ : Space d) :
    ‖weightedFourier d s f ξ‖ₑ ^ 2 =
      ENNReal.ofReal (frequencyBase ξ ^ s) * ‖𝓕 (f : Space d → ℂ) ξ‖ₑ ^ 2 := by
  have hp := Real.rpow_nonneg (frequencyBase_pos ξ).le (s / 2)
  rw [weightedFourier, ContinuousLinearMap.comp_apply, SchwartzMap.smulLeftCLM_apply_apply
      (frequencyWeight_temperate (s / 2)), enorm_smul, mul_pow, ← ofReal_norm,
    Real.norm_of_nonneg hp, ← ENNReal.ofReal_pow hp,
    ← Real.rpow_mul_natCast (frequencyBase_pos ξ).le, SchwartzMap.fourierTransformCLM_apply,
    SchwartzMap.fourier_coe]
  rw [show (s / 2 * (2 : ℕ) : ℝ) = s by norm_num]

private theorem schwartz_lintegral_enorm_sq (f : 𝓢(Space d, ℂ)) :
    ∫⁻ ξ, ‖f ξ‖ₑ ^ 2 = ENNReal.ofReal (‖f.toLp 2‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm, Lp.enorm_def]
  rw [eLpNorm_congr_ae (p := 2) (f.coeFn_toLp 2 volume),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      f.continuous.aestronglyMeasurable, ← ENNReal.rpow_mul_natCast]
  simp

private theorem sobolevNormSq_eq_sum (s : ℝ)
    (Φ : Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (Space d)) ℝ ⊤) :
    sobolevNormSq s Φ =
      ENNReal.ofReal (∑ i, ∑ j, ‖(weightedFourier d s (testSchwartz (Φ i j))).toLp 2‖ ^ 2) := by
  unfold sobolevNormSq
  simp_rw [Finset.mul_sum]
  change (∫⁻ ξ, ∑ i, ∑ j, ENNReal.ofReal (frequencyBase ξ ^ s) * _) = _
  simp_rw [← testSchwartz_coe, ← weightedFourier_enorm_sq]
  have h (i j : Fin d) : Continuous
      (fun ξ => ‖weightedFourier d s (testSchwartz (Φ i j)) ξ‖ₑ ^ 2) :=
    (ENNReal.continuous_pow 2).comp (weightedFourier d s (testSchwartz (Φ i j))).continuous.enorm
  have hsum (i : Fin d) :
      (∫⁻ ξ, ∑ j, ‖weightedFourier d s (testSchwartz (Φ i j)) ξ‖ₑ ^ 2) =
        ∑ j, ∫⁻ ξ, ‖weightedFourier d s (testSchwartz (Φ i j)) ξ‖ₑ ^ 2 :=
    lintegral_finsetSum _ (fun j _ => (h i j).measurable)
  rw [lintegral_finsetSum _ (fun i _ =>
    (continuous_finsetSum _ (fun j _ => h i j)).measurable)]
  simp_rw [hsum, schwartz_lintegral_enorm_sq]
  simp only [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- Smooth compactly supported matrix tests have finite Fourier Sobolev norm at every real order. -/
theorem sobolevNormSq_lt_top (s : ℝ)
    (Φ : Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    sobolevNormSq s Φ < ⊤ := by
  rw [sobolevNormSq_eq_sum]
  exact ENNReal.ofReal_lt_top

private theorem sobolevNormSq_smul (s c : ℝ)
    (Φ : Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (Space d)) ℝ ⊤) :
    sobolevNormSq s (c • Φ) = ‖c‖ₑ ^ 2 * sobolevNormSq s Φ := by
  have hc (i j : Fin d) : testSchwartz ((c • Φ) i j) = c • testSchwartz (Φ i j) := by
    ext x
    change ((c * Φ i j x : ℝ) : ℂ) = c • (Φ i j x : ℂ)
    rw [Complex.ofReal_mul, Complex.real_smul]
  simp_rw [sobolevNormSq_eq_sum, hc, map_smul, ← SchwartzMap.toLpCLM_apply (𝕜 := ℝ),
    map_smul, norm_smul, mul_pow, ← Finset.mul_sum]
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]

private theorem test_eq_zero_of_sobolevNormSq_eq_zero {s : ℝ}
    {Φ : Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (Space d)) ℝ ⊤}
    (h : sobolevNormSq s Φ = 0) : Φ = 0 := by
  rw [sobolevNormSq_eq_sum, ENNReal.ofReal_eq_zero] at h
  have hsum : ∑ i, ∑ j, ‖(weightedFourier d s (testSchwartz (Φ i j))).toLp 2‖ ^ 2 = 0 :=
    le_antisymm h (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  ext i j x
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hsum i (Finset.mem_univ _)
  have hij := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _)).mp hi j (Finset.mem_univ _)
  have hz : (weightedFourier d s (testSchwartz (Φ i j))).toLp 2 = 0 := by
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  have hw : weightedFourier d s (testSchwartz (Φ i j)) = 0 := by
    apply SchwartzMap.injective_toLp 2
    simpa only [← SchwartzMap.toLpCLM_apply (𝕜 := ℝ), map_zero] using hz
  have hf : 𝓕 (testSchwartz (Φ i j)) = 0 := by
    ext ξ
    have hh := DFunLike.congr_fun hw ξ
    rw [weightedFourier, ContinuousLinearMap.comp_apply, SchwartzMap.smulLeftCLM_apply_apply
      (frequencyWeight_temperate (s / 2)), SchwartzMap.fourierTransformCLM_apply] at hh
    exact (smul_eq_zero.mp hh).resolve_left (Real.rpow_pos_of_pos (frequencyBase_pos ξ) _).ne'
  have hφ : testSchwartz (Φ i j) = 0 :=
    (FourierTransform.fourierCLE ℝ 𝓢(Space d, ℂ)).injective
      (by
        change 𝓕 (testSchwartz (Φ i j)) = 𝓕 (0 : 𝓢(Space d, ℂ))
        exact hf.trans (FourierTransform.fourier_zero (E := 𝓢(Space d, ℂ))).symm)
  exact Complex.ofReal_injective (DFunLike.congr_fun hφ x)

/-- Testing a homogeneous functional costs at most the test function's Sobolev norm. -/
theorem enorm_le_sobolevNegNorm {s : ℝ}
    {L : (Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) → ℝ}
    (hL : ∀ (c : ℝ) Φ, L (c • Φ) = c * L Φ)
    (Φ : Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    ‖L Φ‖ₑ ≤ (sobolevNormSq s Φ) ^ (1 / 2 : ℝ) * sobolevNegNorm s L := by
  by_cases hΦ : sobolevNormSq s Φ = 0
  · have hL0 : L 0 = 0 := by simpa only [zero_smul, zero_mul] using hL 0 Φ
    simp [test_eq_zero_of_sobolevNormSq_eq_zero hΦ, hL0]
  have hfin := (sobolevNormSq_lt_top s Φ).ne
  let r : ℝ≥0∞ := (sobolevNormSq s Φ) ^ (1 / 2 : ℝ)
  have hr0 : r ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hΦ) hfin).ne'
  have hrt : r ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin).ne
  have hr : r ^ 2 = sobolevNormSq s Φ := by
    dsimp [r]
    rw [← ENNReal.rpow_mul_natCast]
    norm_num
  have hcast : ‖r.toReal⁻¹‖ₑ = r⁻¹ := by
    rw [Real.enorm_eq_ofReal (by positivity), ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hr0 hrt),
      ENNReal.ofReal_toReal hrt]
  have hunit : sobolevNormSq s (r.toReal⁻¹ • Φ) ≤ 1 := by
    rw [sobolevNormSq_smul, hcast, ← hr, ← mul_pow, ENNReal.inv_mul_cancel hr0 hrt, one_pow]
  have hbound : ‖L (r.toReal⁻¹ • Φ)‖ₑ ≤ sobolevNegNorm s L :=
    le_iSup_of_le _ (le_iSup_of_le hunit le_rfl)
  rw [hL, enorm_mul, hcast] at hbound
  calc
    ‖L Φ‖ₑ = r * (r⁻¹ * ‖L Φ‖ₑ) := by rw [← mul_assoc, ENNReal.mul_inv_cancel hr0 hrt, one_mul]
    _ ≤ r * sobolevNegNorm s L := mul_le_mul' le_rfl hbound

private theorem norm_test_iteratedFDeriv_le_iSup
    (φ : TestFunction (⊤ : TopologicalSpace.Opens (Space d)) ℝ ⊤) (k : ℕ) (x : Space d) :
    ‖iteratedFDeriv ℝ k φ x‖ ≤ ⨆ y, ‖iteratedFDeriv ℝ k φ y‖ := by
  obtain ⟨C, hC⟩ := (φ.contDiff.continuous_iteratedFDeriv (by simp)).bounded_above_of_compact_support
    (φ.hasCompactSupport.iteratedFDeriv k)
  exact le_ciSup (⟨C, by rintro _ ⟨y, rfl⟩; exact hC y⟩ : BddAbove _) x

private theorem testSchwartz_seminorm_le {K : Set (Space d)} {R : ℝ} (hR : 1 ≤ R)
    (hK : ∀ x ∈ K, ‖x‖ ≤ R) {φ : TestFunction (⊤ : TopologicalSpace.Opens (Space d)) ℝ ⊤}
    (hφ : tsupport φ ⊆ K) (a k : ℕ) :
    SchwartzMap.seminorm ℝ a k (testSchwartz φ) ≤
      R ^ a * (⨆ x, ‖iteratedFDeriv ℝ k φ x‖) := by
  have hs := norm_test_iteratedFDeriv_le_iSup φ k
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hn := (norm_nonneg _).trans (hs (0 : Space d))
  apply SchwartzMap.seminorm_le_bound ℝ a k _ (mul_nonneg (by positivity) hn)
  intro x
  have hc : (testSchwartz φ : Space d → ℂ) = Complex.ofRealLI ∘ (φ : Space d → ℝ) :=
    testSchwartz_coe φ
  rw [hc, Complex.ofRealLI.norm_iteratedFDeriv_comp_left φ.contDiff.contDiffAt (by simp)]
  by_cases hx : x ∈ K
  · exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hK x hx) _) (hs x) (norm_nonneg _) (by positivity)
  · have hx' : x ∉ tsupport (iteratedFDeriv ℝ k φ) :=
      fun h => hx (hφ (tsupport_iteratedFDeriv_subset k h))
    rw [image_eq_zero_of_notMem_tsupport hx', norm_zero, mul_zero]
    positivity

private theorem weightedFourier_bounded (s : ℝ) :
    ∃ (I : Finset (ℕ × ℕ)) (A : ℝ≥0), ∀ f : 𝓢(Space d, ℂ),
      ‖(weightedFourier d s f).toLp 2‖ ≤ (A : ℝ) * I.sup (schwartzSeminormFamily ℝ (Space d) ℂ) f := by
  let T := SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure (Space d)) ∘L weightedFourier d s
  let q := (normSeminorm ℝ (Lp ℂ 2 (volume : Measure (Space d)))).comp T.toLinearMap
  have hq : Continuous q := continuous_norm.comp T.continuous
  obtain ⟨I, A, _, hA⟩ :=
    Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ (Space d) ℂ) q hq
  exact ⟨I, A, fun f => hA f⟩

private theorem finite_testSchwartz_seminorms_le
    {K : Set (Space d)} {R : ℝ} (hR : 1 ≤ R) (hK : ∀ x ∈ K, ‖x‖ ≤ R)
    {φ : TestFunction (⊤ : TopologicalSpace.Opens (Space d)) ℝ ⊤} (hφ : tsupport φ ⊆ K)
    (I : Finset (ℕ × ℕ)) (m : ℕ) (hm : I.sup Prod.snd ≤ m) :
    I.sup (schwartzSeminormFamily ℝ (Space d) ℂ) (testSchwartz φ) ≤
      R ^ I.sup Prod.fst * √(∑ k ∈ Finset.range (m + 1), (⨆ x, ‖iteratedFDeriv ℝ k φ x‖) ^ 2) := by
  let D (k : ℕ) := ⨆ x, ‖iteratedFDeriv ℝ k φ x‖
  let B := ∑ k ∈ Finset.range (m + 1), D k ^ 2
  have hRpos : 0 ≤ R := zero_le_one.trans hR
  change _ ≤ R ^ I.sup Prod.fst * √B
  apply Seminorm.finset_sup_apply_le (mul_nonneg (pow_nonneg hRpos _) (Real.sqrt_nonneg _))
  intro p hp
  have hp₁ : p.1 ≤ I.sup Prod.fst := Finset.le_sup hp
  have hp₂ : p.2 ≤ m := (Finset.le_sup hp : p.2 ≤ I.sup Prod.snd).trans hm
  have hD : D p.2 ≤ √B := by
    apply Real.le_sqrt_of_sq_le
    exact Finset.single_le_sum (f := fun k => D k ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hp₂))
  exact (testSchwartz_seminorm_le hR hK hφ p.1 p.2).trans
    (mul_le_mul (pow_le_pow_right₀ hR hp₁) hD
      ((norm_nonneg _).trans (norm_test_iteratedFDeriv_le_iSup φ p.2 0)) (pow_nonneg hRpos _))

private theorem weightedFourier_norm_sq_le_seminorm (s : ℝ) {K : Set (Space d)} (hK : IsCompact K) :
    ∃ (m : ℕ) (C : ℝ), ∀ (φ : TestFunction (⊤ : TopologicalSpace.Opens (Space d)) ℝ ⊤),
      tsupport φ ⊆ K → ‖(weightedFourier d s (testSchwartz φ)).toLp 2‖ ^ 2 ≤
        C * ∑ k ∈ Finset.range (m + 1), (⨆ x, ‖iteratedFDeriv ℝ k φ x‖) ^ 2 := by
  obtain ⟨I, A, hA⟩ := weightedFourier_bounded (d := d) s
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
  let R := max 1 R₀
  have hR : 1 ≤ R := le_max_left _ _
  let a := I.sup Prod.fst
  let n := I.sup Prod.snd
  -- Enlarge the derivative order to an even integer at least s + d / 2 + 1.
  obtain ⟨b, _⟩ := exists_nat_ge (s + (d : ℝ) / 2 + 1)
  let m := 2 * (n + b)
  have hnm : n ≤ m := by dsimp [m]; omega
  refine ⟨m, ((A : ℝ) * R ^ a) ^ 2, fun φ hφ => ?_⟩
  let D k := ⨆ x, ‖iteratedFDeriv ℝ k φ x‖
  let B := ∑ k ∈ Finset.range (m + 1), D k ^ 2
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hseminorm := finite_testSchwartz_seminorms_le hR
    (fun x hx => (hR₀ x hx).trans (le_max_right _ _)) hφ I m hnm
  have hnorm : ‖(weightedFourier d s (testSchwartz φ)).toLp 2‖ ≤ (A : ℝ) * (R ^ a * √B) :=
    (hA (testSchwartz φ)).trans (mul_le_mul_of_nonneg_left hseminorm A.coe_nonneg)
  change _ ≤ ((A : ℝ) * R ^ a) ^ 2 * B
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [← mul_assoc, mul_pow, Real.sq_sqrt hB] at hsq
  exact hsq

/-- On a fixed compact support, finitely many uniform derivative norms control the Sobolev norm. -/
theorem sobolevNormSq_le_seminorm (s : ℝ) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    ∃ (m : ℕ) (C : ℝ), ∀ (Φ : Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤),
      (∀ i j, tsupport (Φ i j) ⊆ K) →
      sobolevNormSq s Φ ≤ ENNReal.ofReal (C * ∑ i, ∑ j, ∑ k ∈ Finset.range (m + 1),
        (⨆ x, ‖iteratedFDeriv ℝ k (Φ i j) x‖) ^ 2) := by
  obtain ⟨m, C, h⟩ := weightedFourier_norm_sq_le_seminorm s hK
  refine ⟨m, C, fun Φ hΦ => ?_⟩
  rw [sobolevNormSq_eq_sum]
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => h (Φ i j) (hΦ i j)

private theorem integral_fourier_inner_test (φ : TestFunction (⊤ : TopologicalSpace.Opens (Space d)) ℝ ⊤)
    {g : Space d → ℝ} (hg : Integrable g) :
    (∫ x, φ x * g x : ℝ) =
      (∫ ξ, inner ℂ (𝓕 (fun x => (g x : ℂ)) ξ) (𝓕 (testSchwartz φ) ξ)).re := by
  let G : Space d → ℂ := fun x => g x
  have hG : Integrable G := hg.ofReal
  have hflip : (innerₗ (Space d)).flip = innerₗ (Space d) := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change inner ℝ y x = inner ℝ x y
    exact real_inner_comm x y
  -- Fourier inversion is needed only for the Schwartz test.
  have h := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip
    (innerSL ℂ) (L := innerₗ (Space d)) Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ) (E := Space d)) hG
      ((𝓕 (testSchwartz φ)).integrable (μ := (volume : Measure (Space d))))
  rw [hflip] at h
  change (∫ ξ, inner ℂ (𝓕 G ξ) (𝓕 (testSchwartz φ) ξ)) =
    ∫ x, inner ℂ (G x) (𝓕⁻ (⇑(𝓕 (testSchwartz φ) : 𝓢(Space d, ℂ))) x) at h
  rw [← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq] at h
  rw [h]
  simp_rw [G, RCLike.inner_apply, testSchwartz_coe, Complex.conj_ofReal, ← Complex.ofReal_mul,
    integral_complex_ofReal, Complex.ofReal_re]

private theorem enorm_integral_test_mul_le (φ : TestFunction (⊤ : TopologicalSpace.Opens (Space d)) ℝ ⊤)
    {g : Space d → ℝ} (hg : Integrable g) :
    ‖∫ x, φ x * g x‖ₑ ≤
      ∫⁻ ξ, ‖𝓕 (fun x => (φ x : ℂ)) ξ‖ₑ * ‖𝓕 (fun x => (g x : ℂ)) ξ‖ₑ := by
  rw [integral_fourier_inner_test φ hg]
  let z := ∫ ξ, inner ℂ (𝓕 (fun x => (g x : ℂ)) ξ) (𝓕 (testSchwartz φ) ξ)
  have hz : ‖z.re‖ₑ ≤ ‖z‖ₑ := enorm_le_iff_norm_le.mpr (RCLike.norm_re_le_norm z)
  refine hz.trans ?_
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun ξ => ?_)
  rw [← testSchwartz_coe, ← SchwartzMap.fourier_coe, mul_comm]
  exact enorm_inner_le_enorm _ _

private theorem sum_enorm_mul_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ∑ i, ‖u i‖ₑ * ‖v i‖ₑ ≤
      (∑ i, ‖u i‖ₑ ^ 2) ^ (1 / 2 : ℝ) * (∑ i, ‖v i‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  have h := NNReal.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖u i‖₊) (fun i => ‖v i‖₊)
  simp only [NNReal.sqrt_eq_rpow] at h
  have hh := ENNReal.coe_le_coe.mpr h
  simpa only [ENNReal.coe_mul, ENNReal.ofNNReal_finsetSum, ENNReal.coe_pow,
    ENNReal.coe_rpow_of_nonneg _ (by norm_num : 0 ≤ (1 / 2 : ℝ)), ← enorm_eq_nnnorm] using hh

private theorem sobolev_fourier_continuous {f : Space d → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf

private theorem enorm_funPairing_le_fourier
    (Φ : Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (Space d)) ℝ ⊤)
    {g : Space d → Matrix (Fin d) (Fin d) ℝ} (hg : ∀ i j, Integrable (fun x => g x i j))
    (hg₂ : ∀ i j, MemLp (fun x => g x i j) 2) :
    ‖funPairing (testMatrix Φ) g‖ₑ ≤
      ∫⁻ ξ, ∑ i, ∑ j, ‖𝓕 (fun x => (Φ i j x : ℂ)) ξ‖ₑ * ‖𝓕 (fun x => (g x i j : ℂ)) ξ‖ₑ := by
  let f (i j : Fin d) (x : Space d) := Φ i j x * g x i j
  have hf i j : Integrable (f i j) := by
    have hφ : MemLp (⇑(Φ i j)) 2 (volume : Measure (Space d)) :=
      (Φ i j).continuous.memLp_of_hasCompactSupport (Φ i j).hasCompactSupport
    exact hφ.integrable_mul (hg₂ i j)
  have heq : funPairing (testMatrix Φ) g = ∑ i, ∑ j, ∫ x, f i j x := by
    unfold funPairing
    simp only [frob_eq_sum_entries, testMatrix, Matrix.of_apply]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hf i j))]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hf i j)
  let F (i j : Fin d) (ξ : Space d) :=
    ‖𝓕 (fun x => (Φ i j x : ℂ)) ξ‖ₑ * ‖𝓕 (fun x => (g x i j : ℂ)) ξ‖ₑ
  have hm i j : Measurable (F i j) := by
    have hΦ := (testSchwartz (Φ i j)).integrable (μ := (volume : Measure (Space d)))
    rw [testSchwartz_coe] at hΦ
    exact (sobolev_fourier_continuous hΦ).enorm.measurable.mul
      (sobolev_fourier_continuous (hg i j).ofReal).enorm.measurable
  rw [heq]
  calc
    ‖∑ i, ∑ j, ∫ x, f i j x‖ₑ ≤ ∑ i, ‖∑ j, ∫ x, f i j x‖ₑ := enorm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ∫⁻ ξ, F i j ξ :=
      Finset.sum_le_sum fun i _ => (enorm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ => enorm_integral_test_mul_le (Φ i j) (hg i j))
    _ = _ := by
      change _ = ∫⁻ ξ, ∑ i, ∑ j, F i j ξ
      rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ (fun j _ => hm i j))]
      exact Finset.sum_congr rfl fun i _ => (lintegral_finsetSum _ (fun j _ => hm i j)).symm

private theorem lintegral_fourier_test_mul_le {s : ℝ} (hs : 0 ≤ s)
    (Φ : Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (Space d)) ℝ ⊤)
    {g : Space d → Matrix (Fin d) (Fin d) ℝ} (hg : ∀ i j, Integrable (fun x => g x i j)) :
    (∫⁻ ξ, ∑ i, ∑ j, ‖𝓕 (fun x => (Φ i j x : ℂ)) ξ‖ₑ * ‖𝓕 (fun x => (g x i j : ℂ)) ξ‖ₑ) ≤
      (sobolevNormSq s Φ) ^ (1 / 2 : ℝ) *
        (∫⁻ ξ, ENNReal.ofReal (frequencyBase ξ ^ (-s)) * ∑ i, ∑ j,
          ‖𝓕 (fun x => (g x i j : ℂ)) ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  let u (i j : Fin d) := 𝓕 (fun x : Space d => (Φ i j x : ℂ))
  let v (i j : Fin d) := 𝓕 (fun x : Space d => (g x i j : ℂ))
  let U ξ := ∑ i, ∑ j, ‖u i j ξ‖ₑ ^ 2
  let V ξ := ∑ i, ∑ j, ‖v i j ξ‖ₑ ^ 2
  let A ξ := ENNReal.ofReal (frequencyBase ξ ^ s) * U ξ
  let B ξ := ENNReal.ofReal (frequencyBase ξ ^ (-s)) * V ξ
  have hA : Measurable A := by
    have hbase : Continuous (frequencyBase (d := d)) := by unfold frequencyBase; fun_prop
    apply ((Real.continuous_rpow_const hs).comp hbase).measurable.ennreal_ofReal.mul
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    have h := (testSchwartz (Φ i j)).integrable (μ := (volume : Measure (Space d)))
    rw [testSchwartz_coe] at h
    exact (sobolev_fourier_continuous h).enorm.measurable.pow_const 2
  have hB : Measurable B := by
    exact (frequencyWeight_temperate (-s)).1.continuous.measurable.ennreal_ofReal.mul
      (Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ fun j _ =>
        (sobolev_fourier_continuous (hg i j).ofReal).enorm.measurable.pow_const 2))
  have hpoint (ξ : Space d) :
      ∑ i, ∑ j, ‖u i j ξ‖ₑ * ‖v i j ξ‖ₑ ≤ A ξ ^ (1 / 2 : ℝ) * B ξ ^ (1 / 2 : ℝ) := by
    have hw : ENNReal.ofReal (frequencyBase ξ ^ s) * ENNReal.ofReal (frequencyBase ξ ^ (-s)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (frequencyBase_pos ξ).le _),
        ← Real.rpow_add (frequencyBase_pos ξ), add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    dsimp only [A, B]
    simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    rw [mul_mul_mul_comm, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hw, ENNReal.one_rpow, one_mul]
    simpa only [Fintype.sum_prod_type, U, V] using
      sum_enorm_mul_le (fun p : Fin d × Fin d => u p.1 p.2 ξ) (fun p : Fin d × Fin d => v p.1 p.2 ξ)
  have hh : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  refine (lintegral_mono hpoint).trans ?_
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hh
    (hA.pow_const (1 / 2 : ℝ)).aemeasurable (hB.pow_const (1 / 2 : ℝ)).aemeasurable
  have hhalf (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := by
    rw [← ENNReal.rpow_mul]
    norm_num
  simp only [Pi.mul_apply, hhalf] at h
  exact h

/-- The dual Sobolev norm of an integrable matrix field is bounded by the Fourier norm. -/
theorem sobolevNegNorm_funPairing_sq_le {s : ℝ} (hs : 0 ≤ s)
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hg1 : ∀ i j, Integrable (fun x => g x i j)) (hg2 : ∀ i j, MemLp (fun x => g x i j) 2) :
    sobolevNegNorm s (fun Φ => funPairing (testMatrix Φ) g) ^ 2 ≤
      ∫⁻ ξ, ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-s)) * ∑ i, ∑ j,
        ‖FourierTransform.fourier (fun x => ((g x i j : ℝ) : ℂ)) ξ‖ₑ ^ 2 := by
  let J := ∫⁻ ξ, ENNReal.ofReal (frequencyBase ξ ^ (-s)) * ∑ i, ∑ j,
    ‖𝓕 (fun x => (g x i j : ℂ)) ξ‖ₑ ^ 2
  suffices h : sobolevNegNorm s (fun Φ => funPairing (testMatrix Φ) g) ≤ J ^ (1 / 2 : ℝ) by
    calc
      _ ≤ (J ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left' h 2
      _ = J := by rw [← ENNReal.rpow_mul_natCast]; norm_num
  apply iSup₂_le
  intro Φ hΦ
  calc
    _ ≤ (sobolevNormSq s Φ) ^ (1 / 2 : ℝ) * J ^ (1 / 2 : ℝ) :=
      (enorm_funPairing_le_fourier Φ hg1 hg2).trans (lintegral_fourier_test_mul_le hs Φ hg1)
    _ ≤ J ^ (1 / 2 : ℝ) := by
      simpa only [ENNReal.one_rpow, one_mul] using
        mul_le_mul' (ENNReal.rpow_le_rpow hΦ (by norm_num : 0 ≤ (1 / 2 : ℝ))) (le_rfl (a := J ^ (1 / 2 : ℝ)))

end MatrixChaos
