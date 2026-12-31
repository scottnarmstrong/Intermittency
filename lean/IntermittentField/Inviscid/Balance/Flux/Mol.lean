module

public import IntermittentField.Inviscid.Balance.Flux.Defs
import IntermittentField.Inviscid.PreA.Affine
import IntermittentField.Inviscid.Negative.Cells

/-!
# The molecular term of (e.inv.viscous) tends to zero (Lemma 7.3)

`sections/07-inviscid.tex:196-199`. `|ν ∫_D ∇u · (u ∇χ)| ≤ (√ν R_ν / 2)(σ̄_0(ν)|ξ|² + B²)` (`ivbal_mol_bound`, from
the energy bound of Lemma 7.1(i) and the maximum principle), and `ν_n R_{ν_n}² → 0` on `Ω₂` (`ivbal_molecular`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

local notation "D" => cube (0 : Vec d) 0

omit [NeZero d] in
/-- The pointwise Young inequality `|a·b| ≤ (t|a|² + B/t)/2` for `|b|² ≤ B`. -/
theorem ivbal_young (a b : Vec d) {t B : ℝ} (ht : 0 < t) (hb : vecNormSq b ≤ B) :
    |vecDot a b| ≤ (t * vecNormSq a + B / t) / 2 := by
  have h1 := sq_vecDot_le_vecNormSq_mul_vecNormSq a b
  have hp : 0 ≤ vecNormSq a := by unfold vecNormSq vecDot; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have h3 : t * (B / t) = B := mul_div_cancel₀ _ ht.ne'
  have hB : 0 ≤ B / t := by
    have : 0 ≤ vecNormSq b := by unfold vecNormSq vecDot; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    exact div_nonneg (this.trans hb) ht.le
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  nlinarith [sq_nonneg (t * vecNormSq a - B / t), mul_le_mul_of_nonneg_left hb hp]

omit [NeZero d] in
/-- `|∇χ|²` is bounded for `χ ∈ C^∞_c`. -/
theorem ivbal_gradSq_bound {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, vecNormSq (fun i ↦ fderiv ℝ χ x (basisVec i)) ≤ B := by
  have hζ j : ContDiff ℝ 1 fun x ↦ fderiv ℝ χ x (basisVec j) :=
    (hχ.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
  have hζc j : HasCompactSupport fun x ↦ fderiv ℝ χ x (basisVec j) := hc.fderiv_apply ℝ _
  choose Bz hBz using fun j ↦ (hζc j).exists_bound_of_continuous (hζ j).continuous
  refine ⟨∑ i, Bz i ^ 2, Finset.sum_nonneg fun i _ ↦ sq_nonneg _, fun x ↦ ?_⟩
  unfold vecNormSq vecDot
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have := hBz i x
  rw [Real.norm_eq_abs] at this
  nlinarith [abs_nonneg (fderiv ℝ χ x (basisVec i)), sq_abs (fderiv ℝ χ x (basisVec i))]

/-- **Bound on the molecular term**: `ν|∫_D ∇u · (u ∇χ)| ≤ (√ν R/2)(σ̄|ξ|² + B)` if `|∇χ|²(x) ≤ Bχ` everywhere. -/
theorem ivbal_mol_bound (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d)
    (ζ : Vec d → Vec d) {Bχ : ℝ} (hBχ : ∀ x, vecNormSq (ζ x) ≤ Bχ) :
    ‖ν.1 * ∫ x in D, vecDot (ivbalGrad ν ω ξ x) (fun i ↦ ivlim_sol 0 ξ ω ν x * ζ x i)‖ ≤
      Real.sqrt ν.1 * ivpre_R M ν ω / 2 * (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 * vecNormSq ξ +
        (1 / 2 * Real.sqrt d * vecNorm ξ) ^ 2 * Bχ) := by
  obtain ⟨hI, hE⟩ : IntegrableOn (fun x ↦ vecNormSq (ivbalGrad ν ω ξ x)) D volume ∧
      ν.1 * ∫ x in D, vecNormSq (ivbalGrad ν ω ξ x) ≤
        sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 * ivpre_R M ν ω ^ 2 * vecNormSq ξ := ivpre_energy M ν ω ξ
  obtain ⟨hM, hS⟩ := ivpre_maxPrinciple ν ω ξ
  have hR := ivpre_one_le_R M ν ω
  set R := ivpre_R M ν ω
  set B2 := (1 / 2 * Real.sqrt d * vecNorm ξ) ^ 2 * Bχ with hB2
  set t := Real.sqrt ν.1 / R with ht
  have hν := ν.2
  have htpos : 0 < t := div_pos (Real.sqrt_pos.2 hν) (by linarith)
  have hvol : volume D = 1 := by
    simp [ivneg_cube_volume]
  have : IsFiniteMeasure (volume.restrict D) := ⟨by rw [Measure.restrict_apply_univ, hvol]; exact ENNReal.one_lt_top⟩
  have hbd : ∀ᵐ x ∂volume.restrict D, ‖vecDot (ivbalGrad ν ω ξ x) (fun i ↦ ivlim_sol 0 ξ ω ν x * ζ x i)‖ ≤
      (t * vecNormSq (ivbalGrad ν ω ξ x) + B2 / t) / 2 := by
    filter_upwards [ae_le_lpNorm_exponent_top hM] with x hx
    rw [Real.norm_eq_abs]
    refine ivbal_young _ _ htpos ?_
    have hs : ivlim_sol 0 ξ ω ν x ^ 2 ≤ (1 / 2 * Real.sqrt d * vecNorm ξ) ^ 2 := by
      have h : |ivlim_sol 0 ξ ω ν x| ≤ 1 / 2 * Real.sqrt d * vecNorm ξ := (Real.norm_eq_abs _ ▸ hx).trans hS
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have : vecNormSq (fun i ↦ ivlim_sol 0 ξ ω ν x * ζ x i) = ivlim_sol 0 ξ ω ν x ^ 2 * vecNormSq (ζ x) := by
      simp only [vecNormSq, vecDot, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [this]
    exact mul_le_mul hs (hBχ x) (by unfold vecNormSq vecDot; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
      (sq_nonneg _)
  have hg : Integrable (fun x ↦ (t * vecNormSq (ivbalGrad ν ω ξ x) + B2 / t) / 2) (volume.restrict D) :=
    ((hI.const_mul t).add (integrable_const _)).div_const 2
  have h1 := norm_integral_le_of_norm_le hg hbd
  have h2 : ∫ x in D, (t * vecNormSq (ivbalGrad ν ω ξ x) + B2 / t) / 2 =
      (t * (∫ x in D, vecNormSq (ivbalGrad ν ω ξ x)) + B2 / t) / 2 := by
    rw [integral_div, integral_add (hI.const_mul t) (integrable_const _), integral_const_mul]
    simp [Measure.real, hvol]
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos hν]
  refine (mul_le_mul_of_nonneg_left (h1.trans_eq h2) hν.le).trans ?_
  have hsq : Real.sqrt ν.1 ^ 2 = ν.1 := Real.sq_sqrt hν.le
  have hs0 := Real.sqrt_pos.2 hν
  have hE' : t * (ν.1 * ∫ x in D, vecNormSq (ivbalGrad ν ω ξ x)) ≤
      t * (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 * R ^ 2 * vecNormSq ξ) := mul_le_mul_of_nonneg_left hE htpos.le
  have e1 : t * (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 * R ^ 2 * vecNormSq ξ) =
      Real.sqrt ν.1 * R * (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 * vecNormSq ξ) := by
    rw [ht]; field_simp
  have e2 : ν.1 * (B2 / t) = Real.sqrt ν.1 * R * B2 := by
    rw [ht]; field_simp; rw [hsq]; ring
  nlinarith [hE', e1, e2]

/-- **The molecular term tends to zero along `ν_n`** on `Ω₂` (`Σ ν_n R_n² < ∞`, `σ̄_0(ν_n)` bounded). -/
theorem ivbal_molecular (M : ABKModel d) (σ₀ : {v : ℝ // 0 < v}) {ω : ℤ → ShellField d}
    (hω : ω ∈ ivbalEvent M σ₀)
    (hσ : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 σ₀.1)) (ξ : Vec d) (ζ : Vec d → Vec d) {Bχ : ℝ}
    (hBχ : ∀ x, vecNormSq (ζ x) ≤ Bχ) :
    Tendsto (fun n ↦ (ivbalNu σ₀ n).1 * ∫ x in D, vecDot (ivbalGrad (ivbalNu σ₀ n) ω ξ x)
      (fun i ↦ ivlim_sol 0 ξ ω (ivbalNu σ₀ n) x * ζ x i)) atTop (𝓝 0) := by
  have hν : Tendsto (fun k ↦ (ivbalNu σ₀ k).1) atTop (𝓝 0) := by
    simp only [ivbalNu]
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hν' : Tendsto (ivbalNu σ₀) atTop (comap Subtype.val (𝓝[>] 0)) :=
    tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨hν, Eventually.of_forall fun k ↦ (ivbalNu σ₀ k).2⟩)
  obtain ⟨S, hS⟩ := (hσ.comp hν').bddAbove_range
  have hS' n : sigmaBar { M with nu := (ivbalNu σ₀ n).1, nu_pos := (ivbalNu σ₀ n).2 } 0 ≤ S := hS ⟨n, rfl⟩
  have hT := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.2.2.2.2
  have hT' : Tendsto (fun n ↦ (ivbalNu σ₀ n).1 * ivpre_R M (ivbalNu σ₀ n) ω ^ 2) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT
    simp only [Function.comp_def, ENNReal.toReal_zero] at this
    refine this.congr fun n ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (ivbalNu σ₀ n).2.le,
      ENNReal.toReal_ofReal (by linarith [ivpre_one_le_R M (ivbalNu σ₀ n) ω])]
  have hq : 0 ≤ vecNormSq ξ := by unfold vecNormSq vecDot; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  refine squeeze_zero_norm (a := fun n ↦ Real.sqrt ((ivbalNu σ₀ n).1 * ivpre_R M (ivbalNu σ₀ n) ω ^ 2) / 2 *
    (S * vecNormSq ξ + (1 / 2 * Real.sqrt d * vecNorm ξ) ^ 2 * Bχ)) (fun n ↦ ?_) ?_
  · refine (ivbal_mol_bound M (ivbalNu σ₀ n) ω ξ ζ hBχ).trans ?_
    have hR := ivpre_one_le_R M (ivbalNu σ₀ n) ω
    rw [Real.sqrt_mul (ivbalNu σ₀ n).2.le, Real.sqrt_sq (by linarith)]
    gcongr
    exact hS' n
  · simpa using ((Real.continuous_sqrt.tendsto 0).comp hT').div_const 2 |>.mul_const
      (S * vecNormSq ξ + (1 / 2 * Real.sqrt d * vecNorm ξ) ^ 2 * Bχ)

end IntermittentField
