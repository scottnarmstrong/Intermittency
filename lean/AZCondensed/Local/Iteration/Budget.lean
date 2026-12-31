module

public import AZCondensed.Frozen.Defs.normalizedSize
public import AZCondensed.Prelim.Fractional.Holder
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier

/-! # Forcing budgets for the concentric-cube iteration.

The scalar approximation gives the required decay directly on the carrier of
Lemma 4.3, where only that approximation is assumed. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Local.Iteration

variable {d : ℕ}

private theorem bookNorm_eq_euclideanNorm (x : Vec d) :
    Book.Ch02.vecNorm x = euclideanNorm x := by
  apply (sq_eq_sq₀ (Book.Ch02.vecNorm_nonneg _) (euclideanNorm_nonneg _)).mp
  rw [Book.Ch02.vecNorm_sq_eq_vecNormSq, euclideanNorm_sq]

private theorem holderHalfSup_eq (U : Set (Vec d)) (g : Vec d → Vec d) :
    (⨆ x ∈ U, ⨆ y ∈ U, ⨆ _ : x ≠ y,
      ENNReal.ofReal (Book.Ch02.vecNorm (g x - g y) /
        Book.Ch02.vecNorm (x - y) ^ (1 / 2 : ℝ))) = Prelim.holderHalfSup U g := by
  unfold Prelim.holderHalfSup
  simp only [bookNorm_eq_euclideanNorm, euclideanDist]
  apply le_antisymm
  · exact iSup_le fun x ↦ iSup_le fun hx ↦ iSup_le fun y ↦ iSup_le fun hy ↦
      iSup_le fun _ ↦ le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy le_rfl)))
  · refine iSup_le fun x ↦ iSup_le fun hx ↦ iSup_le fun y ↦ iSup_le fun hy ↦ ?_
    by_cases h : x = y
    · subst y
      simp
    · exact le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy (le_iSup_of_le h le_rfl))))

theorem iteration_holderHalf_eq_prelim (U : Set (Vec d)) (g : Vec d → Vec d) :
    holderHalfSeminorm U g = Prelim.holderHalfSeminorm U g := by
  unfold holderHalfSeminorm Prelim.holderHalfSeminorm
  simp only [holderHalfSup_eq]

theorem iteration_holderHalf_mono {U V : Set (Vec d)} (hUV : U ⊆ V) (g : Vec d → Vec d) :
    holderHalfSeminorm U g ≤ holderHalfSeminorm V g := by
  unfold holderHalfSeminorm
  refine le_iInf₂ fun g' hg' ↦ ?_
  have h' : g' =ᵐ[volume.restrict U] g :=
    hg'.filter_mono (ae_mono (Measure.restrict_mono hUV le_rfl))
  refine (iInf_le_of_le g' (iInf_le_of_le h' ?_))
  exact iSup_le fun x ↦ iSup_le fun hx ↦ iSup_le fun y ↦ iSup_le fun hy ↦
    iSup_le fun hxy ↦ le_iSup_of_le x (le_iSup_of_le (hUV hx)
      (le_iSup_of_le y (le_iSup_of_le (hUV hy) (le_iSup_of_le hxy le_rfl))))

theorem iteration_sigma_pos (M : ABKModel d) (j : ℤ) : 0 < sigmaBar M j :=
  (Annealed.sigmaBar M j).2

private theorem scalar_ratio_le (M : ABKModel d) (cstar : ℝ) (hc : 0 < cstar)
    (hscalar : ∀ j : ℤ,
      |1 - Real.sqrt (M.nu ^ 2 + cstar * M.gamma⁻¹ * (3 : ℝ) ^ (2 * M.gamma * (j : ℝ))) /
        sigmaBar M j| ≤ 1 / 4)
    {k j : ℤ} (hkj : k ≤ j) :
    sigmaBar M j ≤ 2 * (3 : ℝ) ^ (M.gamma * ((j : ℝ) - k)) * sigmaBar M k := by
  let R := fun i : ℤ ↦ Real.sqrt (M.nu ^ 2 + cstar * M.gamma⁻¹ * (3 : ℝ) ^ (2 * M.gamma * (i : ℝ)))
  let t := (3 : ℝ) ^ (M.gamma * ((j : ℝ) - k))
  have hg := M.shellPrefix.gamma_pos
  have ht : 1 ≤ t := Real.one_le_rpow (by norm_num) (mul_nonneg hg.le (by exact_mod_cast sub_nonneg.mpr hkj))
  have hσ (i : ℤ) := iteration_sigma_pos M i
  have hR (i : ℤ) : (3 / 4 : ℝ) * sigmaBar M i ≤ R i ∧ R i ≤ (5 / 4 : ℝ) * sigmaBar M i := by
    obtain ⟨hl, hr⟩ := abs_le.1 (hscalar i)
    change -(1 / 4 : ℝ) ≤ 1 - R i / sigmaBar M i at hl
    change 1 - R i / sigmaBar M i ≤ 1 / 4 at hr
    exact ⟨(le_div_iff₀ (hσ i)).1 (by linarith only [hr]),
      (div_le_iff₀ (hσ i)).1 (by linarith only [hl])⟩
  have hRt : R j ≤ t * R k := by
    have hpos (i : ℤ) : 0 ≤ M.nu ^ 2 + cstar * M.gamma⁻¹ * (3 : ℝ) ^ (2 * M.gamma * (i : ℝ)) := by positivity
    have hp : (3 : ℝ) ^ (2 * M.gamma * (j : ℝ)) =
        t ^ 2 * (3 : ℝ) ^ (2 * M.gamma * (k : ℝ)) := by
      dsimp only [t]
      rw [pow_two, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3), ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      congr 1
      ring
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (zero_le_one.trans ht) (Real.sqrt_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (hpos _), Real.sq_sqrt (hpos _), hp]
    have hn : M.nu ^ 2 ≤ t ^ 2 * M.nu ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ ht)
    linarith only [hn]
  have h1 := (hR j).1.trans (hRt.trans (mul_le_mul_of_nonneg_left (hR k).2 (zero_le_one.trans ht)))
  have h2 : 0 ≤ t * sigmaBar M k := mul_nonneg (zero_le_one.trans ht) (hσ k).le
  linarith only [h1, h2]

/-- The budget descent needed here follows from the scalar approximation, even
without the smallness threshold of the homogenization proposition. -/
theorem iteration_sizeDelta_descent (M : ABKModel d) (cstar : ℝ) (hc : 0 < cstar)
    (hscalar : ∀ j : ℤ,
      |1 - Real.sqrt (M.nu ^ 2 + cstar * M.gamma⁻¹ * (3 : ℝ) ^ (2 * M.gamma * (j : ℝ))) /
        sigmaBar M j| ≤ 1 / 4)
    (z y : Vec d) (k j : ℤ) (hkj : k ≤ j) (hsub : cube z k ⊆ cube y j) (g : Vec d → Vec d) :
    sizeDelta M k (cube z k) g ≤
      ENNReal.ofReal (2 * (3 : ℝ) ^ (-((j : ℝ) - k) / 4)) * sizeDelta M j (cube y j) g := by
  have hk := iteration_sigma_pos M k
  have hj := iteration_sigma_pos M j
  have hratio := scalar_ratio_le M cstar hc hscalar hkj
  have hkj' : (k : ℝ) ≤ j := by exact_mod_cast hkj
  have hpow : (3 : ℝ) ^ (M.gamma * ((j : ℝ) - k)) ≤ (3 : ℝ) ^ (((j : ℝ) - k) / 4) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [M.shellPrefix.gamma_le_quarter, hkj'])
  have hrat := hratio.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 2)) hk.le)
  have hc' : (sigmaBar M k)⁻¹ * (3 : ℝ) ^ ((k : ℝ) / 2) ≤
      (2 * (3 : ℝ) ^ (-((j : ℝ) - k) / 4)) *
        ((sigmaBar M j)⁻¹ * (3 : ℝ) ^ ((j : ℝ) / 2)) := by
    rw [← div_eq_inv_mul, ← div_eq_inv_mul, ← mul_div_assoc]
    apply (div_le_div_iff₀ hk hj).2
    have h := mul_le_mul_of_nonneg_left hrat (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) ((k : ℝ) / 2))
    convert h using 1
    rw [show (2 * (3 : ℝ) ^ (-((j : ℝ) - k) / 4) * (3 : ℝ) ^ ((j : ℝ) / 2)) =
        2 * (3 : ℝ) ^ ((k : ℝ) / 2) * (3 : ℝ) ^ (((j : ℝ) - k) / 4) by
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
        mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      congr 2
      ring]
    ring
  unfold sizeDelta
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hc') (iteration_holderHalf_mono hsub g)

theorem iteration_holderHalf_ne_top (M : ABKModel d) (j : ℤ) (x : Vec d) (g : Vec d → Vec d)
    (h : sizeDelta M j (cube x j) g ≠ ⊤) :
    holderHalfSeminorm (cube x j) g ≠ ⊤ := by
  intro he
  apply h
  unfold sizeDelta
  rw [he, ENNReal.mul_top]
  exact (ENNReal.ofReal_pos.2 (by have := iteration_sigma_pos M j; positivity)).ne'

end AZCondensed.Local.Iteration
