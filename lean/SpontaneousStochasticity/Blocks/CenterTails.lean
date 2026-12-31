module

public import SpontaneousStochasticity.Blocks.Fields
public import Homogenization.Probability.IndependentSums.WeakOrlicz
import SpontaneousStochasticity.Blocks.ShellScale
import SpontaneousStochasticity.CoarseObservables.Model
import Algsuperdiff.Section3.Provider.Stream.LargeCubeLinfty
import Homogenization.Probability.IndependentSums.GammaSigma.Basic

/-! # Concentration of the normalized block at its centre

The proved ABK concentration theorem for centered independent shell entries
gives the square-root dependence on the number of retained shells.
-/

public section

namespace SpontaneousStochasticity.Blocks

open Algsuperdiff.Section3.Provider.Stream
open Homogenization Homogenization.Book.Ch02 Homogenization.IndependentSums MeasureTheory

private theorem normalized_center_amplitude_le {gamma cstar sigma D : ℝ} (hg : 0 < gamma)
    (hc : 0 < cstar) (hs : 0 < sigma) (hD : 0 ≤ D) {m a b : ℤ} (hab : a < b)
    (hb : (b : ℝ) ≤ gamma⁻¹)
    (hscale : sigma⁻¹ * (3 : ℝ) ^ (gamma * ((m + b : ℤ) : ℝ)) ≤
      2 * Real.sqrt (gamma / cstar) * (3 : ℝ) ^ (gamma * (b : ℝ))) :
    sigma⁻¹ * (D * min (Real.sqrt gamma⁻¹) (Real.sqrt ((m + b : ℤ) - (m + a : ℤ) : ℝ)) *
      (3 : ℝ) ^ (gamma * ((m + b : ℤ) : ℝ))) ≤
        (6 * D / Real.sqrt cstar) * Real.sqrt (gamma * ((b : ℝ) - (a : ℝ))) := by
  have hd : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (by exact_mod_cast hab.le)
  have he : gamma * (b : ℝ) ≤ 1 := by
    calc
      _ ≤ gamma * gamma⁻¹ := mul_le_mul_of_nonneg_left hb hg.le
      _ = 1 := mul_inv_cancel₀ hg.ne'
  have hpow : (3 : ℝ) ^ (gamma * (b : ℝ)) ≤ 3 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) he
  have hB : 0 ≤ D * Real.sqrt ((b : ℝ) - (a : ℝ)) := mul_nonneg hD (Real.sqrt_nonneg _)
  have hmin : min (Real.sqrt gamma⁻¹) (Real.sqrt ((m + b : ℤ) - (m + a : ℤ) : ℝ)) ≤
      Real.sqrt ((b : ℝ) - (a : ℝ)) := by
    rw [Int.cast_add, Int.cast_add, add_sub_add_left_eq_sub]
    exact min_le_right _ _
  calc
    _ = (D * min (Real.sqrt gamma⁻¹) (Real.sqrt ((m + b : ℤ) - (m + a : ℤ) : ℝ))) *
        (sigma⁻¹ * (3 : ℝ) ^ (gamma * ((m + b : ℤ) : ℝ))) := by ring
    _ ≤ (D * Real.sqrt ((b : ℝ) - (a : ℝ))) *
        (sigma⁻¹ * (3 : ℝ) ^ (gamma * ((m + b : ℤ) : ℝ))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin hD) (by positivity)
    _ ≤ (D * Real.sqrt ((b : ℝ) - (a : ℝ))) *
        (2 * Real.sqrt (gamma / cstar) * 3) :=
      mul_le_mul_of_nonneg_left
        (hscale.trans (mul_le_mul_of_nonneg_left hpow (by positivity))) hB
    _ = _ := by
      rw [Real.sqrt_mul hg.le, Real.sqrt_div hg.le]
      ring

private noncomputable def centerTailFactor (d : ℕ) : ℝ :=
  gammaTriangleConst 2 * ((max (d : ℝ) 1) ^ 2 * geometricConcentrationConst)

private theorem centerTailFactor_pos (d : ℕ) : 0 < centerTailFactor d :=
  mul_pos gammaTriangleConst_pos
    (mul_pos (pow_pos (zero_lt_one.trans_le (le_max_right _ _)) _) geometricConcentrationConst_pos)

private theorem centerTailFactor_bound (d : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    gammaTriangleConst 2 * ((d : ℝ) ^ 2 * (geometricConcentrationConst * u * v)) ≤
      centerTailFactor d * u * v := by
  calc
    _ = (gammaTriangleConst 2 * ((d : ℝ) ^ 2 * geometricConcentrationConst)) * u * v := by ring
    _ ≤ _ := by
      unfold centerTailFactor
      apply mul_le_mul_of_nonneg_right _ hv
      apply mul_le_mul_of_nonneg_right _ hu
      apply mul_le_mul_of_nonneg_left _ gammaTriangleConst_pos.le
      apply mul_le_mul_of_nonneg_right _ geometricConcentrationConst_pos.le
      exact pow_le_pow_left₀ (Nat.cast_nonneg d) (le_max_left (d : ℝ) 1) 2

private theorem raw_center_tail {d : ℕ} {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) {n l : ℤ} (hnl : n < l) (z : Vec d) :
    IsBigOWith P.toMeasure (gammaSigma 2) (fun j => matrixOperatorNorm
      (Algsuperdiff.Section3.Cutoff.finiteShellIncrement j n l z))
      (centerTailFactor d * min (Real.sqrt gamma⁻¹) (Real.sqrt ((l : ℝ) - (n : ℝ))) *
        (3 : ℝ) ^ (gamma * (l : ℝ))) := by
  have H := isBigOWith_gammaSigma_incrementAt (CoarseObservables.cutoffABKModel P hP nu) hnl z
  exact H.mono_scale (centerTailFactor_bound d (le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (Real.rpow_nonneg (by norm_num) _))

private theorem matrixOperatorNorm_smul_of_nonneg {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (A : Mat d) :
    matrixOperatorNorm (c • A) = c * matrixOperatorNorm A := by
  rw [matrixOperatorNorm_smul_real, abs_of_nonneg hc]

private theorem normalized_center_tail_of_scale {d : ℕ} {gamma cstar sigma : ℝ}
    (hgamma : 0 < gamma) (hcstar : 0 < cstar) (hs : 0 < sigma)
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m a b : ℤ) (hab : a < b) (hb : (b : ℝ) ≤ gamma⁻¹)
    (z : Vec d)
    (hscale : sigma⁻¹ * (3 : ℝ) ^ (gamma * ((m + b : ℤ) : ℝ)) ≤
      2 * Real.sqrt (gamma / cstar) * (3 : ℝ) ^ (gamma * (b : ℝ))) :
    IsBigOWith P.toMeasure (gammaSigma 2)
      (fun j => matrixOperatorNorm
        (sigma⁻¹ • Algsuperdiff.Section3.Cutoff.finiteShellIncrement j (m + a) (m + b) z))
      ((6 * centerTailFactor d / Real.sqrt cstar) * Real.sqrt (gamma * ((b : ℝ) - (a : ℝ)))) := by
  let Y : ShellSequence d → ℝ := fun j => matrixOperatorNorm
    (Algsuperdiff.Section3.Cutoff.finiteShellIncrement j (m + a) (m + b) z)
  have hc : 0 ≤ sigma⁻¹ := inv_nonneg.mpr hs.le
  let A := centerTailFactor d *
    min (Real.sqrt gamma⁻¹) (Real.sqrt (((m+b : ℤ) : ℝ) - ((m+a : ℤ) : ℝ))) *
      (3 : ℝ) ^ (gamma * ((m + b : ℤ) : ℝ))
  have htail : IsBigOWith P.toMeasure (gammaSigma 2) Y A :=
    raw_center_tail P hP nu (n := m + a) (l := m + b) (by omega) z
  have hle : sigma⁻¹ * A ≤
      (6 * centerTailFactor d / Real.sqrt cstar) * Real.sqrt (gamma * ((b : ℝ) - (a : ℝ))) :=
    normalized_center_amplitude_le (m := m) hgamma hcstar hs (centerTailFactor_pos d).le hab hb hscale
  have hnormalized : IsBigOWith P.toMeasure (gammaSigma 2) (fun j => sigma⁻¹ * Y j)
      ((6 * centerTailFactor d / Real.sqrt cstar) * Real.sqrt (gamma * ((b : ℝ) - (a : ℝ)))) :=
    IsBigOWith.mono_scale (IsBigOWith.const_mul hc htail) hle
  have heq : (fun j : ShellSequence d => matrixOperatorNorm
        (sigma⁻¹ • Algsuperdiff.Section3.Cutoff.finiteShellIncrement j (m + a) (m + b) z)) =
      (fun j => sigma⁻¹ * Y j) :=
    funext fun j => matrixOperatorNorm_smul_of_nonneg hc
      (Algsuperdiff.Section3.Cutoff.finiteShellIncrement j (m + a) (m + b) z)
  exact heq.symm ▸ hnormalized

/-- The normalized operator norm at any block centre is bounded by the
one-sided Gaussian tail profile at the square-root block-width scale. -/
theorem normalized_upperBlock_center_tail (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma0 C : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < C ∧
      ∀ (gamma : ℝ), 0 < gamma → gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
          (nu : {v : ℝ // 0 < v}) (m a b : ℤ), 0 ≤ a → a < b → (b : ℝ) ≤ gamma⁻¹ →
          ∀ z : Vec d,
            IsBigOWith P.toMeasure (gammaSigma 2)
              (fun j => matrixOperatorNorm (normalizedUpperBlock P hP nu m b a j z))
              (C * Real.sqrt (gamma * ((b : ℝ) - (a : ℝ)))) := by
  obtain ⟨g0, hg0, hg032, hscale⟩ := normalized_shell_scale d cstar hcstar
  refine ⟨g0, 6 * centerTailFactor d / Real.sqrt cstar, hg0, hg032,
    div_pos (mul_pos (by norm_num) (centerTailFactor_pos d)) (Real.sqrt_pos.2 hcstar), ?_⟩
  intro gamma hgamma hsmall P hP nu m a b _ hab hb z
  apply normalized_center_tail_of_scale hgamma hcstar (effectiveDiffusivity P hP m nu).2
    P hP nu m a b hab hb z
  simpa only [add_sub_cancel_left] using hscale gamma hgamma hsmall P hP nu (m + b) m

/-- The block width implies both the admissible shell range and the
square-root size of the normalized centre value. -/
theorem blockWidth_scale_bounds {gamma c1 : ℝ} (hg : 0 < gamma) (hg1 : gamma ≤ 1)
    (hc1 : c1 ≤ 1) (h0 : ℤ) (hh0 : 1 ≤ h0) :
    (blockWidth c1 gamma : ℝ) ≤ gamma⁻¹ ∧
      gamma * ((blockWidth c1 gamma : ℝ) - (h0 : ℝ)) ≤ c1 * Real.sqrt gamma := by
  have hr : 0 < Real.sqrt gamma := Real.sqrt_pos.2 hg
  have hsq := Real.sq_sqrt hg.le
  have h1 : Real.sqrt gamma ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hg1
  have hwidth : (blockWidth c1 gamma : ℝ) ≤ c1 * (Real.sqrt gamma)⁻¹ :=
    Int.floor_le _
  have hscaled : gamma * (blockWidth c1 gamma : ℝ) ≤ c1 * Real.sqrt gamma := by
    refine (mul_le_mul_of_nonneg_left hwidth hg.le).trans_eq ?_
    calc
      gamma * (c1 * (Real.sqrt gamma)⁻¹) = (Real.sqrt gamma)^2 * (c1 * (Real.sqrt gamma)⁻¹) :=
        congrArg (· * (c1 * (Real.sqrt gamma)⁻¹)) hsq.symm
      _ = _ := by field_simp [hr.ne']
  have hh0' : 0 ≤ (h0 : ℝ) := by exact_mod_cast (show 0 ≤ h0 by omega)
  constructor
  · rw [← one_div, le_div_iff₀ hg, mul_comm]
    exact hscaled.trans ((mul_le_mul_of_nonneg_right hc1 hr.le).trans
      (by rwa [one_mul]))
  · exact (mul_le_mul_of_nonneg_left (sub_le_self _ hh0') hg.le).trans hscaled

private theorem normalizedUpperBlock_operatorNorm_measurable {d : ℕ} {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ) (z : Vec d) :
    Measurable (fun j => matrixOperatorNorm (normalizedUpperBlock P hP nu m h h0 j z)) := by
  let c := (effectiveDiffusivity P hP m nu : ℝ)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (effectiveDiffusivity P hP m nu).2.le
  have heq : (fun j => matrixOperatorNorm (normalizedUpperBlock P hP nu m h h0 j z)) =
      (fun j => c * matrixOperatorNorm
        (Algsuperdiff.Section3.Cutoff.finiteShellIncrement j (m + h0) (m + h) z)) :=
    funext fun j => matrixOperatorNorm_smul_of_nonneg hc
      (Algsuperdiff.Section3.Cutoff.finiteShellIncrement j (m + h0) (m + h) z)
  rw [heq]
  exact measurable_const.mul (measurable_matrixOperatorNorm_finiteShellIncrement _ _ _)

/-- The normalized upper block at the origin has the Frobenius Gaussian
bound and the fixed operator-norm moment of order 256. -/
theorem upperBlock_origin_tail_and_moment (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma0 C : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < C ∧
      ∀ (gamma : ℝ), 0 < gamma → gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
          (nu : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ), 0 < c1 → c1 ≤ 1 →
          ∀ (h0 : ℤ), 1 ≤ h0 →
            let h := blockWidth c1 gamma
            4 ≤ h → (h0 : ℝ) ≤ (h : ℝ) / 4 →
            IsBigOWith P.toMeasure (gammaSigma 2)
              (fun j => matrixFrobeniusNorm (normalizedUpperBlock P hP nu m h h0 j 0))
              (C * Real.sqrt (c1 * Real.sqrt gamma)) ∧
            (∫ j, matrixOperatorNorm (normalizedUpperBlock P hP nu m h h0 j 0) ^ (256 : ℕ)
              ∂P.toMeasure) ≤ C := by
  obtain ⟨g0, K, hg0, hg032, hK, htail⟩ :=
    normalized_upperBlock_center_tail d cstar hcstar
  let D := gammaMomentConst 2 * ((256 : ℕ) : ℝ) ^ (2 : ℝ)⁻¹ * K
  let C := (d : ℝ) * K + D ^ (256 : ℕ) + 1
  have hD : 0 < D := by
    exact mul_pos (mul_pos (gammaMomentConst_pos (by norm_num)) (by positivity)) hK
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨g0, C, hg0, hg032, hC, ?_⟩
  intro gamma hgamma hsmall P hP nu m c1 hc1 hc1le h0 hh0 h hh hquarter
  have hg1 : gamma ≤ 1 := hsmall.trans (hg032.trans (by norm_num))
  have hhalf := blockWidth_scale_bounds hgamma hg1 hc1le h0 hh0
  have h0h : h0 < h := by
    have hh' : (4 : ℝ) ≤ h := by exact_mod_cast hh
    have hq : (h0 : ℝ) ≤ (h : ℝ) / 4 := hquarter
    exact Int.cast_lt.mp (hq.trans_lt (by linarith only [hh']))
  let Y (j : ShellSequence d) := matrixOperatorNorm (normalizedUpperBlock P hP nu m h h0 j 0)
  have hy : IsBigOWith P.toMeasure (gammaSigma 2) Y
      (K * Real.sqrt (c1 * Real.sqrt gamma)) :=
    (htail gamma hgamma hsmall P hP nu m h0 h (by omega) h0h hhalf.1 0).mono_scale
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hhalf.2) hK.le)
  have hyN (j : ShellSequence d) : 0 ≤ Y j := matrixOperatorNorm_nonneg _
  have hsqrt : Real.sqrt (c1 * Real.sqrt gamma) ≤ 1 := by
    have hs : Real.sqrt gamma ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hg1
    have hh' := mul_le_mul hc1le hs (Real.sqrt_nonneg _) zero_le_one
    simpa only [one_mul, Real.sqrt_one] using Real.sqrt_le_sqrt hh'
  constructor
  · have hy' := (IsBigOWith.const_mul (Nat.cast_nonneg d) hy).of_le fun j =>
      matrixFrobeniusNorm_le_dim_mul_matrixOperatorNorm (normalizedUpperBlock P hP nu m h h0 j 0)
    refine hy'.mono_scale ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (pow_nonneg hD.le _)|>.trans (le_add_of_nonneg_right zero_le_one))
      (Real.sqrt_nonneg _)
  · have hY : IsBigOWith P.toMeasure (gammaSigma 2) Y K :=
      hy.mono_scale (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsqrt hK.le)
    have h := integral_rpow_le_of_isBigOWith_gammaSigma (p := (256 : ℕ)) (by norm_num) hK
      (by norm_num) hyN (normalizedUpperBlock_operatorNorm_measurable P hP nu m h h0 0).aemeasurable hY
    have h' : (∫ j, Y j ^ (256 : ℕ) ∂P.toMeasure) ≤ D ^ (256 : ℕ) := by
      simpa only [D, ← Real.rpow_natCast] using h
    exact h'.trans ((le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg d) hK.le)).trans
      (le_add_of_nonneg_right zero_le_one))

end SpontaneousStochasticity.Blocks
