module

public import AnomalousScaling.Fresh.Fresh.Clock
public import AnomalousScaling.Fresh.Fresh.ShellCovariance
import AnomalousScaling.Fresh.Fresh.IndependentMoments
import AnomalousScaling.Fresh.Fresh.OneShellAverage
import AnomalousScaling.Fresh.Fresh.SecondMoments
import AnomalousScaling.Fresh.Shell.Average
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fresh matrix covariance

The covariance errors of the individual shells are summable from the two
ends of the block. The scalar variance of their sum is compared with `τ`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Fresh

open AnomalousScaling.SubGaussian

private theorem abs_freshC_le_one {d : ℕ} (hd : 2 ≤ d) (i j m n : Fin d) :
    |freshC d i j m n| ≤ 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : 0 < ((d : ℝ) - 1) * ((d : ℝ) + 2) := mul_pos (by linarith) (by linarith)
  unfold freshC
  rw [abs_div, abs_of_pos hden, div_le_one hden, abs_le]
  have hD : (d : ℝ) + 1 ≤ ((d : ℝ) - 1) * ((d : ℝ) + 2) := by
    nlinarith only [mul_nonneg (show 0 ≤ (d : ℝ) - 2 by linarith) (show 0 ≤ (d : ℝ) + 2 by positivity)]
  simp only [Matrix.one_apply]
  split <;> split <;> split <;> split <;> split <;> split <;> constructor <;>
    simp only [mul_zero, mul_one, sub_zero, zero_sub] <;> linarith only [hD, hd']

private theorem sum_geom_le_of_injOn {S : Finset ℤ} {f : ℤ → ℕ} (hf : Set.InjOn f S)
    {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r < 1) :
    ∑ k ∈ S, r ^ f k ≤ (1 - r)⁻¹ := by
  rw [← Finset.sum_image (f := fun n : ℕ ↦ r ^ n) hf, ← tsum_geometric_of_lt_one h₀ h₁]
  exact (summable_geometric_of_lt_one h₀ h₁).sum_le_tsum _ (fun n _ ↦ pow_nonneg h₀ n)

private theorem add_one_le_two_pow (n : ℕ) : (1 : ℝ) + n ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [pow_succ, Nat.cast_succ]
    linarith only [ih, h]

private theorem shell_cov_weights_sum_le {d : ℕ} (hd : 2 ≤ d) (L l : ℤ) :
    (∑ k ∈ Finset.Ioc L l, ((1 + ((k - L : ℤ) : ℝ)) * (3 : ℝ) ^ (L - k) +
      (3 : ℝ) ^ (-((d : ℝ) * ((l - k : ℤ) : ℝ)) / 2))) ≤ 5 := by
  let S := Finset.Ioc L l
  let f (k : ℤ) := (k - L).toNat
  let g (k : ℤ) := (l - k).toNat
  have hf (k : ℤ) (hk : k ∈ S) : (f k : ℤ) = k - L :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.mem_Ioc.1 hk).1.le)
  have hg (k : ℤ) (hk : k ∈ S) : (g k : ℤ) = l - k :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.mem_Ioc.1 hk).2)
  have hfi : Set.InjOn f S := by intro a ha b hb h; have := hf a ha; have := hf b hb; omega
  have hgi : Set.InjOn g S := by intro a ha b hb h; have := hg a ha; have := hg b hb; omega
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq (k : ℤ) (hk : k ∈ S) :
      (1 + ((k - L : ℤ) : ℝ)) * (3 : ℝ) ^ (L - k) ≤ (2 / 3 : ℝ) ^ f k := by
    rw [show (L - k : ℤ) = -((f k : ℕ) : ℤ) by rw [hf k hk, neg_sub],
      zpow_neg, zpow_natCast, ← hf k hk, Int.cast_natCast, div_pow]
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_right (add_one_le_two_pow (f k))
      (inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _))
  have hr (k : ℤ) (hk : k ∈ S) :
      (3 : ℝ) ^ (-((d : ℝ) * ((l - k : ℤ) : ℝ)) / 2) ≤ (1 / 3 : ℝ) ^ g k := by
    rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg, ← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast,
      ← hg k hk, Int.cast_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α := ℝ) (g k))]
  calc
    _ ≤ ∑ k ∈ S, ((2 / 3 : ℝ) ^ f k + (1 / 3 : ℝ) ^ g k) :=
      Finset.sum_le_sum fun k hk ↦ add_le_add (hq k hk) (hr k hk)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      refine (add_le_add (sum_geom_le_of_injOn hfi (by norm_num) (by norm_num))
        (sum_geom_le_of_injOn hgi (by norm_num) (by norm_num))).trans ?_
      norm_num

/-- Part (b) before substituting the small-block estimates for `r` and `g`. -/
theorem exists_abs_freshMatrix_covariance_sub_tau_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      IsRotationInvariant M → 0 < γ → 0 < cstar →
      ∀ (l : ℤ) (g : ℕ), γ * g ≤ 1 / 4 →
      ∀ (b r : ℝ), 0 ≤ b → r ≤ 1 →
      (∀ k ∈ Finset.Ioc (l - (g : ℤ)) l,
        (3 : ℝ) ^ (γ * (k : ℝ)) ≤ sigmaBar M (l - g) * (b * Real.sqrt γ)) →
      |sigmaBar M (l - g) -
        Real.sqrt (M.nu ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * ((l - (g : ℤ) : ℤ) : ℝ)))| ≤
          r * sigmaBar M (l - g) →
      ∀ (x y : Vec d) (s : ℝ), 0 < s → s ≤ (3 : ℝ) ^ (l - (g : ℤ)) →
        sideCube y s ⊆ cube x (l - 2) →
      ∀ hQ : MeasurableSet (sideCube y s) ∧ sideCube y s ⊆ cube x l ∧ 0 < volume (sideCube y s),
      ∀ i j m n : Fin d,
      |(∫ ω, freshMatrix M x l g _ hQ ω i j * freshMatrix M x l g _ hQ ω m n ∂M.P.toMeasure) -
        tau M.nu γ cstar (l - g) g * freshC d i j m n| ≤
          C * b ^ 2 * γ + 20 * (γ * g) * (r + γ * g) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hsh⟩ := exists_abs_integral_oneShellAverage_mul_sub_le d
  obtain ⟨K, hK, havg⟩ := exists_psi2Norm_oneShellAverage_le d
  refine ⟨5 * C, by positivity, fun M γ cstar hM hI hγ hcstar l g hg b r hb hr hratio happ
    x y s hs hside hinner hQ i j m n ↦ ?_⟩
  let L : ℤ := l - g
  let σ := sigmaBar M L
  have hσ : 0 < σ := (Annealed.sigmaBar M L).2
  let S := Finset.Ioc L l
  let Q := sideCube y s
  let A (k : ℤ) (ω : ℤ → ShellField d) (a e : Fin d) :=
    volumeAverageMat Q (oneShellMatrix (cube_isDomain x l) (ω k)) a e
  let μ := M.P.toMeasure
  let t (k : ℤ) := (3 : ℝ) ^ (γ * (k : ℝ))
  have ht (k : ℤ) : 0 ≤ t k := Real.rpow_nonneg (by norm_num) _
  have ht₂ (k : ℤ) : (3 : ℝ) ^ (2 * γ * (k : ℝ)) = t k ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have hLp (k : ℤ) (a e : Fin d) : MemLp (fun ω ↦ A k ω a e) 2 μ := by
    have hm : Measurable (fun ω ↦ A k ω a e) :=
      (measurable_average_oneShellMatrix (cube_isDomain x l) hQ.1 hQ.2.1 hQ.2.2 a e).comp
        (measurable_pi_apply k)
    refine (memLp_two_and_integral_sq_le_of_psi2Norm hm (mul_nonneg hK.le (ht k)) ?_).1
    refine (psi2Norm_mono_ae (.of_forall fun ω ↦ ?_)).trans
      (havg M γ cstar hM k l x Q hQ.1 hQ.2.1 hQ.2.2)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)]
    exact abs_entry_le_matrixOperatorNorm (A k ω) a e
  have hsum : (∫ ω, freshMatrix M x l g Q hQ ω i j * freshMatrix M x l g Q hQ ω m n ∂μ) =
      σ⁻¹ ^ 2 * (∑ k ∈ S, ∫ ω, A k ω i j * A k ω m n ∂μ) := by
    have hsplit : ∀ᵐ ω ∂μ, freshMatrix M x l g Q hQ ω =
        σ⁻¹ • ∑ k ∈ S, volumeAverageMat Q (oneShellMatrix (cube_isDomain x l) (ω k)) :=
      (freshMatrix_eq_sum_oneShellMatrix M).mono fun ω hω ↦ hω x l g Q hQ
    have hmul : ∀ᵐ ω ∂μ, freshMatrix M x l g Q hQ ω i j * freshMatrix M x l g Q hQ ω m n =
        σ⁻¹ ^ 2 * ((∑ k ∈ S, A k ω i j) * (∑ k ∈ S, A k ω m n)) := by
      filter_upwards [hsplit] with ω hω
      rw [hω]
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, A]
      ring
    rw [integral_congr_ae hmul, integral_const_mul]
    congr 1
    let ev (a e : Fin d) (B : Fin d → Fin d → ℝ) := B a e
    have hev (a e : Fin d) : Measurable (ev a e) :=
      (measurable_pi_apply e).comp (measurable_pi_apply a)
    exact integral_sum_mul_sum_of_indepFun
      (iIndepFun_average_oneShellMatrix M (cube_isDomain x l) hQ.1 hQ.2.1 hQ.2.2)
      (hev i j) (hev m n) S (fun k _ ↦ hLp k i j) (fun k _ ↦ hLp k m n)
      (fun k _ ↦ (integral_average_oneShellMatrix_eq_zero M γ cstar hM (cube_isDomain x l)
        hQ.1 hQ.2.1 hQ.2.2 k i j).2)
  let w (k : ℤ) := (1 + ((k - L : ℤ) : ℝ)) * (3 : ℝ) ^ (L - k) +
    (3 : ℝ) ^ (-((d : ℝ) * ((l - k : ℤ) : ℝ)) / 2)
  have hw (k : ℤ) (hk : k ∈ S) : 0 ≤ w k := by
    have h : 0 ≤ ((k - L : ℤ) : ℝ) := Int.cast_nonneg (sub_nonneg.mpr (Finset.mem_Ioc.1 hk).1.le)
    dsimp [w]
    positivity
  let B (k : ℤ) := cstar * Real.log 3 * (3 : ℝ) ^ (2 * γ * (k : ℝ)) * freshC d i j m n
  let I (k : ℤ) := ∫ ω, A k ω i j * A k ω m n ∂μ
  have herr (k : ℤ) (hk : k ∈ S) : σ⁻¹ ^ 2 * |I k - B k| ≤ C * b ^ 2 * γ * w k := by
    have h := hsh M γ cstar hM hI x y l L k (Finset.mem_Ioc.1 hk).1.le (Finset.mem_Ioc.1 hk).2
      s hs hside hinner hQ.1 hQ.2.1 hQ.2.2 i j m n
    change |I k - B k| ≤ C * (3 : ℝ) ^ (2 * γ * (k : ℝ)) * w k at h
    rw [ht₂] at h
    have ht' : σ⁻¹ * t k ≤ b * Real.sqrt γ := by
      rw [← div_eq_inv_mul, div_le_iff₀ hσ, mul_comm (b * Real.sqrt γ) σ]
      exact hratio k hk
    have ht'' := pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hσ.le) (ht k)) ht' 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hγ.le] at ht''
    calc
      _ ≤ σ⁻¹ ^ 2 * (C * t k ^ 2 * w k) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = C * (σ⁻¹ ^ 2 * t k ^ 2) * w k := by ring
      _ ≤ C * b ^ 2 * γ * w k :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht'' hC.le) (hw k hk)).trans_eq (by ring)
  have hsumB : σ⁻¹ ^ 2 * (∑ k ∈ S, B k) =
      (cstar * Real.log 3 / σ ^ 2 * ∑ k ∈ S, (3 : ℝ) ^ (2 * γ * (k : ℝ))) * freshC d i j m n := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [B]
    ring
  have hsumErr : |σ⁻¹ ^ 2 * (∑ k ∈ S, I k) - σ⁻¹ ^ 2 * (∑ k ∈ S, B k)| ≤ 5 * C * b ^ 2 * γ := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (sq_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum herr).trans ?_
    rw [← Finset.mul_sum]
    calc
      _ ≤ (C * b ^ 2 * γ) * 5 := mul_le_mul_of_nonneg_left (shell_cov_weights_sum_le hd L l) (by positivity)
      _ = _ := by ring
  have hclock := abs_shellVariance_sub_tau_le hγ hcstar hσ hr L g hg happ
  have hLl : L + (g : ℤ) = l := by dsimp [L]; omega
  rw [hLl] at hclock
  have hcl : |σ⁻¹ ^ 2 * (∑ k ∈ S, B k) - tau M.nu γ cstar L g * freshC d i j m n| ≤
      20 * (γ * g) * (r + γ * g) := by
    rw [hsumB, ← sub_mul, abs_mul]
    exact ((mul_le_mul_of_nonneg_left (abs_freshC_le_one hd i j m n) (abs_nonneg _)).trans_eq
      (mul_one _)).trans hclock
  rw [hsum]
  exact (abs_sub_le _ (σ⁻¹ ^ 2 * (∑ k ∈ S, B k)) _).trans (add_le_add hsumErr hcl)

end AnomalousScaling.Fresh
