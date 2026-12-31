module

public import AnomalousScaling.TwoLevel.Defs.Partition
public import AnomalousScaling.TwoLevel.Defs.Box
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.TwoLevel.ChainB.FractionalBound
import AnomalousScaling.TwoLevel.ChainB.L2Bound
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Window readouts for the upper-shell forcings

The small-scale window sum controls the part below the common scale.
The remaining scales use the box bound and are suppressed by the
geometric prefactor in the fractional estimate (AZ 09:422–427).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem freshForcing_tail (i k : ℤ) (A : ℤ → ℝ) (Y : ℝ≥0∞)
    (hlo : (∑' l : {l : ℤ // l ≤ min k i},
      ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((min k i - l : ℤ) : ℝ)) * A l ^ 2)) ≤ Y ^ 2)
    (hhi : ∀ l, min k i < l → l ≤ k + 2 → ENNReal.ofReal (A l ^ 2) ≤ Y ^ 2) :
    (∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^
        (-(3 / 2 : ℝ) * max (((min k i : ℤ) : ℝ) - ((k : ℝ) + 2 - n)) 0)) *
      ENNReal.ofReal (A (k + 2 - n) ^ 2)) ≤
      (((k + 2 - min k i).toNat : ℝ≥0∞) + 1) * Y ^ 2 := by
  let a := min k i
  let R := (k + 2 - a).toNat
  have hR : (R : ℤ) = k + 2 - a := Int.toNat_of_nonneg (by dsimp [a]; omega)
  let F (n : ℕ) := ENNReal.ofReal ((3 : ℝ) ^
    (-(3 / 2 : ℝ) * max (((a : ℤ) : ℝ) - ((k : ℝ) + 2 - n)) 0)) *
      ENNReal.ofReal (A (k + 2 - n) ^ 2)
  change ∑' n, F n ≤ ((R : ℝ≥0∞) + 1) * Y ^ 2
  rw [← ENNReal.sum_add_tsum_compl (Finset.range R) F, add_mul, one_mul]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ ∑ _n ∈ Finset.range R, Y ^ 2 := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hna : a < k + 2 - (n : ℤ) := by
          have hn' : (n : ℤ) < (R : ℤ) := by exact_mod_cast Finset.mem_range.1 hn
          omega
        have hnar : (a : ℝ) - (k + 2 - n) ≤ 0 := by
          have hh : (a : ℝ) < ((k + 2 - (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast hna
          push_cast at hh
          linarith
        simp only [F, max_eq_right hnar, mul_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
        exact hhi _ hna (by omega)
      _ = _ := by simp
  · let f (n : {n : ℕ // n ∉ Finset.range R}) : {l : ℤ // l ≤ a} :=
      ⟨k + 2 - (n : ℕ), by
        have hn : R ≤ (n : ℕ) := Nat.le_of_not_gt (fun hn ↦ n.2 (Finset.mem_range.2 hn))
        have hn' : (R : ℤ) ≤ n := by exact_mod_cast hn
        omega⟩
    have hf : Function.Injective f := by
      intro n m h
      have hh := congrArg Subtype.val h
      change k + 2 - (n : ℕ) = k + 2 - (m : ℕ) at hh
      exact Subtype.ext (by omega)
    let L (l : {l : ℤ // l ≤ a}) :=
      ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((a - (l : ℤ) : ℤ) : ℝ)) * A l ^ 2)
    refine (le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective hf L)).trans hlo
    apply ENNReal.tsum_le_tsum
    intro n
    have hx : (0 : ℝ) ≤ ((a - (f n : ℤ) : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.2 (f n).2
    have he : ((a - (f n : ℤ) : ℤ) : ℝ) = (a : ℝ) - ((k : ℝ) + 2 - (n : ℕ)) := by
      dsimp [f]
      push_cast
      ring
    simp only [F, L, he, max_eq_left (he ▸ hx),
      ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _)]
    rfl

/-- The box and small-scale window bounds imply the normalized, scale-weighted
fractional forcing bound for one fresh shell. -/
theorem exists_freshForcing_window_frac (d : ℕ) {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) (1 / 4)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ShellField d) (k : ℤ) (z : Vec d) (mΞ : ℤ)
      (V : Set (Vec d)) (i : ℤ), IsBox V i → V ⊆ cube z mΞ →
      ∀ φ : Vec d → ℝ, MemLp φ 2 (volume.restrict (cube z mΞ)) →
      ∀ Y : ℝ≥0∞,
      (∑' l : {l : ℤ // l ≤ min k i},
        ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((min k i - l : ℤ) : ℝ)) *
          averagedOscillation z mΞ l φ V ^ 2)) ≤ Y ^ 2 →
      (∀ l, min k i < l → l ≤ k + 2 → ENNReal.ofReal (averagedOscillation z mΞ l φ V) ≤ Y) →
      let S := V + Set.univ.pi fun _ : Fin d ↦
        Set.Ioo (-(3 : ℝ) ^ (k + 1)) ((3 : ℝ) ^ (k + 1))
      ENNReal.ofReal ((3 : ℝ) ^ (s * i)) * fracSeminorm s V (partitionForcing j k z mΞ φ) ≤
        ENNReal.ofReal C * Root.shellSize 0 k S j *
          ENNReal.ofReal ((3 : ℝ) ^ (s * max ((i : ℝ) - k) 0)) * Y := by
  obtain ⟨C₀, hC₀, hC⟩ := two_chain_forcing_frac d hs
  refine ⟨3 * C₀, by positivity, ?_⟩
  intro j k z mΞ V i hV hVU φ hφ Y hlo hhi S
  let R := (k + 2 - min k i).toNat
  have hR : (R : ℤ) = k + 2 - min k i := Int.toNat_of_nonneg (by omega)
  have hsum := freshForcing_tail i k (fun l ↦ averagedOscillation z mΞ l φ V) Y hlo
    (fun l h₁ h₂ ↦ by
      rw [ENNReal.ofReal_pow (show 0 ≤ averagedOscillation z mΞ l φ V from Real.sqrt_nonneg _)]
      exact pow_le_pow_left' (hhi l h₁ h₂) 2)
  refine (hC j k z mΞ V i hV hVU φ hφ).trans ?_
  have hY : ((Y ^ 2) ^ (1 / 2 : ℝ)) = Y := by
    rw [← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
    norm_num
  have hroot := ENNReal.rpow_le_rpow hsum (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hY] at hroot
  have hb : (3 : ℝ) ^ min (s * ((i : ℝ) - k)) ((i : ℝ) - k) *
        Real.sqrt ((R : ℝ) + 1) ≤ 3 * (3 : ℝ) ^ (s * max ((i : ℝ) - k) 0) := by
    by_cases hki : k ≤ i
    · have hR2 : R = 2 := by rw [min_eq_left hki] at hR; omega
      have hi' : (k : ℝ) ≤ i := by exact_mod_cast hki
      have hδ : 0 ≤ (i : ℝ) - k := sub_nonneg.2 hi'
      rw [hR2, max_eq_left hδ, min_eq_left (mul_le_of_le_one_left hδ (by linarith [hs.2]))]
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _)).trans_eq (mul_comm _ _)
    · have hik : i < k := lt_of_not_ge hki
      let t := (k - i).toNat
      have ht : (t : ℤ) = k - i := Int.toNat_of_nonneg (by omega)
      have htR : R = t + 2 := by rw [min_eq_right hik.le] at hR; omega
      have hi' : (i : ℝ) ≤ k := by exact_mod_cast hik.le
      have ht' : (t : ℝ) = (k : ℝ) - i := by exact_mod_cast ht
      have hδ : (i : ℝ) - k ≤ 0 := sub_nonpos.2 hi'
      rw [max_eq_right hδ, mul_zero, Real.rpow_zero, mul_one, min_eq_right]
      · rw [show (i : ℝ) - k = -(t : ℝ) by linarith, Real.rpow_neg (by norm_num),
          Real.rpow_natCast, htR]
        have htp (n : ℕ) : (n : ℝ) + 3 ≤ 3 * (3 : ℝ) ^ n := by
          induction n with
          | zero => norm_num
          | succ n ih =>
            push_cast
            rw [pow_succ]
            have h3 : 1 ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
            linarith
        have hsq : Real.sqrt ((↑(t + 2) : ℝ) + 1) ≤ 3 * (3 : ℝ) ^ t := by
          refine (Real.sqrt_le_self_iff.2 (Or.inr (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) t]))).trans ?_
          simpa only [Nat.cast_add, Nat.cast_ofNat, add_assoc, show (2 : ℝ) + 1 = 3 by norm_num] using htp t
        exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by
          rw [mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one])
      · nlinarith only [mul_nonneg (show 0 ≤ 1 - s by linarith [hs.2]) (neg_nonneg.2 hδ)]
  have he : (((R : ℝ≥0∞) + 1) ^ (1 / 2 : ℝ)) = ENNReal.ofReal (Real.sqrt ((R : ℝ) + 1)) := by
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ (R : ℝ) + 1) (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [he] at hroot
  refine (mul_le_mul' le_rfl hroot).trans ?_
  rw [← mul_assoc, mul_assoc (ENNReal.ofReal C₀ * _), ← ENNReal.ofReal_mul (by positivity)]
  have h := ENNReal.ofReal_le_ofReal hb
  refine (mul_le_mul' (mul_le_mul' le_rfl h) le_rfl).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
  ac_rfl

private theorem freshForcing_geometric_sum (i k : ℤ) :
    (∑ l ∈ Finset.Ioc (min k i) (k + 2), (3 : ℝ) ^ (l - k)) ≤ 27 / 2 := by
  let J := Finset.Ioc (min k i) (k + 2)
  let f (l : ℤ) := (k + 2 - l).toNat
  have hf (l : ℤ) (hl : l ∈ J) : (f l : ℤ) = k + 2 - l :=
    Int.toNat_of_nonneg (sub_nonneg.2 (Finset.mem_Ioc.1 hl).2)
  have hinj : Set.InjOn f (↑J : Set ℤ) := by
    intro l hl m hm h
    change l ∈ J at hl
    change m ∈ J at hm
    have := congrArg (fun n : ℕ ↦ (n : ℤ)) h
    rw [hf l hl, hf m hm] at this
    omega
  calc
    _ = ∑ l ∈ J, 9 * (1 / 3 : ℝ) ^ f l := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [one_div_pow, one_div, ← zpow_natCast, hf l hl, ← zpow_neg,
        ← show (3 : ℝ) ^ (2 : ℤ) = 9 by norm_num, ← zpow_add₀ (by norm_num)]
      congr 1
      omega
    _ ≤ _ := by
      rw [← Finset.sum_image (f := fun n : ℕ ↦ 9 * (1 / 3 : ℝ) ^ n) hinj, ← Finset.mul_sum]
      have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (by norm_num)).sum_le_tsum (J.image f) (fun _ _ ↦ by positivity)
      rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)] at h
      linarith

/-- The box oscillation bound controls the normalized (L²) norm of one
upper-shell forcing, with a constant uniform in the gap between the scales. -/
theorem exists_freshForcing_window_L2 (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ShellField d) (k : ℤ) (z : Vec d) (mΞ : ℤ)
      (V : Set (Vec d)) (i : ℤ), IsBox V i → V ⊆ cube z mΞ →
      ∀ φ : Vec d → ℝ, MemLp φ 2 (volume.restrict (cube z mΞ)) →
      ∀ Y : ℝ≥0∞,
      (∀ l, min k i < l → l ≤ k + 2 → ENNReal.ofReal (averagedOscillation z mΞ l φ V) ≤ Y) →
      let S := V + Set.univ.pi fun _ : Fin d ↦
        Set.Ioo (-(3 : ℝ) ^ (k + 1)) ((3 : ℝ) ^ (k + 1))
      MemVectorL2 V (partitionForcing j k z mΞ φ) ∧
        ENNReal.ofReal (Algsuperdiff.Section4.Support.normalizedL2On V
          (fun x ↦ Book.Ch02.vecNorm (partitionForcing j k z mΞ φ x))) ≤
          ENNReal.ofReal C * Root.shellSize 0 k S j * Y := by
  obtain ⟨C₀, hC₀, hC⟩ := two_chain_forcing_L2 d
  refine ⟨(27 / 2) * C₀, by positivity, ?_⟩
  intro j k z mΞ V i hV hVU φ hφ Y hY S
  obtain ⟨hMem, hread⟩ := hC j k z mΞ V i hV hVU φ hφ
  refine ⟨hMem, (ENNReal.ofReal_le_ofReal hread).trans ?_⟩
  have hS : Root.shellSize 0 k S j ≠ ⊤ := (chain_shellSize_enlarged k j hV.isBounded).1
  let J := Finset.Ioc (min k i) (k + 2)
  let a (l : ℤ) := (3 : ℝ) ^ (l - k)
  have ha (l : ℤ) : 0 ≤ a l := by dsimp [a]; positivity
  have hsum : ENNReal.ofReal (∑ l ∈ J, a l * averagedOscillation z mΞ l φ V) ≤
      ENNReal.ofReal (27 / 2) * Y := by
    have hpos (l : ℤ) : 0 ≤ a l * averagedOscillation z mΞ l φ V :=
      mul_nonneg (ha l) (Real.sqrt_nonneg _)
    rw [ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ hpos l)]
    calc
      _ ≤ ∑ l ∈ J, ENNReal.ofReal (a l) * Y := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        rw [ENNReal.ofReal_mul (ha l)]
        exact mul_le_mul' le_rfl (hY l (Finset.mem_Ioc.1 hl).1 (Finset.mem_Ioc.1 hl).2)
      _ ≤ _ := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ ha l)]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (freshForcing_geometric_sum i k)) le_rfl
  change ENNReal.ofReal (C₀ * (Root.shellSize 0 k S j).toReal *
    ∑ l ∈ J, a l * averagedOscillation z mΞ l φ V) ≤ _
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC₀.le, ENNReal.ofReal_toReal hS]
  refine (mul_le_mul' le_rfl hsum).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 27 / 2)]
  ac_rfl

end AnomalousScaling.TwoLevel
