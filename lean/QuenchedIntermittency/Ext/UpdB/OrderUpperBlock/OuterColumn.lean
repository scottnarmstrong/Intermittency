module

public import AnomalousScaling.Prelim.CountGeo.Variables
import AnomalousScaling.Prelim.CountGeo.ShellBounds

/-! # The column of the shells above a block

The variable `b_j` of Step 5d of Section 11 (`sections/12-order.tex:182`), on the cube `x + □_l`
with `l = l_j`, and its bound by `Π_{l_j}^{1/2}` (`12-order.tex:201`).
-/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency.OrderBlock

variable {d : ℕ}

/-- `b = √γ ∑_{k > l} 3^{-(1-γ)(k-l)} ζ_{l,k}`, a sum over `k = l + n + 1`. -/
@[expose] noncomputable def outerColumn (γ : ℝ) (ω : ℤ → ShellField d) (x : Vec d) (l : ℤ) :
    ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt γ) * ∑' n : ℕ,
    ENNReal.ofReal ((3 : ℝ) ^ (-((1 - γ) * ((n : ℝ) + 1)))) * countZeta γ ∅ ω x l (l + n + 1)

/-- If `Π_l < ∞`, the sizes `ζ_{l,k}` are finite and satisfy the Cauchy–Schwarz inequality
against the weights of `Π_l`. -/
theorem countZeta_cauchySchwarz (s : ℝ) {γ : ℝ} (hγ : 0 < γ) (ω : ℤ → ShellField d) (x : Vec d)
    (l : ℤ) (htop : countPsiS s γ ∅ ω x l ≠ ∞) :
    (∀ k, countZeta γ ∅ ω x l k ≠ ∞) ∧
      ∀ (F : Finset ℤ) (c : ℤ → ℝ) (B : ℝ), 0 ≤ B →
        ∑ k ∈ F, c k ^ 2 * (3 : ℝ) ^ (2 * s * |(l : ℝ) - k|) ≤ B ^ 2 →
        Real.sqrt γ * ∑ k ∈ F, c k * (countZeta γ ∅ ω x l k).toReal ≤
          B * Real.sqrt (9 * (countPsiS s γ ∅ ω x l).toReal) := by
  obtain ⟨ζ, hζ, hshell, hCS⟩ := exists_countZeta_real_s s hγ ∅ ω x l htop
  have hle (k : ℤ) : countZeta γ ∅ ω x l k ≤ ENNReal.ofReal (3 * ζ k) := by
    refine iSup₂_le fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
    obtain ⟨h₀, h₁, h₂⟩ := hshell k y hy
    have e₀ : (3 : ℝ) ^ (-(γ * k)) * (3 : ℝ) ^ (γ * k) = 1 := by
      rw [← Real.rpow_add three_pos, neg_add_cancel, Real.rpow_zero]
    have e₁ : (3 : ℝ) ^ k * (3 : ℝ) ^ (γ * k - k) = (3 : ℝ) ^ (γ * k) := by
      rw [← Real.rpow_intCast, ← Real.rpow_add three_pos]
      congr 1
      ring
    have e₂ : (3 : ℝ) ^ (2 * k) * (3 : ℝ) ^ (γ * k - 2 * k) = (3 : ℝ) ^ (γ * k) := by
      rw [← Real.rpow_intCast, ← Real.rpow_add three_pos]
      congr 1
      push_cast
      ring
    have t₁ := mul_le_mul_of_nonneg_left h₁ (zpow_nonneg (zero_le_three (α := ℝ)) k)
    have t₂ := mul_le_mul_of_nonneg_left h₂ (zpow_nonneg (zero_le_three (α := ℝ)) (2 * k))
    rw [← mul_assoc, e₁] at t₁
    rw [← mul_assoc, e₂] at t₂
    calc countShellSize γ k (ω k) y
        ≤ (3 : ℝ) ^ (-(γ * k)) * (3 * ((3 : ℝ) ^ (γ * k) * ζ k)) :=
          mul_le_mul_of_nonneg_left (by linarith only [h₀, t₁, t₂])
            (Real.rpow_nonneg zero_le_three _)
      _ = 3 * ζ k * ((3 : ℝ) ^ (-(γ * k)) * (3 : ℝ) ^ (γ * k)) := by ring
      _ = 3 * ζ k := by rw [e₀, mul_one]
  refine ⟨fun k ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle k), fun F c B hB hc ↦ ?_⟩
  have h := hCS F (fun k ↦ |c k|) B hB (by simpa only [sq_abs] using hc)
  have hsq : Real.sqrt (9 * (countPsiS s γ ∅ ω x l).toReal) =
      3 * Real.sqrt (countPsiS s γ ∅ ω x l).toReal := by
    rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_three]
  have hsum : ∑ k ∈ F, c k * (countZeta γ ∅ ω x l k).toReal ≤ 3 * ∑ k ∈ F, |c k| * ζ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk := ENNReal.toReal_le_of_le_ofReal (mul_nonneg zero_le_three (hζ k)) (hle k)
    calc c k * (countZeta γ ∅ ω x l k).toReal
        ≤ |c k| * (countZeta γ ∅ ω x l k).toReal :=
          mul_le_mul_of_nonneg_right (le_abs_self _) ENNReal.toReal_nonneg
      _ ≤ |c k| * (3 * ζ k) := mul_le_mul_of_nonneg_left hk (abs_nonneg _)
      _ = 3 * (|c k| * ζ k) := by ring
  have h' := mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg γ)
  rw [hsq]
  linarith only [h, h']

/-- A sum over the scales `l < k ≤ l + N`. -/
theorem sum_shift {A : Type*} [AddCommMonoid A] (f : ℤ → A) (l : ℤ) (N : ℕ) :
    ∑ k ∈ Finset.Ioc l (l + N), f k = ∑ n ∈ Finset.range N, f (l + n + 1) := by
  refine (Finset.sum_nbij' (fun n : ℕ ↦ l + n + 1) (fun k ↦ (k - l - 1).toNat) ?_ ?_ ?_ ?_ ?_).symm
  · intro n hn
    have := Finset.mem_range.1 hn
    exact Finset.mem_Ioc.2 ⟨by omega, by omega⟩
  · intro k hk
    have := Finset.mem_Ioc.1 hk
    exact Finset.mem_range.2 (by omega)
  · intro n _
    omega
  · intro k hk
    have := Finset.mem_Ioc.1 hk
    omega
  · intro n _
    rfl

/-- **`12-order.tex:201`**: `b ≤ C Π_l^{1/2}`, here with `C = 6`. -/
theorem outerColumn_le {s γ : ℝ} (hγ : 0 < γ) (hs : s ≤ 1 / 4) (hγs : γ ≤ 1 / 4)
    (ω : ℤ → ShellField d) (x : Vec d) (l : ℤ) (htop : countPsiS s γ ∅ ω x l ≠ ∞) :
    outerColumn γ ω x l ≤ ENNReal.ofReal (6 * Real.sqrt (countPsiS s γ ∅ ω x l).toReal) := by
  obtain ⟨hfin, hCS⟩ := countZeta_cauchySchwarz s hγ ω x l htop
  rw [outerColumn, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
  let c : ℤ → ℝ := fun k ↦ (3 : ℝ) ^ (-((1 - γ) * ((k : ℝ) - l)))
  have hc (k : ℤ) : 0 ≤ c k := Real.rpow_nonneg zero_le_three _
  have hterm (n : ℕ) : ENNReal.ofReal (Real.sqrt γ) *
      (ENNReal.ofReal ((3 : ℝ) ^ (-((1 - γ) * ((n : ℝ) + 1)))) * countZeta γ ∅ ω x l (l + n + 1)) =
      ENNReal.ofReal (Real.sqrt γ *
        (c (l + n + 1) * (countZeta γ ∅ ω x l (l + n + 1)).toReal)) := by
    have e : (3 : ℝ) ^ (-((1 - γ) * ((n : ℝ) + 1))) = c (l + n + 1) := by
      dsimp only [c]
      congr 3
      push_cast
      ring
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul (hc _),
      ENNReal.ofReal_toReal (hfin _), e]
  simp only [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (hc _) ENNReal.toReal_nonneg), ← Finset.mul_sum,
    ← sum_shift (fun k ↦ c k * (countZeta γ ∅ ω x l k).toReal)]
  refine ENNReal.ofReal_le_ofReal ((hCS _ c 2 zero_le_two ?_).trans_eq ?_)
  · refine (sum_le_of_geometric (k₀ := l + 1) (A := 1) (fun k hk ↦ ?_) zero_le_one
      (Real.rpow_nonneg zero_le_three (-(1 / 2)))
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)) fun k hk ↦ ?_).trans ?_
    · have := Finset.mem_Ioc.1 hk
      omega
    · have hk' : l + 1 ≤ k := by
        have := Finset.mem_Ioc.1 hk
        omega
      have hcast : (((k - (l + 1)).toNat : ℕ) : ℝ) = (k : ℝ) - l - 1 := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hk')]
        push_cast
        ring
      have hkl : (0 : ℝ) ≤ (k : ℝ) - l - 1 := hcast ▸ Nat.cast_nonneg _
      dsimp only [c]
      rw [sq_three_rpow, ← Real.rpow_add three_pos]
      refine (three_rpow_le_geometric (b := 0) ?_).trans_eq (by rw [Real.rpow_zero])
      rw [hcast, abs_of_nonpos (by linarith only [hkl])]
      have h₁ := mul_nonneg (show 0 ≤ 1 - γ - s by linarith only [hs, hγs])
        (show 0 ≤ (k : ℝ) - l by linarith only [hkl])
      nlinarith only [h₁, hkl, hs, hγs, mul_nonneg
        (show 0 ≤ 1 / 2 - γ - s by linarith only [hs, hγs]) hkl]
    · rw [one_mul]
      exact inv_one_sub_three_rpow_le.trans (by norm_num)
  · rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq zero_le_three]
    ring

/-- The finite sums in `b`. -/
theorem sum_le_outerColumn {γ : ℝ} (ω : ℤ → ShellField d) (x : Vec d) (l m : ℤ)
    (hfin : ∀ k, countZeta γ ∅ ω x l k ≠ ∞) (htop : outerColumn γ ω x l ≠ ∞) :
    Real.sqrt γ * ∑ k ∈ Finset.Ioc l m, (3 : ℝ) ^ (-((1 - γ) * ((k : ℝ) - l))) *
      (countZeta γ ∅ ω x l k).toReal ≤ (outerColumn γ ω x l).toReal := by
  have hsub : Finset.Ioc l m ⊆ Finset.Ioc l (l + (m - l).toNat) :=
    Finset.Ioc_subset_Ioc_right (by omega)
  have hnn (k : ℤ) : 0 ≤ (3 : ℝ) ^ (-((1 - γ) * ((k : ℝ) - l))) *
      (countZeta γ ∅ ω x l k).toReal :=
    mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun k _ _ ↦ hnn k) (Real.sqrt_nonneg γ)).trans ?_
  rw [sum_shift]
  refine (ENNReal.ofReal_le_iff_le_toReal htop).1 ?_
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hnn _,
    outerColumn]
  refine mul_le_mul_right (le_trans (Finset.sum_le_sum fun n _ ↦ le_of_eq ?_)
    (ENNReal.sum_le_tsum (Finset.range (m - l).toNat))) _
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_three _), ENNReal.ofReal_toReal (hfin _)]
  congr 5
  push_cast
  ring

end QuenchedIntermittency.OrderBlock
