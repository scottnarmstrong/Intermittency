module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Choice of the cell scales and good-cell tolerance -/

public section

namespace SpontaneousStochasticity.LocalBlock

private theorem localBlock_chooseExponent {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (kmin : ℤ) : ∃ k : ℤ, kmin ≤ k ∧ (3 : ℝ) ^ (-a * (k : ℝ)) ≤ t := by
  let L := -(Real.log t / Real.log 3) / a
  let k := max kmin ⌈L⌉
  refine ⟨k, le_max_left _ _, ?_⟩
  have hk : L ≤ (k : ℝ) :=
    (Int.le_ceil L).trans (Int.cast_le.mpr (le_max_right _ _))
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  apply (Real.rpow_le_iff_le_log (by norm_num) ht).2
  apply (le_div_iff₀ hlog).mp
  have h := mul_le_mul_of_nonneg_right hk ha.le
  dsimp only [L] at h
  rw [div_mul_cancel₀ _ ha.ne'] at h
  linarith only [h]

/-- First choose the child scale, then the parent multiplicity. The two
errors from the mean and the centered matrix average together use at most
one sixteenth of the bottom fourth moment, as in line 557. -/
theorem localBlock_chooseMatrixErrors (d : ℕ) (hd : 0 < d)
    (α A B : ℝ) (hα : 0 < α) (hA : 0 < A) (hB : 0 < B) (kmin : ℤ) :
    ∃ k : ℤ, kmin ≤ k ∧ ∃ k1 : ℤ, 3 ≤ k1 ∧
      A * (3 : ℝ) ^ (-α * (k : ℝ)) +
        (B * (3 : ℝ) ^ ((d : ℝ) * (k : ℝ))) *
            (3 : ℝ) ^ (-(d : ℝ) / 2 * ((k1 : ℝ) - 3)) ≤ 1 / 16 := by
  obtain ⟨k, hk, hmean⟩ := localBlock_chooseExponent hα
    (div_pos (by norm_num : (0 : ℝ) < 1 / 32) hA) kmin
  let L := B * (3 : ℝ) ^ ((d : ℝ) * (k : ℝ))
  have hL : 0 < L := by dsimp [L]; positivity
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  obtain ⟨l, hl, hdev⟩ := localBlock_chooseExponent (a := (d : ℝ) / 2) (by positivity)
    (div_pos (by norm_num : (0 : ℝ) < 1 / 32) hL) 0
  refine ⟨k, hk, l + 3, by omega, ?_⟩
  have hmean' : A * (3 : ℝ) ^ (-α * (k : ℝ)) ≤ 1 / 32 := by
    rw [mul_comm]
    exact (le_div_iff₀ hA).mp hmean
  have hdev' : L * (3 : ℝ) ^ (-(d : ℝ) / 2 * (l : ℝ)) ≤ 1 / 32 := by
    rw [mul_comm, neg_div]
    exact (le_div_iff₀ hL).mp hdev
  have he : (((l + 3 : ℤ) : ℝ) - 3) = (l : ℝ) := by push_cast; ring
  rw [he]
  change A * (3 : ℝ) ^ (-α * (k : ℝ)) + L * _ ≤ _
  linarith only [hmean', hdev']

/-- Next choose the buffer scale and the tolerance. The good-cell errors
carry the full volume factor from the affine comparison. -/
theorem localBlock_chooseGoodErrors (d : ℕ) (k k1 : ℤ) (A B D : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hD : 0 < D) :
    ∃ k2 : ℤ, 3 ≤ k2 ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ e : ℝ, 0 ≤ e → e ≤ δ →
        let G := (A * (3 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ))) *
          ((3 : ℝ) ^ (-k2) +
              (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((k1 + k2 : ℤ) : ℝ)) * (δ + e) + δ)
        D * (B * G + G ^ 2) ≤ 1 / 16 := by
  let L := A * (3 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ))
  let t := min 1 ((1 / 16 : ℝ) / (D * (B + 1)))
  have ht : 0 < t := by dsimp [t]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨k2, hk2, hs⟩ := localBlock_chooseExponent one_pos
    (div_pos (half_pos ht) hL) 3
  let q := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((k1 + k2 : ℤ) : ℝ))
  let δ := min 1 ((t / 2) / (L * (2 * q + 1)))
  have hq : 0 < q := by dsimp [q]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨k2, hk2, δ, hδ, min_le_left _ _, ?_⟩
  intro e he heδ G
  have hsmall : L * (3 : ℝ) ^ (-k2) ≤ t / 2 := by
    rw [mul_comm, ← Real.rpow_intCast, Int.cast_neg]
    apply (le_div_iff₀ hL).mp
    simpa only [neg_mul, one_mul] using hs
  have hδB : δ * (L * (2 * q + 1)) ≤ t / 2 :=
    (le_div_iff₀ (by positivity : 0 < L * (2 * q + 1))).mp (min_le_right _ _)
  have hG₀ : 0 ≤ G := by
    change 0 ≤ L * (_ + q * (δ + e) + δ)
    positivity
  have hG : G ≤ t := by
    change L * (_ + q * (δ + e) + δ) ≤ _
    have hb := mul_le_mul_of_nonneg_left heδ (mul_pos hL hq).le
    linarith only [hsmall, hδB, hb]
  have hG₁ : G ≤ 1 := hG.trans (min_le_left _ _)
  have hsq : G ^ 2 ≤ G := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hG₁ hG₀
  have hlast : t * (D * (B + 1)) ≤ 1 / 16 :=
    (le_div_iff₀ (by positivity : 0 < D * (B + 1))).mp (min_le_right _ _)
  calc
    _ ≤ D * (B * G + G) := mul_le_mul_of_nonneg_left (add_le_add_right hsq _) hD.le
    _ = D * (B + 1) * G := by ring
    _ ≤ D * (B + 1) * t := mul_le_mul_of_nonneg_left hG (by positivity)
    _ ≤ _ := by rwa [mul_comm]

end SpontaneousStochasticity.LocalBlock
