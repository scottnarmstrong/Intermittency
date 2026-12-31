module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Interval
import AnomalousScaling.Prelim.CountGeo.ShellBounds

/-!
# Summing the errors across a gap between active shells

The two decaying terms in Step 1(iii) run in opposite directions. The weight
(3^{-\theta(r-a)}) preserves the decay from the lower endpoint and contributes
its endpoint value to the decay from the upper endpoint
(`08-separation.tex:91–94`).
-/

public section

open AnomalousScaling

namespace QuenchedIntermittency.Separation

private theorem qigrowA_sum_decay {I : Finset ℤ} {a : ℤ} {c t : ℝ} (ht : 0 < t)
    (ha : ∀ r ∈ I, a ≤ r) :
    ∑ r ∈ I, (3 : ℝ) ^ (c - t * ((r : ℝ) - a)) ≤
      (3 : ℝ) ^ c * (1 - (3 : ℝ) ^ (-t))⁻¹ := by
  refine sum_le_of_geometric ha (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ht)) ?_
  intro r hr
  have hcast : ((r - a).toNat : ℝ) = (r : ℝ) - a := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (ha r hr))
  rw [← Real.rpow_mul_natCast (by norm_num), hcast, ← Real.rpow_add three_pos, sub_eq_add_neg, neg_mul]

/-- The gap sum in Step 1(iii), with the geometric constants displayed. The
first term accounts for the uniform background error. The second and third
terms sum the decays from the preceding and the next active shells. -/
theorem qigrowA_gap_sum {a b i k : ℤ} {A B C θ : ℝ}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1 / 4) (hB : 0 ≤ B) (hC : 0 ≤ C) (hA : 0 ≤ A)
    {e : ℤ → ℝ}
    (he : ∀ r ∈ Finset.Icc a b, e r ≤
      A + B * (3 : ℝ) ^ (-(1 / 64 : ℝ) * ((r : ℝ) - i)) +
        C * (3 : ℝ) ^ (-((k : ℝ) - r) / 2)) :
    ∑ r ∈ Finset.Icc a b, (3 : ℝ) ^ (-θ * ((r : ℝ) - a)) * e r ≤
      A * ((Finset.Icc a b).card : ℝ) +
        B * (3 : ℝ) ^ (-(1 / 64 : ℝ) * ((a : ℝ) - i)) * (1 - (3 : ℝ) ^ (-(1 / 64 : ℝ)))⁻¹ +
        C * (3 : ℝ) ^ (-((k : ℝ) - b) / 2 - θ * ((b : ℝ) - a)) *
          (1 - (3 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ := by
  classical
  let I := Finset.Icc a b
  let f (r : ℤ) := (3 : ℝ) ^ (-(1 / 64 : ℝ) * ((r : ℝ) - i))
  let g (r : ℤ) := (3 : ℝ) ^ (-((k : ℝ) - b) / 2 - θ * ((b : ℝ) - a) -
    (1 / 4 : ℝ) * ((b : ℝ) - r))
  have hnear : ∑ r ∈ I, f r ≤
      (3 : ℝ) ^ (-(1 / 64 : ℝ) * ((a : ℝ) - i)) * (1 - (3 : ℝ) ^ (-(1 / 64 : ℝ)))⁻¹ := by
    refine le_trans (Finset.sum_le_sum fun r _ ↦ ?_) (qigrowA_sum_decay
      (a := a) (c := -(1 / 64 : ℝ) * ((a : ℝ) - i)) (t := 1 / 64) (by norm_num)
      fun r hr ↦ (Finset.mem_Icc.mp hr).1)
    dsimp only [f]
    rw [show -(1 / 64 : ℝ) * ((r : ℝ) - i) =
      -(1 / 64 : ℝ) * ((a : ℝ) - i) - (1 / 64 : ℝ) * ((r : ℝ) - a) by ring]
  have hfar : ∑ r ∈ I, g r ≤
      (3 : ℝ) ^ (-((k : ℝ) - b) / 2 - θ * ((b : ℝ) - a)) *
        (1 - (3 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ := by
    let G (q : ℤ) := (3 : ℝ) ^ (-((k : ℝ) - b) / 2 - θ * ((b : ℝ) - a) -
      (1 / 4 : ℝ) * ((q : ℝ) - (-b : ℤ)))
    have hinj : Set.InjOn (fun r : ℤ ↦ -r) I := fun _ _ _ _ h ↦ neg_injective h
    calc
      ∑ r ∈ I, g r = ∑ r ∈ I, G (-r) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [g, G, Int.cast_neg]
        congr 1
        ring
      _ = ∑ q ∈ I.image (fun r : ℤ ↦ -r), G q := (Finset.sum_image hinj).symm
      _ ≤ _ := qigrowA_sum_decay (t := 1 / 4) (by norm_num) (by
        intro q hq
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
        exact neg_le_neg (Finset.mem_Icc.mp hr).2)
  calc
    _ ≤ ∑ r ∈ I, (A + B * f r + C * g r) := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      obtain ⟨har, hrb⟩ := Finset.mem_Icc.mp hr
      have har' : (a : ℝ) ≤ r := by exact_mod_cast har
      have hrb' : (r : ℝ) ≤ b := by exact_mod_cast hrb
      let w := (3 : ℝ) ^ (-θ * ((r : ℝ) - a))
      have hw₀ : 0 ≤ w := Real.rpow_nonneg (by norm_num) _
      have hw₁ : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) (sub_nonneg.mpr har'))
      have hg : w * (3 : ℝ) ^ (-((k : ℝ) - r) / 2) ≤ g r := by
        dsimp only [w, g]
        rw [← Real.rpow_add three_pos]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith only [mul_nonneg (sub_nonneg.mpr hθ') (sub_nonneg.mpr hrb')]
      refine (mul_le_mul_of_nonneg_left (he r hr) hw₀).trans ?_
      rw [mul_add, mul_add, mul_left_comm w B, mul_left_comm w C]
      exact add_le_add (add_le_add (mul_le_of_le_one_left hA hw₁)
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
          (Real.rpow_nonneg (by norm_num) _) hw₁) hB)) (mul_le_mul_of_nonneg_left hg hC)
    _ = A * (I.card : ℝ) + B * (∑ r ∈ I, f r) + C * (∑ r ∈ I, g r) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      ring
    _ ≤ _ := by
      rw [mul_assoc B, mul_assoc C]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hnear hB))
        (mul_le_mul_of_nonneg_left hfar hC)

end QuenchedIntermittency.Separation
