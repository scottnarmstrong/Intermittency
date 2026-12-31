module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ScalarMultifractal.Convex.Stieltjes.Parabola

/-! # Bounds on the curvature of a convex function near a parabola

Let `m` be convex on `[q₀, q₁]` with `|m(q) - a q(q - 1)| ≤ Cγ/h`, `a ≤ γ` and `h ≥ 1`. The mass of
`m''` on an interval `[r, s]` inside `J = (q₀, q₁)` is `2a(s - r)` up to `O(γ h^{-1/2})`, and `m` is
affine on no interval of length larger than a multiple of `h^{-1/2}`
(`sections/10-typical.tex:66-68`, Steps 3 and 4). -/

public section

open Set

namespace ScalarMultifractal.Curvature

variable {m : ℝ → ℝ} {q0 q1 a γ h C : ℝ}

/-- Step 3, with the explicit constant `C_I = 2 + 4C(1 + 1/δ_I)`, `δ_I = min(lo - q₀, q₁ - hi)`. -/
theorem abs_mass_sub_le (hm : ConvexOn ℝ (Icc q0 q1) m) (hγ : 0 < γ) (haγ : a ≤ γ)
    (hh : 1 ≤ h) (hC : 0 < C) (hnear : ∀ q ∈ Icc q0 q1, |m q - a * (q * (q - 1))| ≤ C * γ / h)
    {lo hi r s : ℝ} (hlo : q0 < lo) (hhi : hi < q1) (hr : lo ≤ r) (hrs : r ≤ s) (hs : s ≤ hi) :
    |derivWithin m (Ioi s) s - derivWithin m (Iio r) r - 2 * a * (s - r)| ≤
      (2 + 4 * C * (1 + (min (lo - q0) (q1 - hi))⁻¹)) * γ * h ^ (-(1 / 2 : ℝ)) := by
  set η := min (lo - q0) (q1 - hi)
  set t := h ^ (-(1 / 2 : ℝ))
  have hη : 0 < η := lt_min (sub_pos.2 hlo) (sub_pos.2 hhi)
  have h0 : 0 < h := one_pos.trans_le hh
  have ht : 0 < t := Real.rpow_pos_of_pos h0 _
  have ht1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hh (by norm_num)
  have htt : h⁻¹ = t * t := by
    rw [← Real.rpow_add h0, ← Real.rpow_neg_one]
    norm_num
  have hδ : 0 < min t η := lt_min ht hη
  have hδ1 : min t η ≤ lo - q0 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : min t η ≤ q1 - hi := (min_le_right _ _).trans (min_le_right _ _)
  have hδi : (min t η)⁻¹ ≤ t⁻¹ + η⁻¹ := by
    rcases min_choice t η with e | e <;> rw [e]
    · exact le_add_of_nonneg_right (inv_pos.2 hη).le
    · exact le_add_of_nonneg_left (inv_pos.2 ht).le
  have key := Convex.Stieltjes.abs_mass_sub_le_of_near_parabola (c := a) hm hδ (r := r) (s := s)
    (by rw [interior_Icc]; constructor <;> linarith) (by rw [interior_Icc]; constructor <;> linarith)
    (by constructor <;> linarith) (by constructor <;> linarith) (by constructor <;> linarith)
    (by constructor <;> linarith) hnear
  refine key.trans ?_
  have h1 : a * min t η ≤ γ * t := mul_le_mul haγ (min_le_left _ _) hδ.le hγ.le
  have h2 : 2 * (C * γ / h) / min t η ≤ 2 * (C * γ) * (t * (1 + η⁻¹)) := by
    rw [div_eq_mul_inv _ h, htt, div_eq_mul_inv _ (min t η)]
    have h3 : t * (min t η)⁻¹ ≤ 1 + η⁻¹ := by
      refine (mul_le_mul_of_nonneg_left hδi ht.le).trans ?_
      rw [mul_add, mul_inv_cancel₀ ht.ne']
      gcongr
      exact mul_le_of_le_one_left (inv_pos.2 hη).le ht1
    calc 2 * (C * γ * (t * t)) * (min t η)⁻¹ = 2 * (C * γ) * (t * (t * (min t η)⁻¹)) := by ring
      _ ≤ _ := by gcongr
  linarith

/-- Step 4: `m` is affine on no long interval; here `a = 2γ/(d + 2)`. -/
theorem length_le_of_affine {d : ℕ} (hγ : 0 < γ) (hh : 1 ≤ h) (hC : 0 < C)
    (hnear : ∀ q ∈ Icc q0 q1, |m q - 2 * γ / (d + 2) * (q * (q - 1))| ≤ C * γ / h)
    {r s : ℝ} (hr : q0 ≤ r) (hrs : r < s) (hs : s ≤ q1)
    (haff : ∃ α β : ℝ, ∀ q ∈ Icc r s, m q = α * q + β) :
    s - r ≤ (4 * (d + 2) * C + 1) * h ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨α, β, hαβ⟩ := haff
  have h0 : 0 < h := one_pos.trans_le hh
  have hsub : Icc r s ⊆ Icc q0 q1 := Icc_subset_Icc hr hs
  have b1 := hnear r (hsub ⟨le_rfl, hrs.le⟩)
  have b2 := hnear s (hsub ⟨hrs.le, le_rfl⟩)
  have b3 := hnear ((r + s) / 2) (hsub ⟨by linarith, by linarith⟩)
  rw [hαβ _ ⟨le_rfl, hrs.le⟩] at b1
  rw [hαβ _ ⟨hrs.le, le_rfl⟩] at b2
  rw [hαβ _ ⟨by linarith, by linarith⟩] at b3
  rw [abs_le] at b1 b2 b3
  have h1 : 2 * γ / (d + 2) * (s - r) ^ 2 ≤ 8 * (C * γ / h) := by linarith [b1.1, b2.1, b3.2]
  have h2 : (s - r) ^ 2 ≤ 4 * (d + 2) * C * h⁻¹ := by
    have e : 8 * (C * γ / h) = 2 * γ / (d + 2) * (4 * (d + 2) * C * h⁻¹) := by field_simp; ring
    exact le_of_mul_le_mul_left (h1.trans_eq e) (by positivity)
  have hK : 0 < 4 * ((d : ℝ) + 2) * C := by positivity
  refine le_of_sq_le_sq (h2.trans ?_) (by positivity)
  rw [mul_pow, ← Real.rpow_natCast (h ^ _), ← Real.rpow_mul h0.le, ← Real.rpow_neg_one]
  norm_num only
  gcongr
  nlinarith

end ScalarMultifractal.Curvature
