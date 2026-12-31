module

public import IntermittentField.Inviscid.Bridge.Modulus
import AnomalousScaling.Prelim.Measurability.Cutoff
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The level-zero stream `𝐤_0` is a Hölder multiplier of every order below `γ` (Lemma 7.3)

`sections/07-inviscid.tex:187-190`: `𝐤_0` is locally Hölder with exponents below `γ`
(`(e.inv.modulus)`, here `ivbridge_cutoff_modulus`), so a smooth compactly supported cutoff times
`𝐤_0` is a bounded globally Hölder matrix field. This is the input of the multiplier bound
`SS (10.35)` (`SpontaneousStochasticity.Endpoint.exists_hasSobolevNormLE_multiplier`).
-/

public section

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Homogenization Homogenization.Book.Ch02

namespace IntermittentField

variable {d : ℕ}

private theorem ivbal_vecNorm_le (x y : Vec d) : vecNorm y ≤ vecNorm x + vecNorm (y - x) := by
  calc vecNorm y = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) + WithLp.toLp 2 (y - x)‖ := by
        simp [vecNorm]
    _ ≤ _ := norm_add_le _ _

private theorem ivbal_vecNorm_sub_comm (x y : Vec d) : vecNorm (x - y) = vecNorm (y - x) := by
  rw [vecNorm, vecNorm, ← norm_neg, ← WithLp.toLp_neg, neg_sub]

/-- `r^γ √(1 + |log r|) ≤ (1 + 1/(γ-β)) r^β` for `0 < r ≤ 1` and `0 < β < γ`. -/
private theorem ivbal_log_modulus_le {γ β r : ℝ} (hβγ : β < γ) (hr : 0 < r)
    (hr1 : r ≤ 1) :
    r ^ γ * Real.sqrt (1 + |Real.log r|) ≤ (1 + 1 / (γ - β)) * r ^ β := by
  have hε : 0 < γ - β := sub_pos.2 hβγ
  have hlog : |Real.log r| ≤ (1 / r) ^ (γ - β) / (γ - β) := by
    rw [abs_of_nonpos (Real.log_nonpos hr.le hr1), ← Real.log_inv, ← one_div]
    exact Real.log_le_rpow_div (by positivity) hε
  have h1 : 1 ≤ (1 / r) ^ (γ - β) :=
    Real.one_le_rpow (one_le_one_div hr hr1) hε.le
  have hsq : Real.sqrt (1 + |Real.log r|) ≤ 1 + |Real.log r| := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [abs_nonneg (Real.log r)]
  have hpow : r ^ γ * (1 / r) ^ (γ - β) = r ^ β := by
    rw [one_div, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
    congr 1; ring
  have hrγ : r ^ γ ≤ r ^ β := Real.rpow_le_rpow_of_exponent_ge hr hr1 hβγ.le
  calc r ^ γ * Real.sqrt (1 + |Real.log r|) ≤ r ^ γ * (1 + (1 / r) ^ (γ - β) / (γ - β)) :=
        mul_le_mul_of_nonneg_left (hsq.trans (by linarith only [hlog])) (by positivity)
    _ = r ^ γ + (r ^ γ * (1 / r) ^ (γ - β)) / (γ - β) := by ring
    _ ≤ r ^ β + r ^ β / (γ - β) := by rw [hpow]; gcongr
    _ = _ := by ring

/-- **`𝐤_0` times a cutoff is a bounded Hölder multiplier** (07:187-190): for `ω` in the regularity
event, `0 < β < γ` and `η ∈ C¹_c`, every entry of `η 𝐤_0` is bounded by `L` and `β`-Hölder with
constant `L` (Euclidean distance). -/
theorem ivbal_cutoff_multiplier (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32)
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbridge_regEvent M) {β : ℝ} (hβ : 0 < β)
    (hβγ : β < M.gamma) {η : Vec d → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ x i j, ‖η x * coeffField 0 0 ω x i j‖ ≤ L) ∧
      ∀ x y i j, ‖η y * coeffField 0 0 ω y i j - η x * coeffField 0 0 ω x i j‖ ≤
        L * vecNorm (y - x) ^ β := by
  have hvn : Continuous (vecNorm (d := d)) := (PiLp.continuous_toLp 2 _).norm
  have hk := continuous_coeffField (d := d) 0 0 ω
  have hkij (i j : Fin d) : Continuous fun x ↦ coeffField 0 0 ω x i j := hk.matrix_elem i j
  obtain ⟨B, hB⟩ := hηc.exists_bound_of_continuous hη.continuous
  obtain ⟨Lη, hLη⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hηc hη one_ne_zero
  obtain ⟨R₀, hR₀⟩ := (hηc.isCompact.image hvn).isBounded.subset_closedBall 0
  set R := max R₀ 0 + 2 with hR
  have hR1 : 1 ≤ R := by have := le_max_right R₀ 0; linarith
  have hsupp (x : Vec d) (hx : η x ≠ 0) : vecNorm x ≤ R := by
    have := hR₀ (Set.mem_image_of_mem _ (subset_tsupport η (Function.mem_support.2 hx)))
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg
      (vecNorm_nonneg _)] at this
    linarith [le_max_left R₀ 0]
  have hcpt : IsCompact {x : Vec d | vecNorm x ≤ R + 1} := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le hvn continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : Vec d)) (r := R + 1)).subset fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (ShellField.norm_vec_le_vecNorm x).trans hx
  obtain ⟨Kb, hKb⟩ := hcpt.exists_bound_of_continuousOn (f := fun x ↦
    ∑ i : Fin d, ∑ j : Fin d, |coeffField 0 0 ω x i j|)
    (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (hkij i j).abs).continuousOn
  have hentry {x : Vec d} (hx : vecNorm x ≤ R + 1) (i j : Fin d) : |coeffField 0 0 ω x i j| ≤ Kb := by
    have h1 := hKb x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
    exact le_trans (le_trans (Finset.single_le_sum (f := fun j ↦ |coeffField 0 0 ω x i j|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j))
      (Finset.single_le_sum (f := fun i ↦ ∑ j : Fin d, |coeffField 0 0 ω x i j|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))) h1
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hK0 : 0 ≤ Kb := (norm_nonneg _).trans (hKb 0 (by
    have : vecNorm (0 : Vec d) = 0 := by simp [vecNorm]
    show vecNorm (0 : Vec d) ≤ R + 1
    linarith))
  obtain ⟨C, hC, hmod⟩ := ivbridge_cutoff_modulus M hγ hω (R + 1) (by linarith)
  set c : ℝ := 1 + 1 / (M.gamma - β) with hc
  have hc0 : 0 ≤ c := by
    have : 0 < M.gamma - β := sub_pos.2 hβγ
    rw [hc]; positivity
  have hβ1 : β ≤ 1 := by linarith [hγ.2]
  set L : ℝ := 2 * B * Kb + B * C * c + (Lη : ℝ) * Kb with hL
  have hLη0 : 0 ≤ (Lη : ℝ) := Lη.coe_nonneg
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hAb (x : Vec d) (i j : Fin d) : ‖η x * coeffField 0 0 ω x i j‖ ≤ B * Kb := by
    by_cases hx : η x = 0
    · simp [hx]; positivity
    · rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (hB x) (hentry ((hsupp x hx).trans (by linarith)) i j) (abs_nonneg _) hB0
  have hBK : B * Kb ≤ L := by
    have h1 := mul_nonneg hB0 hK0
    have h2 := mul_nonneg (mul_nonneg hB0 hC) hc0
    have h3 := mul_nonneg hLη0 hK0
    rw [hL]; linarith
  refine ⟨L, hL0, fun x i j ↦ (hAb x i j).trans hBK, fun x y i j ↦ ?_⟩
  set r := vecNorm (y - x) with hr
  have hr0 : 0 ≤ r := vecNorm_nonneg _
  by_cases h1 : 1 < r
  · have : 1 ≤ r ^ β := Real.one_le_rpow h1.le hβ.le
    calc _ ≤ ‖η y * coeffField 0 0 ω y i j‖ + ‖η x * coeffField 0 0 ω x i j‖ := norm_sub_le _ _
      _ ≤ 2 * B * Kb := by linarith [hAb x i j, hAb y i j]
      _ ≤ (2 * B * Kb) * r ^ β := le_mul_of_one_le_right (by positivity) this
      _ ≤ _ := mul_le_mul_of_nonneg_right (by have := mul_nonneg hLη0 hK0
                                              have := mul_nonneg (mul_nonneg hB0 hC) hc0
                                              rw [hL]; linarith) (by positivity)
  rw [not_lt] at h1
  by_cases hxy : η y = 0 ∧ η x = 0
  · simp [hxy.1, hxy.2]; positivity
  have hnear : vecNorm x ≤ R + 1 ∧ vecNorm y ≤ R + 1 := by
    have tri : vecNorm y ≤ vecNorm x + r := ivbal_vecNorm_le x y
    have tri' : vecNorm x ≤ vecNorm y + r := by
      have := ivbal_vecNorm_le y x
      rwa [ivbal_vecNorm_sub_comm] at this
    rcases not_and_or.1 hxy with h | h
    · have := hsupp y h; constructor <;> linarith
    · have := hsupp x h; constructor <;> linarith
  rcases hr0.eq_or_lt with h0 | hpos
  · have : y = x := by
      have h' : (WithLp.toLp 2 (y - x) : EuclideanSpace ℝ (Fin d)) = 0 := by
        rw [← norm_eq_zero]; exact h0.symm
      simpa [sub_eq_zero] using h'
    subst this; simp only [sub_self, norm_zero]; positivity
  have hm := hmod 0 y x (by linarith [hnear.2]) (by linarith [hnear.1]) hpos h1
  have hent : |coeffField 0 0 ω y i j - coeffField 0 0 ω x i j| ≤
      C * r ^ M.gamma * Real.sqrt (1 + |Real.log r|) :=
    (abs_entry_le_matrixOperatorNorm _ i j).trans hm
  have hlog := ivbal_log_modulus_le hβγ hpos h1
  have hη1 : |η y - η x| ≤ Lη * r := by
    have := hLη.dist_le_mul y x
    rw [Real.dist_eq] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hLη0)
    rw [dist_eq_norm]
    exact (ShellField.norm_vec_le_vecNorm _)
  have hrβ : r ≤ r ^ β := by
    calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
      _ ≤ r ^ β := Real.rpow_le_rpow_of_exponent_ge hpos h1 hβ1
  have hky := hentry (hnear.1) i j
  have hrb : 0 ≤ r ^ β := by positivity
  calc ‖η y * coeffField 0 0 ω y i j - η x * coeffField 0 0 ω x i j‖
      = |η y * (coeffField 0 0 ω y i j - coeffField 0 0 ω x i j) +
          (η y - η x) * coeffField 0 0 ω x i j| := by rw [Real.norm_eq_abs]; congr 1; ring
    _ ≤ |η y| * |coeffField 0 0 ω y i j - coeffField 0 0 ω x i j| +
          |η y - η x| * |coeffField 0 0 ω x i j| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ B * (C * (c * r ^ β)) + (Lη * r) * Kb := by
        refine add_le_add (mul_le_mul (hB y |>.trans' (by rw [Real.norm_eq_abs])) ?_
          (abs_nonneg _) hB0) (mul_le_mul hη1 hky (abs_nonneg _) (by positivity))
        calc _ ≤ C * r ^ M.gamma * Real.sqrt (1 + |Real.log r|) := hent
          _ = C * (r ^ M.gamma * Real.sqrt (1 + |Real.log r|)) := by ring
          _ ≤ C * (c * r ^ β) := mul_le_mul_of_nonneg_left hlog hC
    _ ≤ L * r ^ β := by
        rw [hL]; nlinarith [mul_nonneg hB0 hC, mul_nonneg hLη0 hK0, mul_nonneg (mul_nonneg hB0 hC) hc0,
          mul_le_mul_of_nonneg_right hrβ (mul_nonneg hLη0 hK0), mul_nonneg hB0 hK0]

end IntermittentField
