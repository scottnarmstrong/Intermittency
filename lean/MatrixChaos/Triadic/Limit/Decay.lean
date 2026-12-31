module

public import MatrixChaos.Triadic.Mart.Correlation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # Spatial bound for the triadic correlation product -/

public section

open MeasureTheory ProbabilityTheory

namespace MatrixChaos.Triadic

private theorem abs_prod_range_le_geom_exp {v : ℕ → ℝ} {B q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (hB : 0 ≤ B) (hv : ∀ k, |v k - 1| ≤ B * q ^ k) (n : ℕ) :
    |∏ k ∈ Finset.range n, v k| ≤ Real.exp (B / (1 - q)) := by
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ k ∈ Finset.range n, Real.exp (B * q ^ k) := by
      apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro k _
      calc
        |v k| = |(v k - 1) + 1| := by rw [sub_add_cancel]
        _ ≤ |v k - 1| + 1 := by simpa only [abs_one] using abs_add_le (v k - 1) 1
        _ ≤ B * q ^ k + 1 := add_le_add (hv k) le_rfl
        _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (B * q ^ k)
    _ = Real.exp (B * ∑ k ∈ Finset.range n, q ^ k) := by
      rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ _ := by
      rw [div_eq_mul_inv, ← tsum_geometric_of_lt_one hq hq₁]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((summable_geometric_of_lt_one hq hq₁).sum_le_tsum _ (fun k _ => pow_nonneg hq k)) hB)

private theorem exists_triadic_cutoff {r : ℝ} (hr : 0 < r) :
    ∃ m : ℕ, 1 ≤ (3 : ℝ) ^ m * r ∧ (3 : ℝ) ^ m ≤ 3 * (min r 1)⁻¹ := by
  have hex : ∃ m : ℕ, 1 ≤ (3 : ℝ) ^ m * r := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt r⁻¹ (show (1 : ℝ) < 3 by norm_num)
    exact ⟨m, (inv_le_iff_one_le_mul₀ hr).mp hm.le⟩
  let m := Nat.find hex
  refine ⟨m, Nat.find_spec hex, ?_⟩
  have hmin : 0 < min r 1 := lt_min hr zero_lt_one
  rw [mul_comm 3 (min r 1)⁻¹]
  apply (le_inv_mul_iff₀ hmin).mpr
  rw [mul_comm (min r 1) ((3 : ℝ) ^ m)]
  cases hm : m with
  | zero =>
    rw [pow_zero, one_mul]
    exact (min_le_right _ _).trans (by norm_num)
  | succ k =>
    have hk : (3 : ℝ) ^ k * r < 1 := lt_of_not_ge (Nat.find_min hex (show k < m by omega))
    rw [pow_succ, mul_assoc, mul_comm 3 (min r 1), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (min_le_left r 1) (by positivity)).trans hk.le)
      (by norm_num)).trans_eq (one_mul 3)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}

/-- The finite correlation product is bounded uniformly in the depth by the spatial power law. -/
theorem abs_triadic_correlation_prod_le [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hX : IsTriadicNoise P X σS2 σΩ2 k₀) (hXm : Measurable (fun ω => X 0 ω 0))
    (hk : SatisfiesK1 k₀) (hm : mBeta P X β ≠ 0) :
    0 ≤ alphaDisc P X β ∧
      ∃ C ≥ 0, ∀ n (z : EuclideanSpace ℝ (Fin d)), z ≠ 0 →
        |∏ k ∈ Finset.range n, triadicTau (P := P) (X := X) β (k₀ ((3 : ℝ) ^ k • z) / k₀ 0)| ≤
          C * (min ‖z‖ 1) ^ (-alphaDisc P X β) := by
  let a := alphaDisc P X β
  let t := triadicTau (P := P) (X := X) β
  have ht : 1 ≤ t 1 := by
    have h := abs_triadicTau_le_one hd hX hXm hm (ρ := 0) (by norm_num)
    rw [triadicTau_zero hd hX hm, abs_one] at h
    exact h
  have hlog : Real.logb 3 (t 1) = a := by
    dsimp only [t]
    rw [triadicTau_one]
    rfl
  have ha : 0 ≤ a := hlog ▸ Real.logb_nonneg (by norm_num) ht
  have hpow : (3 : ℝ) ^ a = t 1 := by
    rw [← hlog, Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le ht)]
  have hkpos := hk.2.2.2.1
  obtain ⟨η, α, C₀, C₁, -, hα, -, hC₁, -, hdec⟩ := hk.2.2.2.2
  obtain ⟨L, hL, hLip⟩ := abs_triadicTau_sub_one_le hd hX hXm hm
  let B := L * (C₁ / k₀ 0)
  let q := (3 : ℝ) ^ (-α)
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hα)
  have hB : 0 ≤ B := mul_nonneg hL (div_nonneg hC₁.le hkpos.le)
  refine ⟨ha, Real.exp (B / (1 - q)) * (3 : ℝ) ^ a, by positivity, ?_⟩
  intro n z hz
  obtain ⟨m, hm₁, hm₂⟩ := exists_triadic_cutoff (norm_pos_iff.mpr hz)
  let ρ (k : ℕ) := k₀ ((3 : ℝ) ^ k • z) / k₀ 0
  have hρ k : |ρ k| ≤ 1 := by
    rw [show |ρ k| = |k₀ ((3 : ℝ) ^ k • z)| / k₀ 0 by dsimp only [ρ]; rw [abs_div, abs_of_pos hkpos]]
    exact (div_le_one₀ hkpos).mpr (abs_kernel_le_at_zero hk.2.2.1 _)
  have hhead (p : ℕ) (hp : p ≤ m) : |∏ k ∈ Finset.range p, t (ρ k)| ≤
      (t 1) ^ m := by
    rw [Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun k _ =>
      abs_triadicTau_le_one hd hX hXm hm (hρ k))).trans ?_
    rw [Finset.prod_const, Finset.card_range]
    exact pow_le_pow_right₀ ht hp
  have hspace : (t 1) ^ m ≤ (3 : ℝ) ^ a * (min ‖z‖ 1) ^ (-a) := by
    rw [← hpow, ← Real.rpow_mul_natCast (by norm_num), mul_comm a (m : ℝ),
      Real.rpow_natCast_mul (by norm_num), Real.rpow_neg_eq_inv_rpow,
      ← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hm₂ ha
  have htail (p : ℕ) : |∏ k ∈ Finset.range p, t (ρ (m + k))| ≤ Real.exp (B / (1 - q)) := by
    apply abs_prod_range_le_geom_exp hq hq₁ hB _ p
    intro k
    have hscale : (3 : ℝ) ^ k ≤ 1 + ‖(3 : ℝ) ^ (m + k) • z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), pow_add, mul_comm ((3 : ℝ) ^ m), mul_assoc]
      exact (le_mul_of_one_le_right (by positivity) hm₁).trans (le_add_of_nonneg_left zero_le_one)
    calc
      _ ≤ L * |ρ (m + k)| := hLip _ (hρ _)
      _ ≤ L * (C₁ * (1 + ‖(3 : ℝ) ^ (m + k) • z‖) ^ (-α) / k₀ 0) := by
        dsimp only [ρ]; rw [abs_div, abs_of_pos hkpos]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hdec _) hkpos.le) hL
      _ ≤ L * (C₁ * ((3 : ℝ) ^ k) ^ (-α) / k₀ 0) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) hscale (neg_nonpos.mpr hα.le)) hC₁.le) hkpos.le) hL
      _ = _ := by
        rw [← Real.rpow_natCast_mul (by norm_num), mul_comm (k : ℝ), Real.rpow_mul_natCast (by norm_num)]
        simp only [B, q, div_eq_mul_inv]
        ring
  change |∏ k ∈ Finset.range n, t (ρ k)| ≤ _
  rw [show n = min n m + (n - m) by omega, Finset.prod_range_add, abs_mul]
  have htail' : |∏ k ∈ Finset.range (n - m), t (ρ (min n m + k))| ≤
      Real.exp (B / (1 - q)) := by
    by_cases h : n ≤ m
    · simp only [Nat.sub_eq_zero_of_le h, Finset.range_zero, Finset.prod_empty, abs_one]
      exact Real.one_le_exp (div_nonneg hB (sub_nonneg.mpr hq₁.le))
    · rw [min_eq_right (by omega)]
      exact htail _
  calc
    _ ≤ ((t 1) ^ m) * Real.exp (B / (1 - q)) :=
      mul_le_mul (hhead _ (min_le_right _ _)) htail' (abs_nonneg _) (by positivity)
    _ ≤ ((3 : ℝ) ^ a * (min ‖z‖ 1) ^ (-a)) * Real.exp (B / (1 - q)) :=
      mul_le_mul_of_nonneg_right hspace (Real.exp_nonneg _)
    _ = _ := by ring

end MatrixChaos.Triadic
