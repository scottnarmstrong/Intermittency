module

public import ScalarMultifractal.One.Diff.Core.Grid
public import ScalarMultifractal.One.Diff.Core.Ladder
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The constants of the core induction (Section 14.2, Step 6)

Source: `sections/14b-one.tex:511-530`. For large `M` the three bounds for the new super-block are at most one
eighth of the previous weighted trace: an exponential in `M` absorbs the powers of `K_e = M²` and
`K_h = (M/(40 c₂))^{1/2}`, the sum over the rungs is geometric, and the last rung `J` satisfies
`J ≥ N_s/(4 C₀)`. -/

public section

open Filter
open ScalarMultifractal.One.Diff.Moments

namespace ScalarMultifractal.One.Diff.Core

/-- `1 + K_e + K_h`, with `K_e = m²`. -/
@[expose] noncomputable def ladderSize (c₂ : ℝ) (m : ℕ) : ℝ := 1 + (m : ℝ) ^ 2 + shellThreshold c₂ m

theorem ladderSize_pos (c₂ : ℝ) (m : ℕ) : 0 < ladderSize c₂ m := by
  have : 0 ≤ shellThreshold c₂ m := Real.sqrt_nonneg _
  unfold ladderSize; positivity

/-- An exponential absorbs the powers of `1 + K_e + K_h`. -/
theorem eventually_mul_ladderSize_le {c₂ q ε : ℝ} (hc₂ : 0 < c₂) (hq : 0 < q) (hε : 0 < ε) (K : ℝ) (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, K * ladderSize c₂ m ^ k * Real.exp (-(q * m)) ≤ ε := by
  set D : ℝ := 3 + 1 / (40 * c₂)
  have hr : |Real.exp (-q)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]; exact (Real.exp_lt_exp.2 (by linarith : -q < 0)).trans_eq Real.exp_zero
  have h1 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (2 * k) hr).const_mul (|K| * D ^ k)
  rw [mul_zero] at h1
  filter_upwards [h1.eventually (ge_mem_nhds hε), eventually_ge_atTop 1] with m hm hm1
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hsize : ladderSize c₂ m ≤ D * (m : ℝ) ^ 2 := by
    have h2 : shellThreshold c₂ m ≤ 1 + m / (40 * c₂) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have : (0 : ℝ) ≤ m / (40 * c₂) := by positivity
      nlinarith
    have h3 : (m : ℝ) / (40 * c₂) ≤ 1 / (40 * c₂) * (m : ℝ) ^ 2 := by
      rw [div_eq_inv_mul, one_div]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h4 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1'
    simp only [ladderSize, D]
    linarith
  calc _ ≤ |K| * (D * (m : ℝ) ^ 2) ^ k * Real.exp (-(q * m)) := by
        have := (ladderSize_pos c₂ m).le
        gcongr
        exact le_abs_self K
    _ = |K| * D ^ k * ((m : ℝ) ^ (2 * k) * Real.exp (-q) ^ m) := by
        rw [← Real.exp_nat_mul, mul_pow, ← pow_mul]
        ring_nf
    _ ≤ ε := hm

/-- The sum over the rungs. -/
theorem sum_geometric_le {q : ℝ} (hq : 0 ≤ q) (hq2 : q ≤ 1 / 2) (J : ℕ) :
    ∑ j ∈ Finset.Ico 1 J, q ^ j ≤ 2 * q := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simpa using hq
  have h1 : ∀ n : ℕ, ∑ j ∈ Finset.range n, q ^ j ≤ 2 := fun n ↦ by
    refine (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ hq hq2 j).trans ?_
    exact (Summable.sum_le_tsum _ (fun _ _ ↦ by positivity) summable_geometric_two).trans_eq tsum_geometric_two
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [pow_add, pow_one, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (h1 _) hq).trans_eq (mul_comm _ _)

/-- **The last rung**: `i_J = i_top(r)`, and `J ≥ N_s / (4 C₀)`. -/
theorem exists_last_rung (G : BlockGrid) {d₁ : ℕ} (hdvd : d₁ + 4 ∣ G.M) (hM : 4 * (2 * d₁ + 7) ≤ G.M) {n : ℕ}
    (hn : 1 ≤ n) : ∃ J : ℕ, 1 ≤ J ∧ rung (G.top n) d₁ J = topScale d₁ (d₁ + 4) G.r ∧
      G.r + n * G.M * G.H ≤ 4 * (d₁ + 4) * J := by
  obtain ⟨h1, h2, h3⟩ := (eq_topScale_iff (d₁ := d₁) (C₀ := d₁ + 4) (r := G.r) (by lia) _).1 rfl
  obtain ⟨k, hk⟩ := hdvd
  obtain ⟨u, hu⟩ := (Int.modEq_iff_dvd.1 h3)
  have hMN : G.M ≤ n * G.M * G.H := by
    have h4 : 1 ≤ n * G.H := Nat.mul_pos hn (by simp [BlockGrid.H])
    calc _ = G.M * 1 := (mul_one _).symm
      _ ≤ G.M * (n * G.H) := Nat.mul_le_mul_left _ h4
      _ = _ := by ring
  have hkey : topScale d₁ (d₁ + 4) G.r = G.top n + d₁ + (d₁ + 4) * (n * k * G.H - u) := by
    have h5 : ((n * G.M * G.H : ℕ) : ℤ) = (d₁ + 4) * (n * k * G.H) := by rw [hk]; push_cast; ring
    push_cast at h5 hu
    rw [BlockGrid.top, h5]
    linarith
  set v : ℤ := n * k * G.H - u
  have hr : (0 : ℤ) ≤ G.r := by positivity
  have hv : (G.r : ℤ) + (n * G.M * G.H : ℕ) ≤ 4 * (d₁ + 4) * v := by
    have h6 : (d₁ + 4) * v = topScale d₁ (d₁ + 4) G.r + G.r + (n * G.M * G.H : ℕ) - d₁ := by
      rw [hkey, BlockGrid.top]; push_cast; ring
    push_cast at h1
    zify at hM hMN
    push_cast at h6 ⊢
    linarith
  have hv0 : 0 < v := by
    by_contra! h
    have h7 : 4 * ((d₁ : ℤ) + 4) * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    zify at hM hMN
    push_cast at hv
    linarith
  obtain ⟨J, hJ⟩ := Int.eq_ofNat_of_zero_le hv0.le
  refine ⟨J, by lia, ?_, ?_⟩
  · rw [hkey, rung, hJ]
  · rw [hJ] at hv
    exact_mod_cast hv

/-- The exponent of the last event. -/
theorem last_exponent_le {D lam c m J K n : ℝ} (hlam : 0 ≤ lam) (hJ : 0 ≤ J) (hK : K ≤ D * J)
    {e : ℝ} (he : 0 ≤ e) (hnK : n ≤ K) (hmK : m ≤ K) (hm : 2 * D * (e + lam + 1) ≤ c * m) :
    e * K + lam * n - c * m * J / 2 ≤ -m := by
  have h1 : D * J * (e + lam + 1) ≤ c * m * J / 2 := by nlinarith
  have h2 : K * (e + lam + 1) ≤ D * J * (e + lam + 1) := mul_le_mul_of_nonneg_right hK (by linarith)
  have h3 : lam * n ≤ lam * K := mul_le_mul_of_nonneg_left hnK hlam
  linarith

end ScalarMultifractal.One.Diff.Core
