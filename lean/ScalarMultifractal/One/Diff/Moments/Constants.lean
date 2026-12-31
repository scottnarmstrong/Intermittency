module

public import AnomalousScaling.Weighted.Defs.ShellSums
public import IntermittentField.Exponents.Projections.Tail
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import IntermittentField.Exponents.Maximal.Geometry

/-! # The constants and the scales of differentiability at one (Section 14.2, Steps 0-1)

Source: `sections/14b-one.tex:231-263, 266`. The depths `d₀` and `d₁`, the smallness of `γ H`, the number
`K_h`, the top scale `i_top(r)` with the event `G_top(r, M)`, and the inclusion `U_0 ⊆ D`. -/

public section

open Homogenization AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace ScalarMultifractal.One.Diff.Moments

/-- `d₀ = ⌈log₃(10√d)⌉ + 3`. -/
@[expose] noncomputable def separationDepth (d : ℕ) : ℕ := ⌈Real.logb 3 (10 * Real.sqrt d)⌉₊ + 3

/-- `3^{d₀} ≥ 270 √d`. -/
theorem le_three_pow_separationDepth (d : ℕ) [NeZero d] :
    270 * Real.sqrt d ≤ (3 : ℝ) ^ separationDepth d := by
  have hd : 0 < 10 * Real.sqrt d := by
    have : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
    positivity
  have h : 10 * Real.sqrt d ≤ (3 : ℝ) ^ ⌈Real.logb 3 (10 * Real.sqrt d)⌉₊ := by
    rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow (by norm_num) hd]
    exact Nat.le_ceil _
  rw [separationDepth, pow_add]
  linarith only [h]

/-- There is a depth `d₁ ≥ d₀ + 2` which satisfies the condition on `j_d`; the source takes
`d₁ = max {j_d, d₀} + 2`. -/
theorem exists_annulusDepth (d : ℕ) : ∃ d₁ : ℕ, separationDepth d + 2 ≤ d₁ ∧
    8 * (rhoC d + 3) * (Real.sqrt d + 1) ≤ (3 : ℝ) ^ d₁ := by
  obtain ⟨jd, -, h⟩ := exmax_exists_jd d
  exact ⟨max jd (separationDepth d) + 2, by omega,
    h.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩

/-- (e.dif0.gH): `γ H log 3 ≤ 1/20` for `γ` below a threshold which depends on `H`. -/
theorem exists_mul_log_three_le (H : ℕ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, γ ≤ γ₀ → γ * H * Real.log 3 ≤ 1 / 20 := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨1 / (20 * (H + 1) * Real.log 3), by positivity, fun γ hγ ↦ ?_⟩
  calc γ * H * Real.log 3 ≤ 1 / (20 * (H + 1) * Real.log 3) * H * Real.log 3 := by gcongr
    _ = H / (H + 1) / 20 := by field_simp
    _ ≤ 1 / 20 := by
      gcongr
      exact (div_le_one (by positivity)).2 (by linarith)

/-- `3^{γ M H} ≤ e^{M/20}`, from (e.dif0.gH). -/
theorem three_rpow_mul_le_exp {γ : ℝ} {H : ℕ} (h : γ * H * Real.log 3 ≤ 1 / 20) (M : ℕ) :
    (3 : ℝ) ^ (γ * (M * H : ℕ)) ≤ Real.exp (M / 20) := by
  rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) M)]

/-- `K_h = (c₄ M / (20 c₂))^{1/2}`, with `c₄ = 1/2`. -/
@[expose] noncomputable def shellThreshold (c₂ : ℝ) (M : ℕ) : ℝ := Real.sqrt (M / (40 * c₂))

/-- `e^{c₂ x²} ≤ e^{M/40}` for `0 ≤ x ≤ K_h`. -/
theorem exp_mul_sq_le_of_le_shellThreshold {c₂ x : ℝ} (hc₂ : 0 < c₂) (hx : 0 ≤ x) {M : ℕ}
    (h : x ≤ shellThreshold c₂ M) : Real.exp (c₂ * x ^ 2) ≤ Real.exp (M / 40) := by
  have h2 := pow_le_pow_left₀ hx h 2
  rw [shellThreshold, Real.sq_sqrt (by positivity)] at h2
  refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left h2 hc₂.le).trans_eq ?_)
  field_simp

/-- `M' = M - 3 ⌊M/10⌋ ≥ 7M/10`. -/
theorem seven_mul_le_ten_mul_sub (M : ℕ) : 7 * M ≤ 10 * (M - 3 * (M / 10)) := by omega

/-- `i_top(r)`, the integer in `(-3 - C₀, -3]` congruent to `d₁ - r` modulo `C₀`. -/
@[expose] def topScale (d₁ C₀ r : ℕ) : ℤ := -3 - ((r : ℤ) - d₁ - 3) % C₀

/-- The integer `i_top(r)` is characterized by its range and its residue. -/
theorem eq_topScale_iff {d₁ C₀ r : ℕ} (hC₀ : 0 < C₀) (i : ℤ) : i = topScale d₁ C₀ r ↔
    -3 - (C₀ : ℤ) < i ∧ i ≤ -3 ∧ i ≡ d₁ - r [ZMOD C₀] := by
  have hC : (0 : ℤ) < C₀ := by exact_mod_cast hC₀
  have key : i ≡ d₁ - r [ZMOD C₀] ↔ (-3 - i) % (C₀ : ℤ) = ((r : ℤ) - d₁ - 3) % C₀ := by
    rw [Int.modEq_iff_dvd]
    change _ ↔ (-3 - i) ≡ (r - d₁ - 3) [ZMOD C₀]
    rw [Int.modEq_iff_dvd, ← dvd_neg]
    ring_nf
  constructor
  · rintro rfl
    have h1 := Int.emod_nonneg ((r : ℤ) - d₁ - 3) hC.ne'
    have h2 := Int.emod_lt_of_pos ((r : ℤ) - d₁ - 3) hC
    refine ⟨by unfold topScale; omega, by unfold topScale; omega, key.2 ?_⟩
    rw [topScale, sub_sub_cancel, Int.emod_emod]
  · rintro ⟨h1, h2, h3⟩
    have h4 := key.1 h3
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at h4
    rw [topScale, ← h4, sub_sub_cancel]

variable {d : ℕ}

/-- `H̃_top(r) = ∑_{i_top - d₁ < k ≤ 0} 3^{-(1-γ)(k - i_top + d₁)} ζ_k(D)`. -/
@[expose] noncomputable def topShellSum (γ : ℝ) (d₁ C₀ r : ℕ) (ω : ℤ → ShellField d) : ℝ :=
  exprojShellPsi γ (cube 0 0) (topScale d₁ C₀ r - d₁) 0 ω

/-- The event `G_top(r, M) = {H̃_top(r) ≤ K_h}`. -/
@[expose] def topEvent (γ c₂ : ℝ) (d₁ C₀ r M : ℕ) : Set (ℤ → ShellField d) :=
  {ω | topShellSum γ d₁ C₀ r ω ≤ shellThreshold c₂ M}

/-- `U_0 = z_U + □_{L + d₁ + 4} ⊆ D` if `z_U ∈ ½D` and `L ≤ -d₁ - 5`. -/
theorem cube_subset_unit_of_half {c : Vec d} (hc : ‖c‖ ≤ 1 / 4) {L : ℤ} {d₁ : ℕ}
    (hL : L ≤ -(d₁ : ℤ) - 5) : cube c (L + 2 + d₁ + 2) ⊆ cube 0 0 := by
  intro x hx
  rw [mem_cube_iff_norm_sub_lt] at hx ⊢
  have h3 : (3 : ℝ) ^ (L + 2 + d₁ + 2) ≤ (3 : ℝ) ^ (-1 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h := norm_add_le (x - c) c
  rw [sub_add_cancel] at h
  rw [sub_zero, zpow_zero]
  norm_num at h3
  linarith

end ScalarMultifractal.One.Diff.Moments
