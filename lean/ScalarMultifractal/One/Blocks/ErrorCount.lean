module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import ScalarMultifractal.One.Blocks.Scales
public import ScalarMultifractal.One.Blocks.Tests
import ScalarMultifractal.ExceptionalLeaves.ErrorCount

/-! # The count of the error tests along a chain (Section 14.1, Steps 2c and 6b)

Source: `sections/14b-one.tex:66-85` and `:166-184`. Along a chain of `N` blocks more than `N / A` cells fail the
test (iii) with probability at most `C e^{-K N}`, for `γ` small. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.One.Blocks

variable {d : ℕ}

theorem blockScale_eq_sub (b g j : ℕ) :
    blockScale b g j = blockScale b g 0 - (j : ℤ) * ((b + g + 3 : ℕ) : ℤ) := by
  simp only [blockScale, blockTop]
  push_cast
  ring

theorem blockScale_injective (b g : ℕ) : Function.Injective (blockScale b g) := fun i j h ↦ by
  rw [blockScale_eq_sub b g i, blockScale_eq_sub b g j, sub_right_inj] at h
  have := mul_right_cancel₀ (by positivity : ((b + g + 3 : ℕ) : ℤ) ≠ 0) h
  exact_mod_cast this

open Classical in
/-- **The cells which fail the error tests.** -/
theorem exists_errorTest_count (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar ε₂ : ℝ} (hcstar : 0 < cstar)
    (hε₂ : 0 < ε₂) (b g : ℕ) {A : ℕ} (hA : 0 < A) {K : ℝ} (hK : 1 ≤ K) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar →
      IsRotationInvariant M → γ ≤ γ₀ → ∀ (x : Vec d) (N : ℕ),
      M.P.toMeasure {ω | N < A * {j ∈ Finset.range N | ¬ ErrorTest M ε₂ b
        (blockScale b g j) (latticePt (blockScale b g j) (cellOf (blockScale b g j) x)) ω}.card} ≤
        ENNReal.ofReal (2 * (b + 2) * Real.exp (-(K * N))) := by
  obtain ⟨C, γ₀, hC, hγ₀, H⟩ := ExceptionalLeaves.exists_errorCount_tail d hd hcstar hε₂
  have hC0 : 0 < C := one_pos.trans_le hC
  have hK0 : 0 < K := one_pos.trans_le hK
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  set Δ : ℕ := b + g + 3 with hΔ
  set ϑ : ℝ := 1 / (A * (b + 2) * Δ) with hϑ
  have hΔ1 : (1 : ℝ) ≤ Δ := by exact_mod_cast (by omega : 1 ≤ Δ)
  have hϑ0 : 0 < ϑ := by positivity
  have hϑ1 : ϑ ≤ 1 := by
    rw [hϑ, div_le_one (by positivity)]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA1
      (by linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)])) hΔ1
  refine ⟨min γ₀ (ϑ / (C * K)), lt_min hγ₀ (by positivity), fun γ M hM hR hγ x N ↦ ?_⟩
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hKγ : K * (C * γ) ≤ ϑ := by
    have := (le_div_iff₀ (by positivity)).1 (hγ.trans (min_le_right _ _))
    linarith
  have hCγ : C * γ ≤ ϑ := (le_mul_of_one_le_left (by positivity) hK).trans hKγ
  obtain rfl | hN := Nat.eq_zero_or_pos N
  · simp
  have hscale (j : ℕ) (hj : j < N) : blockScale b g (N - 1) ≤ blockScale b g j ∧
      blockScale b g j ≤ blockScale b g 0 := by
    rw [blockScale_eq_sub b g (N - 1), blockScale_eq_sub b g j]
    have h1 : (j : ℤ) ≤ ((N - 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : j ≤ N - 1)
    have h2 := mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg (b + g + 3))
    have h3 : 0 ≤ (j : ℤ) * ((b + g + 3 : ℕ) : ℤ) := by positivity
    constructor <;> linarith
  set s := blockScale b g (N - 1) + 2 with hs
  set e := blockScale b g 0 + 2 + b with he
  have hse : s ≤ e := by have := (hscale (N - 1) (by omega)).2; omega
  have hlen : (e : ℝ) - s + 1 = ((N : ℝ) - 1) * Δ + b + 1 := by
    have h1 : e - s + 1 = ((N - 1 : ℕ) : ℤ) * Δ + b + 1 := by
      rw [he, hs, blockScale_eq_sub b g (N - 1)]; ring
    have h2 : (e : ℝ) - s + 1 = ((N - 1 : ℕ) : ℝ) * Δ + b + 1 := by exact_mod_cast h1
    rw [h2, Nat.cast_sub hN, Nat.cast_one]
  have h := H γ M hM hR (hγ.trans (min_le_left _ _)) b x s e hse ϑ ⟨hCγ, hϑ1⟩
  refine (measure_mono fun ω hω ↦ ?_).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
  · have hcard : {j ∈ Finset.range N | ¬ ErrorTest M ε₂ b
        (blockScale b g j) (latticePt (blockScale b g j) (cellOf (blockScale b g j) x)) ω}.card ≤
        ((Finset.Icc (s - 2) (e - 2 - b)).filter fun l : ℤ ↦ ∃ r ∈ Finset.Icc (l + 2) (l + 2 + b),
            ∃ m'' ≥ r, ε₂ < cubeError M m'' (latticePt l (cellOf l x)) r (1 / 32) ω).card := by
      refine Finset.card_le_card_of_injOn (blockScale b g) (fun j hj ↦ ?_)
        (blockScale_injective b g).injOn
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
      have h1 := hscale j hj.1
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have h2 := hj.2
      rw [ErrorTest, not_and_or] at h2
      obtain h2 | h2 := h2
      · push Not at h2
        obtain ⟨r, hr, h2⟩ := h2
        have h0 : blockScale b g 0 = -2 - ((b + 2 + g : ℕ) : ℤ) := by simp [blockScale, blockTop]
        refine ⟨r, Finset.mem_Icc.1 hr, 0, ?_, h2⟩
        have := (Finset.mem_Icc.1 hr).2
        push_cast at h0
        omega
      · exact ⟨_, ⟨le_rfl, by omega⟩, _, le_rfl, not_le.1 h2⟩
    change (b + 2) * (ϑ * ((e : ℝ) - s + 1)) < _
    have h0 : N < A * _ := hω
    have h1 : (N : ℝ) < ((A * _ : ℕ) : ℝ) := Nat.cast_lt.2 (h0.trans_le (Nat.mul_le_mul_left A hcard))
    rw [Nat.cast_mul A] at h1
    have h2 : (b + 2) * (ϑ * ((e : ℝ) - s + 1)) ≤ N / A := by
      have h3 : (e : ℝ) - s + 1 ≤ N * Δ := by
        have : (b : ℝ) + 1 ≤ Δ := by exact_mod_cast (by omega : b + 1 ≤ Δ)
        rw [hlen]
        linarith
      calc _ ≤ (b + 2) * (ϑ * (N * Δ)) := by gcongr
        _ = N / A := by rw [hϑ]; field_simp
    refine h2.trans_lt (lt_of_lt_of_eq ((div_lt_iff₀' (by positivity)).2 h1) ?_)
    congr!
  · have h1 : K * N ≤ ϑ * ((e : ℝ) - s + 1) / (C * γ) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 : (N : ℝ) ≤ (e : ℝ) - s + 1 := by
        have h3 : (1 : ℝ) ≤ N := by exact_mod_cast hN
        rw [hlen]
        nlinarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
      calc K * N * (C * γ) = K * (C * γ) * N := by ring
        _ ≤ _ := mul_le_mul hKγ h2 (Nat.cast_nonneg _) hϑ0.le
    rw [neg_div]
    calc _ ≤ ((b : ℝ) + 2) * (2 * Real.exp (-(K * N))) := by gcongr
      _ = _ := by ring

end ScalarMultifractal.One.Blocks
