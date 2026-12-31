module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The length of the blocks and the number of children (Lemma 9.9, Step 0)

Source: `sections/09-thin.tex:104`. With `β = e^{-(J+v₀/2)L}`, blocks of the length
`N = ⌊L/(γ log 3)⌋` and `⌊β 3^{dN}⌋` children give the dimension at least `d - γ(J + v₀)`, for `L` large
depending on `v₀` and `γ` small depending on `L`. -/

public section

namespace ScalarMultifractal.Thin.Trees

/-- **The arithmetic of the blocks.** -/
theorem exists_blocks {d : ℕ} (hd : 1 ≤ d) {J v L η R : ℝ} (hJ : 0 ≤ J) (hv : 0 < v) (hL : 0 < L)
    (hLv : 2 * (Real.log 2 + 1) ≤ v * L) (hη : 0 < η) (hR : 0 < R) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∃ N : ℕ, 1 ≤ N ∧ |γ * N * Real.log 3 - L| ≤ η ∧
      R * |γ * N * Real.log 3 - L| ≤ η ∧ 1 ≤ ⌊Real.exp (-((J + v / 2) * L)) * 3 ^ (d * N)⌋₊ ∧
      (d : ℝ) - γ * (J + v) ≤
        Real.log ⌊Real.exp (-((J + v / 2) * L)) * 3 ^ (d * N)⌋₊ / (N * Real.log 3) := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨min (min (L / (2 * Real.log 3)) (η / Real.log 3)) (min (η / (R * Real.log 3))
    (min (1 / ((J + v) * Real.log 3)) (1 / (2 * (J + v))))), by positivity, fun γ hγ hle ↦ ?_⟩
  have g₁ : γ * Real.log 3 ≤ L / 2 := by
    have := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith only [this]
  have g₂ : γ * Real.log 3 ≤ η :=
    (le_div_iff₀ h3).1 (hle.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have g₃ : R * (γ * Real.log 3) ≤ η := by
    have := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith only [this]
  have g₄ : (J + v) * (γ * Real.log 3) ≤ 1 := by
    have := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)] at this
    linarith only [this]
  have g₅ : γ * (2 * (J + v)) ≤ 1 := by
    have := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rwa [le_div_iff₀ (by positivity)] at this
  have hγ3 : 0 < γ * Real.log 3 := by positivity
  set N : ℕ := ⌊L / (γ * Real.log 3)⌋₊ with hN
  have hN1 : (N : ℝ) * (γ * Real.log 3) ≤ L :=
    (le_div_iff₀ hγ3).1 (Nat.floor_le (by positivity))
  have hN2 : L < (N + 1) * (γ * Real.log 3) := (div_lt_iff₀ hγ3).1 (Nat.lt_floor_add_one _)
  have hNpos : 1 ≤ N := (Nat.one_le_floor_iff _).2 ((one_le_div hγ3).2 (by linarith only [g₁, hL]))
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hNpos
  have habs : |γ * N * Real.log 3 - L| ≤ γ * Real.log 3 := by
    rw [abs_le]
    constructor <;> linarith only [hN1, hN2, hγ3]
  -- the number of children
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hNL : (J + v) * L ≤ N * Real.log 3 := by
    have h4 : L / 2 ≤ γ * (N * Real.log 3) := by linarith only [hN2, g₁]
    have h5 : γ * ((J + v) * L) ≤ γ * (N * Real.log 3) := by
      have := mul_le_mul_of_nonneg_right g₅ hL.le
      linarith only [this, h4]
    exact le_of_mul_le_mul_left h5 hγ
  set A : ℝ := Real.exp (-((J + v / 2) * L)) * 3 ^ (d * N) with hA
  have hAexp : A = Real.exp (d * (N * Real.log 3) - (J + v / 2) * L) := by
    rw [hA, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hA2 : 2 ≤ A := by
    rw [hAexp, ← Real.log_le_iff_le_exp (by norm_num)]
    have : 1 * (N * Real.log 3) ≤ d * (N * Real.log 3) := mul_le_mul_of_nonneg_right hdr (by positivity)
    linarith only [this, hNL, hLv, h2]
  have hfl : A / 2 ≤ ⌊A⌋₊ := by
    have := Nat.lt_floor_add_one A
    linarith only [this, hA2]
  refine ⟨N, hNpos, habs.trans g₂, (mul_le_mul_of_nonneg_left habs hR.le).trans g₃,
    (Nat.one_le_floor_iff _).2 (by linarith only [hA2]), ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have hlog : d * (N * Real.log 3) - (J + v / 2) * L - Real.log 2 ≤ Real.log ⌊A⌋₊ := by
    refine le_trans (le_of_eq ?_) (Real.log_le_log (by linarith only [hA2]) hfl)
    rw [Real.log_div (by linarith only [hA2]) (by norm_num), hAexp, Real.log_exp]
  refine le_trans ?_ hlog
  have h4 : (J + v) * L ≤ (J + v) * ((N + 1) * (γ * Real.log 3)) :=
    mul_le_mul_of_nonneg_left hN2.le (by positivity)
  linarith only [h4, g₄, hLv]

end ScalarMultifractal.Thin.Trees
