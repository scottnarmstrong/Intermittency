module

public import AnomalousScaling.TwoLevel.Defs.Admissible
public import AnomalousScaling.Frozen.Defs.admissibleRange
import Mathlib.Tactic.Linarith

/-!
# Degree and moment parameters for the remainder

The factors from part (a) are used at smaller degree and larger moment
parameter. Monotonicity then supplies the Hölder orders through eight times
the largest order in part (b).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

/-- Enlarging the cap threshold allows the window, descent and part (a)
estimates to run at `N / 8` and `D / 8`. -/
theorem exists_twoRem_reduced_parameters {κ s₀ : ℝ} (hs₀ : 0 < s₀) (E : ℝ) :
    ∃ B : ℝ, ∀ (Estar : ℝ) (N D : ℕ), B ≤ Estar →
      Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
      2 ^ 12 * N ≤ D →
      16 ≤ N ∧
      E + max 1 (20 * Real.log 3 / κ) < ((N / 8 : ℕ) : ℝ) * s₀ * Real.log 3 ∧
      max (E * κ / Real.log 3 + 20) (E / Real.log 3 + 2) < ((N / 8 : ℕ) : ℝ) / 4 ∧
      2 ^ 12 * (N / 8) ≤ D / 8 := by
  let S := s₀ * Real.log 3
  have hS : 0 < S := mul_pos hs₀ (Real.log_pos (by norm_num))
  let A := max 1 (20 * Real.log 3 / κ)
  let K := max ((E + A) / S)
    (4 * max (E * κ / Real.log 3 + 20) (E / Real.log 3 + 2))
  refine ⟨16 * (max K 0 + 1) * S, fun Estar N D hE hN hD ↦ ?_⟩
  have hb : (0 : ℝ) ≤ A := zero_le_one.trans (le_max_left _ _)
  have hn : 16 * (max K 0 + 1) < (N : ℝ) := by
    refine lt_of_mul_lt_mul_right ?_ hS.le
    rw [← mul_assoc (N : ℝ)]
    linarith only [hE, hN, hb]
  have h16 : 16 ≤ N := by
    exact_mod_cast (show (16 : ℝ) ≤ N by linarith only [hn, le_max_right K 0])
  have hdiv : (N : ℝ) ≤ 8 * ((N / 8 : ℕ) : ℝ) + 7 := by
    exact_mod_cast (show N ≤ 8 * (N / 8) + 7 by omega)
  have hk : K < ((N / 8 : ℕ) : ℝ) := by
    linarith only [hn, hdiv, le_max_left K 0, le_max_right K 0]
  have h1 := (le_max_left _ _ : (E + A) / S ≤ K).trans_lt hk
  have h2 := (le_max_right _ _ :
    4 * max (E * κ / Real.log 3 + 20) (E / Real.log 3 + 2) ≤ K).trans_lt hk
  rw [div_lt_iff₀ hS, ← mul_assoc] at h1
  refine ⟨h16, h1, (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2 ?_, by omega⟩
  simpa only [mul_comm] using h2

/-- The order eight times the largest order in part (b) lies in the interval
from part (a) when its moment parameter is `1024 * p`. -/
theorem twoRem_reduced_orders {N D : ℕ} (hN : 16 ≤ N) {p : ℝ} (hp : 0 ≤ p) :
    let q := 8 * (2 ^ 14 * (N : ℝ) * (16 * ((D : ℝ) + 3))) * p
    16 * (((D / 8 : ℕ) : ℝ) + 3) * (1024 * p) ≤ q ∧
      q ≤ 2 ^ 14 * ((N / 8 : ℕ) : ℝ) * (16 * (((D / 8 : ℕ) : ℝ) + 3)) * (1024 * p) := by
  intro q
  have hD₁ : ((D / 8 : ℕ) : ℝ) ≤ D := by exact_mod_cast Nat.div_le_self D 8
  have hD₂ : (D : ℝ) + 3 ≤ 8 * (((D / 8 : ℕ) : ℝ) + 3) := by
    have h : (D : ℝ) ≤ 8 * ((D / 8 : ℕ) : ℝ) + 7 := by
      exact_mod_cast (show D ≤ 8 * (D / 8) + 7 by omega)
    linarith only [h]
  have hN₁ : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₂ : (N : ℝ) ≤ 16 * ((N / 8 : ℕ) : ℝ) := by
    exact_mod_cast (show N ≤ 16 * (N / 8) by omega)
  change _ ≤ 8 * (2 ^ 14 * (N : ℝ) * (16 * ((D : ℝ) + 3))) * p ∧
    8 * (2 ^ 14 * (N : ℝ) * (16 * ((D : ℝ) + 3))) * p ≤ _
  constructor
  · have H := mul_le_mul hN₁ (add_le_add hD₁ (le_refl (3 : ℝ))) (by positivity)
        (Nat.cast_nonneg (α := ℝ) N)
    calc
      _ = (1024 * (16 * (((D / 8 : ℕ) : ℝ) + 3))) * p := by ring
      _ ≤ (1024 * ((N : ℝ) * ((D : ℝ) + 3))) * p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H (by norm_num)) hp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hp
        nlinarith only [show 0 ≤ (N : ℝ) * ((D : ℝ) + 3) by positivity]
  · have H := mul_le_mul hN₂ hD₂ (by positivity) (by positivity)
    calc
      _ = (2097152 * ((N : ℝ) * ((D : ℝ) + 3))) * p := by ring
      _ ≤ (2097152 * ((16 * ((N / 8 : ℕ) : ℝ)) * (8 * (((D / 8 : ℕ) : ℝ) + 3)))) * p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H (by norm_num)) hp
      _ = _ := by ring

/-- The smaller range constant permits increasing the moment parameter. -/
theorem twoRem_scaled_range {κ c γ₀ γ p : ℝ} (h : (γ, p) ∈ admissibleRange κ c γ₀) :
    (γ, 1024 * p) ∈ admissibleRange κ (1024 * c) γ₀ := by
  refine ⟨h.1, h.2.1, by linarith only [h.2.2.1], ?_⟩
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h.2.2.2 (by norm_num : (0 : ℝ) ≤ 1024)

/-- The change of moment parameter increases the radius-zero profile at
the base radius for small `γ`. -/
theorem exists_twoRem_base_profile_le {κ cstar : ℝ} (hκ : 2 / 3 < κ) (hcstar : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
      ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ →
      ∀ {cT Ct p : ℝ}, cT ∈ Set.Ioc 0 1 → 0 ≤ Ct → 2 ≤ p →
      let rs := rStar cT cstar γ h
      radiusProfile Ct p γ rs 0 ≤ radiusProfile Ct (1024 * p) γ rs 0 := by
  obtain ⟨γ₀, hγ₀, H⟩ := tProfile_rStar_le hκ hcstar
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ hγ hγle h hh cT Ct p hcT hCt hp rs
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hsqrt : Real.sqrt (1024 * p * γ) = 32 * Real.sqrt (p * γ) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1024)]
    rw [show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hexp : 1 ≤ Real.exp (rs ^ 2 / (1024 * p)) := Real.one_le_exp_iff.2 (by positivity)
  simp only [radiusProfile, pow_zero, one_mul]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 2 * Ct * Real.sqrt (p * γ) := H γ hγ hγle h hh cT hcT.1.le hcT.2 Ct p hCt hp
    _ ≤ Ct * Real.sqrt (1024 * p * γ) := by
      rw [hsqrt]
      have h := mul_nonneg hCt (Real.sqrt_nonneg (p * γ))
      nlinarith only [h]
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hexp

/-- The norms of admissible expansions only use radius zero. A larger
moment parameter can be used to bound those norms uniformly at smaller orders. -/
theorem twoRem_admissible_at_scaled_order {d : ℕ} [NeZero d] {M : ABKModel d}
    {CX δcnt ε₀ s₀ rs Ct p : ℝ} {D a h : ℕ} {T : Finset ℤ} {V : Window d} {cV : ℤ}
    {Y : (ℤ → ShellField d) → ℝ≥0∞} {B B' : ℝ≥0∞ → ℝ≥0∞} {r : ℝ≥0∞}
    (hprof : radiusProfile Ct p M.gamma rs 0 ≤ radiusProfile Ct (1024 * p) M.gamma rs 0)
    (HY : IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct (1024 * p) D a Y B)
    (hB : ∀ q, B' q = ⊤ ∨ q ≤ r ∧ B r ≤ B' q) :
    IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D a Y B' := by
  obtain ⟨hm, ι, hι, E, hE, hPow, hn⟩ := HY
  let : Countable ι := hι
  refine ⟨hm, ι, hι, E, hE, hPow, fun q ↦ ?_⟩
  rcases hB q with htop | ⟨hq, hle⟩
  · exact htop ▸ le_top
  · refine (le_trans ?_ (E.norm_mono CX _ hq)).trans ((hn r).trans hle)
    unfold Expansion.norm
    refine ENNReal.tsum_le_tsum fun i ↦ mul_le_mul' ?_ le_rfl
    unfold PureIndex.profile
    apply mul_le_mul' le_rfl
    generalize hl : (E.index i).factors = l
    have hz : ∀ x ∈ l, x.2 = 0 := hl ▸ (hE i).2.2
    clear hl
    induction l with
    | nil => exact le_rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons, hz x List.mem_cons_self]
      exact mul_le_mul' hprof (ih fun y hy ↦ hz y (List.mem_cons_of_mem _ hy))

end AnomalousScaling.TwoLevel
