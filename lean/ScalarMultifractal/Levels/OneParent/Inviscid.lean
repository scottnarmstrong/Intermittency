module

public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The inviscid structure functions between two powers

Source: `sections/07-levels.tex:109` (proof of Proposition 7.5, Step 3). If `N⁻¹ log₃ 𝒮⁰_p(N) → ξ` and all values are
positive and finite, then `A⁻¹ 3^{(ξ-θ)N} ≤ 𝒮⁰_p(N) ≤ A 3^{(ξ+θ)N}` for every `N ≥ 2`, for all coordinate directions.
-/

public section

open Filter Topology Homogenization IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Levels.OneParent

/-- A sequence which is eventually at most `1` is bounded. -/
private theorem exists_bound {g : ℕ → ℝ} (h0 : ∀ k, 0 ≤ g k) (h : ∀ᶠ k in atTop, g k ≤ 1) : ∃ A : ℝ, 1 ≤ A ∧ ∀ k, g k ≤ A := by
  obtain ⟨k₀, hk⟩ := eventually_atTop.1 h
  have hs : 0 ≤ ∑ k ∈ Finset.range k₀, g k := Finset.sum_nonneg fun k _ ↦ h0 k
  refine ⟨1 + ∑ k ∈ Finset.range k₀, g k, by linarith, fun k ↦ ?_⟩
  rcases lt_or_ge k k₀ with h1 | h1
  · linarith [Finset.single_le_sum (f := g) (fun k _ ↦ h0 k) (Finset.mem_range.2 h1)]
  · linarith [hk k h1]

/-- A positive sequence with the exponential rate `ξ` lies between `A⁻¹ 3^{(ξ-θ)(k+2)}` and `A 3^{(ξ+θ)(k+2)}`. -/
private theorem exists_rate_bounds {s : ℕ → ℝ} (hs : ∀ k, 0 < s k) {ξ θ : ℝ} (hθ : 0 < θ)
    (h : Tendsto (fun k : ℕ ↦ Real.logb 3 (s k) / ((k : ℝ) + 2)) atTop (𝓝 ξ)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ k : ℕ, A⁻¹ * (3 : ℝ) ^ ((ξ - θ) * (k + 2)) ≤ s k ∧ s k ≤ A * (3 : ℝ) ^ ((ξ + θ) * (k + 2)) := by
  have h3 (t : ℝ) : 0 < (3 : ℝ) ^ t := by positivity
  have he := Metric.tendsto_nhds.1 h θ hθ
  have hk0 (k : ℕ) : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  obtain ⟨A₁, hA₁, h₁⟩ := exists_bound (g := fun k ↦ s k / (3 : ℝ) ^ ((ξ + θ) * (k + 2))) (fun k ↦ (div_pos (hs k) (h3 _)).le) (by
    filter_upwards [he] with k hk
    rw [Real.dist_eq, abs_lt] at hk
    rw [div_le_one (h3 _), ← Real.logb_le_iff_le_rpow (by norm_num) (hs k), ← div_le_iff₀ (hk0 k)]
    linarith [hk.2])
  obtain ⟨A₂, hA₂, h₂⟩ := exists_bound (g := fun k ↦ (3 : ℝ) ^ ((ξ - θ) * (k + 2)) / s k) (fun k ↦ (div_pos (h3 _) (hs k)).le) (by
    filter_upwards [he] with k hk
    rw [Real.dist_eq, abs_lt] at hk
    rw [div_le_one (hs k), ← Real.le_logb_iff_rpow_le (by norm_num) (hs k), ← le_div_iff₀ (hk0 k)]
    linarith [hk.1])
  refine ⟨A₁ * A₂, one_le_mul_of_one_le_of_one_le hA₁ hA₂, fun k ↦ ⟨?_, ?_⟩⟩
  · have h4 := (div_le_iff₀ (hs k)).1 (h₂ k)
    rw [inv_mul_le_iff₀ (by positivity)]
    exact h4.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by linarith) hA₁) (hs k).le)
  · have h4 := (div_le_iff₀ (h3 _)).1 (h₁ k)
    exact h4.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) hA₂) (h3 _).le)

variable {d : ℕ}

/-- **The inviscid structure functions between two powers.** -/
theorem exists_inviscid_bounds (M : ABKModel d) {p ξ θ : ℝ} (hθ : 0 < θ)
    (hpos : ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ (N : ℤ) (hN : 2 ≤ N),
      0 < inviscidStructureFn M e' p N hN ∧ inviscidStructureFn M e' p N hN < ⊤)
    (hlim : ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → Tendsto (fun k : ℕ ↦ Real.logb 3
      (inviscidStructureFn M e' p (k + 2) (by omega)).toReal / ((k : ℝ) + 2)) atTop (𝓝 ξ)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (a : Fin d) (N : ℤ) (hN : 2 ≤ N),
      ENNReal.ofReal (A⁻¹ * (3 : ℝ) ^ ((ξ - θ) * N)) ≤ inviscidStructureFn M (Pi.single a 1) p N hN ∧
        inviscidStructureFn M (Pi.single a 1) p N hN ≤ ENNReal.ofReal (A * (3 : ℝ) ^ ((ξ + θ) * N)) := by
  have hunit (a : Fin d) : Book.Ch02.vecNorm (Pi.single a 1 : Vec d) = 1 := by simp [Book.Ch02.vecNorm]
  have h (a : Fin d) := exists_rate_bounds (s := fun k ↦ (inviscidStructureFn M (Pi.single a 1) p (k + 2) (by omega)).toReal)
    (fun k ↦ ENNReal.toReal_pos (hpos _ (hunit a) _ _).1.ne' (hpos _ (hunit a) _ _).2.ne) hθ (hlim _ (hunit a))
  choose A hA1 hA using h
  have hs : 0 ≤ ∑ a, A a := Finset.sum_nonneg fun a _ ↦ zero_le_one.trans (hA1 a)
  refine ⟨1 + ∑ a, A a, by linarith, fun a N hN ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, N = k + 2 := ⟨(N - 2).toNat, by omega⟩
  have hle : A a ≤ 1 + ∑ a, A a := by
    linarith [Finset.single_le_sum (f := A) (fun a _ ↦ zero_le_one.trans (hA1 a)) (Finset.mem_univ a)]
  have hA0 : 0 < A a := zero_lt_one.trans_le (hA1 a)
  obtain ⟨h1, h2⟩ := hA a k
  have ht := (hpos _ (hunit a) (k + 2) (by omega)).2.ne
  push_cast
  constructor
  · rw [← ENNReal.ofReal_toReal ht]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ h1)
    gcongr
  · rw [← ENNReal.ofReal_toReal ht]
    refine ENNReal.ofReal_le_ofReal (h2.trans ?_)
    gcongr

end ScalarMultifractal.Levels.OneParent
