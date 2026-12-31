module

public import IntermittentField.Exponents.Existence.Seq
public import IntermittentField.Exponents.Existence.Limit
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The inequalities for the limits in the sequence form (08:230-236)

The statements of (e.B.moments), of the joining inequality and of (e.ex.frob) at `ν = 0` are
indexed by integers `N` with a proof `2 ≤ N`; here they are converted to `exexistSeq`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- (e.B.moments) in the sequence form. -/
theorem exexist_seq_moments (M : ABKModel d) (e : Vec d) (p a E0 E1 : ℝ)
    (H : ∀ (N : ℤ) (hN : 2 ≤ N), 0 < inviscidStructureFn M e p N hN ∧
      inviscidStructureFn M e p N hN < ⊤ ∧
      |Real.log (inviscidStructureFn M e p N hN).toReal - a * (N - 2) * Real.log 3| ≤
        E0 + E1 * (N - 2)) :
    ∀ n : ℕ, 2 ≤ n → 0 < exexistSeq M e p n ∧ exexistSeq M e p n < ⊤ ∧
      |Real.log (exexistSeq M e p n).toReal - a * (n - 2) * Real.log 3| ≤ E0 + E1 * (n - 2) := by
  intro n hn
  have := H n (by omega)
  rwa [exexistSeq_eq M e p (N := (n : ℤ)) (n := n) (by omega) rfl, Int.cast_natCast] at this

/-- The limit and the lower bound in the form of the statement, with `ξ = L / log 3`. -/
theorem exexist_first (M : ABKModel d) (e : Vec d) (p L C : ℝ) (hC : 0 ≤ C)
    (hT : Tendsto (fun n : ℕ ↦ Real.log (exexistSeq M e p n).toReal / n) atTop (𝓝 L))
    (hB : ∀ n : ℕ, 2 ≤ n →
      (n : ℝ) * L - C * Real.log (n + 3) ≤ Real.log (exexistSeq M e p n).toReal) :
    Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e p (k + 2) (by omega)).toReal /
      ((k : ℝ) + 2)) atTop (𝓝 (L / Real.log 3)) ∧
    ∀ (N : ℤ) (hN : 2 ≤ N), N * (L / Real.log 3) * Real.log 3 - 2 * C * Real.log (N + 2) ≤
      Real.log (inviscidStructureFn M e p N hN).toReal := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨?_, fun N hN ↦ ?_⟩
  · refine (((tendsto_add_atTop_iff_nat 2).2 hT).div_const (Real.log 3)).congr fun k ↦ ?_
    rw [exexist_inv_congr M e p (N' := ((k + 2 : ℕ) : ℤ)) (by push_cast; rfl) _ (by omega),
      exexistSeq_eq M e p (N := ((k + 2 : ℕ) : ℤ)) (n := k + 2) (by omega) rfl]
    unfold Real.logb
    push_cast
    ring
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ N)
    rw [exexistSeq_eq M e p (N := (n : ℤ)) (n := n) hN rfl, Int.cast_natCast]
    have h1 := hB n (by omega)
    have h2 : Real.log ((n : ℝ) + 3) ≤ 2 * Real.log ((n : ℝ) + 2) := by
      rw [← Real.log_rpow (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      norm_num
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h3 : (n : ℝ) * (L / Real.log 3) * Real.log 3 = n * L := by field_simp
    rw [h3]
    nlinarith [mul_le_mul_of_nonneg_left h2 hC]

/-- `log₃ 𝒮⁰_p(k + 2) / (k + 2)` in the sequence form. -/
theorem exexist_logb_seq (M : ABKModel d) (e : Vec d) (p : ℝ) (k : ℕ) :
    Real.logb 3 (inviscidStructureFn M e p (k + 2) (by omega)).toReal =
      Real.logb 3 (exexistSeq M e p (k + 2)).toReal := by
  rw [exexist_inv_congr M e p (N' := ((k + 2 : ℕ) : ℤ)) (by push_cast; rfl) _ (by omega),
    exexistSeq_eq M e p (N := ((k + 2 : ℕ) : ℤ)) (n := k + 2) (by omega) rfl]

/-- The common limit at the order `p`, from the three inequalities (e.B.moments), the joining
inequality and (e.ex.frob). -/
theorem exexist_hp (M : ABKModel d) (e₀ : Vec d) (he₀ : vecNorm e₀ = 1)
    {p a E0 E1 Cp B D : ℝ} (ha : 0 ≤ a) (hE0 : 0 ≤ E0) (hE1 : 0 ≤ E1) (hCp : 0 < Cp)
    (hB : 0 ≤ B) (hD : 0 < D)
    (hmom : ∀ e : Vec d, vecNorm e = 1 → ∀ (N : ℤ) (hN : 2 ≤ N),
      0 < inviscidStructureFn M e p N hN ∧ inviscidStructureFn M e p N hN < ⊤ ∧
      |Real.log (inviscidStructureFn M e p N hN).toReal - a * (N - 2) * Real.log 3| ≤
        E0 + E1 * (N - 2))
    (hjoin : ∀ e : Vec d, vecNorm e = 1 → ∀ (N₁ N₂ : ℤ) (h₁ : 2 ≤ N₁) (h₂ : 2 ≤ N₂),
      inviscidStructureFn M e p (N₁ + N₂) (by omega) ≤
        ENNReal.ofReal (Cp * ((N₁ + N₂ : ℝ) + 3) ^ B) * inviscidStructureFn M e p N₁ h₁ *
          inviscidStructureFn M e p N₂ h₂)
    (hcomp : ∀ e e' : Vec d, vecNorm e = 1 → vecNorm e' = 1 → ∀ (m n : ℤ) (_ : n + 2 ≤ m),
      inviscidStructureFn M e p (m - n) (by omega) ≤
        ENNReal.ofReal D * inviscidStructureFn M e' p (m - n) (by omega)) :
    ∃ L : ℝ, ∀ e : {e : Vec d // vecNorm e = 1},
      Tendsto (fun n : ℕ ↦ Real.log (exexistSeq M e.1 p n).toReal / n) atTop (𝓝 L) ∧
      ∀ n : ℕ, 2 ≤ n → (n : ℝ) * L - exexistFeketeC (max (Real.log Cp) 0) B * Real.log (n + 3) ≤
        Real.log (exexistSeq M e.1 p n).toReal :=
  exexist_limit_moments (S := fun (e : {e : Vec d // vecNorm e = 1}) (n : ℕ) ↦ exexistSeq M e.1 p n)
    ha hE0 hE1 hCp hB hD (fun e ↦ exexist_seq_moments M e.1 p a E0 E1 (hmom e.1 e.2))
    (fun e a b ha hb ↦ by
      have := hjoin e.1 e.2 a b (by omega) (by omega)
      rwa [exexistSeq_eq M e.1 p (N := (a : ℤ) + b) (n := a + b) (by omega) (by push_cast; rfl),
        exexistSeq_eq M e.1 p (N := (a : ℤ)) (n := a) (by omega) rfl,
        exexistSeq_eq M e.1 p (N := (b : ℤ)) (n := b) (by omega) rfl, Int.cast_natCast,
        Int.cast_natCast] at this)
    (fun e e' n hn ↦ by
      have := hcomp e.1 e'.1 e.2 e'.2 0 (-(n : ℤ)) (by omega)
      rwa [exexistSeq_eq M e.1 p (N := 0 - -(n : ℤ)) (n := n) (by omega) (by omega),
        exexistSeq_eq M e'.1 p (N := 0 - -(n : ℤ)) (n := n) (by omega) (by omega)] at this) ⟨e₀, he₀⟩

end IntermittentField
