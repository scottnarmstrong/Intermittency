module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Exponents.Existence.Fekete
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
import IntermittentField.Exponents.Existence.Assemble
import IntermittentField.Exponents.Existence.Perp
import IntermittentField.Exponents.Existence.UnitVec
import QuenchedIntermittency.Common.Rates.LogRate
import QuenchedIntermittency.Zero.Limits.Bridge
import ScalarMultifractal.Growth.Directions.Monotone
import ScalarMultifractal.OrderOne.Validity.Main
import ScalarMultifractal.Pressure.Exponent.Dense
import ScalarMultifractal.Pressure.Exponent.Growth
import ScalarMultifractal.Pressure.Exponent.Limit
import ScalarMultifractal.Pressure.Exponent.StructureFn

/-!
# The exponent `ξ_p` on a compact set of orders, from the joining inequality

Step 2 of the proof of Theorem 3.6(a) of *The multifractal structure* (`sections/06-pressure.tex:132`). The joining
inequality of Step 1 is the numerical hypothesis of `exists_exponent_of_join_cond`:
`𝒮⁰_p(N₁ + N₂) ≤ K (N₁ + N₂ + 3)^B 𝒮⁰_p(N₁) 𝒮⁰_p(N₂)` for `N₁, N₂ ≥ 2`, `p ∈ [p₁, P]` and every unit vector, with `K`
and `B` which may depend on `γ` and on the law.
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Pressure.Exponent

/-- A growth bound for the logarithms passes to the exponent. -/
private theorem abs_exponent_sub_le {x : ℕ → ℝ} {ξ α b c : ℝ}
    (h : Tendsto (fun k : ℕ ↦ Real.logb 3 (x k) / ((k : ℝ) + 2)) atTop (𝓝 ξ))
    (hx : ∀ k : ℕ, |Real.log (x k) - α * k * Real.log 3| ≤ b + c * k) : |ξ - α| ≤ c := by
  refine exexist_abs_sub_le (b := b) h fun k ↦ ?_
  have hl3 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hl0 : 0 < Real.log 3 := by linarith
  rw [show Real.logb 3 (x k) - α * k = (Real.log (x k) - α * k * Real.log 3) / Real.log 3 by
    unfold Real.logb; field_simp, abs_div, abs_of_pos hl0]
  exact (div_le_self (abs_nonneg _) hl3).trans (hx k)

/-- **The exponent on a compact set of orders.** Given the joining inequality for the orders `p ∈ [p₁, P]`, `p₁ ≥ 1`,
there is a convex function `ξ` on `[p₁, P]` such that `ξ p` is the unique inviscid exponent of order `p`, the limit of
`N⁻¹ log₃ 𝒮⁰_p(N)` for every unit vector, with `𝒮⁰_p(N) ≥ (N + 3)^{-C'} 3^{ξ_p N}`, where `C'` depends only on the
constants of the joining inequality, `|ξ_p - γ A_d(p)| ≤ C γ / h` and `0 ≤ 2 ξ_p < p`. The constants `γ0` and `C` depend
only on the data and `P`. -/
theorem exists_exponent_of_join_cond (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (P : ℝ) :
    ∃ γ0 C : ℝ, 0 < γ0 ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p₁ K B : ℝ, 1 ≤ p₁ → 0 < K → 0 ≤ B →
      (∀ p ∈ Set.Icc p₁ P, ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        ∀ (N₁ N₂ : ℤ) (h₁ : 2 ≤ N₁) (h₂ : 2 ≤ N₂),
          inviscidStructureFn M e' p (N₁ + N₂) (by omega) ≤
            ENNReal.ofReal (K * ((N₁ + N₂ : ℝ) + 3) ^ B) * inviscidStructureFn M e' p N₁ h₁ *
              inviscidStructureFn M e' p N₂ h₂) →
      ∃ ξ : ℝ → ℝ,
        (∀ p ∈ Set.Icc p₁ P, IsInviscidExponent M p (ξ p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξ p) ∧
        (∀ p ∈ Set.Icc p₁ P, ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e' p (k + 2) (by omega)).toReal /
            ((k : ℝ) + 2)) atTop (𝓝 (ξ p)) ∧
          ∀ (N : ℤ) (hN : 2 ≤ N), ENNReal.ofReal
            (((N : ℝ) + 3) ^ (-exexistFeketeC (max (Real.log K) 0) B) * (3 : ℝ) ^ (ξ p * N)) ≤
              inviscidStructureFn M e' p N hN) ∧
        ConvexOn ℝ (Set.Icc p₁ P) ξ ∧
        ∀ p ∈ Set.Icc p₁ P, |ξ p - γ * growthExponent d p| ≤ C * γ / (blockLength κ γ : ℝ) ∧
          0 ≤ ξ p ∧ 2 * ξ p < p := by
  obtain ⟨C, hC, HG⟩ := exists_abs_log_inviscidStructureFn_sub_le d hd cstar hcstar κ hκ
  obtain ⟨γ₁, hγ₁, HG⟩ := HG P
  obtain ⟨γ₂, hγ₂, HC⟩ := exists_convexOn_logb_inviscidStructureFn d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, HD⟩ := exists_tendsto_logb_directions d hd cstar hcstar P
  obtain ⟨γ₄, hγ₄, HM⟩ := Growth.exists_inviscidStructureFn_monotone d hd cstar hcstar
  obtain ⟨γ₅, hγ₅, HV⟩ := OrderOne.Validity.exists_structureFn_valid d hd cstar hcstar
  obtain ⟨e₀, he₀⟩ := exexist_unit_vec d hd
  set A : ℝ := growthExponent d (max P 1) with hA
  have hQ : 0 < max P 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hA0 : 0 < A := by rw [hA]; unfold growthExponent; positivity
  refine ⟨min γ₁ (min γ₂ (min γ₃ (min γ₄ (min γ₅ (1 / (4 * (A + C * A))))))), C * A, ?_, by positivity,
    fun γ hγ hle M hM hrot p₁ K B hp₁ hK hB hjoin ↦ ?_⟩
  · exact lt_min hγ₁ (lt_min hγ₂ (lt_min hγ₃ (lt_min hγ₄ (lt_min hγ₅ (by positivity)))))
  simp only [le_min_iff] at hle
  obtain ⟨hle₁, hle₂, hle₃, hle₄, hle₅, hle₆⟩ := hle
  obtain ⟨hh, HG⟩ := HG γ hγ hle₁
  have hh0 : (0 : ℝ) < blockLength κ γ := by linarith
  have hS {p : ℝ} (hp : p ∈ Set.Icc p₁ P) {e' : Vec d} (he : Book.Ch02.vecNorm e' = 1) :=
    (HV γ hγ hle₅ M hM hrot e' he p (by linarith [hp.1])).2
  -- the exponent for one unit vector
  have hone (p) (hp : p ∈ Set.Icc p₁ P) (e' : Vec d) (he : Book.Ch02.vecNorm e' = 1) : ∃ ξ : ℝ, 0 ≤ ξ ∧
      Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e' p (k + 2) (by omega)).toReal /
        ((k : ℝ) + 2)) atTop (𝓝 ξ) ∧
      ∀ (N : ℤ) (hN : 2 ≤ N), ENNReal.ofReal
        (((N : ℝ) + 3) ^ (-exexistFeketeC (max (Real.log K) 0) B) * (3 : ℝ) ^ (ξ * N)) ≤
          inviscidStructureFn M e' p N hN := by
    obtain ⟨hmono, hlow⟩ := HM γ hγ hle₄ M hM hrot p (hp₁.trans hp.1) e' he
    have heq (n : ℕ) (hn : 2 ≤ n) : inviscidStructureFn M e' p n (by omega) = exexistSeq M e' p n :=
      exexistSeq_eq M e' p (by omega) rfl
    obtain ⟨ξ, hξ, hlim, hb⟩ := exists_tendsto_logb_div (S := exexistSeq M e' p) (c := (3 / 4 : ℝ) ^ p)
      (by positivity) hK hB (fun n hn ↦ heq n hn ▸ hlow n (by omega))
      (fun n hn ↦ heq n hn ▸ (hS hp he n (by omega)).2.2)
      (fun a b ha hab ↦ heq a ha ▸ heq b (ha.trans hab) ▸ hmono a b (by omega) (by omega))
      fun a b ha hb ↦ by
        have h := hjoin p hp e' he a b (by omega) (by omega)
        rwa [exexistSeq_eq M e' p (n := a + b) (by omega) (by push_cast; rfl), heq a ha, heq b hb,
          Int.cast_natCast, Int.cast_natCast] at h
    refine ⟨ξ, hξ, ((tendsto_add_atTop_iff_nat 2).2 hlim).congr fun k ↦ ?_, fun N hN ↦ ?_⟩
    · rw [exexist_logb_seq, Nat.cast_add, Nat.cast_ofNat]
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ N)
      rw [heq n (by omega)]
      simpa only [Int.cast_natCast] using hb n (by omega)
  choose! ξ hξ using fun p hp ↦ hone p hp e₀ he₀
  have hall (p) (hp : p ∈ Set.Icc p₁ P) (e' : Vec d) (he : Book.Ch02.vecNorm e' = 1) :=
    ((HD γ hγ hle₃ M hM hrot p (hp₁.trans hp.1) hp.2 e₀ he₀ (ξ p) (hξ p hp).2.1).1 e' he).1
  refine ⟨ξ, fun p hp ↦ ⟨fun e' he ↦ ?_, fun x hx ↦ ?_⟩, fun p hp e' he ↦ ⟨hall p hp e' he, ?_⟩, ?_,
    fun p hp ↦ ?_⟩
  · exact Common.qicommon_tendsto_logRate (.of_forall fun k ↦ (hS hp he _ _).2) (hall p hp e' he)
  · exact Zero.qizero_eq_of_logRate (hx e₀ he₀) (hall p hp e₀ he₀)
  · obtain ⟨x, -, hx, hb⟩ := hone p hp e' he
    rwa [tendsto_nhds_unique hx (hall p hp e' he)] at hb
  · refine convexOn_of_tendsto (l := atTop) (.of_forall fun k : ℕ ↦ ?_) fun p hp ↦ hall p hp e₀ he₀
    have h := (HC γ hγ hle₂ M hM hrot e₀ he₀ (k + 2) (by omega)).subset
      (show Set.Icc p₁ P ⊆ Set.Ioi 0 from fun p hp ↦ zero_lt_one.trans_le (hp₁.trans hp.1)) (convex_Icc _ _)
    simpa only [smul_eq_mul, inv_mul_eq_div] using h.smul (c := ((k : ℝ) + 2)⁻¹) (by positivity)
  · have hp1 : 1 ≤ p := hp₁.trans hp.1
    have hpA : growthExponent d p ≤ A := by
      have : p ≤ max P 1 := hp.2.trans (le_max_left _ _)
      rw [hA]
      unfold growthExponent
      gcongr
    have hpA0 : 0 ≤ growthExponent d p := by unfold growthExponent; positivity
    have h := abs_exponent_sub_le (α := γ * growthExponent d p) (b := C * p * Real.sqrt γ)
      (c := C * (blockLength κ γ : ℝ)⁻¹ * γ * growthExponent d p)
      (hall p hp e₀ he₀) fun k ↦ by
        simpa using HG M hM hrot p hp1 hp.2 e₀ he₀ (k + 2) (by omega)
    have h' : |ξ p - γ * growthExponent d p| ≤ C * A * γ / (blockLength κ γ : ℝ) := by
      refine h.trans ?_
      rw [show C * A * γ / (blockLength κ γ : ℝ) = C * (blockLength κ γ : ℝ)⁻¹ * γ * A by ring]
      gcongr
    refine ⟨h', (hξ p hp).1, ?_⟩
    have h1 : C * A * γ / (blockLength κ γ : ℝ) ≤ C * A * γ := div_le_self (by positivity) hh
    have h2 := mul_le_mul_of_nonneg_left hpA hγ.le
    have h3 : γ * (4 * (A + C * A)) ≤ 1 := (le_div_iff₀ (by positivity)).1 hle₆
    linarith [(abs_le.1 h').2]

end ScalarMultifractal.Pressure.Exponent
