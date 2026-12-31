module

public import AnomalousScaling.Root.CountA.ShellColumn
import AnomalousScaling.Root.CountA.Cover
import AnomalousScaling.Root.CountA.Regions
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Moments of the shell column

The shell moment estimate of `sections/07-root.tex:365–367`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Root

private theorem countA_shellWeights_le {γ : ℝ} (hγ : γ ≤ 1 / 4) {l₀ l₁ c₀ : ℤ}
    (h₁ : l₁ ≤ l₀) (h₂ : l₀ ≤ c₀) :
    ∑ k ∈ Finset.Ioc l₁ c₀, (3 : ℝ) ^ (-(1 - γ) * max ((k - l₀ : ℤ) : ℝ) 0) ≤
      ((l₀ : ℝ) - l₁) + (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
  let r := (3 : ℝ) ^ (-(1 / 2 : ℝ))
  have hr0 : 0 ≤ r := Real.rpow_nonneg zero_le_three _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let w (k : ℤ) := (3 : ℝ) ^ (-(1 - γ) * max ((k - l₀ : ℤ) : ℝ) 0)
  rw [← Finset.Ioc_union_Ioc_eq_Ioc h₁ h₂, Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]
  have he (k : ℤ) (hk : k ∈ Finset.Ioc l₁ l₀) : w k = 1 := by
    have hh : ((k - l₀ : ℤ) : ℝ) ≤ 0 := by
      exact_mod_cast sub_nonpos.2 (Finset.mem_Ioc.1 hk).2
    dsimp only [w]
    rw [max_eq_right hh, mul_zero, Real.rpow_zero]
  have hcard : (((l₀ - l₁).toNat : ℕ) : ℝ) = (l₀ : ℝ) - l₁ := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.2 h₁)
  change ∑ k ∈ Finset.Ioc l₁ l₀, w k + ∑ k ∈ Finset.Ioc l₀ c₀, w k ≤
    ((l₀ : ℝ) - l₁) + (1 - r)⁻¹
  rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Ioc, hcard]
  apply add_le_add_right
  let e (k : Finset.Ioc l₀ c₀) := (k.val - l₀).toNat
  have he₁ (k : Finset.Ioc l₀ c₀) : (e k : ℤ) = k.val - l₀ :=
    Int.toNat_of_nonneg (sub_nonneg.2 (Finset.mem_Ioc.1 k.2).1.le)
  have heinj : Function.Injective e := by
    intro k j h
    apply Subtype.ext
    have h' := congrArg (fun n : ℕ ↦ (n : ℤ)) h
    rw [he₁, he₁] at h'
    omega
  have hw (k : Finset.Ioc l₀ c₀) : w k ≤ r ^ e k := by
    have hcast : ((e k : ℕ) : ℝ) = ((k.val - l₀ : ℤ) : ℝ) := by exact_mod_cast he₁ k
    have hk : 0 ≤ ((k.val - l₀ : ℤ) : ℝ) := by rw [← hcast]; positivity
    dsimp only [w, r]
    rw [max_eq_left hk, ← Real.rpow_mul_natCast zero_le_three, hcast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right (by linarith only [hγ]) hk
  calc
    _ = ∑ k : Finset.Ioc l₀ c₀, w k := (Finset.sum_attach _ _).symm
    _ ≤ ∑ k : Finset.Ioc l₀ c₀, r ^ e k := Finset.sum_le_sum fun k _ ↦ hw k
    _ ≤ ∑' n : ℕ, r ^ n := by
      rw [← tsum_fintype (L := .unconditional _) (f := fun k : Finset.Ioc l₀ c₀ ↦ r ^ e k)]
      exact tsum_comp_le_tsum_of_inj (summable_geometric_of_lt_one hr0 hr1)
        (fun n ↦ pow_nonneg hr0 n) heinj
    _ = _ := tsum_geometric_of_lt_one hr0 hr1

/-- On a chain of span at most `Nstar * h`, the shell column has norm
`C √γ h (√q + √h)` for every `q ≥ 1`. -/
theorem exists_eLpNorm_countA_shellColumn_le (d Nstar : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (V₀ : Window d) {l₁ c₀ : ℤ},
      l₁ ≤ V₀.scale → V₀.scale ≤ c₀ → ∀ h : ℕ,
      1 ≤ h → V₀.scale - l₁ ≤ (Nstar : ℤ) * h →
      ∀ q : ℝ, 1 ≤ q →
      eLpNorm (countA_shellColumn M.gamma V₀ l₁ c₀) (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt M.gamma * (h : ℝ) * (Real.sqrt q + Real.sqrt h)) := by
  obtain ⟨K, hK⟩ := exists_countA_parent_cover d
  obtain ⟨C₀, hC₀, hMoment⟩ := eLpNorm_shellSize_le
  let J := Real.log 2 + d * (Nstar + K : ℕ) * Real.log 3
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  let G := (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
  have hG : 0 < G :=
    inv_pos.2 (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)))
  let C := C₀ * (1 + Real.sqrt J) * ((Nstar : ℝ) + G)
  refine ⟨C, by dsimp only [C]; positivity, fun M V₀ l₁ c₀ h₁ h₂ h hh hg q hq ↦ ?_⟩
  let S := V₀.nbhd (rhoC d + 1)
  let l := V₀.scale + (K : ℤ)
  let w (k : ℤ) := (3 : ℝ) ^ (-(1 - M.gamma) * max ((k - V₀.scale : ℤ) : ℝ) 0)
  let f (k : ℤ) (ω : ℤ → ShellField d) := (shellSize M.gamma k S (ω k)).toReal
  let B := C₀ * (1 + Real.sqrt J) * (Real.sqrt q + Real.sqrt h)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hm (k : ℤ) : AEStronglyMeasurable (f k) M.P.toMeasure :=
    ((measurable_shellSize _ _ _).comp (measurable_pi_apply k)).ennreal_toReal.aestronglyMeasurable
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hf (k : ℤ) (hk : k ∈ Finset.Ioc l₁ c₀) :
      eLpNorm (f k) (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal B := by
    obtain ⟨ctr, hcover⟩ := exists_countA_cube_cover (matVecMul (V₀.rot : Mat d) V₀.centre) l k
    let n := (l - k).toNat
    have hn : n ≤ (Nstar + K) * h := by
      have hk' := (Finset.mem_Ioc.1 hk).1
      have hk₁ : l - k ≤ (Nstar : ℤ) * h + K := by dsimp only [l]; omega
      have hn₁ : n ≤ Nstar * h + K := Int.toNat_le.2 (by push_cast; exact hk₁)
      calc
        n ≤ Nstar * h + K := hn₁
        _ ≤ Nstar * h + K * h := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hh) _
        _ = _ := (Nat.add_mul ..).symm
    have hlog : Real.log (1 + (3 ^ (d * n) : ℕ)) ≤ J * h := by
      have hN : (1 : ℝ) ≤ 3 ^ (d * n) := one_le_pow₀ (by norm_num)
      have hdN : (d : ℝ) * n ≤ d * ((Nstar + K : ℕ) : ℝ) * h := by
        have hnR : (n : ℝ) ≤ ((Nstar + K : ℕ) : ℝ) * h := by exact_mod_cast hn
        nlinarith only [mul_le_mul_of_nonneg_left hnR (Nat.cast_nonneg d)]
      have ht : Real.log 2 ≤ Real.log 2 * h := le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) hhR
      calc
        _ ≤ Real.log (2 * (3 : ℝ) ^ (d * n)) :=
          Real.log_le_log (by positivity) (by push_cast; linarith only [hN])
        _ = Real.log 2 + (d : ℝ) * n * Real.log 3 := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_mul]
        _ ≤ J * h := by
          dsimp only [J]
          nlinarith only [ht, mul_le_mul_of_nonneg_right hdN (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))]
    have hS : S ⊆ ⋃ j, closure (cube (ctr j) k) := (hK V₀).1.trans hcover
    refine (eLpNorm_mono_enorm_ae (hm k) (Filter.Eventually.of_forall fun ω ↦ ?_)).trans
      ((hMoment d M k S _ ctr hS q hq).trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg, enorm_eq_self]
      exact ENNReal.ofReal_toReal_le
    · have hL := Real.sqrt_le_sqrt hlog
      rw [Real.sqrt_mul hJ] at hL
      dsimp only [B]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hC₀)
      nlinarith only [hL, Real.sqrt_nonneg q, Real.sqrt_nonneg h,
        mul_nonneg (Real.sqrt_nonneg J) (Real.sqrt_nonneg q)]
  have hSum :
      eLpNorm (fun ω ↦ ∑ k ∈ Finset.Ioc l₁ c₀, w k * f k ω)
        (ENNReal.ofReal q) M.P.toMeasure ≤
      ENNReal.ofReal ((∑ k ∈ Finset.Ioc l₁ c₀, w k) * B) := by
    have he : (fun ω ↦ ∑ k ∈ Finset.Ioc l₁ c₀, w k * f k ω) =
        ∑ k ∈ Finset.Ioc l₁ c₀, w k • f k := by
      funext ω
      rw [Finset.sum_apply]
      rfl
    rw [he]
    refine (eLpNorm_sum_le (ENNReal.one_le_ofReal.2 hq)).trans ?_
    have hw (k : ℤ) : 0 ≤ w k := Real.rpow_nonneg zero_le_three _
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ mul_nonneg (hw k) hB)]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg (hw k), ENNReal.ofReal_mul (hw k)]
    exact mul_le_mul_right (hf k hk) _
  have hmass := countA_shellWeights_le M.shellPrefix.gamma_le_quarter h₁ h₂
  have hgR : (V₀.scale : ℝ) - l₁ ≤ Nstar * (h : ℝ) := by exact_mod_cast hg
  have hwB : (∑ k ∈ Finset.Ioc l₁ c₀, w k) ≤ ((Nstar : ℝ) + G) * h := by
    exact hmass.trans (by nlinarith only [hgR, le_mul_of_one_le_right hG.le hhR])
  unfold countA_shellColumn
  change eLpNorm (Real.sqrt M.gamma • (fun ω ↦ ∑ k ∈ Finset.Ioc l₁ c₀, w k * f k ω))
    (ENNReal.ofReal q) M.P.toMeasure ≤ _
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_right hSum _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwB hB) (Real.sqrt_nonneg _)).trans_eq ?_
  dsimp only [C, B]
  ring

end AnomalousScaling.Root
