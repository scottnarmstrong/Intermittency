module

public import AnomalousScaling.Interfaces.WeightedChain
public import AnomalousScaling.Ext.Tree.PressureRange
import AnomalousScaling.Ext.HighOrder.Tree.Budgets
import AnomalousScaling.Weighted.Leaf.Lemma
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # The robust-mean induction of Theorem t.wt.moments -/

public section

open Homogenization Homogenization.Book.Ch02 Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Weighted

variable {d : ℕ} [NeZero d]

/-- The induction in 08:700, with the structure-function maximum taken through any
index `b` at least as large as the robust-mean index, at the orders with `√(pγ) ≤ γ ^ β`. The constant
`Csl` depends on `d` and `cstar` only. -/
theorem robustMax_root_le_of_rarePower
    (hd : 2 ≤ d) {cstar : ℝ} (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) :
    ∃ Csl ≥ (1 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∀ {κ β : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
    β ∈ Set.Ioc 0 (1 / 4) → ∀ cT ∈ Set.Ioc 0 cb,
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, γ ∈ Set.Ioc 0 γ₀ → 1 ≤ p → Real.sqrt (p * γ) ≤ γ ^ β →
    ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
    ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (b : ℕ) (a : ℤ), a ≤ b →
      robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p a ^ (1 / p) ≤
        2 + 2 * ENNReal.ofReal (chiConstant d * Csl) *
          (max (structureFunction M n e e' p (n + 2))
            ((Finset.range b).sup fun k ↦ structureFunction M n e e' p (residueScale n h r k)))
            ^ (1 / p) := by
  obtain ⟨Csl, hCsl, cb, hcb, hleaf⟩ := wtLeaf_of_rarePower d hd hcstar
  refine ⟨Csl, hCsl, cb, hcb, ?_⟩
  intro κ β hκ hβ cT hcT
  obtain ⟨γ₀, hγ₀, hleaf⟩ := hleaf hκ hβ cT hcT
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr hp hpow M hM hR h hh n r hrh e e' he he' b
  let θ := thetaOne cT cstar γ h
  let F (k : ℤ) := structureFunction M n e e' p (residueScale n h r k)
  let S := max (structureFunction M n e e' p (n + 2)) ((Finset.range b).sup fun k ↦ F k)
  let R := robustMax M M.nu γ θ n h r e' p
  let B := ENNReal.ofReal (chiConstant d * Csl) * S ^ (1 / p)
  have hp' : 0 ≤ 1 / p := by positivity
  have hbase : ∀ a ≤ 0, R a ^ (1 / p) ≤ 2 + 2 * B := by
    intro a ha
    dsimp only [R]
    rw [robustMax_of_nonpos M M.nu γ θ n h r e' p ha, ENNReal.one_rpow]
    exact (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans le_self_add
  have hstep : B + 2⁻¹ * (2 + 2 * B) ≤ 2 + 2 * B := by
    have htwo : (2 : ℝ≥0∞)⁻¹ * 2 = 1 :=
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    rw [mul_add, ← mul_assoc, htwo, one_mul, two_mul]
    calc
      B + (1 + B) = 1 + (B + B) := by ac_rfl
      _ ≤ 2 + (B + B) := add_le_add (by norm_num) le_rfl
  suffices H : ∀ k : ℕ, k ≤ b → ∀ a : ℤ, a ≤ k → R a ^ (1 / p) ≤ 2 + 2 * B by
    intro a ha
    simpa only [B, mul_assoc] using H b le_rfl a ha
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk a ha
    by_cases h0 : a ≤ 0
    · exact hbase a h0
    have h1 : 1 ≤ a := by omega
    dsimp only [R]
    rw [robustMax, ENNReal.max_rpow hp', ENNReal.one_rpow]
    refine max_le ((by norm_num : (1 : ℝ≥0∞) ≤ 2).trans le_self_add) ?_
    rw [← ENNReal.rpow_le_rpow_iff (show 0 < p by positivity)]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by positivity : 0 < p).ne', ENNReal.rpow_one]
    refine Finset.sup_le fun j hj ↦ ?_
    rw [← ENNReal.rpow_le_rpow_iff (show 0 < 1 / p by positivity)]
    rw [← ENNReal.rpow_mul, mul_one_div_cancel (by positivity : 0 < p).ne', ENNReal.rpow_one]
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
    have hF : F (j - 1) ≤ S := by
      have hm : (j - 1).toNat ∈ Finset.range b := Finset.mem_range.mpr (by omega)
      have hs := Finset.le_sup (f := fun m : ℕ ↦ F m) hm
      rw [Int.toNat_of_nonneg (by omega)] at hs
      exact hs.trans (le_max_right ..)
    have hR' : R (j - 2) ^ (1 / p) ≤ 2 + 2 * B :=
      ih (j - 1).toNat (by omega) (by omega) _ (by omega)
    exact (hleaf hr hp hpow M hM hR h hh n r hrh e e' he he' j hj₁).trans
      ((add_le_add (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hF hp'))
        (mul_le_mul' le_rfl hR')).trans hstep)

/-- `robustMax_root_le_of_rarePower` in the pressure range (`β = 1 / 4`). -/
theorem robustMax_root_le_of_one_le
    (hd : 2 ≤ d) {cstar κ : ℝ} (hcstar : cstar ∈ Set.Ioc 0 (3 / 2))
    (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ Csl ≥ (1 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∀ cT ∈ Set.Ioc 0 cb,
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
    ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (b : ℕ) (a : ℤ), a ≤ b →
      robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p a ^ (1 / p) ≤
        2 + 2 * ENNReal.ofReal (chiConstant d * Csl) *
          (max (structureFunction M n e e' p (n + 2))
            ((Finset.range b).sup fun k ↦ structureFunction M n e e' p (residueScale n h r k)))
            ^ (1 / p) := by
  obtain ⟨Csl, hCsl, cb, hcb, H⟩ := robustMax_root_le_of_rarePower hd hcstar
  exact ⟨Csl, hCsl, cb, hcb, fun cT hcT ↦ exists_pressureRange_of_rarePower hκ.1
    (H hκ ⟨by norm_num, le_rfl⟩ cT hcT)⟩

theorem robustMax_root_le_of_if (hLeaf : AnomalousScaling.Interfaces.wtLeafStmt)
    (hd : 2 ≤ d) {cstar κ : ℝ} (hcstar : cstar ∈ Set.Ioc 0 (3 / 2))
    (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ Csl ≥ (1 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∀ cT ∈ Set.Ioc 0 cb,
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
    ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (b : ℕ) (a : ℤ), a ≤ b →
      robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p a ^ (1 / p) ≤
        2 + 2 * ENNReal.ofReal (chiConstant d * Csl) *
          (max (structureFunction M n e e' p (n + 2))
            ((Finset.range b).sup fun k ↦ structureFunction M n e e' p (residueScale n h r k)))
            ^ (1 / p) := by
  have := hLeaf
  obtain ⟨Csl, hCsl, cb, hcb, H⟩ := robustMax_root_le_of_one_le hd hcstar hκ
  refine ⟨Csl, hCsl, cb, hcb, fun cT hcT ↦ ?_⟩
  obtain ⟨c₀, hc₀, H⟩ := H cT hcT
  refine ⟨c₀, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  exact ⟨γ₀, hγ₀, fun hr ↦ H (admissibleRange_subset_pressureRange _ _ _ hr)⟩

end AnomalousScaling.Weighted
