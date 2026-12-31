module

public import AnomalousScaling.Root.CountA.ShellColumn
public import AnomalousScaling.Root.Defs.Canonical
public import AnomalousScaling.TwoLevel.Defs.ShellBand
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.Weighted.TransferB.Shells
import Mathlib.Tactic.Linarith

/-!
# Child radius from the shell column

The cutoff difference in the near estimate of
`sections/07-root.tex:385` is bounded by the parent's shell column.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.Root

/-- The higher-cutoff perturbation at the child is bounded by the shell
column on the parent region using the comparator normalization. -/
theorem countA_radius_shellBand_le {d : ℕ} (V₀ V₁ : Window d) {γ σ A : ℝ}
    (hγ' : γ ≤ 1) (hσ : 0 < σ)
    (hA : σ⁻¹ * (3 : ℝ) ^ (γ * (V₁.scale : ℝ)) ≤ A * Real.sqrt γ)
    (hscale : V₁.scale ≤ V₀.scale) {c₀ : ℤ} (hc₀ : V₀.scale ≤ c₀)
    (hS : V₁.nbhd (rhoC d + 3) ⊆ V₀.nbhd (rhoC d + 1))
    (ω : ℤ → ShellField d) (hω : Cutoff.LowerTailGood ω) :
    ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ (γ * (V₁.scale : ℝ))) *
        V₁.radius γ (shellBand ω V₀.scale c₀) ≤
      ENNReal.ofReal (2 * A * countA_shellColumn γ V₀ V₁.scale c₀ ω) := by
  let I := Finset.Ioc V₀.scale c₀
  let J := Finset.Ioc V₁.scale c₀
  let S := V₀.nbhd (rhoC d + 1)
  let w (k : ℤ) := (3 : ℝ) ^ (-(1 - γ) * max ((k - V₀.scale : ℤ) : ℝ) 0)
  let f (k : ℤ) := (shellSize γ k S (ω k)).toReal
  have hg : 0 ≤ A * Real.sqrt γ := (mul_nonneg (inv_nonneg.2 hσ.le)
    (Real.rpow_nonneg zero_le_three _)).trans hA
  have he : shellBand ω V₀.scale c₀ = fun x ↦ ∑ k ∈ I, ω k x := by
    funext x
    simp only [I, shellBand, cutoffSum, dite_eq_left hω]
    rw [Cutoff.cutoff_sub_cutoff_eq_finiteShellIncrement ⟨ω, hω⟩ hc₀,
      Cutoff.finiteShellIncrement_apply]
    rfl
  have hW (k : ℤ) (hk : k ∈ I) :
      ENNReal.ofReal ((3 : ℝ) ^ (-((1 - γ) * ((k : ℝ) - V₁.scale)))) *
        shellSize γ k (V₁.nbhd (rhoC d + 3)) (ω k) ≤ ENNReal.ofReal (w k * f k) := by
    have hw : 0 ≤ w k := Real.rpow_nonneg zero_le_three _
    have hmono : shellSize γ k (V₁.nbhd (rhoC d + 3)) (ω k) ≤ shellSize γ k S (ω k) := by
      unfold shellSize
      exact mul_le_mul_right (biSup_mono hS) _
    have hwt : (3 : ℝ) ^ (-((1 - γ) * ((k : ℝ) - V₁.scale))) ≤ w k := by
      have hk' : (0 : ℝ) ≤ ((k - V₀.scale : ℤ) : ℝ) := by
        exact_mod_cast sub_nonneg.2 (Finset.mem_Ioc.1 hk).1.le
      dsimp only [w]
      rw [max_eq_left hk', Int.cast_sub]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (show (V₁.scale : ℝ) ≤ V₀.scale by exact_mod_cast hscale) _) (sub_nonneg.2 hγ'))
    rw [ENNReal.ofReal_mul hw, show ENNReal.ofReal (f k) = shellSize γ k S (ω k) from
      ENNReal.ofReal_toReal (Weighted.transferShellSize_ne_top γ k
        (rootNear_isBounded_nbhd V₀ _) (ω k))]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hwt) hmono
  have hsum : ∑ k ∈ I, ENNReal.ofReal ((3 : ℝ) ^ (-((1 - γ) * ((k : ℝ) - V₁.scale)))) *
      shellSize γ k (V₁.nbhd (rhoC d + 3)) (ω k) ≤
      ENNReal.ofReal (∑ k ∈ J, w k * f k) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg
      (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg]
    exact (Finset.sum_le_sum hW).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ Finset.mem_Ioc.2 ⟨hscale.trans_lt (Finset.mem_Ioc.1 hk).1, (Finset.mem_Ioc.1 hk).2⟩)
      fun _ _ _ ↦ zero_le)
  rw [he]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hA)
    ((rootNear_radius_shellSum_le V₁ γ (I := I) (fun k hk ↦ hscale.trans_lt (Finset.mem_Ioc.1 hk).1) ω).trans
      (mul_le_mul_right hsum _))).trans_eq ?_
  rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul hg]
  congr 1
  unfold countA_shellColumn
  dsimp only [J, w, f, S]
  ring

end AnomalousScaling.Root
