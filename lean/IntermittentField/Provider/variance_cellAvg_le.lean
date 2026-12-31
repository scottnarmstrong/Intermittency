module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.neZero_of_model
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height
public import Mathlib.Probability.Moments.Variance
import AnomalousScaling.Common.Range.Arithmetic
import IntermittentField.Variance.Main.LargeMain
import IntermittentField.Variance.Main.Middle
import IntermittentField.Variance.Main.Zero

/-! # Proof of `variance_cellAvg_le` (Corollary 3.12(b) for `ν > 0`)

`κ = 5/6`; `g = m - n - 2`. Split: `g = 0` (`crvar2_zero`), `1 ≤ g ≤ j₁ h` (`crvar2_middle`) and
`g ≥ j₁ h` (`crvar2_large`), with `J = max(J₁, J₁', 1)`, `j₀ = 2J + 2`, `j₁ = j₀ + J + 1`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

theorem variance_cellAvg_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∀ R T : ℝ, ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
      height M.nu γ cstar m n ≤ T →
    ∀ w : (Fin d → ℤ) → ℝ, (∀ y, |w y| ≤ 1) →
    ∀ (ψ : Mat d → ℝ) (Sψ Lψ : ℝ), (∀ A, |ψ A| ≤ Sψ) →
      (∀ A B, |ψ A - ψ B| ≤ Lψ * Book.Ch02.matrixOperatorNorm (A - B)) →
      haveI := neZero_of_model M
      variance (fun ω ↦ cellAvg (cellIndex d n (m - 2)) fun y ↦
          w y * ψ (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω)) M.P.toMeasure ≤
        C * (Sψ ^ 2 + Lψ ^ 2) * γ := by
  intro R T
  have : NeZero d := ⟨by omega⟩
  have hκ : (2 : ℝ) / 3 < 5 / 6 ∧ (5 : ℝ) / 6 < 1 := by norm_num
  obtain ⟨Hs, hHs, J₁, Hlarge⟩ := crvar2_large d hd cstar hcstar (5 / 6) hκ T
  obtain ⟨J₂, Hmid⟩ := crvar2_middle d hd cstar hcstar (5 / 6) hκ
  let J : ℕ := max (max J₁ J₂) 1
  have hJ₁ : J₁ ≤ J := (le_max_left _ _).trans (le_max_left _ _)
  have hJ₂ : J₂ ≤ J := (le_max_right _ _).trans (le_max_left _ _)
  have hJ1 : 1 ≤ J := le_max_right _ _
  obtain ⟨Cl, γl, hγl, HL⟩ := Hlarge J (2 * J + 2) (2 * J + 2 + J + 1) hJ₁ hJ1 le_rfl rfl
  obtain ⟨Cm, γm, hγm, HM⟩ := Hmid J (2 * J + 2) (2 * J + 2 + J + 1) hJ₂ le_rfl rfl
  obtain ⟨C0, γ0, hγ0, H0⟩ := crvar2_zero d hd cstar hcstar
  obtain ⟨γh, hγh, -, hthr⟩ := Range.exists_block_length_threshold hκ.1
    (Hs * (1 + max R 0)) one_pos 0 one_pos
  set j₁ : ℕ := 2 * J + 2 + J + 1 with hj₁
  refine ⟨max (max C0 0) (max Cl Cm), min (min γl γm) (min γ0 γh),
    lt_min (lt_min hγl hγm) (lt_min hγ0 hγh),
    fun γ hγ hγle M hM hRot n m hnm hϱ hT w hw ψ Sψ Lψ hS hL ↦ ?_⟩
  have := neZero_of_model M
  have hγl' : γ ≤ γl := hγle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγm' : γ ≤ γm := hγle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγ0' : γ ≤ γ0 := hγle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγh' : γ ≤ γh := hγle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hnn : 0 ≤ (Sψ ^ 2 + Lψ ^ 2) * γ := by positivity
  obtain ⟨g, hg⟩ : ∃ g : ℕ, (g : ℤ) = m - n - 2 := ⟨(m - n - 2).toNat, Int.toNat_of_nonneg (by omega)⟩
  by_cases hg0 : g = 0
  · -- `g = 0`
    obtain rfl : n = m - 2 := by subst hg0; omega
    have h := H0 γ hγ hγ0' M hM hRot m w hw ψ Lψ hL
    refine h.trans ?_
    have : C0 * Lψ ^ 2 * γ ≤ max C0 0 * (Sψ ^ 2 + Lψ ^ 2) * γ := by
      have h1 : C0 * Lψ ^ 2 ≤ max C0 0 * Lψ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      have h2 : max C0 0 * Lψ ^ 2 ≤ max C0 0 * (Sψ ^ 2 + Lψ ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg Sψ]) (le_max_right _ _)
      exact mul_le_mul_of_nonneg_right (h1.trans h2) hγ.le
    refine this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hγ.le)
    exact le_max_left _ _
  by_cases hgh : (g : ℤ) ≤ j₁ * blockLength (5 / 6) γ
  · -- `1 ≤ g ≤ j₁ h`
    obtain rfl : n = m - g - 2 := by omega
    have h := HM γ hγ hγm' M hM hRot m g (Nat.one_le_iff_ne_zero.2 hg0) hgh w hw ψ Sψ Lψ hS hL
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_of_le_right (le_max_right _ _)) (by positivity)) hγ.le)
  · -- `g ≥ j₁ h`
    have hh : Hs * (1 + max R 0) ≤ blockLength (5 / 6) γ := by
      have hh0 : 0 ≤ blockLength (5 / 6) γ := Int.ceil_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
      have hcast : (((blockLength (5 / 6) γ).toNat : ℕ) : ℤ) = ⌈(5 / 6) * |Real.logb 3 γ|⌉ :=
        Int.toNat_of_nonneg hh0
      obtain ⟨h1, -⟩ := hthr γ hγ hγh' _ hcast
      have hcast' : (((blockLength (5 / 6) γ).toNat : ℕ) : ℝ) = (blockLength (5 / 6) γ : ℝ) := by
        exact_mod_cast hcast
      rwa [hcast'] at h1
    have h := HL (max R 0) (le_max_right _ _) γ hγ hγl' hh M hM hRot n m
      ((hϱ.trans (le_max_left _ _))) (by omega) hT w hw ψ Sψ Lψ hS hL
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_of_le_right (le_max_left _ _)) (by positivity)) hγ.le)

end

end IntermittentField.Provider
