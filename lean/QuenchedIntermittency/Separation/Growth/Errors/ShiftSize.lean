module

public import QuenchedIntermittency.Separation.CameronMartin.Shells
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.Block.Block.Matrix
import AnomalousScaling.Root.Defs.Sigma
import AnomalousScaling.Weighted.Base.ShellGauge

/-!
# The value and two derivative bounds for a shifted shell

The estimates of (e.sep.size) in `08-separation.tex:77–80` hold globally in
space. Each spatial derivative of (f(3^{-k}\cdot)) brings down a factor
(3^{-k}).
-/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Section3 Algsuperdiff.Section3.Provider.Stream
open AnomalousScaling AnomalousScaling.Root

namespace QuenchedIntermittency.Separation

/-- The order-zero, order-one, and order-two estimates of (e.sep.size) for
the shift at an active index `k`. -/
theorem qigrowA_shift_size (d : ℕ) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar →
      γ ≤ γ₀ → ∀ (C K : ℝ), 0 ≤ K → ∀ f : ShellField d, (∀ y, shellWeight 0 f y ≤ C) →
      ∀ (I : Finset ℤ) (k r : ℤ), k ∈ I → ∀ x : Vec d,
      let F := qicm_shellShift γ f K I k
      let S (a : ℝ) := 2 * (Real.sqrt cstar)⁻¹ * C * (K * Real.sqrt γ) *
        (3 : ℝ) ^ (γ * ((k : ℝ) - r) + a * ((r : ℝ) - k))
      (sigmaBar M r)⁻¹ * matrixOperatorNorm (F x) ≤ S 0 ∧
        (sigmaBar M r)⁻¹ * (3 : ℝ) ^ r * matrixDerivativeNorm (ShellField.deriv F x) ≤ S 1 ∧
        (sigmaBar M r)⁻¹ * (3 : ℝ) ^ (2 * r) *
          matrixSecondDerivativeNorm (ShellField.secondDeriv F x) ≤ S 2 := by
  obtain ⟨_, γ₀, _, hγ₀, hSig⟩ := sigmaBar_root_bounds d hcstar
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ M hM hγ C K hK f hf I k r hk x F S
  have hσ : 0 < sigmaBar M r := (Annealed.sigmaBar M r).2
  have hSig' : (sigmaBar M r)⁻¹ * (3 : ℝ) ^ (γ * (r : ℝ)) ≤
      2 * (Real.sqrt cstar)⁻¹ * Real.sqrt γ :=
    hM.1 ▸ (hSig M hM.2.1 (hM.1.symm ▸ hγ) r r le_rfl).1
  let β := (3 : ℝ) ^ (γ * (k : ℝ))
  let s := ((3 : ℝ) ^ k)⁻¹
  let z := s • x
  have hβ : 0 ≤ β := Real.rpow_nonneg three_pos.le _
  have hs : 0 ≤ s := inv_nonneg.mpr (zpow_nonneg three_pos.le _)
  have he : F = ShellField.scale K (ShellField.scale β (ShellField.spatialScale s f)) := by
    change qicm_shellShift γ f K I k = _
    rw [qicm_shellShift, ite_eq_left hk, ShellField.triadicScale, ShellField.rescale]
    rfl
  have h₀ := matrixOperatorNorm_nonneg (f z)
  have h₁ := ShellField.matrixDerivativeNorm_nonneg (ShellField.deriv f z)
  have h₂ := ShellField.matrixSecondDerivativeNorm_nonneg (ShellField.secondDeriv f z)
  have hf' := hf z
  simp only [shellWeight, mul_zero, zpow_zero, one_mul] at hf'
  have hC : 0 ≤ C := by linarith only [hf', h₀, h₁, h₂]
  have hvalue : matrixOperatorNorm (F x) ≤ K * β * s ^ (0 : ℤ) * C := by
    rw [he, ShellField.scale_apply, ShellField.scale_apply, ShellField.spatialScale_apply,
      Block.blk_matrixOperatorNorm_smul, Block.blk_matrixOperatorNorm_smul,
      abs_of_nonneg hK, abs_of_nonneg hβ, zpow_zero, mul_one]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (show matrixOperatorNorm (f z) ≤ C by
      linarith only [hf', h₁, h₂]) (mul_nonneg hK hβ)
  have hfirst : matrixDerivativeNorm (ShellField.deriv F x) ≤ K * β * s ^ (1 : ℤ) * C := by
    rw [he, ShellField.scale_deriv, ShellField.scale_deriv, ShellField.spatialScale_deriv,
      matrixDerivativeNorm_smul_of_nonneg hK, matrixDerivativeNorm_smul_of_nonneg hβ,
      matrixDerivativeNorm_smul_of_nonneg hs, zpow_one]
    simp only [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (show matrixDerivativeNorm (ShellField.deriv f z) ≤ C by
      linarith only [hf', h₀, h₂]) (mul_nonneg (mul_nonneg hK hβ) hs)
  have hsecond : matrixSecondDerivativeNorm (ShellField.secondDeriv F x) ≤
      K * β * s ^ (2 : ℤ) * C := by
    rw [he, ShellField.scale_secondDeriv, ShellField.scale_secondDeriv, ShellField.spatialScale_secondDeriv,
      matrixSecondDerivativeNorm_smul_of_nonneg hK, matrixSecondDerivativeNorm_smul_of_nonneg hβ,
      matrixSecondDerivativeNorm_smul_of_nonneg (sq_nonneg s), zpow_two, ← pow_two s]
    simp only [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (show matrixSecondDerivativeNorm (ShellField.secondDeriv f z) ≤ C by
      linarith only [hf', h₀, h₁]) (mul_nonneg (mul_nonneg hK hβ) (sq_nonneg s))
  have hb (p : ℤ) {w : ℝ} (hw : w ≤ K * β * s ^ p * C) :
      (sigmaBar M r)⁻¹ * (3 : ℝ) ^ (p * r) * w ≤ S (p : ℝ) := by
    have hexp : (3 : ℝ) ^ (p * r) * (β * s ^ p) =
        (3 : ℝ) ^ (γ * (r : ℝ)) *
          (3 : ℝ) ^ (γ * ((k : ℝ) - r) + (p : ℝ) * ((r : ℝ) - k)) := by
      dsimp only [β, s]
      rw [← zpow_neg, ← zpow_mul, ← Real.rpow_intCast, ← Real.rpow_intCast,
        ← Real.rpow_add three_pos, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
      congr 1
      push_cast
      ring
    let P := (3 : ℝ) ^ (γ * ((k : ℝ) - r) + (p : ℝ) * ((r : ℝ) - k))
    calc
      _ ≤ (sigmaBar M r)⁻¹ * (3 : ℝ) ^ (p * r) * (K * β * s ^ p * C) :=
        mul_le_mul_of_nonneg_left hw
          (mul_nonneg (inv_nonneg.mpr hσ.le) (zpow_nonneg three_pos.le _))
      _ = ((sigmaBar M r)⁻¹ * (3 : ℝ) ^ (γ * (r : ℝ))) * (K * C * P) := by
        dsimp only [P]
        rw [show (sigmaBar M r)⁻¹ * (3 : ℝ) ^ (p * r) * (K * β * s ^ p * C) =
          (sigmaBar M r)⁻¹ * (K * C) * ((3 : ℝ) ^ (p * r) * (β * s ^ p)) by ring, hexp]
        ring
      _ ≤ S (p : ℝ) := (mul_le_mul_of_nonneg_right hSig'
        (mul_nonneg (mul_nonneg hK hC) (Real.rpow_nonneg three_pos.le _))).trans_eq (by
          dsimp only [S, P]
          ring)
  exact ⟨by simpa only [zero_mul, zpow_zero, mul_one, Int.cast_zero] using hb 0 hvalue,
    by simpa only [one_mul, Int.cast_one] using hb 1 hfirst,
    by simpa only [Int.cast_ofNat] using hb 2 hsecond⟩

end QuenchedIntermittency.Separation
