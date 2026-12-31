module

public import SpontaneousStochasticity.Omit.ForcedRemainder
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # The common order-six majorant of both forced remainder estimates -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization MeasureTheory
open scoped ENNReal

/-- An order-twelve normalized load and order-twelve inverse ellipticity
produce one order-six majorant for the forced energy and potential size.
In particular the comparison constants do not depend on the volume. -/
theorem omission_forced_majorant {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L B : Ω → ℝ}
    (hL : MemLp L 12 μ) (hB : MemLp B 12 μ)
    (hL₀ : ∀ ω, 0 ≤ L ω) (hB₀ : ∀ ω, 0 ≤ B ω)
    {A D C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hLn : eLpNorm L 12 μ ≤ ENNReal.ofReal A)
    (hBn : eLpNorm B 12 μ ≤ ENNReal.ofReal D) :
    ∃ V : Ω → ℝ, MemLp V 6 μ ∧ eLpNorm V 6 μ ≤ ENNReal.ofReal (C * (1 + A) * D) ∧
      ∀ ω, C * Real.sqrt (L ω) * B ω ≤ V ω ∧ C * L ω * B ω ≤ V ω := by
  let : ENNReal.HolderTriple 12 12 6 := by
    have H : (12 : ℝ).HolderTriple 12 6 := by norm_num [Real.holderTriple_iff]
    simpa only [ENNReal.ofReal_ofNat] using H.ennrealOfReal
  let K := (fun _ : Ω => (1 : ℝ)) + L
  have hK : MemLp K 12 μ := (memLp_const (1 : ℝ)).add hL
  have hKn : eLpNorm K 12 μ ≤ ENNReal.ofReal (1 + A) := by
    apply (eLpNorm_add_le (f := fun _ : Ω => (1 : ℝ)) (g := L) (by norm_num)).trans
    have hconst : eLpNorm (fun _ : Ω => (1 : ℝ)) 12 μ = 1 := by rw [eLpNorm_const (1 : ℝ) (by norm_num) (by exact NeZero.ne _)]; simp
    rw [hconst, ENNReal.ofReal_add zero_le_one hA, ENNReal.ofReal_one]
    exact add_le_add_right hLn 1
  let F := K * B
  have hF : MemLp F 6 μ := hK.smul hB
  have hFn : eLpNorm F 6 μ ≤ ENNReal.ofReal ((1 + A) * D) := by
    rw [ENNReal.ofReal_mul (add_nonneg zero_le_one hA)]
    exact (eLpNorm_smul_le_mul_eLpNorm hK.aestronglyMeasurable hB.aestronglyMeasurable).trans
      (mul_le_mul' hKn hBn)
  let V := C • F
  refine ⟨V, hF.const_smul C, ?_, ?_⟩
  · rw [show V = C • F by rfl, eLpNorm_const_smul, Real.enorm_eq_ofReal hC, mul_assoc,
      ENNReal.ofReal_mul hC]
    exact mul_le_mul_right hFn _
  intro ω
  have hroot : Real.sqrt (L ω) ≤ 1 + L ω := by
    nlinarith only [Real.sq_sqrt (hL₀ ω), sq_nonneg (Real.sqrt (L ω) - 1)]
  have he : V ω = C * ((1 + L ω) * B ω) := rfl
  rw [he, ← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot hC) (hB₀ ω),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC) (hB₀ ω)⟩

end SpontaneousStochasticity.Omit
