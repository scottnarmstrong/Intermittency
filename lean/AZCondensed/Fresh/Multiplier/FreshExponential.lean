module

public import AZCondensed.Frozen.Defs.freshTensor
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.molecularRatio
public import Homogenization.CoarseGraining.Definitions
import AZCondensed.Fresh.Multiplier.Exponential
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! The exponential moment of the normalized fresh vector contraction. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal BigOperators Matrix.Norms.Elementwise

namespace AZCondensed.Fresh.Multiplier

variable {d : ℕ}

private theorem transpose_mulVec_norm_le (A : Mat d) (v : Vec d) :
    Book.Ch02.vecNorm (matVecMul A.transpose v) ≤
      Book.Ch02.matrixOperatorNorm A * Book.Ch02.vecNorm v := by
  have he : Book.Ch02.matrixOperatorNorm A.transpose = Book.Ch02.matrixOperatorNorm A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A]
    change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (star A)‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint.norm_map]
  rw [← he]
  exact Book.Ch02.vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm A.transpose v

/-- Equation (4.34). Uniform exponential integrability of the fresh average applied to a unit
vector; the moment input is the full average moment estimate. -/
theorem exists_integral_exp_fresh_vector_le_of_inputs
    (J : ℕ) (cstar : ℝ) (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (fresh_moments :
      ∃ C C' γ₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ (γ : ℝ), 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z : Vec d) (m : ℤ) (g : ℕ) (U : Set (Vec d)),
        NullMeasurableSet U volume → U ⊆ cube z m → 0 < volume U →
      (∀ x ∈ U, ∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x - a)) →
      ∀ q : ℝ, 1 ≤ q →
      let L : ℤ := m - g
      let B := C * Real.sqrt q * (sigmaBar M L)⁻¹ *
        Real.sqrt (∑ k ∈ Finset.Ioc L m, (3 : ℝ) ^ (2 * γ * k))
      AEStronglyMeasurable (fun ω ↦ volumeAverageMat U (freshTensor M z m g ω)) M.P.toMeasure ∧
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (volumeAverageMat U (freshTensor M z m g ω)))
          (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal B ∧
        B ≤ C' * Real.sqrt (q * γ * g) * (3 : ℝ) ^ (γ * g)) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ lam : ℝ, 0 ≤ lam →
      ∀ (m : ℤ) (g : ℕ) (p : ℝ) (U : Set (Vec d)) (η : Vec d),
        1 ≤ g → (g : ℝ) ≤ 3 * J * (blockLength γ : ℝ) →
        2 ≤ p → p ^ 2 * γ * g ≤ 1 →
        molecularRatio M.nu γ cstar (m - g) ≤ lam / (blockLength γ : ℝ) →
        NullMeasurableSet U volume → U ⊆ cube (0 : Vec d) m → 0 < volume U →
        (∀ x ∈ U, ∀ a ∈ frontier (cube (0 : Vec d) m),
          (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x - a)) →
        (∀ x ∈ U, ∀ y ∈ U, Book.Ch02.vecNorm (x - y) ≤
          Real.sqrt d * (3 : ℝ) ^ (m - (g : ℤ))) →
        Book.Ch02.vecNorm η = 1 →
        let X (ω : ℤ → ShellField d) := matVecMul (volumeAverageMat U (freshTensor M 0 m g ω)).transpose η
        Integrable (fun ω ↦ Real.exp (2 * p * Book.Ch02.vecNorm (X ω))) M.P.toMeasure ∧
        (∫ ω, Real.exp (2 * p * Book.Ch02.vecNorm (X ω)) ∂M.P.toMeasure) ≤ C := by
  obtain ⟨C₀, C₁, γ₀, _hC₀, hC₁, hγ₀, hγ₀4, hm⟩ := fresh_moments
  obtain ⟨C, hC, hExp⟩ := exists_integral_exp_le_of_moment_growth (6 * C₁)
  refine ⟨C, γ₀, hC, hγ₀, hγ₀4, ?_⟩
  intro γ hγ hγmax M hM hrot lam _hlam m g p U η _hg _hgmax hp hpg _hrho hU hsub hvol hint _hdiam hη X
  let μ := M.P.toMeasure
  let A (ω : ℤ → ShellField d) := volumeAverageMat U (freshTensor M 0 m g ω)
  let Y (ω : ℤ → ShellField d) := Book.Ch02.matrixOperatorNorm (A ω)
  have hA := (hm γ hγ hγmax M hM hrot 0 m g U hU hsub hvol hint 1 le_rfl).1
  have hp0 : 0 < p := by linarith
  have hpg' : p ^ 2 * (γ * g) ≤ 1 := by linarith only [hpg]
  have hscale : p * Real.sqrt (γ * g) ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, Real.sq_sqrt (by positivity), one_pow]
    exact hpg'
  have hγg : γ * g ≤ 1 := by
    calc
      _ = 1 * (γ * g) := by ring
      _ ≤ p ^ 2 * (γ * g) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ ≤ 1 := hpg'
  have hpow : (3 : ℝ) ^ (γ * g) ≤ 3 := by
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hγg).trans_eq (Real.rpow_one 3)
  have hmoment (n : ℕ) (hn : 1 ≤ n) :
      Integrable (fun ω ↦ (2 * p * Y ω) ^ n) μ ∧
      (∫ ω, (2 * p * Y ω) ^ n ∂μ) ^ (1 / (n : ℝ)) ≤ 6 * C₁ * Real.sqrt n := by
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega : n ≠ 0)
    have hne : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    obtain ⟨_, h1, h2⟩ := hm γ hγ hγmax M hM hrot 0 m g U hU hsub hvol hint n (by exact_mod_cast hn)
    rw [ENNReal.ofReal_natCast] at h1
    have hbound := h1.trans (ENNReal.ofReal_le_ofReal h2)
    have hLp : MemLp Y n μ := memLp_iff.mpr (hbound.trans_lt ENNReal.ofReal_lt_top)
    have hbound' : (∫ ω, Y ω ^ n ∂μ) ^ (1 / (n : ℝ)) ≤
        C₁ * Real.sqrt ((n : ℝ) * γ * g) * (3 : ℝ) ^ (γ * g) := by
      change eLpNorm Y n μ ≤ _ at hbound
      rw [hLp.eLpNorm_eq_integral_rpow_norm hne (by simp), ENNReal.toReal_natCast, ← one_div] at hbound
      have hYnon (ω : ℤ → ShellField d) : ‖Y ω‖ = Y ω :=
        Real.norm_of_nonneg (Book.Ch02.matrixOperatorNorm_nonneg _)
      simp_rw [Real.rpow_natCast, hYnon] at hbound
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hbound
    have hi : Integrable (fun ω ↦ Y ω ^ n) μ := by
      have hYnon (ω : ℤ → ShellField d) : ‖Y ω‖ = Y ω :=
        Real.norm_of_nonneg (Book.Ch02.matrixOperatorNorm_nonneg _)
      simpa only [hYnon] using
        hLp.integrable_norm_pow (show n ≠ 0 by omega)
    simp_rw [show ∀ ω, (2 * p * Y ω) ^ n = (2 * p) ^ n * Y ω ^ n from fun ω ↦ mul_pow ..]
    refine ⟨hi.const_mul _, ?_⟩
    rw [integral_const_mul, Real.mul_rpow (by positivity)
      (integral_nonneg fun ω ↦ pow_nonneg (Book.Ch02.matrixOperatorNorm_nonneg (A ω)) _),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 2 * p)]
    rw [show (n : ℝ) * (1 / (n : ℝ)) = 1 by field_simp, Real.rpow_one]
    rw [show (n : ℝ) * γ * g = n * (γ * g) by ring, Real.sqrt_mul (Nat.cast_nonneg n)] at hbound'
    calc
      _ ≤ 2 * p * (C₁ * (Real.sqrt n * Real.sqrt (γ * g)) * (3 : ℝ) ^ (γ * g)) :=
        mul_le_mul_of_nonneg_left hbound' (by positivity)
      _ = 2 * C₁ * Real.sqrt n * (p * Real.sqrt (γ * g)) * (3 : ℝ) ^ (γ * g) := by ring
      _ ≤ 2 * C₁ * Real.sqrt n * 1 * 3 := by gcongr
      _ = _ := by ring
  obtain ⟨hi, hI⟩ := hExp (fun ω ↦ 2 * p * Y ω)
    (fun ω ↦ mul_nonneg (by positivity) (Book.Ch02.matrixOperatorNorm_nonneg _)) hmoment
  have hX : AEStronglyMeasurable (fun ω ↦ Book.Ch02.vecNorm (X ω)) μ := by
    have hc : Continuous (fun A : Mat d ↦ matVecMul A.transpose η) :=
      continuous_id.matrix_transpose.matrix_mulVec continuous_const
    exact (continuous_norm.comp ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp hc)).comp_aestronglyMeasurable hA
  have hdom (ω : ℤ → ShellField d) : Real.exp (2 * p * Book.Ch02.vecNorm (X ω)) ≤
      Real.exp (2 * p * Y ω) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [hη, mul_one] using transpose_mulVec_norm_le (A ω) η
  have hif := hi.mono_nonneg
    (Real.continuous_exp.comp_aestronglyMeasurable (hX.const_mul _))
    (.of_forall fun _ ↦ Real.exp_nonneg _) (.of_forall hdom)
  exact ⟨hif, (integral_mono hif hi hdom).trans hI⟩

end AZCondensed.Fresh.Multiplier
