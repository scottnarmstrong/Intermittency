module

public import AZCondensed.Frozen.Defs.freshPairMatrix
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
import AZCondensed.Frozen.neZero_of_model
import AZCondensed.Local.Response.Geometry
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Model.Basic.Domains
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! Coarse-slope moments from the mean fresh tensor estimate. -/

public section

open MeasureTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open scoped ENNReal BigOperators Matrix.Norms.Elementwise

namespace AZCondensed.Local.Response

variable {d : ℕ}

private theorem slope_moment_algebra {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NeZero d]
    (T : Ω → Mat d) (hT : AEStronglyMeasurable T μ) (ξ : Vec d)
    (r K : ℝ) (hr : 1 ≤ r) (hK : 0 ≤ K)
    (hbound : eLpNorm (fun ω ↦ matrixOperatorNorm (T ω)) (ENNReal.ofReal r) μ ≤
      ENNReal.ofReal K) :
    AEStronglyMeasurable (fun ω ↦ matVecMul (1 + T ω) ξ) μ ∧
    eLpNorm (fun ω ↦ vecNorm (matVecMul (1 + T ω) ξ)) (ENNReal.ofReal r) μ ≤
      ENNReal.ofReal ((1 + K) * vecNorm ξ) := by
  have hmat : Continuous (fun A : Mat d ↦ matVecMul (1 + A) ξ) := by
    refine continuous_pi fun i ↦ ?_
    change Continuous (fun A : Mat d ↦ ∑ j, (1 + A) i j * ξ j)
    apply continuous_finsetSum
    intro j _
    change Continuous (fun A : Mat d ↦ ((1 : Mat d) i j + A i j) * ξ j)
    have h : Continuous (fun A : Mat d ↦ A i j) := by
      change Continuous (fun A : Fin d → Fin d → ℝ ↦ A i j)
      exact (continuous_apply j).comp (continuous_apply i)
    exact (continuous_const.add h).mul continuous_const
  have hs := hmat.comp_aestronglyMeasurable hT
  have hnorm := continuous_vecNorm.comp_aestronglyMeasurable hs
  have hr' : 1 ≤ ENNReal.ofReal r := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
  have hconst : eLpNorm (fun _ : Ω ↦ (1 : ℝ)) (ENNReal.ofReal r) μ = 1 := by
    rw [eLpNorm_const _ (by positivity) (NeZero.ne μ)]
    simp
  refine ⟨hs, ?_⟩
  calc
    _ ≤ eLpNorm (fun ω ↦ vecNorm ξ * (1 + matrixOperatorNorm (T ω)))
        (ENNReal.ofReal r) μ := by
      apply eLpNorm_mono_real hnorm
      intro ω
      rw [Real.norm_eq_abs, abs_of_nonneg (vecNorm_nonneg _), mul_comm]
      refine (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm _ _).trans ?_
      apply mul_le_mul_of_nonneg_right _ (vecNorm_nonneg ξ)
      have ht := matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub
        ((1 : Mat d) + T ω) (1 : Mat d)
      have he : (1 : Mat d) + T ω - (1 : Mat d) = T ω := by abel
      rw [he, matrixOperatorNorm_one] at ht
      exact ht
    _ ≤ ENNReal.ofReal ((1 + K) * vecNorm ξ) := by
      change eLpNorm (vecNorm ξ • ((fun _ : Ω ↦ (1 : ℝ)) +
        (fun ω ↦ matrixOperatorNorm (T ω)))) (ENNReal.ofReal r) μ ≤ _
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (vecNorm_nonneg ξ)]
      calc
        _ ≤ ENNReal.ofReal (vecNorm ξ) * (1 + ENNReal.ofReal K) := by
          gcongr
          exact (eLpNorm_add_le hr').trans (by rw [hconst]; exact add_le_add_right hbound 1)
        _ = _ := by rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hK,
          ← ENNReal.ofReal_mul (vecNorm_nonneg ξ), mul_comm]

/-- Proposition 7.3 (coarse slope moments). The moment of the fresh coarse slope is bounded
uniformly in the local range. -/
theorem coarse_slope_moment_le_of_inputs (J : ℕ) (hJ : 64 ≤ J) (cstar : ℝ)
    (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (fresh_moments : ∃ C C' γ₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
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
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n m L₁ c : ℤ), n + 2 ≤ c → (blockLength γ : ℤ) ≤ m - L₁ →
    (J : ℤ) * blockLength γ ≤ L₁ - c → m - c ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ z z' : Vec d, z ∈ cube 0 (m - 2) → z' - z ∈ cube 0 (L₁ - 2) →
    (∃ k : Fin d → ℤ, z = fun i ↦ (3 : ℝ) ^ (L₁ - 2) * k i) →
    (∃ k : Fin d → ℤ, z' - z = fun i ↦ (3 : ℝ) ^ (c - 2) * k i) →
    cube z' c ⊆ cube z L₁ → cube z L₁ ⊆ cube 0 m →
    ∀ ξ : Vec d, ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
    AEStronglyMeasurable (fun ω ↦ matVecMul (freshPairMatrix M 0 z m L₁ ω) ξ) M.P.toMeasure ∧
    eLpNorm (fun ω ↦ vecNorm (matVecMul (freshPairMatrix M 0 z m L₁ ω) ξ))
      (ENNReal.ofReal (2 * q)) M.P.toMeasure ≤ ENNReal.ofReal (C * vecNorm ξ) := by
  obtain ⟨C, C', γ₀, hC, hC', hγ₀, hγ₀max, hmom⟩ := fresh_moments
  let C₀ : ℝ := max 256 (3 * (J : ℝ))
  have hC₀ : 0 < C₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 256) (le_max_left ..)
  have hCJ : 3 * (J : ℝ) ≤ C₀ := le_max_right ..
  refine ⟨C₀, le_rfl, ?_⟩
  intro A hA
  refine ⟨1 + C' * Real.sqrt (2 * A) * 3, min γ₀ C₀⁻¹, le_add_of_nonneg_right (by positivity),
    lt_min hγ₀ (inv_pos.mpr hC₀), min_le_right .., ?_⟩
  intro γ hγ hγmax p hp hrange M hM hrot n m L₁ c _ hgap hgap' hgapmax z z' hz _ _ _ _ _ ξ q hq hqmax
  have := neZero_of_model M
  have hγquarter : γ ≤ 1 / 4 := hγmax.trans ((min_le_left ..).trans hγ₀max)
  have hh : 0 < (blockLength γ : ℤ) := Int.ceil_pos.2 (mul_pos (by norm_num)
    (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith)).ne))
  have hmL : L₁ < m := by omega
  let g := (m - L₁).toNat
  have hgcast : (g : ℤ) = m - L₁ := Int.toNat_of_nonneg (by omega)
  have hJpos : (0 : ℤ) ≤ J := by positivity
  have hgapnonneg : 0 ≤ L₁ - c := (mul_nonneg hJpos hh.le).trans hgap'
  have hgmax : (g : ℝ) ≤ 3 * (J : ℝ) * blockLength γ := by
    exact_mod_cast (show (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ by omega)
  have hgh : γ * g ≤ C₀ * (γ * blockLength γ) := by
    calc
      _ ≤ γ * (3 * (J : ℝ) * blockLength γ) := mul_le_mul_of_nonneg_left hgmax hγ.le
      _ = (3 * (J : ℝ)) * (γ * blockLength γ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCJ (by positivity)
  have hhreal : 0 ≤ (blockLength γ : ℝ) := by exact_mod_cast hh.le
  have hpγg : p ^ 2 * (γ * g) ≤ 1 := by
    calc
      _ ≤ p ^ 2 * (C₀ * (γ * blockLength γ)) := mul_le_mul_of_nonneg_left hgh (sq_nonneg _)
      _ = C₀ * (p ^ 2 * γ * blockLength γ) := by ring
      _ ≤ C₀ * C₀⁻¹ := mul_le_mul_of_nonneg_left hrange hC₀.le
      _ = 1 := mul_inv_cancel₀ hC₀.ne'
  have hγg : γ * g ≤ 1 := by
    exact (le_mul_of_one_le_left (by positivity) (by nlinarith only [hp])).trans hpγg
  have hqγg : (2 * q) * γ * g ≤ 2 * A := by
    have hpγg' : p * (γ * g) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (show p ≤ p ^ 2 by nlinarith only [hp]) (by positivity)).trans hpγg
    calc
      _ ≤ (2 * (A * p)) * (γ * g) := by rw [mul_assoc]; gcongr
      _ = (2 * A) * (p * (γ * g)) := by ring
      _ ≤ (2 * A) * 1 := mul_le_mul_of_nonneg_left hpγg' (by positivity)
      _ = _ := mul_one _
  have hi := response_cube_interior hz (show L₁ - 2 < m by omega)
  have hU : IsOpen (cube z (L₁ - 2)) := (Model.cube_isDomain z (L₁ - 2)).1
  have hvol : 0 < volume (cube z (L₁ - 2)) := by
    have h := Prelim.volume_cube_toReal z (L₁ - 2)
    exact (ENNReal.toReal_pos_iff.1 (h.symm ▸ (by positivity : 0 < ((3 : ℝ) ^ (L₁ - 2)) ^ d))).1
  obtain ⟨hT, hbound, hB⟩ := hmom γ hγ (hγmax.trans (min_le_left ..)) M hM hrot 0 m g
    (cube z (L₁ - 2)) hU.measurableSet.nullMeasurableSet hi.1 hvol hi.2 (2 * q) (by linarith)
  have hb : C' * Real.sqrt (2 * q * γ * g) * (3 : ℝ) ^ (γ * g) ≤
      C' * Real.sqrt (2 * A) * 3 := by
    gcongr
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hγg
  exact slope_moment_algebra _ hT ξ (2 * q) _ (by linarith) (by positivity)
    (hbound.trans (ENNReal.ofReal_le_ofReal (hB.trans hb)))

end AZCondensed.Local.Response
