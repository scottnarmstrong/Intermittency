module

public import AZCondensed.Local.Response.GradientAverage
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
import AZCondensed.Local.Response.FreshResponse
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Local.Response.Geometry
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8

/-! The auxiliary moment estimate for the fresh gradient about its coarse average. -/

public section

open MeasureTheory Homogenization Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open scoped ENNReal BigOperators Matrix.Norms.Elementwise

namespace AZCondensed.Local.Response

variable {d : ℕ}

private theorem fresh_zero_fluctuation (M : ABKModel d) (m : ℤ) (e : Vec d)
    (ω : ℤ → ShellField d) :
    normalizedL2On (cube (0 : Vec d) m) (fun x ↦ vecNorm
      (e - matVecMul (freshPairMatrix M 0 0 m m ω) e + matVecMul (freshTensor M 0 m 0 ω x) e)) = 0 := by
  have ht : freshTensor M 0 m 0 ω =ᵐ[volume.restrict (cube (0 : Vec d) m)] 0 := by
    have hc : ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) m), ∀ j : Fin d,
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient
          (freshSolutionZeroTrace M 0 m 0 ω (Pi.single j 1))) x = 0 := by
      apply ae_all_iff.2
      intro j
      rw [freshSolutionZeroTrace_zero_gap, map_zero, map_zero]
      exact Lp.coeFn_zero _ _ _
    exact hc.mono fun _ hx ↦ Matrix.ext fun i j ↦ congrFun (hx j) i
  have hU : cube (0 : Vec d) (m - 2) ⊆ cube 0 m :=
    (Prelim.cube_subset_cube_iff (by omega) _ _).2 (by
      simp only [sub_self, norm_zero, mul_zero, sub_nonneg]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega))
  have hM : freshPairMatrix M 0 0 m m ω = 1 := by
    rw [freshPairMatrix, sub_self, Int.toNat_zero]
    suffices volumeAverageMat (cube (0 : Vec d) (m - 2)) (freshTensor M 0 m 0 ω) = 0 by rw [this, add_zero]
    ext i j
    unfold volumeAverageMat volumeAverage
    have htU : ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) (m - 2)),
        freshTensor M 0 m 0 ω x = (0 : Mat d) := ae_mono (Measure.restrict_mono hU le_rfl) ht
    rw [integral_eq_zero_of_ae (htU.mono
      fun x hx ↦ congrFun (congrFun hx i) j), mul_zero]
    rfl
  unfold normalizedL2On volumeAverage
  rw [hM, show matVecMul (1 : Mat d) e = e from Matrix.one_mulVec e]
  have hi : (∫ x in cube (0 : Vec d) m,
      vecNorm (e - e + matVecMul (freshTensor M 0 m 0 ω x) e) ^ 2) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ht] with x hx
    change freshTensor M 0 m 0 ω x = (0 : Mat d) at hx
    rw [hx, sub_self, show matVecMul (0 : Mat d) e = 0 from Matrix.zero_mulVec e, add_zero]
    simp [vecNorm]
  rw [hi, mul_zero, Real.sqrt_zero]

/-- Equation (7.32). The fresh gradient fluctuates about its coarse average by order √(q γ). -/
theorem fresh_gradient_fluctuation_le_of_inputs (J : ℕ) (cstar : ℝ)
    (fresh_increment : ∃ C C' γ₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ (γ : ℝ), 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m : ℤ) (g : ℕ) (x y : cube z m),
    (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x.1 - a)) →
    (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (y.1 - a)) →
    Book.Ch02.vecNorm (x.1 - y.1) ≤ Real.sqrt d * (3 : ℝ) ^ (m - (g : ℤ)) →
    ∀ q : ℝ, 1 ≤ q →
    let B := C * Real.sqrt (q * γ) *
      ∑ j ∈ Finset.Icc 1 g, (3 : ℝ) ^ (-(1 - γ) * (j : ℝ))
    AEStronglyMeasurable (fun ω ↦ freshTensorAt M z m g ω x - freshTensorAt M z m g ω y) M.P.toMeasure ∧
    eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm
        (freshTensorAt M z m g ω x - freshTensorAt M z m g ω y))
        (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal B ∧
      B ≤ C' * Real.sqrt (q * γ)) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n m : ℤ) (g : ℕ), n + 2 ≤ m - (g : ℤ) →
    (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ z : Vec d, z ∈ cube 0 (m - 2) →
    (∃ k : Fin d → ℤ, z = fun i ↦ (3 : ℝ) ^ (m - (g : ℤ) - 2) * k i) →
    ∀ e : Vec d, vecNorm e = 1 → ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
    let L : ℤ := m - g
    eLpNorm (fun ω ↦ normalizedL2On (cube z L) (fun x ↦ vecNorm
      (e - matVecMul (freshPairMatrix M 0 z m L ω) e + matVecMul (freshTensor M 0 m g ω x) e)))
      (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  obtain ⟨C, C', γ₀, _, hC', hγ₀, _, hinc⟩ := fresh_increment
  let C₀ : ℝ := max 256 (3 * (J : ℝ))
  have hC₀ : 0 < C₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 256) (le_max_left ..)
  refine ⟨C₀, le_rfl, fun A hA ↦ ⟨1 + C' * Real.sqrt 2, min γ₀ C₀⁻¹,
    le_add_of_nonneg_right (by positivity), lt_min hγ₀ (inv_pos.mpr hC₀), min_le_right .., ?_⟩⟩
  intro γ hγ hγmax p hp _ M hM hrot n m g hn hg z hz hzgrid e he q hq hqmax L
  by_cases hg0 : g = 0
  · subst g
    simp only [Nat.cast_zero, sub_zero] at hzgrid
    obtain rfl := response_center_eq_zero_of_grid hz hzgrid
    simp only [L, Nat.cast_zero, sub_zero]
    simp_rw [fresh_zero_fluctuation M m e]
    rw [eLpNorm_fun_zero]
    exact zero_le
  have hL : L < m := by dsimp [L]; omega
  have hW : cube z (L - 2) ⊆ cube z L :=
    (Prelim.cube_subset_cube_iff (by omega) _ _).2 (by
      simp only [sub_self, norm_zero, mul_zero, sub_nonneg]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega))
  have hV := response_cube_interior hz hL
  let r := max q 2
  have hB (x y : cube (0 : Vec d) m) (hx : x.1 ∈ cube z L) (hy : y.1 ∈ cube z (L - 2)) :
      eLpNorm (fun ω ↦ matrixOperatorNorm (freshTensorAt M 0 m g ω x - freshTensorAt M 0 m g ω y))
        (ENNReal.ofReal r) M.P.toMeasure ≤ ENNReal.ofReal (C' * Real.sqrt (r * γ)) := by
    obtain ⟨_, h1, h2⟩ := hinc γ hγ (hγmax.trans (min_le_left ..)) M hM hrot 0 m g x y
      (hV.2 _ hx) (hV.2 _ (hW hy)) (response_cube_diameter_le hx (hW hy)) r (hq.trans (le_max_left ..))
    exact h1.trans (ENNReal.ofReal_le_ofReal h2)
  refine (fresh_loaded_gradient_fluctuation_le M m L g z e he hV.1 hW (by simp [L])
    (zero_lt_one.trans_le hq) (le_max_left ..) (le_max_right ..) hB).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hrq : r ≤ 2 * q := max_le (by linarith) (by linarith)
  have hrsq : Real.sqrt (r * γ) ≤ Real.sqrt 2 * Real.sqrt (q * γ) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hrq hγ.le)
  calc
    _ ≤ C' * (Real.sqrt 2 * Real.sqrt (q * γ)) := mul_le_mul_of_nonneg_left hrsq hC'.le
    _ = (C' * Real.sqrt 2) * Real.sqrt (q * γ) := by ring
    _ ≤ _ := by gcongr; linarith

end AZCondensed.Local.Response
