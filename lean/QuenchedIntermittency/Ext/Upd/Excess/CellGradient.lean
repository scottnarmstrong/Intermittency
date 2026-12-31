module

public import IntermittentField.Exponents.Second.Det
public import AnomalousScaling.LocalStability.Pairings.Equations
import IntermittentField.Exponents.Projections.Coefficients
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths

/-! # The cell gradient and the enclosing-cube oscillation

The deterministic estimate in the first paragraph of the proof of Lemma 10.7
in `sections/10-bounded.tex:108–111`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency

/-- Apply the mean-gradient estimate on the cell and Caccioppoli two levels above it. -/
theorem qAnnB_cellGradient_le_oscillation (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (ξ : Vec d) (z : Vec d) (n m : ℤ),
        cube z (n + 2) ⊆ cube 0 m →
        sigmaBar M (n + 2) ≤ 6 * sigmaBar M n →
        ∀ H₁ H₂ : Mat d, matTranspose H₁ = -H₁ → matTranspose H₂ = -H₂ →
          let a := coeffField M.nu m ω
          let Z₁ := 1 + homogErrorS (1 / 32) 1 z n (fun p ↦ a p - H₁) (sigmaBar M n)
          let Z₂ := 1 + homogErrorS (1 / 32) 1 z (n + 2) (fun p ↦ a p - H₂) (sigmaBar M (n + 2))
          ∀ u : H1Function (cube 0 m), IsDivFormWeakSolutionOn a (cube 0 m) u 0 →
            u.grad =ᵐ[volume.restrict (cube (0 : Vec d) m)]
              solutionGrad (cube 0 m) (cube_isDomain 0 m) a
                (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 →
            vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube z n) ω) ξ) ≤
              C * (Z₁ * Z₂ ^ 2) * cubeOscillation (cube z (n + 2)) (n + 2) u.toFun := by
  obtain ⟨K, hK, hCacc⟩ := exproj_cacc (d := d)
  refine ⟨Real.sqrt (12 * K), by positivity, ?_⟩
  intro M ω ξ z n m hbig hσ H₁ H₂ hH₁ hH₂ a Z₁ Z₂ u hu hgrad
  have hU (i : ℤ) (hi : i ≤ n + 2) : rotCube (1 : Mat d) z i ⊆ cube 0 m := by
    rw [compare_rotCube_one]
    exact (TwoLevel.chainA_cube_subset z hi).trans hbig
  have hopen (i : ℤ) : IsOpen (rotCube (1 : Mat d) z i) :=
    (rotCube_isDomain (one_mem _) z i).1
  have hell (i : ℤ) (hi : i ≤ n + 2) : IsUniformlyElliptic (rotCube (1 : Mat d) z i) a :=
    compare_isUniformlyElliptic_mono
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) (hU i hi)
  have hsym (i : ℤ) :
      ∀ᵐ p ∂volume.restrict (rotCube (1 : Mat d) z i), symmPart (a p) = M.nu • (1 : Mat d) :=
    Filter.Eventually.of_forall (FirstOrder.osa_symmPart_coeffField M.nu m ω)
  have hn : n ≤ n + 2 := by omega
  have hm := exproj_mean (hell n hn) M.nu_pos (hsym n) hH₁ (Annealed.sigmaBar M n).2
    (le_refl Z₁) (u.restrict (hopen n) (hU n hn))
    (isDivFormWeakSolutionOn_restrict (hopen n) (hU n hn) hu)
  have hE := hCacc z (n + 2) a (hell (n + 2) le_rfl) M.nu M.nu_pos (hsym (n + 2))
    H₂ hH₂ (sigmaBar M (n + 2)) Z₂ (Annealed.sigmaBar M (n + 2)).2 (le_refl Z₂)
    (u.restrict (hopen (n + 2)) (hU (n + 2) le_rfl))
    (isDivFormWeakSolutionOn_restrict (hopen (n + 2)) (hU (n + 2) le_rfl) hu)
    z (by rw [sub_self, norm_zero]; positivity)
  have hQ : cube z n ⊆ cube 0 m := by simpa only [compare_rotCube_one] using hU n hn
  have havg := extwo_cubeMatrix_eq_volumeAverage M m 0 ω ξ hQ
    (ae_restrict_of_ae_restrict_of_subset hQ hgrad)
  have hm' : sigmaBar M n * vecNormSq (volumeAverageVec (cube z n) u.grad) ≤
      2 * Z₁ ^ 2 * (M.nu * volumeAverage (cube z n) (fun p ↦ vecNormSq (u.grad p))) := by
    simpa only [compare_rotCube_one, H1Function.restrict, sigmaBar] using hm
  have hE' : M.nu * volumeAverage (cube z n) (fun p ↦ vecNormSq (u.grad p)) ≤
      K * Z₂ ^ 4 * sigmaBar M (n + 2) * cubeOscillation (cube z (n + 2)) (n + 2) u.toFun ^ 2 := by
    simpa only [compare_rotCube_one, add_sub_cancel_right, H1Function.restrict] using hE
  have hZ₁ : 0 ≤ Z₁ := by
    have := homogErrorS_nonneg (by norm_num : (0 : ℝ) < 1 / 32) 1 z n
      (fun p ↦ a p - H₁) (sigmaBar M n)
    dsimp only [Z₁]
    linarith
  have hosc : 0 ≤ cubeOscillation (cube z (n + 2)) (n + 2) u.toFun :=
    mul_nonneg (zpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)
  have hσ₀ : 0 < sigmaBar M n := (Annealed.sigmaBar M n).2
  rw [← vecNorm_sq_eq_vecNormSq, ← havg] at hm'
  have hprod := hm'.trans (mul_le_mul_of_nonneg_left hE' (by positivity))
  apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
  rw [← pow_two, ← pow_two, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  apply le_of_mul_le_mul_left _ hσ₀
  refine hprod.trans ?_
  calc
    _ ≤ 2 * Z₁ ^ 2 * (K * Z₂ ^ 4 * (6 * sigmaBar M n) *
        cubeOscillation (cube z (n + 2)) (n + 2) u.toFun ^ 2) := by
      gcongr
    _ = _ := by ring

end QuenchedIntermittency
