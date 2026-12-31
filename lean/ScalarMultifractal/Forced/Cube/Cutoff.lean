module

public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Prelim.Defs.Paths
public import AnomalousScaling.Prelim.Defs.Size
public import AnomalousScaling.Frozen.Defs.IsShellModel
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Root.ExpA.Far
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Frozen.pathError_eq_cubeError
import ScalarMultifractal.Forced.Cube.Load

/-! # One good cube with a load, for a cutoff field (Lemma 13.2)

Source: `sections/14-forced.tex:62-70`. `loadedCube_bounds` is Lemma 13.2(a)-(c) for a cutoff field
`a_m` on a cube with `e(x + □_r; m) ≤ 1`, so with `Z = 2`; `loadedCube_gamma` is 13.2(d) in real
numbers. `loadedCube_osc_energy` has the clauses (b) and (c) with (d) inserted. All the constants
depend on `d` only. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.FirstOrder IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- Lemma 13.2(a)-(c) for `a_m` on `x + □_r` with `e(x + □_r; m) ≤ 1`. -/
theorem loadedCube_bounds (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (x : Vec d) {r m : ℤ}, r ≤ m →
      pathError M.nu (sigmaBar M) ∅ 1 ω x r m ≤ 1 →
      ∀ (φ : H1Function (cube x r)) (g : Vec d → Vec d), MemVectorL2 (cube x r) g →
      fracSeminorm (1 / 4) (cube x r) g ≠ ⊤ → IsDivFormWeakSolutionOn (coeffField M.nu m ω)
        (cube x r) φ g →
      let E := volumeAverage (cube x r) fun y ↦ M.nu * vecNormSq (φ.grad y)
      let Γ := (sigmaBar M r)⁻¹ * (3 : ℝ) ^ ((r : ℝ) / 2) *
        (fracSeminorm (1 / 4) (cube x r) g).toReal ^ 2
      ENNReal.ofReal (sigmaBar M r * (3 : ℝ) ^ (-((r : ℝ) / 2))) * besovNegSeminorm (1 / 4) 1 x r
        φ.grad ^ 2 ≤
          ENNReal.ofReal (C * (E + Γ)) ∧
      sigmaBar M r * cubeOscillation (cube x r) r φ.toFun ^ 2 ≤ C * (E + Γ) ∧
      volumeAverage (cube x (r - 2)) (fun y ↦ M.nu * vecNormSq (φ.grad y)) ≤
        C * (sigmaBar M r * cubeOscillation (cube x r) r φ.toFun ^ 2 + Γ) := by
  obtain ⟨C, hC, H⟩ := foCube_load d
  refine ⟨C * 2 ^ 7, by linarith only [hC], ?_⟩
  intro M ω x r m hrm he φ g hg hfin hφ E Γ
  have hσ : 0 < sigmaBar M r := (Annealed.sigmaBar M r).2
  rw [pathError_eq_cubeError M ∅ ω x hrm, pathCentre_empty] at he
  have hs (y ζ : Vec d) : vecDot ζ (matVecMul (coeffField M.nu m ω y) ζ) = M.nu * vecNormSq ζ := by
    rw [← vecDot_matVecMul_symmPart, osa_symmPart_coeffField]
    simp only [matVecMul, vecNormSq, vecDot, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one,
      mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h := H x r _ M.nu _ 2 _ M.nu_pos hσ
    (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain x r).2.1) hs
    (Root.rootCutoffShift_isSkew M.nu 1 x r m ω)
    ((add_le_add le_rfl he).trans_eq one_add_one_eq_two) φ g hg hfin hφ
  have hE : 0 ≤ E := mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
    (integral_nonneg fun _ ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _))
  have hEΓ : 0 ≤ E + Γ := add_nonneg hE (by positivity)
  have h4 : C * 2 ^ 4 * (E + Γ) ≤ C * 2 ^ 7 * (E + Γ) :=
    mul_le_mul_of_nonneg_right (by linarith only [hC]) hEΓ
  exact ⟨h.1.trans (ENNReal.ofReal_le_ofReal h4), h.2.1.trans h4, h.2.2⟩

/-- Lemma 13.2(d) in real numbers: `Γ ≤ C σ̄_r Φ²` for a load of size `δ_r(x + □_r; g) ≤ Φ`. -/
theorem loadedCube_gamma (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ABKModel d) (x : Vec d) (r : ℤ) (g : Vec d → Vec d) (Φ : ℝ), 0 ≤ Φ →
      sizeDelta (sigmaBar M) r (cube x r) g ≤ ENNReal.ofReal Φ →
      fracSeminorm (1 / 4) (cube x r) g ≠ ⊤ ∧
        (sigmaBar M r)⁻¹ * (3 : ℝ) ^ ((r : ℝ) / 2) * (fracSeminorm (1 / 4) (cube x r) g).toReal ^
          2 ≤
          C * (sigmaBar M r * Φ ^ 2) := by
  obtain ⟨C, hC, H⟩ := foCube_gamma d
  refine ⟨C, hC, fun M x r g Φ hΦ hg ↦ ?_⟩
  have hσ : 0 < sigmaBar M r := (Annealed.sigmaBar M r).2
  have hc : 0 < (sigmaBar M r)⁻¹ * (3 : ℝ) ^ ((r : ℝ) / 2) := by positivity
  have h := (H (sigmaBar M) x r g hσ).trans (mul_le_mul' le_rfl (pow_le_pow_left' hg 2))
  have hne : ENNReal.ofReal (C * sigmaBar M r) * ENNReal.ofReal Φ ^ 2 ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hfin : fracSeminorm (1 / 4) (cube x r) g ≠ ⊤ := fun ht ↦ by
    rw [ht, ENNReal.top_pow two_ne_zero, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne',
      top_le_iff] at h
    exact hne h
  have h' := ENNReal.toReal_mono hne h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hc.le,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hΦ] at h'
  exact ⟨hfin, h'.trans_eq (mul_assoc _ _ _)⟩

/-- Lemma 13.2(b), (c), (d) on a cube with `e(x + □_r; m) ≤ 1` and a load of size at most `Φ`:
`σ̄_r M(x + □_r; φ)² ≤ C (⨍ ν|∇φ|² + σ̄_r Φ²)` and
`⨍_{x + □_{r-2}} ν|∇φ|² ≤ C σ̄_r (M(x + □_r; φ)² + Φ²)`. -/
theorem loadedCube_osc_energy (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (x : Vec d) {r m : ℤ}, r ≤ m →
      pathError M.nu (sigmaBar M) ∅ 1 ω x r m ≤ 1 →
      ∀ (φ : H1Function (cube x r)) (g : Vec d → Vec d), MemVectorL2 (cube x r) g →
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube x r) φ g →
      ∀ Φ : ℝ, 0 ≤ Φ → sizeDelta (sigmaBar M) r (cube x r) g ≤ ENNReal.ofReal Φ →
        sigmaBar M r * cubeOscillation (cube x r) r φ.toFun ^ 2 ≤
          C * (volumeAverage (cube x r) (fun y ↦ M.nu * vecNormSq (φ.grad y)) +
            sigmaBar M r * Φ ^ 2) ∧
        volumeAverage (cube x (r - 2)) (fun y ↦ M.nu * vecNormSq (φ.grad y)) ≤
          C * (sigmaBar M r * (cubeOscillation (cube x r) r φ.toFun ^ 2 + Φ ^ 2)) := by
  obtain ⟨C₁, hC₁, H₁⟩ := loadedCube_bounds d
  obtain ⟨C₂, hC₂, H₂⟩ := loadedCube_gamma d
  refine ⟨C₁ * C₂, one_le_mul_of_one_le_of_one_le hC₁ hC₂,
    fun M ω x r m hrm he φ g hg hφ Φ hΦ hload ↦ ?_⟩
  obtain ⟨hfin, hΓ⟩ := H₂ M x r g Φ hΦ hload
  obtain ⟨-, h₁, h₂⟩ := H₁ M ω x hrm he φ g hg hfin hφ
  have key {a b X : ℝ} (ha : 0 ≤ a) (hb : b ≤ C₂ * X) : C₁ * (a + b) ≤ C₁ * C₂ * (a + X) :=
    (mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left ha hC₂) hb)
      (zero_le_one.trans hC₁)).trans_eq (by ring)
  refine ⟨h₁.trans (key ?_ hΓ), h₂.trans ((key ?_ hΓ).trans_eq (by ring))⟩
  · exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (integral_nonneg fun _ ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _))
  · exact mul_nonneg (Annealed.sigmaBar M r).2.le (sq_nonneg _)

end ScalarMultifractal.Forced
