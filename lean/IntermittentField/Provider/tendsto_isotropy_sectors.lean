module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height
import IntermittentField.Frozen.tendsto_isotropy
import IntermittentField.Isotropy.Viscous.Harmonics

/-! # Proof of `IntermittentField.tendsto_isotropy_sectors` (Corollary 3.10, `ν > 0`)

`sections/01-statements.tex:361-371`, proof `06:146`: the three averages are `tendsto_isotropy` for
`(p, j) = (2, 0)`, `(2, 2)`, `(3, 1)`, with the spherical harmonics `1`, `θ·Hθ`, `w·θ`, and the
eigenvalues of `angularEigenvalue`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal
open IntermittentField.Isotropy

namespace IntermittentField.Provider

noncomputable section

/-- Corollary 3.10, (e.isotropy.sectors), at `ν > 0`: for symmetric `H` with `tr H = 0` and unit
`w`, `⟨Z·HZ⟩/⟨|Z|²⟩ → e^{−dβλ} η·Hη` and `⟨|Z|²(w·Z)⟩/⟨|Z|²⟩^{3/2} → e^{−(d−2)λ/(2(d+2))} (w·η)`,
for `Z_Q = 𝔹_Q η` and for `Z_Q = 𝔹_Qᵗ η`. -/
theorem tendsto_isotropy_sectors (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (η : Vec d) (hη : Book.Ch02.vecNorm η = 1) (H : Mat d) (hH : H.transpose = H)
    (hH0 : Matrix.trace H = 0) (w : Vec d) (hw : Book.Ch02.vecNorm w = 1) :
    haveI : NeZero d := ⟨by omega⟩
    let B : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → Mat d := fun N y ω ↦
      cubeMatrix (M N).nu_pos (m N) 0 (cube (latticePt (n N) y) (n N)) ω
    ∀ Z : Mat d → Vec d, (Z = fun A ↦ matVecMul A η) ∨ (Z = fun A ↦ matVecMul (matTranspose A) η) →
      let avg : ℕ → (Vec d → ℝ) → ℝ := fun N f ↦
        ∫ ω, cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦ f (Z (B N y ω))) ∂(M N).P.toMeasure
      Tendsto (fun N ↦ avg N (fun z ↦ vecDot z (matVecMul H z)) / avg N (fun z ↦ vecDot z z))
        atTop (𝓝 (Real.exp (-(d * ((d + 1) / ((d - 1) * (d + 2))) * lam)) *
          vecDot η (matVecMul H η))) ∧
      Tendsto (fun N ↦ avg N (fun z ↦ vecDot z z * vecDot w z) /
          avg N (fun z ↦ vecDot z z) ^ (3 / 2 : ℝ))
        atTop (𝓝 (Real.exp (-((d - 2) * lam / (2 * (d + 2)))) * vecDot w η)) := by
  have _ := And.intro hH hw
  have : NeZero d := ⟨by omega⟩
  intro B Z hZ avg
  have key : ∀ (p : ℝ) (hp : 0 < p) (j : ℕ) (h : (Fin d → ℝ) → ℝ)
      (hh : MatrixChaos.IsSphericalHarmonic j h) (f : Vec d → ℝ),
      f = MatrixChaos.radialHarmonic p h →
      Tendsto (fun N ↦ avg N f) atTop (𝓝 (Real.exp (MatrixChaos.angularEigenvalue d p j * lam) *
        MatrixChaos.radialHarmonic p h η)) := by
    intro p hp j h hh f hf
    subst hf
    exact (IntermittentField.tendsto_isotropy d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hn hϱ lam hlam hlim
      η hη p hp j h hh Z hZ).2
  have hq := isSphericalHarmonic_quad H hH0
  have hdot := isSphericalHarmonic_dot w
  have hη1 := vecDot_self_eq_one hη
  have k0 := key 2 two_pos 0 _ isSphericalHarmonic_one _ radialHarmonic_two_zero.symm
  have k1 := key 2 two_pos 2 _ hq _ (radialHarmonic_two_two H).symm
  have k3 := key 3 three_pos 1 _ hdot _ (radialHarmonic_three_one w).symm
  simp only [radialHarmonic_two_zero, angularEigenvalue_two_zero hd, hη1, mul_one] at k0
  simp only [radialHarmonic_two_two] at k1
  simp only [radialHarmonic_three_one, hη1, one_mul] at k3
  have hA2 := angularEigenvalue_two_two hd
  have hA3 := angularEigenvalue_three_one hd
  have e1 : Real.exp (-(d * ((d + 1) / ((d - 1) * (d + 2))) * lam)) =
      Real.exp (MatrixChaos.angularEigenvalue d 2 2 * lam) / Real.exp (1 * lam) := by
    rw [← Real.exp_sub]
    congr 1
    linear_combination (-lam) * hA2
  have e2 : Real.exp (-((d - 2) * lam / (2 * (d + 2)))) =
      Real.exp (MatrixChaos.angularEigenvalue d 3 1 * lam) / Real.exp (1 * lam) ^ (3 / 2 : ℝ) := by
    rw [← Real.exp_mul, ← Real.exp_sub]
    congr 1
    linear_combination (-lam) * hA3
  refine ⟨?_, ?_⟩
  · convert k1.div k0 (Real.exp_pos _).ne' using 2
    rw [e1]; ring
  · convert k3.div (k0.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 2)))
      (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne' using 2
    rw [e2]; ring

end

end IntermittentField.Provider
