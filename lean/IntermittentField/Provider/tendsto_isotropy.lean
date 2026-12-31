module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height
public import MatrixChaos.Frozen.Defs.IsSphericalHarmonic
public import MatrixChaos.Frozen.Defs.angularEigenvalue
public import MatrixChaos.Frozen.Defs.radialHarmonic
import IntermittentField.Frozen.tendsto_cell_uniform
import IntermittentField.Isotropy.Viscous.Growth
import MatrixChaos.Frozen.exists_isSlBrownian
import MatrixChaos.Frozen.integral_radialHarmonic_brownianSL

/-! # Proof of `IntermittentField.tendsto_isotropy` (Corollary 3.10, `ν > 0`)

`sections/01-statements.tex:361-371`, proof `06:144-146`: Corollary 3.7(a) (`tendsto_cell_uniform`)
is applied to `A ↦ g (Z A.1)`, `g = radialHarmonic p h` (continuous, of polynomial growth); the
Brownian side is `integral_radialHarmonic_brownianSL`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal
open IntermittentField.Isotropy

namespace IntermittentField.Provider

noncomputable section

/-- Corollary 3.10, (e.isotropy.general), at `ν > 0`:
`E ⨍_Q g(Z_Q) → e^{A_d(p,j)λ} g(η)` for `Z_Q = 𝔹_Q η` and for `Z_Q = 𝔹_Qᵗ η`. -/
theorem tendsto_isotropy (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (η : Vec d) (hη : Book.Ch02.vecNorm η = 1) (p : ℝ) (hp : 0 < p) (j : ℕ)
    (h : (Fin d → ℝ) → ℝ) (hh : MatrixChaos.IsSphericalHarmonic j h) :
    haveI : NeZero d := ⟨by omega⟩
    let B : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → Mat d := fun N y ω ↦
      cubeMatrix (M N).nu_pos (m N) 0 (cube (latticePt (n N) y) (n N)) ω
    ∀ Z : Mat d → Vec d, (Z = fun A ↦ matVecMul A η) ∨ (Z = fun A ↦ matVecMul (matTranspose A) η) →
      (∀ᶠ N in atTop, ∀ y ∈ cellIndex d (n N) (m N - 2), Integrable (fun ω ↦ MatrixChaos.radialHarmonic p h (Z (B N y ω)))
        (M N).P.toMeasure) ∧
      Tendsto (fun N ↦ ∫ ω, cellAvg (cellIndex d (n N) (m N - 2))
          (fun y ↦ MatrixChaos.radialHarmonic p h (Z (B N y ω))) ∂(M N).P.toMeasure) atTop
        (𝓝 (Real.exp (MatrixChaos.angularEigenvalue d p j * lam) *
          MatrixChaos.radialHarmonic p h η)) := by
  have : NeZero d := ⟨by omega⟩
  intro B Z hZ
  have hη0 : η ≠ 0 := by
    rintro rfl
    simp [Book.Ch02.vecNorm] at hη
  obtain ⟨hcont, hgrow⟩ := continuous_and_growth_radialHarmonic hh hp η Z hZ
  obtain ⟨Ω₀, _, P₀, G₀, hP₀, hG₀⟩ := MatrixChaos.exists_isSlBrownian hd
    (σS2 := 1 / 2) (σΩ2 := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨-, -, c3⟩ := IntermittentField.tendsto_cell_uniform d hd cstar hcstar R γ hγ hγ0
    M hM hRot m n hn hϱ lam hlam hlim Ω₀ P₀ G₀ hG₀
  obtain ⟨hI, -, hL⟩ := c3 _ hcont hgrow
  refine ⟨hI, ?_⟩
  convert hL using 2
  obtain ⟨h1, h2, h3, h4⟩ := MatrixChaos.integral_radialHarmonic_brownianSL hd hG₀ p hh hη0
    lam.toNNReal
  rw [Real.coe_toNNReal _ hlam] at h4
  rcases hZ with rfl | rfl
  · exact h4.symm
  · exact (h3.trans h4).symm

end

end IntermittentField.Provider
