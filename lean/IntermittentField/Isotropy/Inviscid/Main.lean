module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import MatrixChaos.Frozen.Defs.IsSphericalHarmonic
public import MatrixChaos.Frozen.Defs.angularEigenvalue
public import MatrixChaos.Frozen.Defs.radialHarmonic
import IntermittentField.Frozen.exists_isEnergyMeasure
import IntermittentField.Frozen.tendsto_cell_uniform_inviscid
import IntermittentField.Isotropy.Viscous.Growth
import MatrixChaos.Frozen.exists_isSlBrownian
import MatrixChaos.Frozen.integral_radialHarmonic_brownianSL

/-! # Return to isotropy at `ν = 0`: the general form (Corollary 3.10)

Proof of `tendsto_isotropy_inviscid` (`sections/01-statements.tex:361-371`; proof `09:6`):
`tendsto_cell_uniform_inviscid` is applied to `A ↦ g (Z A.1)`, `g = radialHarmonic p h`. The energy
measures `Mγ N` exist for large `N` by `exists_isEnergyMeasure`; the Brownian side is
`integral_radialHarmonic_brownianSL`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace IntermittentField.Isotropy

noncomputable section

theorem tendsto_isotropy_inviscid_main (d : ℕ) (hd : 2 ≤ d)
    (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height 0 (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (η : Vec d) (hη : Book.Ch02.vecNorm η = 1) (p : ℝ) (hp : 0 < p) (j : ℕ)
    (h : (Fin d → ℝ) → ℝ) (hh : MatrixChaos.IsSphericalHarmonic j h) :
    haveI : NeZero d := ⟨by omega⟩
    let B : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → Mat d := fun N y ω ↦
      inviscidCellMatrix (m N) (latticePt (n N) y) (n N) ω
    ∀ Z : Mat d → Vec d, (Z = fun A ↦ matVecMul A η) ∨ (Z = fun A ↦ matVecMul (matTranspose A) η) →
      (∀ᶠ N in atTop, ∀ y ∈ cellIndex d (n N) (m N - 2),
        Integrable (fun ω ↦ MatrixChaos.radialHarmonic p h (Z (B N y ω))) (M N).P.toMeasure) ∧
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
  classical
  let Mγ : ℕ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d) := fun N ↦
    if hN : ∃ μ, IsEnergyMeasure (M N) (m N) μ then hN.choose else fun _ ↦ 0
  have hMγ : ∀ᶠ N in atTop, IsEnergyMeasure (M N) (m N) (Mγ N) := by
    obtain ⟨γA, hγA, hE⟩ := exists_isEnergyMeasure d hd cstar hcstar
    filter_upwards [hγ0.eventually (Iic_mem_nhds hγA)] with N hN
    have hex := (hE (γ N) (hγ N) hN (M N) (hM N) (hRot N)).1 (m N)
    simp only [Mγ, hex, dite_true]
    exact hex.choose_spec
  obtain ⟨-, -, c3⟩ := tendsto_cell_uniform_inviscid d hd cstar hcstar γ hγ hγ0
    M hM hRot m n hn Mγ hMγ lam hlam hlim Ω₀ P₀ G₀ hG₀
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

end IntermittentField.Isotropy
