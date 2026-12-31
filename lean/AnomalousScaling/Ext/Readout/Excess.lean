module

public import AnomalousScaling.Prelim.Defs.Paths
public import AnomalousScaling.Prelim.Defs.Size
public import AnomalousScaling.Prelim.HomogDet.ExcessDecay
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.RegAB.OneStep
import AnomalousScaling.Prelim.RegAB.Size

/-! # Localized excess decay at the errors tested by the AZ count -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AnomalousScaling.Readout

/-- Equation (5.4) on the precise translated windows of the bad-scale count.
The equation uses the cutoff field, while the smallness test uses the same
field with the shell increment's average removed. -/
theorem exists_pathError_excess_oneStep (d : ℕ) [NeZero d] :
    ∃ (k : ℕ) (ε C : ℝ), 4 ≤ k ∧ ε ∈ Set.Ioc 0 1 ∧ 1 ≤ C ∧
      ∀ (M : ABKModel d) (T : Finset ℤ) {R : Mat d}, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (ω : ℤ → ShellField d) (x : Vec d) {j m : ℤ}, j ≤ m →
      let y := pathCentre T j x
      let U := rotCube R y j
      let e := pathError M.nu (sigmaBar M) T R ω x j m
      ∀ (g : Vec d → Vec d), MemVectorL2 U g →
      ∀ (u : H1Function U), IsDivFormWeakSolutionOn (coeffField M.nu m ω).toFun U u g →
      ∀ (a : ℝ) (ξ : Vec d), IsAffineMinimizer U u.toFun a ξ → e ≤ ε →
      ENNReal.ofReal (affineExcess (rotCube R y (j - k)) u.toFun) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (-((k : ℝ) / 4)) * affineExcess U u.toFun) +
          ENNReal.ofReal C *
            (ENNReal.ofReal (e * slopeMagnitude ξ) + sizeDelta (sigmaBar M) j U g) := by
  obtain ⟨k, ε, C, hk, hε, hC, hstep⟩ := Prelim.exists_localizedExcess_oneStep d
  refine ⟨k, ε, C, hk, hε, hC, ?_⟩
  intro M T R hR ω x j m _ y U e g hg u hu a ξ hfit he
  let K : CoeffField d := fun z ↦ coeffField M.nu m ω z - coeffField M.nu j ω z
  let H := volumeAverageMat U K
  have hU := rotCube_isDomain hR y j
  have hH : matTranspose H = -H := by
    ext i b
    change volumeAverage U (fun z ↦ K z b i) = -(volumeAverage U (fun z ↦ K z i b))
    have hK : (fun z ↦ K z b i) = fun z ↦ -K z i b := by
      funext z
      dsimp only [K, Matrix.sub_apply]
      linarith only [coeffField_add_swap M.nu m ω z i b, coeffField_add_swap M.nu j ω z i b]
    rw [hK, volumeAverage, volumeAverage, integral_neg, mul_neg]
  exact hstep R hR y j (coeffField M.nu m ω).toFun
    (coeffField_isUniformlyElliptic M.nu_pos m ω hU.2.1) H hH (sigmaBar M)
    (Annealed.sigmaBar M j).2 g hg u hu a ξ hfit he

/-- The normalized forcing size at a smaller window, with the diffusivity ratio
proved for the shell law and constants chosen before the model. -/
theorem exists_sizeDelta_scaleSeparation (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 4),
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ {l' l : ℤ}, l' ≤ l → ∀ {Q W : Set (Vec d)}, Q ⊆ W → ∀ g : Vec d → Vec d,
        sizeDelta (sigmaBar M) l' Q g ≤
          ENNReal.ofReal (2 * (3 : ℝ) ^ (-((1 / 2 - γ) * ((l : ℝ) - l')))) *
            sizeDelta (sigmaBar M) l W g := by
  obtain ⟨_, _, hdiff⟩ := Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨γ₀, hγ₀, hratio⟩ := hdiff cstar hcstar
  refine ⟨γ₀, hγ₀, fun γ M hM hγ l' l hl Q W hQ g ↦ ?_⟩
  exact Prelim.sizeDelta_le_of_diffusivityRatio (σbar := sigmaBar M)
    (fun j ↦ (Annealed.sigmaBar M j).2) hQ ((hratio γ M hM).2 hγ l' l hl).2.1 g

end AnomalousScaling.Readout
