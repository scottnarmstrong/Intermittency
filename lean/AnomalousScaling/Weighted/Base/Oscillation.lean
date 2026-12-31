module

public import AnomalousScaling.Weighted.Base.MarkedScales
public import AnomalousScaling.Prelim.RegAB.Iteration
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.RegAB.Forcing
import AnomalousScaling.Prelim.HomogModel.Diffusivity

import AnomalousScaling.Weighted.Base.OscillationBox

/-!
# Oscillation at a local scale of a bottom window

The application of ABK26 Lemma 4.13 in AZ 08:367–372. Apply the concentric path iteration through
scale `l - 1` and bound its initial oscillation by restricting from the window at scale `l`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Prelim

/-- Step 4 of AZ `l.wt.base` through (08:371). The constant `E` is the
coefficient in the good-scale error estimate of Step 3. -/
theorem exists_baseOscillation (d : ℕ) [NeZero d] {cstar E : ℝ}
    (hcstar : 0 < cstar) (hE : 0 < E) :
    ∃ γ₀ > 0, ∃ csep ∈ Set.Ioc (0 : ℝ) 1, ∃ C ≥ 1,
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (h : ℕ), 2 ≤ h → ∀ Cδ : ℝ, 1 ≤ Cδ →
      ∀ {i₀ l : ℤ}, i₀ < l → ∀ (η : Cutoff.CutoffSample d) (depth Z : ℕ),
      BaseScalesGood M l (csep / h) η Z →
      ∀ (v : Fin d → ℤ), v ∈ latticeCubeSet d (i₀ - 1) (l - 2) →
      let z := triadicLatticePoint (i₀ - 1) v
      let W := cube (0 : Vec d) l
      ∀ (a : CoeffField d), IsUniformlyElliptic W a →
      ∀ (H : ℤ → Mat d), (∀ i, matTranspose (H i) = -(H i)) →
      (∀ i ∈ Finset.Icc i₀ (l - 1), i ≤ l - (depth : ℤ) →
        η ∈ baseLocalGood M l (csep / h) i z →
        homogErrorS (1 / 32) 1 z i (fun x ↦ a x - H i) (sigmaBar M i) ≤ E * (csep / h)) →
      ∀ (g : Vec d → Vec d), MemVectorL2 W g →
      ∀ (u : H1Function W), IsDivFormWeakSolutionOn a W u g →
      normalizedSize (sigmaBar M) Cδ l W u.toFun g ≤ 1 →
      cubeOscillation (cube z i₀) i₀ u.toFun ≤
        C * Real.exp (C * ((depth : ℝ) + Z)) * (3 : ℝ) ^ (((l : ℝ) - i₀) / h) := by
  obtain ⟨γ₀, hγ₀, csep, hcsep, C, hC, h⟩ := exists_baseOscillation_on_interior_cube d hcstar hE
  refine ⟨γ₀, hγ₀, csep, hcsep, C, hC, ?_⟩
  intro γ M hM hγ h' hh Cδ hCδ i₀ l hi η depth Z hZ v hv
  refine h γ M hM hγ h' hh Cδ hCδ hi η depth Z hZ v ?_
  change triadicLatticePoint (i₀ - 1) v ∈ openCubeSet (originCube d (l - 1))
  change triadicLatticePoint (i₀ - 1) v ∈ openCubeSet (originCube d (l - 2)) at hv
  rw [mem_openCubeSet_originCube_iff] at hv ⊢
  have hp : (3 : ℝ) ^ (l - 2) ≤ 3 ^ (l - 1) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  exact fun k ↦ ⟨by linarith only [(hv k).1, hp], by linarith only [(hv k).2, hp]⟩

end AnomalousScaling.Weighted
