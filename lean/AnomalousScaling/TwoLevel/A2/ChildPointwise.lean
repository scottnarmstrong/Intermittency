module

public import AnomalousScaling.TwoLevel.A2.CountTransfer
public import AnomalousScaling.TwoLevel.A2.DriftMajorant
public import AnomalousScaling.TwoLevel.Defs.Solutions
import AnomalousScaling.TwoLevel.A1.ParentFit
import AnomalousScaling.TwoLevel.A1.ChainGeometry
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.Prelim.RegAB.Size
import AnomalousScaling.Prelim.Compare.OffGrid
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-!
# The child drift before bounding the parent oscillation

The parent solution is restricted to the cube one scale above the child,
and the regularity estimate is applied with zero forcing (AZ 09:446).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open AnomalousScaling.Root AnomalousScaling.Prelim AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- Oscillation depends only on the representative on the cube. -/
theorem twoLevel_cubeOscillation_congr {U : Set (Vec d)} (l : ℤ) {f g : Vec d → ℝ}
    (h : f =ᵐ[volume.restrict U] g) : cubeOscillation U l f = cubeOscillation U l g := by
  have ha : volumeAverage U f = volumeAverage U g := by
    unfold volumeAverage
    rw [integral_congr_ae h]
  unfold cubeOscillation normalizedL2On volumeAverage
  unfold volumeAverage at ha
  rw [ha]
  congr 3
  exact integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])

/-- The child-band drift depends on the parent oscillation on the enlarged
child and the minimized count and shell budget of the child. -/
theorem exists_twoLevel_child_drift_pointwise (d : ℕ) [NeZero d] {cstar ε₀ δcnt CX : ℝ}
    (hcstar : cstar ∈ Set.Ioc (0 : ℝ) (3 / 2)) (hCX : 1 ≤ CX)
    (hTriple : IsRegularityTriple d cstar ε₀ δcnt CX) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256), ∃ H C : ℝ, 8 ≤ H ∧ 1 ≤ C ∧
      ∀ {κ γ cT : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 → 0 < γ → γ ≤ γ₀ →
      cT ∈ Set.Ioc 0 1 →
      ∀ (M : ABKModel d), IsShellModel M γ cstar →
      ∀ {h : ℕ}, H ≤ (h : ℝ) → (h : ℤ) = blockLength κ γ →
      ∀ {n L' L m : ℤ} {J0 Nstar h3 : ℕ} (hs : IsTwoScales n h J0 Nstar h3 L' L m)
        (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) (ξ : Vec d),
      let y := latticePt n i.1.1
      let W := childWindow hs.order i
      let Y := leafDriftCoeff C 1 γ cT cstar h W m ω * twoLevel_countInf M CX δcnt ε₀ h W m ω
      ∀ (x : Vec d) (k : ℤ), k ≤ L → cube x k ⊆ cube y L →
      sizeDelta (sigmaBar M) k (cube x k) (twoG M n L m i.1.1 ω ξ) ≤
        Y * ENNReal.ofReal (cubeOscillation (cube y (L + 1)) (L + 1) (twoU M n m ω ξ)) *
          ENNReal.ofReal ((3 : ℝ) ^ (-((7 / 8 - γ) * ((L - k : ℤ) : ℝ)))) := by
  obtain ⟨γ₀, hγ₀, H, _, C, hH, _, hC, hband⟩ := exists_twoLevel_band_drift d hcstar hCX hTriple
  refine ⟨γ₀, hγ₀, H, C, hH, hC, ?_⟩
  intro κ γ cT hκ hγpos hγ hcT M hM h hh hh' n L' L m J0 Nstar h3 hs i ω ξ y W Y x k hk hx
  let U := cube y (L + 1)
  let Um := cube (latticePt n (0 : Fin d → ℤ)) m
  have hU : rotCube (W.rot : Mat d) W.centre (W.scale + 1) = U := compare_rotCube_one y (L + 1)
  have hW : W.carrier = cube y L := compare_rotCube_one y L
  have hW' : W.scale = L := rfl
  have hUp := (parentChain_config_geometry hs.order i (c' := L) le_rfl).2.2.1
  have hL : L + 1 ≤ m - 1 := by
    have hh2 : (2 : ℤ) ≤ h := by
      exact_mod_cast (show (2 : ℝ) ≤ h from (by norm_num : (2 : ℝ) ≤ 8).trans (hH.trans hh))
    have hgap := hs.2.2.1
    omega
  have hsub : U ⊆ Um := (chainA_cube_subset y hL).trans hUp
  have hsmall : cube y L ⊆ U := chainA_cube_subset y (by omega)
  obtain ⟨u, _, hu, _, huEq, _, _, _⟩ := exists_parentFresh_h1 M n L m ω ξ
  let u' := u.restrict (cube_isDomain y (L + 1)).1 hsub
  have hu' := isDivFormWeakSolutionOn_restrict (cube_isDomain y (L + 1)).1 hsub huEq
  have huf : u'.toFun =ᵐ[volume.restrict U] twoU M n m ω ξ :=
    ae_restrict_of_ae_restrict_of_subset hsub hu
  obtain ⟨Yband, hYband, _, hpoint⟩ := hband hκ hγpos hγ hcT M hM hh hh' W m hs.order.2.2
  have hpoint' := hpoint ω
  rw [hU] at hpoint'
  have he : rotCube (1 : Mat d) x k = cube x k := compare_rotCube_one x k
  have p := hpoint' u' 0 MemLp.zero hu' 1 (one_mem _) x k (hW'.symm ▸ hk) (he.symm ▸ hW.symm ▸ hx)
  rw [he, hW, hW'] at p
  have huv := ae_restrict_of_ae_restrict_of_subset hsmall huf
  have havg : volumeAverage (cube y L) u' = volumeAverage (cube y L) (twoU M n m ω ξ) := by
    rw [volumeAverage, volumeAverage, integral_congr_ae huv]
  have hforce : (fun y' ↦ (u' y' - volumeAverage (cube y L) u') • bandForcing ω m L y')
      =ᵐ[volume.restrict (cube x k)] twoG M n L m i.1.1 ω ξ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hx huv] with a ha
    rw [havg, ha]
    rfl
  have hzero : sizeDelta (sigmaBar M) (L + 1) U (0 : Vec d → Vec d) = 0 := by
    simpa only [zero_smul, abs_zero, ENNReal.ofReal_zero, zero_mul] using
      (sizeDelta_smul (sigmaBar M) (L + 1) U 0 (0 : Vec d → Vec d))
  have hvalue : Yband ω = Y := hYband ω
  rw [hvalue, normalizedSize, hzero, mul_zero, add_zero, twoLevel_cubeOscillation_congr _ huf,
    AnomalousScaling.TwoLevel.twoLevel_sizeDelta_congr_ae _ _ hforce, ← Int.cast_sub] at p
  exact p

end AnomalousScaling.TwoLevel
