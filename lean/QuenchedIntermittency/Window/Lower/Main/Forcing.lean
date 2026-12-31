module

public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import AnomalousScaling.TwoLevel.A2.LocalizedDrift
public import AnomalousScaling.Weighted.Defs.ShellSums
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.TwoLevel.C.Remainders
import AnomalousScaling.Weighted.Leaf.Fields
import AnomalousScaling.Weighted.TransferA.Deterministic
import AnomalousScaling.Weighted.Basic.Homogeneity

/-! # Forcing in the local comparison

The difference between the full-window solution and the local affine-data solution
has the centered band forcing of `04-window.tex:77`. The drift estimate controls it on
the comparison cube using the regularity count at the scale of that cube. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open AnomalousScaling AnomalousScaling.Prelim AnomalousScaling.Root AnomalousScaling.Root.Algebra
open AnomalousScaling.TwoLevel AnomalousScaling.Weighted
open scoped ENNReal

namespace QuenchedIntermittency.Window

variable {d : ℕ}

/-- The restriction of the full solution minus the local comparison solves the local
equation with the centered cutoff-band forcing, which belongs to (L^2). -/
theorem qiwinlowB_comparison_equation {ν : ℝ} (hν : 0 < ν) (ω : ℤ → ShellField d)
    {U V : Set (Vec d)} (hV : IsOpenBoundedConvexDomain V) (hVU : V ⊆ U)
    (l k : ℤ) (u : H1Function U) (v : H1Function V)
    (hu : IsDivFormWeakSolutionOn (coeffField ν l ω) U u 0)
    (hv : IsDivFormWeakSolutionOn (coeffField ν k ω) V v 0) :
    let ψ := u.restrict hV.isOpen hVU - v
    let g := fun x ↦ (u.toFun x - volumeAverage V u.toFun) • bandForcing ω l k x
    MemVectorL2 V g ∧ IsDivFormWeakSolutionOn (coeffField ν k ω) V ψ g := by
  intro ψ g
  let c := volumeAverage V u.toFun
  have hr := isDivFormWeakSolutionOn_restrict hV.isOpen hVU hu
  have hrep : (u.restrict hV.isOpen hVU).toFun =ᵐ[volume.restrict V] u.toFun := .rfl
  have hL : MemVectorL2 V g :=
    band_forcing_memL2 hV ω l k ((u.restrict hV.isOpen hVU).memL2.ae_eq hrep) c
  have hcut : IsDivFormWeakSolutionOn (coeffField ν k ω) V (u.restrict hV.isOpen hVU) g := by
    simpa only [Pi.zero_apply, zero_add] using weak_change_cutoff hV hν ω l k MemLp.zero hr hrep c
  refine ⟨hL, ?_⟩
  simpa only [sub_zero] using weak_sub
    (coeffField_isUniformlyElliptic hν k ω hV.isBoundedDomain.isBounded) hL MemLp.zero hcut hv

/-- The window shell sum and the count of bad scales control the local band forcing
for every homogeneous solution on the concentric parent cube. -/
theorem qiwinlowB_comparison_forcing [NeZero d] {cstar ε₀ δcnt CX : ℝ}
    (hcstar : 0 < cstar) (hCX : 1 ≤ CX) (hTriple : IsRegularityTriple d cstar ε₀ δcnt CX) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 4), ∃ H C : ℝ, 8 ≤ H ∧ 1 ≤ C ∧
      ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ {h : ℕ}, H ≤ (h : ℝ) →
      ∀ (V : Window d) (l : ℤ), V.scale ≤ l → ∀ (ω : ℤ → ShellField d),
      let U := rotCube (V.rot : Mat d) V.centre (V.scale + 1)
      ∀ u : H1Function U, IsDivFormWeakSolutionOn (coeffField M.nu l ω) U u 0 →
      sizeDelta (sigmaBar M) V.scale V.carrier
        (fun y ↦ (u y - volumeAverage V.carrier u) • bandForcing ω l V.scale y) ≤
        ENNReal.ofReal (C * Real.sqrt γ * (windowShellSum γ l V ω + 1)) *
          (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h ∅ V l ω *
            ENNReal.ofReal (cubeOscillation U (V.scale + 1) u.toFun)) := by
  obtain ⟨γ₀, hγ₀, H, C, hH, hC, hforce⟩ := exists_twoLevel_localized_drift d hcstar hCX hTriple
  refine ⟨γ₀, hγ₀, H, C, hH, hC, ?_⟩
  intro γ M hM hγ h hh V l hVl ω U u hu
  have hs₀ := windowShellSum_nonneg γ l V ω
  obtain ⟨hq, hs⟩ := leaf_skewSize_of_perturbation hs₀ one_pos
    (shellBand_mem_perturbations_of_le γ V hVl ω) le_rfl (subset_closure.trans (leaf_closure_carrier_subset V))
  have hbound : skewSize 1 V.scale V.carrier (shellBand ω V.scale l) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (γ * V.scale) * (windowShellSum γ l V ω + 1)) := by
    refine hs.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [inv_one, one_mul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
  have hmarked : IsMarkedScales h (∅ : Finset ℤ) := by
    intro s hs
    simp at hs
  have hzero : sizeDelta (sigmaBar M) (V.scale + 1) (rotCube (V.rot : Mat d) V.centre (V.scale + 1)) (0 : Vec d → Vec d) = 0 := by
    simpa only [zero_smul, abs_zero, ENNReal.ofReal_zero, zero_mul] using
      (sizeDelta_smul (sigmaBar M) (V.scale + 1) (rotCube (V.rot : Mat d) V.centre (V.scale + 1)) 0 (0 : Vec d → Vec d))
  have hd := hforce M hM hγ hh hmarked V l hVl ω u 0 MemLp.zero hu (Cδ := 1) le_rfl
    (shellBand ω V.scale l) hq (add_pos_of_nonneg_of_pos hs₀ one_pos) hbound
    V.rot V.rot.2 V.centre V.scale le_rfl (fun _ hx ↦ hx)
  have hpow : (3 : ℝ) ^ (-((7 / 8 - γ) * ((V.scale : ℝ) - (V.scale : ℝ)))) = 1 := by
    rw [sub_self, mul_zero, neg_zero, Real.rpow_zero]
  rw [hpow, ENNReal.ofReal_one, mul_one, normalizedSize, hzero, mul_zero, add_zero] at hd
  exact hd

end QuenchedIntermittency.Window
