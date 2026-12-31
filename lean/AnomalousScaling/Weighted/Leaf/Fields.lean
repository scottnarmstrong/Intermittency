module

public import AnomalousScaling.Weighted.Defs.Bad
public import AnomalousScaling.Prelim.Defs.Weighted
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.TwoLevel.Defs.ShellBand
import AnomalousScaling.Weighted.TransferA.Deterministic
import AnomalousScaling.Weighted.TransferB.TopCubes
import AnomalousScaling.Weighted.Shells.Radius
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Root.Defs.Stability

/-!
# Perturbations on the parent and child

The shell band and original perturbation in AZ 08:662–678.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- The closed carrier lies in the neighbourhood on which the perturbations
and shell radii are defined. -/
theorem leaf_closure_carrier_subset [NeZero d] (w : Window d) :
    closure w.carrier ⊆ w.nbhd (rhoC d + 3) :=
  (closure_carrier_subset_nbhd_one w).trans
    (w.nbhd_mono (by
      unfold rhoC rho2
      have H : (0 : ℝ) ≤ 3 ^ cG d := by positivity
      linarith only [H]))

/-- The window radius bounds the skew size on any smaller set and scale. -/
theorem leaf_skewSize_of_perturbation {w : Window d} {γ r σ : ℝ} (hr : 0 ≤ r) (hσ : 0 < σ)
    {K : Vec d → Mat d} (hK : K ∈ w.perturbations γ r) {i : ℤ} (hi : i ≤ w.scale)
    {Q : Set (Vec d)} (hQ : Q ⊆ w.nbhd (rhoC d + 3)) :
    IsSkewW2Infty Q K ∧
      skewSize σ i Q K ≤ ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ (γ * (w.scale : ℝ)) * r) := by
  obtain ⟨⟨hs, hd, L, hL⟩, hsize⟩ := skewSize_le_of_mem_perturbations hr hσ hK
  refine ⟨⟨fun x hx ↦ hs x (hQ hx), fun x hx ↦ hd x (hQ hx), L, hL.mono hQ⟩, ?_⟩
  refine le_trans ?_ hsize
  unfold skewSize
  exact mul_le_mul' le_rfl (add_le_add
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ (by norm_num) hi))
      (essSup_mono_measure' (Measure.restrict_mono hQ le_rfl)))
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ (by norm_num) (by omega)))
      (essSup_mono_measure' (Measure.restrict_mono hQ le_rfl))))

/-- Adding a window perturbation preserves ellipticity and the exact symmetric part. -/
theorem leaf_elliptic_perturbation [NeZero d] {ν γ r : ℝ} (hν : 0 < ν) (w : Window d)
    (ω : ℤ → ShellField d) {K : Vec d → Mat d} (hK : K ∈ w.perturbations γ r) :
    let a : CoeffField d := fun x ↦ coeffField ν w.scale ω x + K x
    IsUniformlyElliptic w.carrier a ∧
      ∀ᵐ x ∂volume.restrict w.carrier, symmPart (a x) = ν • (1 : Mat d) := by
  intro a
  have hsub := leaf_closure_carrier_subset w
  have hsym (x : Vec d) (hx : x ∈ closure w.carrier) : symmPart (a x) = ν • (1 : Mat d) := by
    ext i j
    have H := coeffField_add_swap ν w.scale ω x i j
    have H' := congrFun₂ (hK.2.1 x (hsub hx)) i j
    change K x j i = -K x i j at H'
    change ((coeffField ν w.scale ω x i j + K x i j) +
      (coeffField ν w.scale ω x j i + K x j i)) / 2 = ν * (1 : Mat d) i j
    linarith only [H, H']
  have hc : ContinuousOn a (closure w.carrier) :=
    (continuous_coeffField ν w.scale ω).continuousOn.add
      (fun x hx ↦ (hK.1 x (hsub hx)).continuousAt.continuousWithinAt)
  exact ⟨isUniformlyElliptic_rotCube_of_continuousOn w.rot.2 hν hc hsym,
    (ae_restrict_mem (rotCube_isDomain w.rot.2 w.centre w.scale).1.measurableSet).mono
      fun x hx ↦ hsym x (subset_closure hx)⟩

/-- The original perturbation and the shell band have a common radius bound
on the child, independent of the affine boundary slope. -/
theorem leaf_child_perturbation [NeZero d] {w : Window d} {h : ℕ} (hh : 0 < h)
    {j : Fin d → ℤ}
    (hΩ : (childWindow h w j).nbhd (rhoC d + 3) ⊆ w.nbhd (rhoC d + 3))
    {γ r : ℝ} (hr : 0 ≤ r) (ω : ℤ → ShellField d) {K : Vec d → Mat d}
    (hK : K ∈ w.perturbations γ r) :
    let v := childWindow h w j
    (fun x ↦ shellBand ω v.scale w.scale x + K x) ∈
      v.perturbations γ (windowShellSum γ w.scale v ω + shellRatio γ h * r) := by
  intro v
  have hK' : K ∈ v.perturbations γ (shellRatio γ h * r) := by
    refine ⟨fun x hx ↦ hK.1 x (hΩ hx), fun x hx ↦ hK.2.1 x (hΩ hx), ?_⟩
    have hratio : 0 ≤ shellRatio γ h := Real.rpow_nonneg zero_le_three _
    rw [ENNReal.ofReal_mul hratio]
    exact (radius_childWindow_le γ h w j hΩ K).trans (mul_le_mul_right hK.2.2 _)
  exact add_mem_perturbations (windowShellSum_nonneg ..)
    (mul_nonneg (Real.rpow_nonneg zero_le_three _) hr)
    (shellBand_mem_windowPerturbations γ v (show v.scale < w.scale by
      change w.scale - (h : ℤ) < w.scale
      omega) le_rfl ω) hK'

end AnomalousScaling.Weighted
