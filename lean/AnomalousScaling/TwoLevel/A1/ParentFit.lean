module

public import AnomalousScaling.TwoLevel.A1.ParentRepresentatives
import AnomalousScaling.TwoLevel.ChainA.Cubes

/-!
# Restricting the parent fit to the child

The pointwise window calculation uses arbitrary Sobolev representatives
on the parent. The fit on the child is independent of those choices.
-/

public section

open MeasureTheory Homogenization Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} [NeZero d]

/-- The restriction of the parent Dirichlet correction is in (L²). -/
theorem memLp_twoU_sub_affine (M : ABKModel d) (n m : ℤ)
    (ω : ℤ → ShellField d) (ξ : Vec d) {U : Set (Vec d)}
    (hU : U ⊆ cube (latticePt n (0 : Fin d → ℤ)) m) :
    MemLp (fun p ↦ twoU M n m ω ξ p - vecDot ξ p) 2 (volume.restrict U) := by
  let V := cube (latticePt n (0 : Fin d → ℤ)) m
  let hV := cube_isDomain (latticePt n (0 : Fin d → ℤ)) m
  let a := coeffField M.nu m ω
  let ha := coeffField_isUniformlyElliptic M.nu_pos m ω hV.2.1
  let w := ZeroTraceSobolev.toL2 (solutionZeroTrace V hV a ha ξ 0)
  refine ((Lp.memLp w).mono_measure (Measure.restrict_mono hU le_rfl)).ae_eq ?_
  exact Filter.Eventually.of_forall fun p ↦
    (show vecDot ξ p + w p - vecDot ξ p = w p from add_sub_cancel_left _ _).symm

/-- Transferring the nonlinear fit bound and adding the fresh fit bound
gives the slope bound for the canonical Dirichlet correction. -/
theorem parentFit_canonical_le (M : ABKModel d) (n L m : ℤ) (y : Vec d)
    (hW : cube y L ⊆ cube (latticePt n (0 : Fin d → ℤ)) m)
    (ω : ℤ → ShellField d) (ξ t : Vec d)
    (u ψ : H1Function (cube (latticePt n (0 : Fin d → ℤ)) m))
    (hu : u.toFun =ᵐ[volume.restrict (cube (latticePt n (0 : Fin d → ℤ)) m)] twoU M n m ω ξ)
    (hψ : ψ.toFun =ᵐ[volume.restrict (cube (latticePt n (0 : Fin d → ℤ)) m)] (twoPsi M n L m ω ξ).toL2)
    (G Y : ℝ≥0∞) :
    let U := cube y L
    let hU := cube_isDomain y L
    let f := fun p ↦ twoU M n m ω ξ p - vecDot ξ p
    let ψ₀ := (twoPsi M n L m ω ξ).toL2
    let F := fun p ↦ u.toFun p - vecDot ξ p - ψ.toFun p
    let hf := memLp_twoU_sub_affine M n m ω ξ hW
    let hp := (Lp.memLp ψ₀).mono_measure (Measure.restrict_mono hW le_rfl)
    (∀ hF : MemLp F 2 (volume.restrict U),
      ENNReal.ofReal (vecNorm (affineSlope U hU (hF.toLp F))) ≤ Y) →
      ENNReal.ofReal (vecNorm (affineSlope U hU (hp.toLp ψ₀) - t)) ≤ G →
      ENNReal.ofReal (vecNorm (affineSlope U hU (hf.toLp f) - t)) ≤ G + Y := by
  intro U hU f ψ₀ F hf hp
  have hm := Measure.restrict_mono hW (le_rfl : (volume : Measure (Vec d)) ≤ volume)
  have he : F =ᵐ[volume.restrict U] f - ψ₀ := by
    filter_upwards [hu.filter_mono (ae_mono hm), hψ.filter_mono (ae_mono hm)] with p h₁ h₂
    exact show u.toFun p - vecDot ξ p - ψ.toFun p =
        twoU M n m ω ξ p - vecDot ξ p - ψ₀ p by rw [h₁, h₂]
  have hF := (hf.sub hp).ae_eq he.symm
  intro hChain hFit
  have hLp : hF.toLp F = hf.toLp f - hp.toLp ψ₀ := by
    apply Lp.ext
    filter_upwards [hF.coeFn_toLp, hf.coeFn_toLp, hp.coeFn_toLp, he, Lp.coeFn_sub (hf.toLp f) (hp.toLp ψ₀)]
      with p h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₄, h₅]
    change f p - ψ₀ p = (hf.toLp f) p - (hp.toLp ψ₀) p
    exact (congrArg₂ (· - ·) h₂ h₃).symm
  refine (ENNReal.ofReal_le_ofReal (parentFit_sub_fresh_le hU hLp t)).trans ?_
  rw [ENNReal.ofReal_add (vecNorm_nonneg _) (vecNorm_nonneg _), add_comm]
  exact add_le_add hFit (hChain hF)

end AnomalousScaling.TwoLevel
