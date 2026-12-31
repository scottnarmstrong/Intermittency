module

public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Definition
import AnomalousScaling.Block.Defect12.Setup
import AnomalousScaling.Block.Defect3.Energy
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.B4.AssemblyAlgebra
import AnomalousScaling.Weighted.Basic.Homogeneity

/-!
# Energy of the increment solutions

Lemma 14.2 of AZ, Section 14, lines 17–23. The block energy estimate applies to the canonical
solution, also at the bottom scale.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal

namespace AnomalousScaling

open FirstOrder TwoLevel

/-- Lemma 14.2. The energy majorant holds on all clipped cubes, with a single
exceptional set for the slopes and the windows. The bound is valid for any
parent scale, including the first scale. -/
theorem inc_energy (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ C A γ₀ : ℝ, 0 < C ∧ 0 < A ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (x : Vec d) (m : ℤ), ∃ Θ : (ℤ → ShellField d) → ℝ,
        Measurable Θ ∧ (∀ ω, 0 ≤ Θ ω) ∧
        eLpNorm Θ (ENNReal.ofReal (512 * p)) M.P.toMeasure ≤ ENNReal.ofReal C ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, vecNorm ξ = 1 →
          let U := cube x m
          let hU := cube_isDomain x m
          let a := coeffField M.nu m ω
          let ha := coeffField_isUniformlyElliptic M.nu_pos m ω hU.2.1
          ∀ y ∈ U, ∀ i : ℤ, i ≤ m →
            foEnergy (Annealed.sigmaBar M m) M.nu (cube y i ∩ U)
                (solutionGrad U hU a ha ξ 0) ≤
              (3 : ℝ) ^ (Real.sqrt (A * p * γ) * ((m : ℝ) - i)) * Θ ω := by
  obtain ⟨C, A, δ, hC, hA, hδ, hmajor⟩ :=
    Block.blk_exists_energy_majorant d cstar hcstar
  obtain ⟨η, hη, hηmax, hsmall⟩ :=
    Block.blk_exists_range_smallness d κ hκ.1 0 (1 / (4 * A)) C (by positivity) hC
  refine ⟨C, A, min δ η, hC, hA, lt_min hδ hη, (min_le_right _ _).trans hηmax, ?_⟩
  intro c hc hc1 γ p hp M hM hrot x m
  have hpη : (γ, p) ∈ admissibleRange κ c η :=
    ⟨hp.1, hp.2.1.trans (min_le_right _ _), hp.2.2⟩
  have hs := hsmall c hc hc1 γ p hpη 0 (by simp)
  have hsmall' : A * p * γ ≤ 1 / 4 := by
    have hb : (p * γ * 4) ≤ 1 / (4 * A) := by
      simpa only [Nat.cast_zero, add_zero, show (2 : ℝ) ^ 2 = 4 by norm_num] using hs.1
    have hh := mul_le_mul_of_nonneg_left hb hA.le
    have heq : A * (1 / (4 * A)) = 1 / 4 := by field_simp
    rw [heq] at hh
    nlinarith only [hh]
  have horders : 1024 * p ≤ (C * γ)⁻¹ := by
    norm_num at hs
    simpa only [mul_inv_rev] using hs.2.2
  obtain ⟨Θ, hΘ, hnorm, hpath⟩ :=
    hmajor γ p M hM hrot hp.1 (hp.2.1.trans (min_le_left _ _)) hp.2.2.1 hsmall' horders x m
  refine ⟨fun ω ↦ ‖Θ ω‖, hΘ.norm, fun _ ↦ abs_nonneg _, ?_, ?_⟩
  · exact (eLpNorm_norm Θ hΘ.aestronglyMeasurable).trans_le hnorm
  · filter_upwards [hpath] with ω hω
    intro ξ hξ U hU a ha y hy i hi
    let hdom := (compare_cube_domain x m).1
    let := hdom.isBoundedDomain.isFiniteMeasure_restrict_volume
    let ℓ := H1Function.affineOnIsSobolevRegularDomain hdom.isSobolevRegularDomain ξ
    obtain ⟨u, ⟨f, hf⟩, _, hg, hu⟩ := Weighted.exists_h1_of_isWeakSolution hdom
      ((eq_solution_iff U hU a ha ξ 0 _).1 rfl)
    have hfun : (ℓ + f.toH1Function).toFun = u.toFun := by
      rw [hf, H1Function.add_toFun]
      funext t
      exact congrArg (· + f.toFun t) (H1Function.affineOnIsSobolevRegularDomain_apply _ _ _)
    have hgrad := Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq hU.1
      (Filter.EventuallyEq.of_eq (f := (ℓ + f.toH1Function).toFun) hfun)
    have hweak : Algsuperdiff.Section4.Support.IsDivFormWeakSolutionOn a U (ℓ + f.toH1Function) 0 :=
      fun φ ↦ (integral_congr_ae (hgrad.mono fun t ht ↦ congrArg
        (fun v ↦ vecDot (matVecMul (a t) v) (φ.grad t)) ht)).trans
        ((hu φ).trans (congrArg Neg.neg (integral_congr_ae
          ((Lp.coeFn_zero (Vec d) 2 (volume.restrict U)).mono fun t ht ↦ congrArg (fun v ↦ vecDot v (φ.grad t)) ht))))
    have h := hω ξ hξ ℓ (H1Function.affineOnIsSobolevRegularDomain_apply _ _)
      (H1Function.affineOnIsSobolevRegularDomain_grad _ _)
      f hweak y hy i hi
    have he := twoRem_foEnergy_congr (Annealed.sigmaBar M m) M.nu (U := cube y i ∩ U)
      (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right
        (hgrad.trans (show u.grad =ᵐ[volume.restrict U] solutionGrad U hU a ha ξ 0 from hg)))
    rw [← he]
    exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))

end AnomalousScaling
