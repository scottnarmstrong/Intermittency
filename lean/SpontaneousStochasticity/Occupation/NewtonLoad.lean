module

public import SpontaneousStochasticity.Holdercut.Finite
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolution
import SpontaneousStochasticity.Brown.Forcing
import SpontaneousStochasticity.Viscous.Data.Freezing

/-! # The Newtonian divergence datum of the killed equation at unit discount -/

public section

namespace SpontaneousStochasticity.Occupation

open Algsuperdiff.Section4.Support DivergenceFormProcess.Form Homogenization
open Homogenization.Book.Ch02 MeasureTheory Viscous
open scoped ENNReal

private theorem occupation_newtonian_seminorm {d : ℕ} {m : ℤ} {Q : Set (Vec d)}
    {C : ℝ} {g : Vec d → Vec d} {K : ℝ}
    (hK : (3 : ℝ) ^ ((m : ℝ) / 2) * K ≤ C * (3 : ℝ) ^ m)
    (hhold : ∀ x ∈ Q, ∀ y ∈ Q, vecNorm (g x - g y) ≤ K * Real.sqrt (vecNorm (x - y))) :
    Holdercut.holdercutDataSeminorm Q g ≤ ENNReal.ofReal (C * (3 : ℝ) ^ ((m : ℝ) / 2)) := by
  let R : ℝ := (3 : ℝ) ^ ((m : ℝ) / 2)
  have hR : 0 < R := by dsimp [R]; positivity
  have hR₂ : R * R = (3 : ℝ) ^ m := by
    change (3 : ℝ) ^ ((m : ℝ) / 2) * (3 : ℝ) ^ ((m : ℝ) / 2) = _
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
      add_halves, Real.rpow_intCast]
  have hK' : K ≤ C * R := by
    apply (le_of_mul_le_mul_left ?_ hR)
    calc
      R * K ≤ C * (3 : ℝ) ^ m := hK
      _ = R * (C * R) := by rw [← hR₂]; ring
  simp only [Holdercut.holdercutDataSeminorm, iSup_le_iff]
  intro x hx y hy hxy
  apply ENNReal.ofReal_le_ofReal
  have hpos : 0 < euclideanDist x y := by
    rw [euclideanDist_eq_norm_sub_ofVec]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hxy
      ((HilbertVec.continuousLinearEquivVec d).symm.injective h)))
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hpos _)).mpr
  have h := hhold x hx y hy
  rw [viscous_vecNorm_eq_euclideanNorm, viscous_vecNorm_eq_euclideanNorm,
    Real.sqrt_eq_rpow] at h
  exact h.trans (mul_le_mul_of_nonneg_right hK' (by positivity))

/-- The residual of a unit-discount solution with values and datum in the unit
interval has a divergence lift with half-Hölder seminorm bounded at the cube scale. -/
theorem occupation_viscous_newton_load (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (z : Vec d) (m : ℤ) (a : CoeffField d) (f : Vec d → ℝ),
        let Q := openCube z ((3 : ℝ) ^ m)
        ∀ u : H10Function Q,
          IsScalarForcedWeakSolution a Q (fun x => f x - u.toH1Function.toFun x) u.toH1Function →
          (∀ᵐ x ∂volume.restrict Q, 0 ≤ f x ∧ f x ≤ 1) →
          (∀ᵐ x ∂volume.restrict Q, 0 ≤ u.toH1Function.toFun x ∧ u.toH1Function.toFun x ≤ 1) →
          ∃ g : Vec d → Vec d, IsDivFormWeakSolutionOn a Q u.toH1Function g ∧
            Holdercut.holdercutDataSeminorm Q g ≤ ENNReal.ofReal (C * (3 : ℝ) ^ ((m : ℝ) / 2)) := by
  obtain ⟨C, hC, hNewt⟩ := Brown.brownian_newton_divergence d hd
  refine ⟨C, hC, ?_⟩
  intro z m a f Q u hweak hf hu
  let b : Vec d → ℝ := fun x => f x - u.toH1Function.toFun x
  have hb₁ : ∀ᵐ x ∂volume.restrict Q, ‖b x‖ ≤ 1 := by
    filter_upwards [hf, hu] with x hx hy
    rw [Real.norm_eq_abs, abs_le]
    change -1 ≤ f x - u.toH1Function.toFun x ∧ f x - u.toH1Function.toFun x ≤ 1
    exact ⟨by linarith only [hx.1, hy.2], by linarith only [hx.2, hy.1]⟩
  have hb : MemLp b ∞ (volume.restrict Q) :=
    memLp_top_of_bound hweak.1.aestronglyMeasurable 1 hb₁
  have hnorm : lpNorm b ∞ (volume.restrict Q) ≤ 1 := by
    rw [← toReal_eLpNorm, eLpNorm_exponent_top hb.aestronglyMeasurable, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (by
      simpa only [ENNReal.ofReal_one] using eLpNormEssSup_le_of_ae_bound hb₁)
  obtain ⟨g, K, _, hK, hhold, hdiv⟩ := hNewt z m b hb
  refine ⟨g, isDivFormWeakSolutionOn_def.mpr (fun φ => ?_), ?_⟩
  · rw [hdiv φ, neg_neg]
    exact hweak.2 φ
  · refine occupation_newtonian_seminorm (hK.trans ?_) hhold
    exact mul_le_of_le_one_right (by positivity) hnorm

end SpontaneousStochasticity.Occupation
