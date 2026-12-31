module

public import SpontaneousStochasticity.Bilinear.SampleLoad
public import SpontaneousStochasticity.Bilinear.LocalEnergy
public import SpontaneousStochasticity.Holdercut.Finite
import SpontaneousStochasticity.Bilinear.LoadContinuity
import SpontaneousStochasticity.Perturb.HolderCalculus
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # The sample estimates in the normalized cutoff regularity carriers -/

public section

namespace SpontaneousStochasticity.Bilinear

open Algsuperdiff.Section4.Support DivergenceFormProcess.Form
open Homogenization Holdercut MeasureTheory Pairing Perturb Resolvent Set
open scoped ENNReal

/-- Convert the clipped load and sample energy into the quantities
used by the parent and boundary regularity estimates. -/
theorem bilinear_scaled_sample_load (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (j : OmegaReg d γ)
        (M : ℕ) (ν lam : Ioi (0 : ℝ)) (β : ℝ), 0 < β → β < 1 →
        let R := (3 : ℝ) ^ M
        let Q := openCube (0 : Vec d) R
        let μ := volume.restrict Q
        ∀ (f : ScalarL2 Q), MemLp f ∞ μ →
          let F := lpNorm f ∞ μ
          ∃ (u : H10Function Q) (g : Vec d → Vec d),
            ZeroTraceSobolev.ofH10Function u = killedResolvent hγ j 0 R ν.property lam.property.le f ∧
            MemLp u.toH1Function.toFun ∞ μ ∧
            lpNorm u.toH1Function.toFun ∞ μ ≤ (lam : ℝ)⁻¹ * F ∧
            Real.sqrt (ν : ℝ) * normalizedL2On Q (fun x => Real.sqrt (vecNormSq (u.toH1Function.grad x))) ≤
              (Real.sqrt (4 * lam : ℝ))⁻¹ * F ∧
            IsDivFormWeakSolutionOn (fun x => (ν : ℝ) • (1 : Mat d) + anchoredStream hγ j x)
              Q u.toH1Function g ∧ ContinuousOn g (closure Q) ∧
            let S := pairingHolderSeminormOn (closure Q) (1 / 2) (HilbertVec.ofVec ∘ g)
            let T := pairingHolderSeminormOn (closure Q) (1 - β) (HilbertVec.ofVec ∘ g)
            S < ∞ ∧ T < ∞ ∧ S.toReal ≤ C * (3 : ℝ) ^ ((M : ℝ) / 2) * F ∧
              T.toReal ≤ (C * R / (β * (3 : ℝ) ^ ((1 - β) * (M : ℝ)))) * F := by
  obtain ⟨C, hC, hload⟩ := bilinear_sample_load d hd
  refine ⟨C, hC, ?_⟩
  intro γ hγ j M ν lam β hβ hβ₁ R Q μ f hf F
  obtain ⟨u, g, hu, hum, hsup, henergy, heq, hS, hT, hsizes⟩ :=
    hload hγ j 0 M ν lam β hβ hβ₁ f hf
  refine ⟨u, g, hu, hum, hsup, ?_, heq, ?_, hS, hT, ?_, ?_⟩
  · have hR : 0 < R := pow_pos (by norm_num) _
    have hV : 0 < (volume Q).toReal := by
      change 0 < (volume (openCube (0 : Vec d) R)).toReal
      rw [Classical.volume_openCube_side _ hR, ENNReal.toReal_ofReal (pow_nonneg hR.le _)]
      exact pow_pos hR _
    let b := normalizedL2On Q (fun x => Real.sqrt (vecNormSq (u.toH1Function.grad x)))
    let L := (4 * lam : ℝ)
    have hL : 0 < L := mul_pos (by norm_num) lam.property
    rw [← bilinear_gradient_norm_eq hV] at henergy
    change (ν : ℝ) * (Real.sqrt (volume Q).toReal * b) ^ 2 ≤ _ at henergy
    rw [mul_pow, Real.sq_sqrt hV.le, ← mul_left_comm] at henergy
    have hb : (ν : ℝ) * b ^ 2 ≤ F ^ 2 / L :=
      (le_of_mul_le_mul_left ((show (volume Q).toReal * ((ν : ℝ) * b ^ 2) ≤
        (volume Q).toReal * (F ^ 2 / L) by simpa only [mul_div_assoc] using henergy)) hV)
    have hF : 0 ≤ F := lpNorm_nonneg
    change Real.sqrt (ν : ℝ) * b ≤ (Real.sqrt L)⁻¹ * F
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _))
      (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hF)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt ν.property.le, inv_pow, Real.sq_sqrt hL.le, inv_mul_eq_div]
    exact hb
  · have h := bilinear_continuousOn_of_finite_holder (by norm_num : (0 : ℝ) < 1 / 2) hS
    exact (HilbertVec.continuousLinearEquivVec d).continuous.comp_continuousOn h
  · let a := (3 : ℝ) ^ ((M : ℝ) / 2)
    let S := (pairingHolderSeminormOn (closure Q) (1 / 2) (HilbertVec.ofVec ∘ g)).toReal
    have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
    have ha₂ : R = a * a := by
      dsimp only [R, a]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      rw [show (M : ℝ) / 2 + M / 2 = M by ring, Real.rpow_natCast]
    have hnon : 0 ≤ β * (3 : ℝ) ^ ((1 - β) * (M : ℝ)) *
        (pairingHolderSeminormOn (closure Q) (1 - β) (HilbertVec.ofVec ∘ g)).toReal :=
      mul_nonneg (mul_nonneg hβ.le (Real.rpow_nonneg (by norm_num) _)) ENNReal.toReal_nonneg
    have h : a * S ≤ C * R * F := (le_add_of_nonneg_right hnon).trans hsizes
    apply (le_of_mul_le_mul_left _ ha)
    rw [ha₂] at h
    convert h using 1
    ring
  · have hcoef : 0 < β * (3 : ℝ) ^ ((1 - β) * (M : ℝ)) :=
      mul_pos hβ (Real.rpow_pos_of_pos (by norm_num) _)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hcoef).2
    rw [mul_comm]
    exact (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _)
      ENNReal.toReal_nonneg)).trans hsizes

end SpontaneousStochasticity.Bilinear
