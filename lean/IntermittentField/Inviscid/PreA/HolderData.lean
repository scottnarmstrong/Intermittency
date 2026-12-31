module

public import IntermittentField.Inviscid.PreA.NewtonHolder
public import SpontaneousStochasticity.Holdercut.Finite
public import SpontaneousStochasticity.Classical.CampanatoAverages
import SpontaneousStochasticity.CutoffRegularity.FiniteEnergy

/-! # The Hölder datum of the adjoint problem on the unit cube -/

public section

open MeasureTheory AnomalousScaling Homogenization SpontaneousStochasticity SpontaneousStochasticity.Holdercut
open SpontaneousStochasticity.Classical SpontaneousStochasticity.Newton
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The Euclidean half-Hölder seminorm of the Newtonian lift on the unit cube. -/
theorem ivpre_newton_dataSeminorm (hd : 2 ≤ d) : ∃ K : ℝ, 0 < K ∧ ∀ g : Vec d → ℝ,
    MemLp g ⊤ (volume.restrict (cube (0 : Vec d) 0)) →
    lpNorm g ⊤ (volume.restrict (cube (0 : Vec d) 0)) ≤ 1 →
    holdercutDataSeminorm (openCube (0 : Vec d) 1) (fun x ↦ WithLp.ofLp (newtonField 0 1 g x)) ≤
      ENNReal.ofReal K := by
  obtain ⟨C, hC, h⟩ := ivpre_newton_holder hd
  refine ⟨C / (1 - 1 / 2), div_pos hC (by norm_num), fun g hg hg1 ↦ ?_⟩
  rw [Perturb.perturb_half_holder_data]
  refine Perturb.perturb_holder_le_of_pairs fun x hx z hz ↦ ?_
  have := h (1 / 2) (by norm_num) (by norm_num) g hg hg1 x (subset_closure hx) z (subset_closure hz)
  rw [euclideanDist, euclideanNorm_eq_norm_ofVec] at this
  have he (a b : Vec d) : HilbertVec.ofVec (a - b) = HilbertVec.ofVec a - HilbertVec.ofVec b :=
    (HilbertVec.ofVecL d).map_sub _ _
  simp only [Function.comp_apply]
  rw [← he]
  exact this

/-- A function bounded by `A` has normalized oscillation at most `A` on a cube. -/
theorem ivpre_oscillation_le_sup {Q : Set (Vec d)} (hpos : 0 < volume Q)
    (hfin : volume Q ≠ ∞) {u : Vec d → ℝ} (hu : MemLp u 2 (volume.restrict Q)) {A : ℝ}
    (hA : 0 ≤ A) (hbound : ∀ᵐ x ∂volume.restrict Q, |u x| ≤ A) :
    normalizedCubeOscillation Q u ≤ A := by
  let : IsFiniteMeasure (volume.restrict Q) := ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  refine (normalizedL2On_sub_average_le_sub_const hpos hfin
    (hu.integrable one_le_two) hu.integrable_sq 0).trans ?_
  simp only [sub_zero]
  apply normalizedL2On_le_of_sq_le hA
  have hle : (∫ x in Q, u x ^ 2) ≤ ∫ _ in Q, A ^ 2 :=
    integral_mono_ae hu.integrable_sq (integrable_const _)
      (hbound.mono fun x hx ↦ by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2)
  unfold volumeAverage
  rw [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul] at hle
  exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ENNReal.toReal_nonneg)).trans_eq (by
    rw [← mul_assoc, inv_mul_cancel₀ (ENNReal.toReal_pos hpos.ne' hfin).ne', one_mul])

end IntermittentField
