module

public import SpontaneousStochasticity.Omit.HessianPoincare
public import SpontaneousStochasticity.Interfaces.Energy
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # The triangle inequality in the normalized gradient energy -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization MeasureTheory Algsuperdiff.Section4.Support Interfaces.Energy
open scoped ENNReal

/-- The normalized spatial L² norm of a vector sum satisfies Minkowski
on the same finite cube used for the stochastic energy estimates. -/
theorem omission_spatial_norm_add_le {d : ℕ} {U : Set (Vec d)} {E : Type*}
    [NormedAddCommGroup E] {f g : Vec d → E}
    (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U)) :
    normalizedL2On U (fun x => ‖f x + g x‖) ≤
      normalizedL2On U (fun x => ‖f x‖) + normalizedL2On U (fun x => ‖g x‖) := by
  apply (omission_normalized_l2_mono (hf.add hg).norm (hf.norm.add hg.norm) ?_).trans
    (normalizedL2On_add_le hf.norm hg.norm)
  exact ae_of_all _ fun x => by
    change ‖‖f x + g x‖‖ ≤ ‖‖f x‖ + ‖g x‖‖
    rw [norm_norm, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact norm_add_le _ _

/-- The normalized vector energy is subadditive on a common spatial
window. -/
theorem omission_energy_add_le {d : ℕ} {U : Set (Vec d)} (ν σ : ℝ)
    (u v : H1Function U) :
    blockNormalizedEnergy ν σ U (u + v).grad ≤
      blockNormalizedEnergy ν σ U u.grad + blockNormalizedEnergy ν σ U v.grad := by
  have hm (w : H1Function U) : MemLp (fun x => HilbertVec.ofVec (w.grad x)) 2 (volume.restrict U) := by
    rw [memLp_piLp_iff]
    exact w.gradMemL2
  have he (x : Vec d) : HilbertVec.ofVec ((u + v).grad x) =
      HilbertVec.ofVec (u.grad x) + HilbertVec.ofVec (v.grad x) := rfl
  unfold Interfaces.Common.blockNormalizedEnergy
  simp_rw [he, ← mul_add]
  exact mul_le_mul_of_nonneg_left (omission_spatial_norm_add_le (hm u) (hm v)) (Real.sqrt_nonneg _)

/-- The normalized spatial L² norm commutes with the absolute value of
a fixed scalar multiplying a vector field. -/
theorem omission_spatial_norm_smul {d : ℕ} {U : Set (Vec d)} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ) (f : Vec d → E) :
    normalizedL2On U (fun x => ‖a • f x‖) = |a| * normalizedL2On U (fun x => ‖f x‖) := by
  simp_rw [norm_smul, Real.norm_eq_abs]
  simpa only [abs_abs] using normalizedL2On_const_mul U |a| (fun x => ‖f x‖)

/-- The finite affine combination is bounded by the sum of the individual
spatial L² norms, each weighted by the absolute value of its slope. -/
theorem omission_spatial_norm_sum_le {d : ℕ} {U : Set (Vec d)} {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Finset ι) (p : ι → ℝ) (V : ι → Vec d → E)
    (hV : ∀ i ∈ T, MemLp (V i) 2 (volume.restrict U)) :
    normalizedL2On U (fun x => ‖∑ i ∈ T, p i • V i x‖) ≤
      ∑ i ∈ T, |p i| * normalizedL2On U (fun x => ‖V i x‖) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [normalizedL2On, volumeAverage]
  | insert i T hi IH =>
    simp only [Finset.sum_insert hi]
    have hV' (j) (hj : j ∈ T) := hV j (Finset.mem_insert_of_mem hj)
    have hsum : MemLp (fun x => ∑ j ∈ T, p j • V j x) 2 (volume.restrict U) :=
      memLp_finsetSum _ (fun j hj => (hV' j hj).const_smul _)
    refine (omission_spatial_norm_add_le ((hV i (Finset.mem_insert_self _ _)).const_smul _) hsum).trans ?_
    change normalizedL2On U (fun x => ‖p i • V i x‖) + _ ≤ _
    rw [omission_spatial_norm_smul]
    exact add_le_add_right (IH hV') _

end SpontaneousStochasticity.Omit
