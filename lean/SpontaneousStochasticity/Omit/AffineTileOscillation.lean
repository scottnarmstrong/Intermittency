module

public import SpontaneousStochasticity.Omit.SpatialTriangle
import Homogenization.HighContrast.Coupled.WeakForm
import Homogenization.CoarseGraining.ResponseIdentities.Foundations.Algebra

/-! # The oscillation of an affine expansion difference on one tile -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open scoped ENNReal

/-- On a padded tile, the centered affine difference is bounded by the
centered neutral potential and the slope-weighted centered base correctors. -/
theorem omission_affine_tile_oscillation {d : ℕ} {U : Set (Vec d)}
    [IsFiniteMeasure (volume.restrict U)] (u : H1Function U) (ui : Fin d → H1Function U) (p : Vec d) :
    let ξ := u - ∑ i, p i • ui i
    normalizedL2On U (fun x => ξ.toFun x - volumeAverage U ξ.toFun) ≤
      normalizedL2On U (fun x => u.toFun x - volumeAverage U u.toFun) +
        ∑ i, |p i| * normalizedL2On U (fun x => (ui i).toFun x - volumeAverage U (ui i).toFun) := by
  intro ξ
  let f := fun x => u.toFun x - volumeAverage U u.toFun
  let g (i : Fin d) := fun x => (ui i).toFun x - volumeAverage U (ui i).toFun
  have hf : MemLp f 2 (volume.restrict U) := u.memL2.sub (memLp_const _)
  have hg (i : Fin d) : MemLp (g i) 2 (volume.restrict U) := (ui i).memL2.sub (memLp_const _)
  have hgi (i : Fin d) : IntegrableOn (fun x => p i * (ui i).toFun x) U :=
    ((ui i).memL2.integrable one_le_two).const_mul _
  have hG : IntegrableOn (fun x => ∑ i, p i * (ui i).toFun x) U :=
    integrable_finsetSum _ (fun i _ => hgi i)
  have hA : volumeAverage U ξ.toFun = volumeAverage U u.toFun - ∑ i, p i * volumeAverage U (ui i).toFun := by
    simp only [ξ, H1Function.sub_toFun, H1Function.sum_toFun, H1Function.smul_toFun]
    unfold volumeAverage
    rw [integral_sub (u.memL2.integrable one_le_two) hG, integral_finsetSum _ (fun i _ => hgi i),
      mul_sub, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul]
    ring
  have he (x : Vec d) : ξ.toFun x - volumeAverage U ξ.toFun = f x - ∑ i, p i • g i x := by
    rw [hA]
    simp only [ξ, f, g, H1Function.sub_toFun, H1Function.sum_toFun, H1Function.smul_toFun,
      smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  have hn (f : Vec d → ℝ) : normalizedL2On U (fun x => ‖f x‖) = normalizedL2On U f := by
    simp only [normalizedL2On, Real.norm_eq_abs, sq_abs]
  have hsum : MemLp (fun x => ∑ i, p i • g i x) 2 (volume.restrict U) :=
    memLp_finsetSum _ (fun i _ => by exact (hg i).const_smul (p i))
  simp_rw [he, sub_eq_add_neg]
  have h := omission_spatial_norm_add_le (f := f) (g := -(fun x => ∑ i, p i • g i x)) hf hsum.neg
  have H := omission_spatial_norm_sum_le (U := U) Finset.univ p g (fun i _ => hg i)
  simp only [Pi.neg_apply, norm_neg, hn] at h H
  exact h.trans (add_le_add_right H _)

end SpontaneousStochasticity.Omit
