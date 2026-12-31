module

public import AnomalousScaling.Model.Core.Solution
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Linearity of the slope of the affine fit

The slope `∇ℓ(w, U)` of AZ Definition 3.2(a) is linear in `w ∈ L²(U)`: the closest affine
function is the orthogonal projection of `w` onto the affine functions.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support
open scoped RealInnerProductSpace

namespace AnomalousScaling.Model

variable {d : ℕ} {U : Set (Vec d)}

private theorem affineDistOn_sq_of_ae (w f : ScalarL2 U) (p : ℝ × Vec d)
    (hf : f =ᵐ[volume.restrict U] affineEval p.1 p.2) :
    affineDistOn U w p.1 p.2 ^ 2 = (volume U).toReal⁻¹ * ‖w - f‖ ^ 2 := by
  rw [affineDistOn, normalizedL2On_sq, volumeAverage, ← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub w f, hf] with x hsub hx
  rw [hsub, Pi.sub_apply, hx]
  simp [pow_two]

private theorem starProjection_isAffineMinimizer
    (B : (ℝ × Vec d) →ₗ[ℝ] ScalarL2 U)
    (hB : ∀ q : ℝ × Vec d, B q =ᵐ[volume.restrict U] affineEval q.1 q.2)
    {w : ScalarL2 U} {p : ℝ × Vec d} (hp : B p = B.range.starProjection w) :
    IsAffineMinimizer U w p.1 p.2 := by
  refine le_antisymm ?_ (affineExcessRaw_le_affineDistOn U w p.1 p.2)
  apply le_csInf (affineDistSet_nonempty U w)
  rintro _ ⟨q, rfl⟩
  apply le_of_pow_le_pow_left₀ two_ne_zero (affineDistOn_nonneg U w q.1 q.2)
  rw [affineDistOn_sq_of_ae w (B p) p (hB p), affineDistOn_sq_of_ae w (B q) q (hB q)]
  apply mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ENNReal.toReal_nonneg)
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [hp, Submodule.starProjection_minimal]
  have hb : BddBelow (Set.range fun x : B.range => ‖w - (x : ScalarL2 U)‖) := by
    exact ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩
  exact ciInf_le hb ⟨B q, ⟨q, rfl⟩⟩

/-- `w ↦ ∇ℓ(w, U)` is linear. -/
theorem affineSlope_smul_add
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (a : ℝ) (u v : ScalarL2 U) :
    affineSlope U hU (a • u + v) = a • affineSlope U hU u + affineSlope U hU v := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
  have hm (p : ℝ × Vec d) : MemLp (affineEval p.1 p.2) 2 (volume.restrict U) := by
    have hc : Continuous (affineEval p.1 p.2) := by
      unfold affineEval vecDot
      fun_prop
    obtain ⟨C, hC⟩ := hU.2.1.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
    exact MemLp.of_bound hc.aestronglyMeasurable C
      (ae_restrict_of_ae_restrict_of_subset subset_closure
        (ae_restrict_of_forall_mem isClosed_closure.measurableSet hC))
  have hlin (c : ℝ) (p q : ℝ × Vec d) (x : Vec d) :
      affineEval (c • p + q).1 (c • p + q).2 x =
        c * affineEval p.1 p.2 x + affineEval q.1 q.2 x := by
    change c * p.1 + q.1 + dotProduct (c • p.2 + q.2) x = _
    rw [add_dotProduct, smul_dotProduct]
    change _ = c * (p.1 + dotProduct p.2 x) + (q.1 + dotProduct q.2 x)
    ring
  let A (p : ℝ × Vec d) : ScalarL2 U := (hm p).toLp _
  have ha (c : ℝ) (p q : ℝ × Vec d) : A (c • p + q) = c • A p + A q := by
    apply Lp.ext
    filter_upwards [(hm (c • p + q)).coeFn_toLp, (hm p).coeFn_toLp, (hm q).coeFn_toLp,
      Lp.coeFn_add (c • A p) (A q), Lp.coeFn_smul c (A p)] with x hsum hp hq hadd hc
    rw [hsum, hadd, Pi.add_apply, hc, Pi.smul_apply, hp, hq]
    exact hlin c p q x
  have h0 : A 0 = 0 := by
    simpa only [one_smul, add_zero, left_eq_add] using ha 1 0 0
  let B : (ℝ × Vec d) →ₗ[ℝ] ScalarL2 U :=
    { toFun := A
      map_add' := fun p q => by simpa only [one_smul] using ha 1 p q
      map_smul' := fun c p => by simpa only [add_zero, h0, RingHom.id_apply] using ha c p 0 }
  let K := LinearMap.range B
  have hslope (w : ScalarL2 U) (p : ℝ × Vec d) (hp : B p = K.starProjection w) :
      p.2 = affineSlope U hU w :=
    (eq_affineSlope_iff U hU w p.2).2 ⟨p.1, starProjection_isAffineMinimizer B
      (fun q => (hm q).coeFn_toLp) hp⟩
  have hrange (w : ScalarL2 U) : K.starProjection w ∈ LinearMap.range B := by
    rw [Submodule.starProjection_apply]
    exact Submodule.coe_mem _
  obtain ⟨p, hp⟩ := hrange u
  obtain ⟨q, hq⟩ := hrange v
  have hpq : B (a • p + q) = K.starProjection (a • u + v) := by
    rw [map_add, map_smul, hp, hq, map_add, map_smul]
  rw [← hslope u p hp, ← hslope v q hq, ← hslope (a • u + v) (a • p + q) hpq]
  rfl

end AnomalousScaling.Model
