module

public import SpontaneousStochasticity.Pathtest.Tests
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Time and space rescaling of the whole-space path tests

The general change of variables specializes to the translation and triadic
dilation in sections/07-exits.tex:142–154 and 235–239.
-/

public section

namespace SpontaneousStochasticity.Viscous

open Homogenization MarkovProcess MeasureTheory Pathtest Set
open scoped BoundedContinuousFunction NNReal Pointwise

variable {d k : ℕ}

/-- Apply the given spatial transformation and multiply the path clock by `c`. -/
@[expose] noncomputable def viscousReparametrizePath (a : C(Vec d, Vec d)) (c : ℝ≥0)
    (w : ContinuousPath (Vec d)) : ContinuousPath (Vec d) :=
  a.comp (w.comp ⟨fun t => c * t, continuous_const.mul continuous_id⟩)

theorem continuous_viscousReparametrizePath (a : C(Vec d, Vec d)) (c : ℝ≥0) :
    Continuous (viscousReparametrizePath a c) :=
  (ContinuousMap.continuous_postcomp a).comp (ContinuousMap.continuous_precomp _)

theorem viscousPathTestTime_smul {c : ℝ} (hc : 0 ≤ c)
    (s : Fin k → ℝ) (i : Fin k) :
    pathTestTime (c • s) i = c.toNNReal * pathTestTime s i := by
  unfold pathTestTime
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Real.toNNReal_mul hc]

theorem viscousPathTestWeight_inv_mul_smul {c : ℝ} (hc : c ≠ 0)
    (lam s : Fin k → ℝ) :
    pathTestWeight (fun i => c⁻¹ * lam i) (c • s) = pathTestWeight lam s := by
  unfold pathTestWeight
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply, smul_eq_mul]
  field_simp

private theorem viscousGap_smul_nonnegativeOrthant {c : ℝ} (hc : 0 < c) :
    c • (Ici (0 : Fin k → ℝ)) = Ici 0 := by
  ext s
  change (∃ t ∈ Ici (0 : Fin k → ℝ), c • t = s) ↔ s ∈ Ici (0 : Fin k → ℝ)
  constructor
  · rintro ⟨t, ht, rfl⟩ i
    exact mul_nonneg hc.le (ht i)
  · intro hs
    refine ⟨c⁻¹ • s, fun i => mul_nonneg (inv_nonneg.mpr hc.le) (hs i), ?_⟩
    rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

/-- The gap orthant is invariant under a positive uniform change of scale. -/
theorem viscousGapIntegral_comp_smul {c : ℝ} (hc : 0 < c) (G : (Fin k → ℝ) → ℝ) :
    (∫ s in Ici 0, G (c • s)) = (c ^ k)⁻¹ * ∫ s in Ici 0, G s := by
  rw [Measure.setIntegral_comp_smul_of_pos volume G (Ici 0) hc,
    viscousGap_smul_nonnegativeOrthant hc, Module.finrank_pi, Fintype.card_fin, smul_eq_mul]

/-- A spatial map composes the test data, while multiplying the clock by a
positive factor divides each discount by that factor and contributes its
inverse (k)-th power. -/
theorem viscousPathTest_reparametrize (a : C(Vec d, Vec d)) {c : ℝ} (hc : 0 < c)
    (lam : Fin k → ℝ) (f : Fin k → Vec d →ᵇ ℝ) (w : ContinuousPath (Vec d)) :
    pathTest lam f (viscousReparametrizePath a c.toNNReal w) =
      (c ^ k)⁻¹ * pathTest (fun i => c⁻¹ * lam i) (fun i => (f i).compContinuous a) w := by
  let G (s : Fin k → ℝ) := pathTestWeight (fun i => c⁻¹ * lam i) s *
    pathTestProduct (fun i => (f i).compContinuous a) w s
  have heq (s : Fin k → ℝ) : G (c • s) =
      pathTestWeight lam s * pathTestProduct f (viscousReparametrizePath a c.toNNReal w) s := by
    unfold G
    rw [viscousPathTestWeight_inv_mul_smul hc.ne']
    congr 1
    unfold pathTestProduct
    apply Finset.prod_congr rfl
    intro i _
    rw [viscousPathTestTime_smul hc.le]
    rfl
  change (∫ s in Ici 0, _) = (c ^ k)⁻¹ * ∫ s in Ici 0, G s
  simp_rw [← heq]
  exact viscousGapIntegral_comp_smul hc G

end SpontaneousStochasticity.Viscous
