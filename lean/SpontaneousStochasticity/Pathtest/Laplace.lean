module

public import SpontaneousStochasticity.Pathtest.Tests
public import Mathlib.Data.PNat.Basic
import SpontaneousStochasticity.Classical.Laplace
import Mathlib.MeasureTheory.Integral.Prod

/-! # Recovering finite-dimensional observations from path-test expectations -/

public section

namespace SpontaneousStochasticity.Pathtest

open Homogenization MarkovProcess MeasureTheory Set
open scoped BoundedContinuousFunction

variable {d : ℕ}

private theorem pathTest_integral_prod (Q : PathLaw d) {k : ℕ}
    (lam : Fin k → ℝ) (hlam : ∀ i, 0 < lam i) (f : Fin k → Vec d →ᵇ ℝ) :
    (∫ w, pathTest lam f w ∂Q.toMeasure) =
      ∫ s in Ici 0, pathTestWeight lam s * ∫ w, pathTestProduct f w s ∂Q.toMeasure := by
  let μ : Measure (Fin k → ℝ) := volume.restrict (Ici 0)
  let W := pathTestWeight lam
  let M := ∏ i, ‖f i‖
  let F (p : ContinuousPath (Vec d) × (Fin k → ℝ)) := W p.2 * pathTestProduct f p.1 p.2
  have hW : Integrable W μ := integrableOn_pathTestWeight lam hlam
  have hF : Integrable F (Q.toMeasure.prod μ) := by
    refine ((integrable_const (μ := Q.toMeasure) M).mul_prod hW).mono'
      (((continuous_pathTestWeight lam).comp continuous_snd).mul
        (continuous_pathTestProduct f)).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun p ↦ by
      change ‖W p.2 * pathTestProduct f p.1 p.2‖ ≤ M * W p.2
      have hw : 0 ≤ W p.2 := (Real.exp_pos _).le
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hw, mul_comm M]
      exact mul_le_mul_of_nonneg_left (norm_pathTestProduct_le f p.1 p.2) hw
  change (∫ w, (∫ s, F (w, s) ∂μ) ∂Q.toMeasure) = _
  rw [← integral_prod F hF, integral_prod_symm F hF]
  simp_rw [F, integral_const_mul]
  rfl

private theorem pathTest_observation_continuous (Q : PathLaw d) {k : ℕ}
    (f : Fin k → Vec d →ᵇ ℝ) :
    Continuous (fun s ↦ ∫ w, pathTestProduct f w s ∂Q.toMeasure) := by
  apply continuous_of_dominated (bound := fun _ ↦ ∏ i, ‖f i‖)
  · intro s
    exact ((continuous_pathTestProduct f).comp (continuous_id.prodMk continuous_const)
      ).aestronglyMeasurable
  · exact fun s ↦ Filter.Eventually.of_forall fun w ↦ norm_pathTestProduct_le f w s
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun w ↦
      (continuous_pathTestProduct f).comp (continuous_const.prodMk continuous_id)

private theorem norm_pathTest_observation_le (Q : PathLaw d) {k : ℕ}
    (f : Fin k → Vec d →ᵇ ℝ) (s : Fin k → ℝ) :
    ‖∫ w, pathTestProduct f w s ∂Q.toMeasure‖ ≤ ∏ i, ‖f i‖ := by
  simpa only [integral_const, probReal_univ, one_smul] using
    (norm_integral_le_of_norm_le
      (integrable_const (μ := Q.toMeasure) (∏ i, ‖f i‖))
      (Filter.Eventually.of_forall fun w ↦ norm_pathTestProduct_le f w s))

/-- The positive-integer Laplace expectations for one tuple determine its expected
product at every vector of nonnegative time gaps. -/
theorem pathTest_observation_eq_of_integer_tests (Q₁ Q₂ : PathLaw d) (k : ℕ+)
    (f : Fin k → Vec d →ᵇ ℝ)
    (h : ∀ n : Fin k → ℕ+,
      (∫ w, pathTest (fun i ↦ ((n i : ℕ) : ℝ)) f w ∂Q₁.toMeasure) =
      ∫ w, pathTest (fun i ↦ ((n i : ℕ) : ℝ)) f w ∂Q₂.toMeasure)
    (s : Fin k → ℝ) (hs : s ∈ Ici 0) :
    (∫ w, pathTestProduct f w s ∂Q₁.toMeasure) =
      ∫ w, pathTestProduct f w s ∂Q₂.toMeasure := by
  let A (Q : PathLaw d) (s : Fin k → ℝ) := ∫ w, pathTestProduct f w s ∂Q.toMeasure
  let H (s : Fin k → ℝ) := A Q₁ s - A Q₂ s
  have hA (Q : PathLaw d) : Continuous (A Q) := pathTest_observation_continuous Q f
  have hH : Continuous H := (hA Q₁).sub (hA Q₂)
  let M := ∏ i, ‖f i‖
  have hb (Q : PathLaw d) (s : Fin k → ℝ) : ‖A Q s‖ ≤ M :=
    norm_pathTest_observation_le Q f s
  have hz (n : Fin k → ℕ+) :
      ∫ s in Ici 0, pathTestWeight (fun i ↦ ((n i : ℕ) : ℝ)) s * H s = 0 := by
    let lam (i : Fin k) := ((n i : ℕ) : ℝ)
    have hlam (i : Fin k) : 0 < lam i := Nat.cast_pos.mpr (n i).pos
    have hW := integrableOn_pathTestWeight lam hlam
    have hi (Q : PathLaw d) :
        IntegrableOn (fun s ↦ pathTestWeight lam s * A Q s) (Ici 0) :=
      (hW.mul_const M).mono' ((continuous_pathTestWeight lam).mul (hA Q)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun s ↦ by
          have hw : 0 ≤ pathTestWeight lam s := (Real.exp_pos _).le
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hw]
          exact mul_le_mul_of_nonneg_left (hb Q s) hw)
    change (∫ s in Ici 0, pathTestWeight lam s * (A Q₁ s - A Q₂ s)) = 0
    simp_rw [mul_sub]
    rw [integral_sub (hi Q₁) (hi Q₂), ← pathTest_integral_prod Q₁ lam hlam f,
      ← pathTest_integral_prod Q₂ lam hlam f, h n, sub_self]
  have hzero := Classical.laplace_transform_uniqueness k H hH.continuousOn
    ⟨M + M, fun s _ ↦ by
      rw [← Real.norm_eq_abs]
      exact (norm_sub_le _ _).trans (add_le_add (hb Q₁ s) (hb Q₂ s))⟩ hz hs
  exact sub_eq_zero.mp hzero

end SpontaneousStochasticity.Pathtest
