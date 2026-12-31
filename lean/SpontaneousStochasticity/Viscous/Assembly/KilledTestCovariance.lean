module

public import SpontaneousStochasticity.Viscous.Tests.Basic
public import SpontaneousStochasticity.Scale.Path
import SpontaneousStochasticity.Viscous.Assembly.PathCovariance

/-! # Covariance of the killed path tests under the affine path map -/

public section

namespace SpontaneousStochasticity.Viscous

open Homogenization MarkovProcess MeasureTheory Pathtest Scale Set
open scoped BoundedContinuousFunction ENNReal NNReal

variable {d k : ℕ}

/-- Precomposition of a spatial datum by the inverse of `y ↦ z + s • y`. -/
@[expose] noncomputable def viscousInverseAffineDatum (z : Vec d) (s : ℝ)
    (f : Vec d →ᵇ ℝ) : Vec d →ᵇ ℝ :=
  f.compContinuous ⟨fun x => s⁻¹ • (x - z), by fun_prop⟩

private theorem viscousTriadic_test_survival (gamma : ℝ) (z : Vec d) (l : ℤ)
    (c : Vec d) (r : ℝ) (w : ContinuousPath (Vec d)) (u : Fin k → ℝ) :
    let s : ℝ := (3 : ℝ) ^ l
    let T : ℝ := (3 : ℝ) ^ ((2 - gamma) * (l : ℝ))
    ENNReal.ofReal (∑ i, (T • u) i) < w.exitTime (openCube c r) ↔
      ENNReal.ofReal (∑ i, u i) <
        (affinePullbackPath z s T.toNNReal w).exitTime (openCube (s⁻¹ • (c - z)) (r / s)) := by
  intro s T
  have hT : 0 < T := Real.rpow_pos_of_pos (by norm_num) _
  have he := exitTime_triadic_pullback gamma z l c r w
  change _ = (T.toNNReal : ℝ≥0∞) * _ at he
  rw [he]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ENNReal.ofReal_mul hT.le]
  exact ENNReal.mul_lt_mul_iff_right (ne_of_gt (ENNReal.ofReal_pos.mpr hT)) ENNReal.ofReal_ne_top

/-- The gap substitution transforms the discount and the strict survival
event together. It contributes the inverse power of the clock factor. -/
theorem viscousKilledPathTest_triadic (gamma : ℝ) (z : Vec d) (l : ℤ)
    (c : Vec d) (r : ℝ) (lam : Fin k → ℝ) (f : Fin k → Vec d →ᵇ ℝ)
    (w : ContinuousPath (Vec d)) :
    let s : ℝ := (3 : ℝ) ^ l
    let t : ℝ := (3 : ℝ) ^ ((2 - gamma) * (l : ℝ))
    let Q := openCube c r
    let Q' := openCube (s⁻¹ • (c - z)) (r / s)
    killedPathTest Q' lam (fun i => restrictBCF Q' (f i))
        (affinePullbackPath z s t.toNNReal w) =
      (t ^ k)⁻¹ * killedPathTest Q (fun i => t⁻¹ * lam i)
        (fun i => restrictBCF Q (viscousInverseAffineDatum z s (f i))) w := by
  classical
  intro s t Q Q'
  have ht : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  let W := affinePullbackPath z s t.toNNReal w
  let G (u : Fin k → ℝ) : ℝ :=
    if ENNReal.ofReal (∑ i, u i) < w.exitTime Q then
      pathTestWeight (fun i => t⁻¹ * lam i) u * ∏ i,
        if hx : w (pathTestTime u i) ∈ Q then
          restrictBCF Q (viscousInverseAffineDatum z s (f i)) ⟨w (pathTestTime u i), hx⟩
        else 0
    else 0
  unfold killedPathTest
  change (∫ u in Ici 0, _) = (t ^ k)⁻¹ * ∫ u in Ici 0, G u
  rw [← viscousGapIntegral_comp_smul ht G]
  apply setIntegral_congr_fun measurableSet_Ici
  intro u hu
  dsimp only
  have hu' : t • u ∈ Ici (0 : Fin k → ℝ) := fun i => mul_nonneg ht.le (hu i)
  by_cases h : ENNReal.ofReal (∑ i, u i) < W.exitTime Q'
  · have h' := (viscousTriadic_test_survival gamma z l c r w u).2 h
    rw [ite_eq_left h, show G (t • u) = _ from ite_eq_left h',
      viscousPathTestWeight_inv_mul_smul ht.ne']
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    have hmem := pathTest_observation_mem W u hu h i
    have hmem' : w (pathTestTime (t • u) i) ∈ Q :=
      pathTest_observation_mem w (t • u) hu' h' i
    rw [dite_eq_left hmem, dite_eq_left hmem']
    change f i (s⁻¹ • (w (t.toNNReal * pathTestTime u i) - z)) =
      f i (s⁻¹ • (w (pathTestTime (t • u) i) - z))
    rw [viscousPathTestTime_smul ht.le]
  · have h' := fun h' => h ((viscousTriadic_test_survival gamma z l c r w u).1 h')
    rw [ite_eq_right h, show G (t • u) = 0 from ite_eq_right h']

end SpontaneousStochasticity.Viscous
