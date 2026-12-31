module

public import IntermittentField.Frozen.Defs.designAverage
public import IntermittentField.Frozen.Defs.designLaw
import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Common.DesignTuple

/-! Proof of the theorem `IntermittentField.designAverage_eq_integral_designLaw`
(`sections/01-statements.tex:503-506`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

variable {d : ℕ}

theorem designAverage_eq_integral_designLaw {r : ℕ} (M : ABKModel d) (D : Design d r) (s : ℤ)
    (hs : D.ambient + 2 ≤ s) (f : (Fin r → Mat d) →ᵇ ℝ) :
    IsProbabilityMeasure (designLaw M D s hs) ∧
      designAverage M D s hs f = ∫ U, f U ∂designLaw M D s hs := by
  classical
  have := neZero_of_model M
  set S := cellIndex d D.ambient (s - 2) with hS
  have : Fintype S := (finite_cellIndex d _ _).fintype
  have : ∀ j, Fintype (cellIndex d (D.slot j) D.ambient) :=
    fun j ↦ (finite_cellIndex d _ _).fintype
  set Φ : S → ((j : Fin r) → cellIndex d (D.slot j) D.ambient) → (ℤ → ShellField d) →
      Fin r → Mat d := fun x T ω j ↦ (meanFactor M s)⁻¹ • cubeMatrix M.nu_pos s 0
        (cube (latticePt D.ambient (x : Fin d → ℤ) + latticePt (D.slot j) (T j : Fin d → ℤ))
          (D.slot j)) ω with hΦ
  have hmeas : ∀ x T, Measurable (Φ x T) := measurable_designTuple M D s hs
  have h0 : (0 : Fin d → ℤ) ∈ S :=
    mem_openCubeSet_originCube_iff.2 fun i ↦ by
      have := zpow_pos (by norm_num : (0 : ℝ) < 3) (s - 2)
      simp only [Pi.smul_apply, Pi.zero_apply, Int.cast_zero, smul_zero]
      constructor <;> linarith
  have hcard : (Nat.card S : ℝ≥0∞) ≠ 0 := by
    have : Nonempty S := ⟨⟨0, h0⟩⟩
    exact_mod_cast Nat.card_pos.ne'
  have hlaw : designLaw M D s hs =
      (Nat.card S : ℝ≥0∞)⁻¹ • ∑ x : S, ∑ T, D.law T • M.P.toMeasure.map (Φ x T) := by
    simp only [designLaw, Measure.sum_fintype]
    rfl
  have : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hint : ∀ x T, Integrable (fun ω ↦ f (Φ x T ω)) M.P.toMeasure := fun x T ↦
    Integrable.of_bound (f.continuous.measurable.comp (hmeas x T)).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun ω ↦ f.norm_coe_le_norm _)
  have hsum : ∑ T, D.law T = 1 := by rw [← D.law.tsum_coe, tsum_fintype]
  refine ⟨⟨?_⟩, ?_⟩
  · rw [hlaw]
    simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul,
      Measure.map_apply (hmeas _ _) MeasurableSet.univ, Set.preimage_univ, measure_univ, mul_one,
      hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.card_eq_fintype_card] at hcard ⊢
    exact ENNReal.inv_mul_cancel hcard (ENNReal.natCast_ne_top _)
  · have hpt : ∀ ω, cellAvg S (fun x ↦ ∑' T, (D.law T).toReal * f (Φ x T ω)) =
        (Nat.card S : ℝ)⁻¹ * ∑ x, ∑ T, (D.law T).toReal * f (Φ x T ω) := by
      intro ω
      rw [cellAvg, finsum_eq_sum_of_fintype, div_eq_inv_mul]
      simp only [tsum_fintype]
    have hR : ∀ x : S, Integrable f (∑ T, D.law T • M.P.toMeasure.map (Φ x T)) := fun x ↦
      (integrable_finsetSum_measure).2 fun T _ ↦
        (f.integrable _).smul_measure (D.law.apply_ne_top T)
    show ∫ ω, cellAvg S (fun x ↦ ∑' T, (D.law T).toReal * f (Φ x T ω)) ∂M.P.toMeasure = _
    simp_rw [hpt]
    rw [hlaw, integral_smul_measure, integral_finsetSum_measure fun x _ ↦ hR x,
      integral_const_mul, integral_finsetSum _ fun x _ ↦
        integrable_finsetSum _ fun T _ ↦ (hint x T).const_mul _,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [integral_finsetSum _ fun T _ ↦ (hint x T).const_mul _,
      integral_finsetSum_measure fun T _ ↦
        (f.integrable _).smul_measure (D.law.apply_ne_top T)]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [integral_const_mul, integral_smul_measure, integral_map (hmeas x T).aemeasurable
      f.continuous.aestronglyMeasurable, smul_eq_mul]

end IntermittentField.Provider
