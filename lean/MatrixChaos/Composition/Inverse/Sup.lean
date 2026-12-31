module

public import MatrixChaos.Common.KolmogorovQ.Sup
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Order.IsLUB

/-! # Spatial supremum estimates for Euler compositions -/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace MatrixChaos

/-- A spatial supremum of a continuous field is measurable, by restriction
to a countable dense subset of the spatial domain. -/
theorem compFlow_measurable_iSup {X Ω : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace Ω] {A : X → Ω → ℝ≥0∞}
    (hm : ∀ x, Measurable (A x)) (hc : ∀ ω, Continuous fun x => A x ω) :
    Measurable (fun ω => ⨆ x, A x ω) := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense X
  have := hDc.to_subtype
  have h (ω : Ω) : (⨆ x : D, A x ω) = ⨆ x, A x ω :=
    hD.ciSup (hc ω) (OrderTop.bddAbove _)
  simp_rw [← h]
  exact Measurable.iSup fun x : D => hm x

/-- The order-(p) moment of the supremum of a field on an open ball is bounded
by its moment at the centre and the spatial increment bound. -/
theorem compFlow_lintegral_sup_pow_le {d : ℕ} {G : Type*}
    [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {p b : ℕ} (hp : 1 ≤ p) (hb : d < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      (A : EuclideanSpace ℝ (Fin d) → Ω → G) (a : EuclideanSpace ℝ (Fin d))
      {r M L : ℝ}, 0 < r → 0 ≤ M → 0 ≤ L →
      (∀ y, Measurable (A y)) → (∀ ω, Continuous fun y => A y ω) →
      (∫⁻ ω, ‖A a ω‖ₑ ^ p ∂P) ≤ ENNReal.ofReal L →
      (∀ y z, y ∈ Metric.closedBall a r → z ∈ Metric.closedBall a r →
        ∫⁻ ω, ‖A y ω - A z ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal (M * ‖y - z‖ ^ b)) →
      ∫⁻ ω, ⨆ y : Metric.ball a r, ‖A y ω‖ₑ ^ p ∂P ≤
        ENNReal.ofReal (C * (L + M * r ^ b)) := by
  have hpℝ : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hα : 0 < (b : ℝ) - d := sub_pos.mpr (by exact_mod_cast hb)
  obtain ⟨C, hC⟩ :=
    KolmogorovQ.lintegral_iSup_dist_rpow_le (n := d) (E := G) (p := p) hpℝ hα
  let k := (2 : ℝ) ^ (p - 1)
  have hk : 0 ≤ k := by positivity
  refine ⟨k * max 1 C, mul_nonneg hk (le_trans zero_le_one (le_max_left _ _)), ?_⟩
  intro Ω _ P A a r M L hr hM hL hm hc ha hinc
  let D (ω : Ω) := ⨆ y : Metric.ball a r, ‖A y ω - A a ω‖ₑ ^ p
  have hD : Measurable D :=
    compFlow_measurable_iSup (fun y => ((hm y).sub (hm a)).enorm.pow_const p)
      (fun ω => (ENNReal.continuous_pow p).comp (((hc ω).comp continuous_subtype_val).sub
        continuous_const).enorm)
  have hDint : (∫⁻ ω, D ω ∂P) ≤ ENNReal.ofReal (max 1 C * M * r ^ b) := by
    have h := hC P A M a r hr hm hc (fun y z hy hz => by
      simpa only [add_sub_cancel, ENNReal.rpow_natCast, Real.rpow_natCast] using hinc y z hy hz)
    simp only [add_sub_cancel, ENNReal.rpow_natCast, Real.rpow_natCast] at h
    simp_rw [← iSup_subtype'' (Metric.ball a r)] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr.le _)
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hM))
  have hpt (ω : Ω) : (⨆ y : Metric.ball a r, ‖A y ω‖ₑ ^ p) ≤
      ENNReal.ofReal k * (‖A a ω‖ₑ ^ p + D ω) := by
    refine iSup_le fun y => ?_
    have h₁ := enorm_add_le (A a ω) (A y ω - A a ω)
    rw [add_sub_cancel] at h₁
    refine (pow_le_pow_left' h₁ _).trans ?_
    have h₂ := ENNReal.rpow_add_le_mul_rpow_add_rpow (‖A a ω‖ₑ) (‖A y ω - A a ω‖ₑ) hpℝ
    have he : (2 : ℝ≥0∞) ^ ((p : ℝ) - 1) = ENNReal.ofReal k := by
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp, ENNReal.rpow_natCast]
      simp [k, ENNReal.ofReal_pow]
    rw [ENNReal.rpow_natCast, ENNReal.rpow_natCast, ENNReal.rpow_natCast, he] at h₂
    have hy : ‖A y ω - A a ω‖ₑ ^ p ≤ D ω :=
      le_iSup (fun z : Metric.ball a r => ‖A z ω - A a ω‖ₑ ^ p) y
    exact h₂.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hy) zero_le)
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal k * (‖A a ω‖ₑ ^ p + D ω) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal k * ((∫⁻ ω, ‖A a ω‖ₑ ^ p ∂P) + (∫⁻ ω, D ω ∂P)) := by
      rw [lintegral_const_mul (f := fun ω => ‖A a ω‖ₑ ^ p + D ω) _ (((hm a).enorm.pow_const p).add hD),
        lintegral_add_left ((hm a).enorm.pow_const p)]
    _ ≤ ENNReal.ofReal k * (ENNReal.ofReal L + ENNReal.ofReal (max 1 C * M * r ^ b)) :=
      mul_le_mul_of_nonneg_left (add_le_add ha hDint) zero_le
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add hL (by positivity), ← ENNReal.ofReal_mul hk]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc k (max 1 C)]
      apply mul_le_mul_of_nonneg_left _ hk
      rw [mul_add]
      exact add_le_add (le_mul_of_one_le_left hL (le_max_left _ _)) (mul_assoc _ _ _).le

end MatrixChaos
