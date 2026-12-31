module

public import IntermittentField.Exponents.Dimension.Moment
public import IntermittentField.Exponents.Dimension.Frostman

/-!
# The expected energy of `μ_tr`

`E ∬ |x - y|^{-α} dμ_tr dμ_tr ≤ 3^{2α} E[μ_tr(Ā_*)^2] + 3^α 3^d ∑_n 3^{α(n+2)} E ∑_Q μ_tr(Q)^2`
and `E ∑_Q μ_tr(Q)^2 ≤ d^2 3^{-nd} 𝒟_2(n+2)` (`sections/08-exponents.tex:312-314`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace IntermittentField.Dimension

variable {d : ℕ}

theorem measurable_massSq {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    (μ : Ω → VectorMeasure (Vec d) (Mat d))
    (hμ : ∀ E, MeasurableSet E → Measurable fun ω ↦ μ ω E) :
    Measurable fun ω ↦ massSq n (μ ω) :=
  Measurable.tsum fun z => (ENNReal.measurable_ofReal.comp
    ((continuous_id.matrix_trace.measurable).comp (hμ _ (measurableSet_cellSet n z.1)))).pow_const 2

/-- `E ∑_Q μ_tr(Q)^2 ≤ d^2 3^{-nd} 𝒟_2(n + 2)`. -/
theorem lintegral_massSq_le (hd : 0 < d) (M : ABKModel d)
    (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (hpsd : ∀ᵐ ω ∂M.P.toMeasure, ∀ E, MeasurableSet E → (μ ω E).PosSemidef) (n : ℕ) :
    ∫⁻ ω, massSq n (μ ω) ∂M.P.toMeasure ≤
      ENNReal.ofReal ((d : ℝ) ^ 2 * ((3 : ℝ) ^ (n * d))⁻¹) *
        dissipationMoment M μ 2 ((n : ℤ) + 2) (by omega) := by
  have hc : (0 : ℝ) ≤ (d : ℝ) ^ 2 * ((3 : ℝ) ^ (n * d))⁻¹ := by positivity
  calc ∫⁻ ω, massSq n (μ ω) ∂M.P.toMeasure
      ≤ ∫⁻ ω, ENNReal.ofReal ((d : ℝ) ^ 2 * ((3 : ℝ) ^ (n * d))⁻¹) *
          ENNReal.ofReal (cellAvg (cellIndex d (-((n : ℤ) + 2)) (-2))
            fun y => cellMoment n (μ ω) (y : Fin d → ℤ)) ∂M.P.toMeasure :=
        lintegral_mono_ae (hpsd.mono fun ω h => by
          refine (massSq_le hd n (μ ω) h).trans_eq ?_
          rw [← ENNReal.ofReal_mul hc, mul_assoc])
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rfl

theorem trMass_univ_sq_le_massSq (m : VectorMeasure (Vec d) (Mat d))
    (hpsd : ∀ E, MeasurableSet E → (m E).PosSemidef)
    (hA : m (frontier (Metric.ball (0 : Vec d) ((3 : ℝ) ^ (-2 : ℤ) / 2))) = 0) :
    trMass m Set.univ ^ 2 ≤ massSq 0 m := by
  have hz : (0 : Fin d → ℤ) ∈ cellIndex d (-(((0 : ℕ) : ℤ) + 2)) (-2) := by
    rw [mem_cellIndex_iff]; intro i; simp
  have hcs : cellSet 0 0 = cube (0 : Vec d) (-2) := by
    have h0 : latticePt (-2) (0 : Fin d → ℤ) = 0 := by
      ext i; simp [latticePt]
    simp only [cellSet, h0, show (-(((0 : ℕ) : ℤ) + 2)) = -2 by norm_num]
  calc trMass m Set.univ ^ 2 ≤ ENNReal.ofReal (Matrix.trace (m (cube 0 (-2)))) ^ 2 := by
        gcongr; exact trMass_univ_le hpsd hA
    _ ≤ massSq 0 m := (ENNReal.le_tsum (⟨0, hz⟩ : cellIndex d (-(((0 : ℕ) : ℤ) + 2)) (-2))).trans' (by
        show _ ≤ ENNReal.ofReal (Matrix.trace (m (cellSet 0 0))) ^ 2
        rw [hcs])

/-- For one `α`, the expected energy of `μ_tr` is finite once the series is. -/
theorem energy_ae_lt_top (hd : 2 ≤ d) (M : ABKModel d)
    (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)) (hE : IsEnergyMeasure M 0 μ)
    (hpsd : ∀ᵐ ω ∂M.P.toMeasure, ∀ E, MeasurableSet E → (μ ω E).PosSemidef)
    (hfr : ∀ᵐ ω ∂M.P.toMeasure,
      μ ω (frontier (Metric.ball (0 : Vec d) ((3 : ℝ) ^ (-2 : ℤ) / 2))) = 0 ∧
      ∀ (n : ℕ) (z : Fin d → ℤ), z ∈ cellIndex d (-((n : ℤ) + 2)) (-2) →
        μ ω (frontier (Metric.ball (latticePt (-((n : ℤ) + 2)) z)
          ((3 : ℝ) ^ (-((n : ℤ) + 2)) / 2))) = 0)
    {α : ℝ} (hα : 0 < α)
    (hD0 : dissipationMoment M μ 2 (((0 : ℕ) : ℤ) + 2) (by omega) < ⊤)
    (hsum : ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (α * (n + 3))) * (3 ^ d *
      (ENNReal.ofReal ((d : ℝ) ^ 2 * ((3 : ℝ) ^ (n * d))⁻¹) *
        dissipationMoment M μ 2 ((n : ℤ) + 2) (by omega))) ≠ ⊤) :
    ∀ᵐ ω ∂M.P.toMeasure, energy (trMass (μ ω)) α < ⊤ := by
  have hmeas : ∀ n : ℕ, Measurable fun ω ↦ massSq n (μ ω) := fun n =>
    measurable_massSq n μ hE.2.1
  set c : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((3 : ℝ) ^ (α * (n + 3))) with hc
  set Ψ : (ℤ → ShellField d) → ℝ≥0∞ := fun ω => ENNReal.ofReal ((3 : ℝ) ^ (2 * α)) * massSq 0 (μ ω) +
    ∑' n : ℕ, c n * (3 ^ d * massSq n (μ ω)) with hΨ
  have hint : ∫⁻ ω, Ψ ω ∂M.P.toMeasure ≠ ⊤ := by
    have h1 : ∫⁻ ω, Ψ ω ∂M.P.toMeasure =
        ENNReal.ofReal ((3 : ℝ) ^ (2 * α)) * ∫⁻ ω, massSq 0 (μ ω) ∂M.P.toMeasure +
          ∑' n : ℕ, c n * (3 ^ d * ∫⁻ ω, massSq n (μ ω) ∂M.P.toMeasure) := by
      show ∫⁻ ω, (ENNReal.ofReal ((3 : ℝ) ^ (2 * α)) * massSq 0 (μ ω) +
        ∑' n : ℕ, c n * (3 ^ d * massSq n (μ ω))) ∂M.P.toMeasure = _
      rw [lintegral_add_left (f := fun ω => ENNReal.ofReal ((3 : ℝ) ^ (2 * α)) * massSq 0 (μ ω))
          (measurable_const.mul (hmeas 0)),
        lintegral_const_mul _ (hmeas 0), lintegral_tsum (f := fun n ω => c n * (3 ^ d * massSq n (μ ω))) fun n =>
          (measurable_const.mul (measurable_const.mul (hmeas n))).aemeasurable]
      congr 1
      exact tsum_congr fun n => by
        rw [lintegral_const_mul (f := fun ω => 3 ^ d * massSq n (μ ω)) _
            (measurable_const.mul (hmeas n)),
          lintegral_const_mul (f := fun ω => massSq n (μ ω)) _ (hmeas n)]
    rw [h1]
    refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
    · refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ?_
        (lintegral_massSq_le (by omega) M μ hpsd 0))
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD0.ne
    · refine ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum fun n => ?_)
      gcongr
      exact lintegral_massSq_le (by omega) M μ hpsd n
  have hae : ∀ᵐ ω ∂M.P.toMeasure, Ψ ω < ⊤ := by
    refine ae_lt_top' ?_ hint
    exact (measurable_const.mul (hmeas 0) |>.add (Measurable.tsum fun n =>
      measurable_const.mul (measurable_const.mul (hmeas n)))).aemeasurable
  filter_upwards [hae, hpsd, hfr] with ω hΨω hp hf
  refine lt_of_le_of_lt ?_ hΨω
  have := energy_le (trMass (μ ω)) α hα
  refine this.trans (add_le_add ?_ ?_)
  · gcongr
    exact trMass_univ_sq_le_massSq _ hp hf.1
  · refine ENNReal.tsum_le_tsum fun n => ?_
    gcongr
    exact tsum_trMass_sq_le n (μ ω) hp hf.1 (hf.2 n)

/-- The almost-sure conclusions of Theorem 3.4(f): for `δ > 0`, if the energy series converges for
every `α < δ`, then almost surely `μ_tr` has no atoms, finite `α`-energy for every `α ∈ (0, δ)`, and
every Borel set of positive `μ_tr`-measure has Hausdorff dimension at least `δ`
(`sections/08-exponents.tex:313-318`). -/
theorem ae_conclusions (hd : 2 ≤ d) (M : ABKModel d)
    (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)) (hE : IsEnergyMeasure M 0 μ)
    (hpsd : ∀ᵐ ω ∂M.P.toMeasure, ∀ E, MeasurableSet E → (μ ω E).PosSemidef)
    (hfr : ∀ᵐ ω ∂M.P.toMeasure,
      μ ω (frontier (Metric.ball (0 : Vec d) ((3 : ℝ) ^ (-2 : ℤ) / 2))) = 0 ∧
      ∀ (n : ℕ) (z : Fin d → ℤ), z ∈ cellIndex d (-((n : ℤ) + 2)) (-2) →
        μ ω (frontier (Metric.ball (latticePt (-((n : ℤ) + 2)) z)
          ((3 : ℝ) ^ (-((n : ℤ) + 2)) / 2))) = 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hD0 : dissipationMoment M μ 2 (((0 : ℕ) : ℤ) + 2) (by omega) < ⊤)
    (hsum : ∀ α : ℝ, 0 < α → α < δ →
      ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (α * (n + 3))) * (3 ^ d *
        (ENNReal.ofReal ((d : ℝ) ^ 2 * ((3 : ℝ) ^ (n * d))⁻¹) *
          dissipationMoment M μ 2 ((n : ℤ) + 2) (by omega))) ≠ ⊤) :
    ∀ᵐ ω ∂M.P.toMeasure, (∀ x : Vec d, trMass (μ ω) {x} = 0) ∧
      (∀ α : ℝ, 0 < α → α < δ → energy (trMass (μ ω)) α < ⊤) ∧
      ∀ E : Set (Vec d), MeasurableSet E → 0 < trMass (μ ω) E →
        ENNReal.ofReal δ ≤ dimH E := by
  set a : ℕ → ℝ := fun k => δ * (1 - 1 / ((k : ℝ) + 2)) with ha
  have ha0 : ∀ k, 0 < a k := fun k => by
    have : 1 / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact mul_pos hδ (by linarith)
  have haδ : ∀ k, a k < δ := fun k => by
    have : 0 < 1 / ((k : ℝ) + 2) := by positivity
    simp only [ha]; nlinarith
  have hall : ∀ᵐ ω ∂M.P.toMeasure, ∀ k : ℕ, energy (trMass (μ ω)) (a k) < ⊤ :=
    ae_all_iff.2 fun k => energy_ae_lt_top hd M μ hE hpsd hfr (ha0 k) hD0 (hsum _ (ha0 k) (haδ k))
  filter_upwards [hall] with ω hω
  have hfin : IsFiniteMeasure (trMass (μ ω)) := inferInstance
  have hen : ∀ α : ℝ, 0 < α → α < δ → energy (trMass (μ ω)) α < ⊤ := by
    intro α hα hαδ
    obtain ⟨k, hk⟩ := exists_nat_gt (δ / (δ - α))
    have hk' : α ≤ a k := by
      have h1 : 0 < δ - α := by linarith
      rw [div_lt_iff₀ h1] at hk
      simp only [ha]
      have h2 : δ / ((k : ℝ) + 2) ≤ δ - α := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      calc α ≤ δ - δ / ((k : ℝ) + 2) := by linarith
        _ = _ := by ring
    exact lt_of_le_of_lt (energy_le_add _ hα hk') (ENNReal.add_lt_top.2
      ⟨ENNReal.pow_lt_top (measure_lt_top _ _), hω k⟩)
  exact ⟨fun x => measure_singleton_eq_zero_of_energy_lt_top _ (ha0 0) (hω 0) x, hen,
    fun E hE hτ => ofReal_le_dimH_of_energy_lt_top _ hen hE hτ⟩

end IntermittentField.Dimension
