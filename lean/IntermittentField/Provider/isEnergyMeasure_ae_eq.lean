module

public import IntermittentField.Frozen.Defs.IsEnergyMeasure
import IntermittentField.Inviscid.Uniqueness.Approximation
import IntermittentField.Inviscid.Uniqueness.IntegralMeasurable
import IntermittentField.Inviscid.Uniqueness.Viscous
import Mathlib.Analysis.Matrix.MeasurableSpace

/-! Proof of `IntermittentField.isEnergyMeasure_ae_eq`: the `L^1(ℙ)` limits of (e.A.measure) are
unique, and a matrix-valued measure on `□̄_m` is determined by its integrals against a countable
sup-norm dense family of continuous functions. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

private theorem ivuniq_opNorm_sub_le (X Y Z : Mat d) :
    Book.Ch02.matrixOperatorNorm (X - Z) ≤
      Book.Ch02.matrixOperatorNorm (Y - X) + Book.Ch02.matrixOperatorNorm (Y - Z) := by
  have : X - Z = (Y - Z) - (Y - X) := by abel
  rw [this, add_comm]
  unfold Book.Ch02.matrixOperatorNorm
  rw [map_sub]
  exact norm_sub_le _ _

private theorem ivuniq_continuous_opNorm :
    Continuous (Book.Ch02.matrixOperatorNorm : Mat d → ℝ) := by
  unfold Book.Ch02.matrixOperatorNorm
  exact continuous_norm.comp
    (LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearMap)

private theorem ivuniq_eq_of_opNorm_le {X : Mat d} (h : Book.Ch02.matrixOperatorNorm X ≤ 0) :
    X = 0 := by
  unfold Book.Ch02.matrixOperatorNorm at h
  exact (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).injective
    (by rw [map_zero]; exact norm_le_zero_iff.1 h)

private theorem ivuniq_ae_eq_integral (M : ABKModel d) (m : ℤ)
    {μ μ' : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hμ : IsEnergyMeasure M m μ) (hμ' : IsEnergyMeasure M m μ')
    {g : Vec d → ℝ} (hg : Continuous g) :
    ∀ᵐ ω ∂M.P.toMeasure, ∫ᵛ x, g x ∂•μ ω = ∫ᵛ x, g x ∂•μ' ω := by
  have := neZero_of_model M
  unfold IsEnergyMeasure at hμ hμ'
  obtain ⟨hs, hm, hc⟩ := hμ
  obtain ⟨hs', hm', hc'⟩ := hμ'
  have hK : IsCompact (closure (cube (0 : Vec d) m)) := (cube_isDomain 0 m).2.1.isCompact_closure
  have hX := @ivuniq_measurable_integral (Vec d) _ _ _ (Mat d) _ _ _ _
    (inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ)))
    (inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))) _ _ _ hK _ hm hs _ hg
  have hX' := @ivuniq_measurable_integral (Vec d) _ _ _ (Mat d) _ _ _ _
    (inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ)))
    (inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))) _ _ _ hK _ hm' hs' _ hg
  let A (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) : Mat d :=
    (ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m) • Matrix.of fun a b ↦
      ∫ x in cube 0 m, g x * ((gradMatrix ν.2 m ω x).transpose * gradMatrix ν.2 m ω x) a b
  have hA (ν : {v : ℝ // 0 < v}) : Measurable (A ν) :=
    Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ by
      simpa [A, Matrix.smul_apply] using (ivuniq_measurable_energyIntegral ν.2 m hg a b).const_mul _
  have hN (ν : {v : ℝ // 0 < v}) {Z : (ℤ → ShellField d) → Mat d} (hZ : Measurable Z) :
      Measurable fun ω ↦ ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (A ν ω - Z ω)) :=
    ENNReal.measurable_ofReal.comp (ivuniq_continuous_opNorm.measurable.comp
      (Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦
        ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp (hA ν))).sub
          ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp hZ))))
  have h1 : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ENNReal.ofReal
      (Book.Ch02.matrixOperatorNorm (A ν ω - ∫ᵛ x, g x ∂•μ ω)) ∂M.P.toMeasure)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
    simpa only [Real.rpow_one] using hc g hg.continuousOn 1 one_pos
  have h2 : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ENNReal.ofReal
      (Book.Ch02.matrixOperatorNorm (A ν ω - ∫ᵛ x, g x ∂•μ' ω)) ∂M.P.toMeasure)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
    simpa only [Real.rpow_one] using hc' g hg.continuousOn 1 one_pos
  have : (comap Subtype.val (𝓝[>] (0 : ℝ)) : Filter {v : ℝ // 0 < v}).NeBot := by
    refine Filter.comap_neBot fun t ht ↦ ?_
    obtain ⟨u, hu, hut⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ht
    exact ⟨⟨u / 2, by simpa using hu⟩, hut ⟨by simpa using hu, by simpa using hu⟩⟩
  have hle (ν : {v : ℝ // 0 < v}) : ∫⁻ ω, ENNReal.ofReal (Book.Ch02.matrixOperatorNorm
      (∫ᵛ x, g x ∂•μ ω - ∫ᵛ x, g x ∂•μ' ω)) ∂M.P.toMeasure ≤
      ∫⁻ ω, ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (A ν ω - ∫ᵛ x, g x ∂•μ ω)) ∂M.P.toMeasure +
      ∫⁻ ω, ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (A ν ω - ∫ᵛ x, g x ∂•μ' ω))
        ∂M.P.toMeasure := by
    rw [← lintegral_add_left (hN ν hX)]
    refine lintegral_mono fun ω ↦ ?_
    rw [← ENNReal.ofReal_add (Book.Ch02.matrixOperatorNorm_nonneg _)
      (Book.Ch02.matrixOperatorNorm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (ivuniq_opNorm_sub_le _ (A ν ω) _)
  have h0 := ge_of_tendsto' (h1.add h2) hle
  have hNZ : Measurable fun ω ↦ ENNReal.ofReal (Book.Ch02.matrixOperatorNorm
      (∫ᵛ x, g x ∂•μ ω - ∫ᵛ x, g x ∂•μ' ω)) :=
    ENNReal.measurable_ofReal.comp (ivuniq_continuous_opNorm.measurable.comp
      (Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦
        ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp hX)).sub
          ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp hX'))))
  rw [add_zero, nonpos_iff_eq_zero] at h0
  replace h0 := (lintegral_eq_zero_iff hNZ).1 h0
  filter_upwards [h0] with ω hω
  exact sub_eq_zero.1 (ivuniq_eq_of_opNorm_le (by simpa using hω))

/-- Two energy measures of the same law and scale agree almost surely (the limit in (e.A.measure)
is unique). -/
theorem isEnergyMeasure_ae_eq (M : ABKModel d) (m : ℤ)
    {μ μ' : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hμ : IsEnergyMeasure M m μ) (hμ' : IsEnergyMeasure M m μ') :
    ∀ᵐ ω ∂M.P.toMeasure, μ ω = μ' ω := by
  have hK : IsCompact (closure (cube (0 : Vec d) m)) := (cube_isDomain 0 m).2.1.isCompact_closure
  obtain ⟨f, hfc, hdense⟩ := ivuniq_exists_dense hK
  have h := ae_all_iff.2 fun n ↦ ivuniq_ae_eq_integral M m hμ hμ' (hfc n)
  have := neZero_of_model M
  unfold IsEnergyMeasure at hμ hμ'
  filter_upwards [h] with ω hω
  exact ivuniq_eq_of_dense hK (hμ.1 ω) (hμ'.1 ω) hfc hdense hω

end

end IntermittentField.Provider
