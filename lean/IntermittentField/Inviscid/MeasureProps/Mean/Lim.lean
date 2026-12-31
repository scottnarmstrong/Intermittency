module

public import IntermittentField.Inviscid.MeasureProps.Mean.Symm
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
import IntermittentField.Inviscid.Limit.Dict
import IntermittentField.Inviscid.Uniqueness.Variation

/-! # The mean of an energy measure is the limit of the means at positive viscosity

For `μ` with `IsEnergyMeasure M 0 μ` (its last clause with `f ≡ 1`, `p = 1`): the integrals
`(ν/σ̄) ∫_D (JᵗJ)_{ab}` converge to `μ ω univ` in `L¹(ℙ)`, so `μ ω univ` is integrable and its mean is
the limit of the means. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- **`L¹` limit of the viscous means** (Theorem 3.1(d), (e.A.measure) with `f = 1`). -/
theorem ivpropA_tendsto_mean (M : ABKModel d) {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hμ : IsEnergyMeasure M 0 μ)
    (hint : ∀ (ν : {v : ℝ // 0 < v}) (a b : Fin d),
      Integrable (fun ω ↦ ivpropA_diss ν ω a b) M.P.toMeasure) (a b : Fin d) :
    Integrable (fun ω ↦ μ ω Set.univ a b) M.P.toMeasure ∧
      Tendsto (fun ν : {v : ℝ // 0 < v} ↦ (ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0) *
          ∫ ω, ivpropA_diss ν ω a b ∂M.P.toMeasure)
        (comap Subtype.val (𝓝[>] 0)) (𝓝 (∫ ω, μ ω Set.univ a b ∂M.P.toMeasure)) := by
  obtain ⟨-, hmeas, hconv⟩ := hμ
  have h1 := hconv (fun _ ↦ 1) continuousOn_const 1 one_pos
  have hG : ∀ ω, ∫ᵛ x, (fun _ : Vec d ↦ (1 : ℝ)) x ∂• μ ω = μ ω Set.univ := fun ω ↦ by
    have := ivuniq_isFiniteMeasure_variation (μ ω)
    have := VectorMeasure.integral_const (μ := μ ω) (B := ContinuousLinearMap.lsmul ℝ ℝ) (1 : ℝ)
    simp only [ContinuousLinearMap.lsmul_apply, one_smul] at this
    exact this
  set F : Filter {v : ℝ // 0 < v} := comap Subtype.val (𝓝[>] 0) with hF
  have := ivlim_neBot
  have hGm : AEStronglyMeasurable (fun ω ↦ μ ω Set.univ a b) M.P.toMeasure :=
    (((measurable_pi_apply b).comp ((measurable_pi_apply a).comp
      (hmeas Set.univ MeasurableSet.univ))) : Measurable fun ω ↦ μ ω Set.univ a b).aestronglyMeasurable
  have hAint (ν : {v : ℝ // 0 < v}) : Integrable (fun ω ↦ (ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0) *
      ivpropA_diss ν ω a b) M.P.toMeasure := (hint ν a b).const_mul _
  have hlim : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ‖(ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0) *
      ivpropA_diss ν ω a b - μ ω Set.univ a b‖ₑ ∂M.P.toMeasure) F (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le) (fun ν ↦ ?_)
    refine lintegral_mono fun ω ↦ ?_
    rw [Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_one, hG ω]
    refine le_of_eq_of_le ?_ (abs_entry_le_matrixOperatorNorm
      (((ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0) • Matrix.of fun a b ↦
        ∫ x in cube 0 0, 1 * ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) a b) -
          μ ω Set.univ) a b)
    simp only [ivpropA_diss, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, one_mul,
      smul_eq_mul]
  obtain ⟨ν₀, hν₀⟩ := (hlim.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))).exists
  have hdiff : Integrable (fun ω ↦ (ν₀.1 / sigmaBar { M with nu := ν₀.1, nu_pos := ν₀.2 } 0) *
      ivpropA_diss ν₀ ω a b - μ ω Set.univ a b) M.P.toMeasure :=
    ⟨(hAint ν₀).aestronglyMeasurable.sub hGm, hν₀.trans ENNReal.one_lt_top⟩
  have hGi : Integrable (fun ω ↦ μ ω Set.univ a b) M.P.toMeasure :=
    ((hAint ν₀).sub hdiff).congr (ae_of_all _ fun ω ↦ by simp)
  refine ⟨hGi, ?_⟩
  have := tendsto_integral_of_L1' (μ := M.P.toMeasure) (fun ω ↦ μ ω Set.univ a b)
    (Eventually.of_forall hAint)
    (hlim.congr fun ν ↦ (eLpNorm_one_eq_lintegral_enorm ((hAint ν).aestronglyMeasurable.sub hGm)).symm)
  simpa only [integral_const_mul] using this

end IntermittentField
