module

public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import QuenchedIntermittency.Frozen.Defs.Flat_qiholder_Dbar
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.traceMeasure
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_traceMeasure
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_slopeEnergyMeasure
import IntermittentField.Inviscid.MeasureProps.Pos.Extend
import IntermittentField.Inviscid.MeasureProps.Props.Psd
import QuenchedIntermittency.Flat.Analytic.Step1.Geometry
import ScalarMultifractal.Frozen.slopeEnergyMeasure_apply
import ScalarMultifractal.Frozen.traceMeasure_apply

/-! # The scalar energy measures as a measurable family (Section 10.3)

Source: `sections/10-typical.tex:95-100`. The trace `τ` and the measures `μ_ξ` are the measures
`∑ c_{ij} 𝓜_{ij}`, with `c` the identity or `ξ ⊗ ξ`. Outside a null set, on which they are replaced by
zero, they form measurable families of finite measures carried by the closed cube. -/

public section

open MeasureTheory Set Homogenization AnomalousScaling IntermittentField QuenchedIntermittency
open QuenchedIntermittency.Flat
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.Constancy

variable {d : ℕ}

/-- The trace measure (`none`) and the energy measures in the directions `ξ`. -/
@[expose] noncomputable def scalarMeasure (s : Option (Vec d)) (A : VectorMeasure (Vec d) (Mat d))
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) : Measure (Vec d) :=
  match s with
  | none => traceMeasure A hA
  | some ξ => slopeEnergyMeasure ξ A

/-- The coefficients of the trace and of the directions. -/
@[expose] noncomputable def scalarCoeff (s : Option (Vec d)) (i j : Fin d) : ℝ :=
  match s with
  | none => if i = j then 1 else 0
  | some ξ => ξ i * ξ j

private theorem vecDot_quad (ξ : Vec d) (Z : Mat d) :
    vecDot ξ (matVecMul Z ξ) = ∑ i, ∑ j, scalarCoeff (some ξ) i j * Z i j := by
  simp only [vecDot, matVecMul, scalarCoeff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem trace_eq (Z : Mat d) : Matrix.trace Z = ∑ i, ∑ j, scalarCoeff none i j * Z i j := by
  simp [Matrix.trace, scalarCoeff]

/-- The mass of a set. -/
theorem scalarMeasure_apply (s : Option (Vec d)) {A : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) {E : Set (Vec d)} (hE : MeasurableSet E) :
    scalarMeasure s A hA E = ENNReal.ofReal (∑ i, ∑ j, scalarCoeff s i j * A E i j) := by
  cases s with
  | none => exact (traceMeasure_apply hA hE).trans (by rw [trace_eq])
  | some ξ => exact (slopeEnergyMeasure_apply hA ξ hE).trans (by rw [vecDot_quad])

theorem isFiniteMeasure_scalarMeasure (s : Option (Vec d)) {A : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) : IsFiniteMeasure (scalarMeasure s A hA) :=
  ⟨by rw [scalarMeasure_apply s hA .univ]; exact ENNReal.ofReal_lt_top⟩

/-- The trace measure is the sum of the energy measures in the coordinate directions. -/
theorem scalarMeasure_none_eq_sum {A : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) :
    scalarMeasure none A hA = ∑ l, scalarMeasure (some (basisVec l)) A hA := by
  have he (l : Fin d) (Z : Mat d) : ∑ i, ∑ j, scalarCoeff (some (basisVec l)) i j * Z i j = Z l l := by
    simp [scalarCoeff, basisVec, Pi.single_apply]
  ext E hE
  rw [Measure.finsetSum_apply]
  simp only [scalarMeasure_apply _ hA hE, he]
  rw [← trace_eq]
  exact ENNReal.ofReal_sum_of_nonneg fun l _ ↦ (hA E hE).diag_nonneg

/-- The integrals of bounded continuous functions are combinations of the entries. -/
theorem integral_scalarMeasure (s : Option (Vec d)) {A : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef)
    (hc : ∀ E, MeasurableSet E → A E = A (E ∩ closure (cube (0 : Vec d) 0))) {g : Vec d → ℝ}
    (hg : Continuous g) {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) :
    ∫ x, g x ∂scalarMeasure s A hA = ∑ i, ∑ j, scalarCoeff s i j * (∫ᵛ x, g x ∂•A) i j := by
  have hsome (ξ : Vec d) : ∫ x, g x ∂scalarMeasure (some ξ) A hA =
      ∑ i, ∑ j, scalarCoeff (some ξ) i j * (∫ᵛ x, g x ∂•A) i j := by
    obtain ⟨ρ, _, hρ, hρg⟩ := ivpos_quad_measure hA hc ξ
    rw [← vecDot_quad, hρg g hg]
    congr 1
    ext E hE
    rw [scalarMeasure_apply _ hA hE, ← vecDot_quad, ← hρ E hE, ofReal_measureReal]
  cases s with
  | some ξ => exact hsome ξ
  | none =>
    have := fun l ↦ isFiniteMeasure_scalarMeasure (some (basisVec l)) hA
    rw [scalarMeasure_none_eq_sum hA, integral_finsetSum_measure fun l _ ↦
      (integrable_const B).mono' hg.aestronglyMeasurable (ae_of_all _ hB)]
    simp only [hsome, ← vecDot_quad, ← trace_eq]
    simp [vecDot, matVecMul, basisVec, Matrix.trace, Pi.single_apply]

/-- **The scalar energy measures form measurable families** of finite measures carried by the closed
cube, up to a modification on a null set. -/
theorem exists_family (M : ABKModel d) {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hμ : IsEnergyMeasure M 0 μ) : ∃ κ : Option (Vec d) → (ℤ → ShellField d) → Measure (Vec d),
      (∀ s ω, IsFiniteMeasure (κ s ω)) ∧ (∀ s, Measurable (κ s)) ∧
      (∀ s ω, κ s ω (qiholder_Dbar d)ᶜ = 0) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
        ∀ s, κ s ω = scalarMeasure s (μ ω) hA := by
  classical
  have := neZero_of_model M
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (ivprop_psd M hμ))
  have hG (ω : ℤ → ShellField d) (h : ω ∉ N) : ∀ E, MeasurableSet E → (μ ω E).PosSemidef :=
    not_not.1 fun h' ↦ h (hN h')
  let κ (s : Option (Vec d)) (ω : ℤ → ShellField d) : Measure (Vec d) :=
    if h : ω ∉ N then scalarMeasure s (μ ω) (hG ω h) else 0
  have hκ {ω : ℤ → ShellField d} (h : ω ∉ N) (s : Option (Vec d)) : κ s ω = scalarMeasure s (μ ω) (hG ω h) :=
    dite_eq_left h
  have hκ' {ω : ℤ → ShellField d} (h : ω ∈ N) (s : Option (Vec d)) : κ s ω = 0 := dite_eq_right (not_not.2 h)
  have hent (E : Set (Vec d)) (hE : MeasurableSet E) (i j : Fin d) : Measurable fun ω ↦ μ ω E i j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hμ.2.1 E hE))
  refine ⟨κ, fun s ω ↦ ?_, fun s ↦ Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_, fun s ω ↦ ?_, ?_⟩
  · by_cases h : ω ∈ N
    · rw [hκ' h]; infer_instance
    · rw [hκ h]; exact isFiniteMeasure_scalarMeasure s _
  · have he : (fun ω ↦ κ s ω E) = N.indicator 0 + Nᶜ.indicator
        fun ω ↦ ENNReal.ofReal (∑ i, ∑ j, scalarCoeff s i j * μ ω E i j) := by
      funext ω
      by_cases h : ω ∈ N
      · simp [hκ' h, h]
      · simp [hκ h, h, scalarMeasure_apply s _ hE]
    rw [he]
    exact (measurable_const.indicator hNm).add ((Measurable.ennreal_ofReal (Finset.measurable_sum _ fun i _ ↦
      Finset.measurable_sum _ fun j _ ↦ (hent E hE i j).const_mul _)).indicator hNm.compl)
  · by_cases h : ω ∈ N
    · rw [hκ' h]; rfl
    · have hm : MeasurableSet (qiholder_Dbar d)ᶜ := Metric.isClosed_closedBall.measurableSet.compl
      have h0 : μ ω (qiholder_Dbar d)ᶜ = 0 := by
        rw [hμ.1 ω _ hm, qiflatS1_closure_cube, compl_inter_self, VectorMeasure.empty]
      rw [hκ h, scalarMeasure_apply s _ hm, h0]
      simp
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω
    exact ⟨hG ω hω, hκ hω⟩

end ScalarMultifractal.Constancy
