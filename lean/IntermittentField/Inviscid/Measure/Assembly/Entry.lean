module

public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Inviscid.Uniqueness.IntegralMeasurable
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.Instances.Matrix
import IntermittentField.Inviscid.Uniqueness.Approximation
import Mathlib.MeasureTheory.Function.SimpleFunc

/-!
# Matrix-valued measures and their entrywise integrals

`ivmeasA_matMeasure s` is the `Mat d`-valued vector measure with `(a, b)` entry the signed measure `s a b`.
For a vector measure carried by a compact set, `L ∫ f dμ = ∫ f d(L ∘ μ)` for continuous linear `L`
(`ivmeasA_integral_comp`), so the `(a, b)` entry of `∫ f d(ivmeasA_matMeasure s)` is `∫ f d(s a b)`
(`ivmeasA_integral_matMeasure`). `ivmeasA_polar l₁ l₂ = (l₁ - l₂)/4` is the polarization identity's signed measure.
-/

public section

open MeasureTheory Filter Topology Set Homogenization AnomalousScaling Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

section

variable {X : Type*} [MeasurableSpace X] {d : ℕ}

/-- The `Mat d`-valued vector measure with entries `s a b`. -/
@[expose] def ivmeasA_matMeasure (s : Fin d → Fin d → SignedMeasure X) :
    VectorMeasure X (Mat d) where
  measureOf' E := Matrix.of fun a b ↦ s a b E
  empty' := by ext a b; simp
  not_measurable' i hi := by ext a b; simp [VectorMeasure.not_measurable _ hi]
  m_iUnion' f hf hd := Pi.hasSum.2 fun a ↦ Pi.hasSum.2 fun b ↦ (s a b).m_iUnion hf hd

theorem ivmeasA_matMeasure_apply (s : Fin d → Fin d → SignedMeasure X) (E : Set X) (a b : Fin d) :
    ivmeasA_matMeasure s E a b = s a b E := rfl

end

section

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {d : ℕ}

private theorem ivmeasA_tendsto_approx {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {K : Set X} (hK : IsCompact K) {f : X → ℝ} (hf : Continuous f)
    (ρ : VectorMeasure X G) (hρ : ∀ E, MeasurableSet E → ρ E = ρ (E ∩ K)) :
    Tendsto (fun n ↦ ∫ᵛ x, (SimpleFunc.approxOn f hf.measurable Set.univ 0 (Set.mem_univ 0) n) x ∂•ρ)
      atTop (𝓝 (∫ᵛ x, f x ∂•ρ)) := by
  have : CompleteSpace G := FiniteDimensional.complete ℝ G
  have := ivuniq_isFiniteMeasure_variation ρ
  exact VectorMeasure.tendsto_integral_of_dominated_convergence (B := ContinuousLinearMap.lsmul ℝ ℝ)
    (fun x ↦ ‖f x‖ + ‖f x‖) (fun n ↦ SimpleFunc.aestronglyMeasurable _)
    ((ivuniq_integrable hK hρ hf).norm.add (ivuniq_integrable hK hρ hf).norm)
    (fun n ↦ Eventually.of_forall fun x ↦
      SimpleFunc.norm_approxOn_zero_le hf.measurable (Set.mem_univ 0) x n)
    (Eventually.of_forall fun x ↦
      SimpleFunc.tendsto_approxOn hf.measurable (Set.mem_univ 0) (subset_closure (Set.mem_univ _)))

/-- The integral commutes with a continuous linear functional of the range. -/
theorem ivmeasA_integral_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {K : Set X} (hK : IsCompact K) {μ : VectorMeasure X F}
    (hμ : ∀ E, MeasurableSet E → μ E = μ (E ∩ K)) (L : F →L[ℝ] ℝ) {f : X → ℝ}
    (hf : Continuous f) :
    L (∫ᵛ x, f x ∂•μ) = ∫ᵛ x, f x ∂•(μ.mapRange L.toAddMonoidHom L.continuous) := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  set ν := μ.mapRange L.toAddMonoidHom L.continuous with hν
  have hν' : ∀ E, MeasurableSet E → ν E = ν (E ∩ K) := fun E hE ↦ by
    show L (μ E) = L (μ (E ∩ K))
    rw [hμ E hE]
  have h1 := ivuniq_isFiniteMeasure_variation μ
  have h2 := ivuniq_isFiniteMeasure_variation ν
  have hsimple (s : SimpleFunc X ℝ) : L (∫ᵛ x, s x ∂•μ) = ∫ᵛ x, s x ∂•ν := by
    induction s using SimpleFunc.induction with
    | @const c s hs =>
      have e : ⇑(SimpleFunc.piecewise s hs (SimpleFunc.const X c) (SimpleFunc.const X 0)) =
          s.indicator fun _ ↦ c := by
        funext x
        by_cases hx : x ∈ s <;> simp [hx, SimpleFunc.piecewise_apply]
      simp only [e, VectorMeasure.integral_indicator_const _ hs, ContinuousLinearMap.lsmul_apply,
        map_smul, hν]
      rfl
    | @add f g hdisj hf hg =>
      simp only [SimpleFunc.coe_add, Pi.add_apply]
      rw [VectorMeasure.integral_fun_add (SimpleFunc.integrable_of_isFiniteMeasure _)
        (SimpleFunc.integrable_of_isFiniteMeasure _),
        VectorMeasure.integral_fun_add (SimpleFunc.integrable_of_isFiniteMeasure _)
        (SimpleFunc.integrable_of_isFiniteMeasure _), map_add, hf, hg]
  exact tendsto_nhds_unique ((L.continuous.tendsto _).comp (ivmeasA_tendsto_approx hK hf μ hμ))
    ((ivmeasA_tendsto_approx hK hf ν hν').congr fun n ↦ (hsimple _).symm)

/-- **The entrywise integral formula**: the `(a, b)` entry of `∫ f d(ivmeasA_matMeasure s)` is `∫ f d(s a b)`
(for continuous `f` and entries carried by the compact set `K`). -/
theorem ivmeasA_integral_matMeasure {K : Set X} (hK : IsCompact K) (s : Fin d → Fin d → SignedMeasure X)
    (hs : ∀ a b E, MeasurableSet E → s a b E = s a b (E ∩ K)) {f : X → ℝ} (hf : Continuous f)
    (a b : Fin d) : (∫ᵛ x, f x ∂•ivmeasA_matMeasure s) a b = ∫ᵛ x, f x ∂•s a b := by
  let L : Mat d →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) b).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Fin d → ℝ) a)
  have hμ : ∀ E, MeasurableSet E → ivmeasA_matMeasure s E = ivmeasA_matMeasure s (E ∩ K) :=
    fun E hE ↦ by ext a b; exact hs a b E hE
  have := ivmeasA_integral_comp hK hμ L hf
  have e : (ivmeasA_matMeasure s).mapRange L.toAddMonoidHom L.continuous = s a b :=
    VectorMeasure.ext fun E _ ↦ rfl
  exact this.trans (congrArg (fun m ↦ ∫ᵛ x, f x ∂•m) e)

/-- The signed measure `(l₁ - l₂)/4` of the polarization identity. -/
@[expose] noncomputable def ivmeasA_polar (l₁ l₂ : Measure X) [IsFiniteMeasure l₁] [IsFiniteMeasure l₂] :
    SignedMeasure X :=
  (1 / 4 : ℝ) • (l₁.toSignedMeasure - l₂.toSignedMeasure)

omit [MetricSpace X] [BorelSpace X] in
/-- The integral against `ivmeasA_polar`. -/
theorem ivmeasA_integral_polar (l₁ l₂ : Measure X) [IsFiniteMeasure l₁] [IsFiniteMeasure l₂] {f : X → ℝ}
    (h₁ : Integrable f l₁) (h₂ : Integrable f l₂) :
    ∫ᵛ x, f x ∂•ivmeasA_polar l₁ l₂ = (∫ x, f x ∂l₁ - ∫ x, f x ∂l₂) / 4 := by
  have e : ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ) = (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip := by
    exact ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ by simp [mul_comm]
  have i₁ : (l₁.toSignedMeasure).Integrable f := by simpa [VectorMeasure.Integrable] using h₁
  have i₂ : (l₂.toSignedMeasure).Integrable f := by simpa [VectorMeasure.Integrable] using h₂
  unfold ivmeasA_polar
  rw [VectorMeasure.integral_smul_vectorMeasure, VectorMeasure.integral_sub_vectorMeasure i₁ i₂, e]
  simp only [VectorMeasure.integral_toSignedMeasure]
  simp [smul_eq_mul]
  ring

end

end IntermittentField
