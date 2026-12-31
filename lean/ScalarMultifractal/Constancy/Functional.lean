module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import ScalarMultifractal.Constancy.Classes
public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Separation of a null class by a functional (Section 10.3)

Source: `sections/10-typical.tex:98`. A finite measure on a compact metric space `K` is read as a
functional on `C(K)`. The functionals dominated by a measure of a null class span a subspace whose
closure contains the functional of `ρ` only when `ρ` is in the class. The Hahn-Banach theorem then
separates a measure outside the class from the class by a continuous functional on the dual. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ScalarMultifractal.Constancy

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

private theorem integrable_cont (ρ : Measure K) [IsFiniteMeasure ρ] (g : C(K, ℝ)) :
    Integrable g ρ :=
  (integrable_const ‖g‖).mono' g.continuous.aestronglyMeasurable (ae_of_all _ g.norm_coe_le_norm)

/-- The integral against a finite measure, as a functional on `C(K)`. -/
noncomputable def measureFunctional (ρ : Measure K) [IsFiniteMeasure ρ] : C(K, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ x, g x ∂ρ
      map_add' := fun f g ↦ integral_add (integrable_cont ρ f) (integrable_cont ρ g)
      map_smul' := fun c g ↦ integral_const_mul c g } (ρ.real univ) fun g ↦ by
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ g.norm_coe_le_norm)).trans ?_
    rw [mul_comm]

@[simp] theorem measureFunctional_apply (ρ : Measure K) [IsFiniteMeasure ρ] (g : C(K, ℝ)) :
    measureFunctional ρ g = ∫ x, g x ∂ρ := by
  simp [measureFunctional]

/-- The functionals dominated by a measure of the class. -/
private def dominated {I : Measure K → Prop} (hI : IsNullClass I) : Submodule ℝ (C(K, ℝ) →L[ℝ] ℝ) where
  carrier := {L | ∃ ρ : Measure K, IsFiniteMeasure ρ ∧ I ρ ∧ ∀ g : C(K, ℝ), |L g| ≤ ∫ x, |g x| ∂ρ}
  zero_mem' := ⟨0, inferInstance, hI.zero, by simp⟩
  add_mem' := by
    rintro L L' ⟨ρ, _, h, hL⟩ ⟨ρ', _, h', hL'⟩
    refine ⟨ρ + ρ', inferInstance, hI.add _ _ h h', fun g ↦ ?_⟩
    rw [integral_add_measure (integrable_cont ρ g).abs (integrable_cont ρ' g).abs]
    exact (abs_add_le _ _).trans (add_le_add (hL g) (hL' g))
  smul_mem' := by
    rintro c L ⟨ρ, _, h, hL⟩
    refine ⟨‖c‖₊ • ρ, inferInstance, hI.of_ac Measure.smul_absolutelyContinuous h, fun g ↦ ?_⟩
    rw [integral_smul_nnreal_measure]
    simpa [abs_mul, NNReal.smul_def] using mul_le_mul_of_nonneg_left (hL g) (abs_nonneg c)

private theorem mem_of_mem_closure {I : Measure K → Prop} (hI : IsNullClass I) (ρ : Measure K)
    [IsFiniteMeasure ρ] (h : measureFunctional ρ ∈ (dominated hI).topologicalClosure) : I ρ := by
  refine hI.lim ρ inferInstance fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hδ0 : 0 < δ := ENNReal.ofReal_pos.1 hδε.1
  obtain ⟨L, ⟨ρ', _, hI', hL⟩, hLd⟩ := (Metric.mem_closure_iff (α := C(K, ℝ) →L[ℝ] ℝ)).1 h δ hδ0
  refine ⟨ρ', inferInstance, hI', fun E hE hE0 ↦ ?_⟩
  rw [hE.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top ρ E)]
  refine iSup₂_le fun F hFE ↦ iSup_le fun hF ↦ ?_
  let g (n : ℕ) : C(K, ℝ) := ⟨fun x ↦ (hF.apprSeq n x : ℝ), by fun_prop⟩
  have hF0 : ρ'.real F = 0 := by simp [Measure.real, measure_mono_null hFE hE0]
  have hlim (m : Measure K) [IsFiniteMeasure m] : Tendsto (fun n ↦ ∫ x, g n x ∂m) atTop (𝓝 (m.real F)) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := m) (F := fun n x ↦ g n x)
      (f := F.indicator fun _ ↦ 1) (l := atTop) (fun _ ↦ 1)
      (.of_forall fun n ↦ (g n).continuous.aestronglyMeasurable)
      (.of_forall fun n ↦ ae_of_all _ fun x ↦ by
        simpa [g] using HasOuterApproxClosed.apprSeq_apply_le_one hF n x) (integrable_const _) (ae_of_all _ fun x ↦ by
          have h := (tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hF) x)
          have h' := (NNReal.continuous_coe.tendsto _).comp h
          have he : F.indicator (fun _ ↦ (1 : ℝ)) x = ((F.indicator (fun _ ↦ (1 : ℝ≥0)) x : ℝ≥0) : ℝ) := by
            by_cases hx : x ∈ F <;> simp [hx]
          rw [he]
          exact h')
    rwa [integral_indicator hF.measurableSet, setIntegral_const, smul_eq_mul, mul_one] at h
  have key (n : ℕ) : ∫ x, g n x ∂ρ ≤ δ + ∫ x, g n x ∂ρ' := by
    have hn0 (x : K) : 0 ≤ g n x := NNReal.coe_nonneg _
    have hn : ‖g n‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).2 fun x ↦ by
      simpa [g] using HasOuterApproxClosed.apprSeq_apply_le_one hF n x
    have h₁ : |(measureFunctional ρ - L) (g n)| ≤ δ :=
      ((measureFunctional ρ - L).le_opNorm (g n)).trans <| by
        rw [← dist_eq_norm]
        exact (mul_le_mul hLd.le hn (norm_nonneg _) hδ0.le).trans (mul_one δ).le
    have h₂ := hL (g n)
    simp only [abs_of_nonneg (hn0 _)] at h₂
    have h₃ := le_abs_self (L (g n))
    have h₄ := le_abs_self ((measureFunctional ρ - L) (g n))
    rw [sub_apply, measureFunctional_apply] at h₁ h₄
    linarith
  have h := le_of_tendsto_of_tendsto' (hlim ρ) ((hlim ρ').const_add δ) key
  rw [hF0, add_zero] at h
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ0.le).2 h |>.trans hδε.2.le

private theorem exists_functional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Submodule ℝ E} (hD : IsClosed (D : Set E)) {x : E} (hx : x ∉ D) :
    ∃ ℓ : E →L[ℝ] ℝ, ℓ x ≠ 0 ∧ ∀ y ∈ D, ℓ y = 0 := by
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) (x := D.mkQL x)
    fun h0 ↦ hx ((Submodule.Quotient.mk_eq_zero _).1 h0)
  refine ⟨ℓ.comp D.mkQL, hℓ, fun y hy ↦ ?_⟩
  have h0 : D.mkQL y = 0 := (Submodule.Quotient.mk_eq_zero _).2 hy
  rw [ContinuousLinearMap.comp_apply, h0, map_zero]

/-- **Separation.** A measure outside a null class is separated from the class by a continuous
functional on the dual of `C(K)`. -/
theorem IsNullClass.exists_separating {I : Measure K → Prop} (hI : IsNullClass I) (ρ : Measure K)
    [IsFiniteMeasure ρ] (h : ¬ I ρ) : ∃ ℓ : (C(K, ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ, ℓ (measureFunctional ρ) ≠ 0 ∧
      ∀ (ρ' : Measure K) [IsFiniteMeasure ρ'], I ρ' → ℓ (measureFunctional ρ') = 0 := by
  have hn : measureFunctional ρ ∉ (dominated hI).topologicalClosure := fun h' ↦ h (mem_of_mem_closure hI ρ h')
  obtain ⟨ℓ, h₁, h₂⟩ := exists_functional (E := C(K, ℝ) →L[ℝ] ℝ)
    (D := (dominated hI).topologicalClosure) (Submodule.isClosed_topologicalClosure _) (x := measureFunctional ρ) hn
  refine ⟨ℓ, h₁, fun ρ' _ hρ' ↦ h₂ _ (Submodule.le_topologicalClosure _
    ⟨ρ', inferInstance, hρ', fun g ↦ ?_⟩)⟩
  rw [measureFunctional_apply]
  exact abs_integral_le_integral_abs

end ScalarMultifractal.Constancy
