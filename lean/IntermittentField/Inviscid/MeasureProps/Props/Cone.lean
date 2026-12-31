module

public import IntermittentField.Inviscid.MeasureProps.Props.Approx
public import IntermittentField.Inviscid.MeasureProps.Props.Lp
import IntermittentField.Inviscid.Uniqueness.Approximation
import IntermittentField.Inviscid.Limit.Dict

/-!
# Closed conditions on `∫ g dμ` that hold for the approximants `A^ν(g)` hold for `μ`

For an energy measure `μ` and a continuous `g`: if `A^ν(g)` lies in a closed set `C` for all `ν`,
then `∫ g dμ_ω ∈ C` almost surely (`ivprop_ae_mem`), because `A^ν(g) → ∫ g dμ` in `L^1(ℙ)`.
`ivprop_mem_of_dense` passes a closed condition from a countable dense family of integrands to all
continuous integrands, and `ivprop_isClosed_posSemidef` is the closedness of the cone.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology Metric
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

theorem ivprop_isClosed_posSemidef : IsClosed {Z : Mat d | Z.PosSemidef} := by
  have h : {Z : Mat d | Z.PosSemidef} = {Z : Mat d | Z.IsHermitian} ∩ ⋂ x : Fin d → ℝ,
      {Z : Mat d | 0 ≤ star x ⬝ᵥ (Z *ᵥ x)} := by
    ext Z
    simp [Matrix.posSemidef_iff_dotProduct_mulVec]
  rw [h]
  refine IsClosed.inter ?_ (isClosed_iInter fun x ↦ isClosed_le continuous_const ?_)
  · exact isClosed_eq (by fun_prop) continuous_id
  · unfold dotProduct Matrix.mulVec
    fun_prop

theorem ivprop_isClosed_hermitian : IsClosed {Z : Mat d | Z.IsHermitian} :=
  isClosed_eq (by fun_prop) continuous_id

theorem ivprop_norm_le_S (X : Mat d) : ‖X‖ ≤ ivprop_S X := by
  refine (Matrix.norm_le_iff (ivprop_S_nonneg X)).2 fun i j ↦ ?_
  rw [Real.norm_eq_abs]
  exact ivprop_abs_le_S X i j

variable [NeZero d]

/-- **Closed conditions**: if `A^ν(g) ∈ C` for every `ν`, then `∫ g dμ ∈ C` almost surely. -/
theorem ivprop_ae_mem (M : ABKModel d) {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hμ : IsEnergyMeasure M 0 μ) {g : Vec d → ℝ} (hg : Continuous g) {C : Set (Mat d)}
    (hC : IsClosed C) (hA : ∀ ν ω, ivmeasC_A M ν ω g ∈ C) :
    ∀ᵐ ω ∂M.P.toMeasure, ∫ᵛ x, g x ∂•μ ω ∈ C := by
  have := ivlim_neBot
  have hne : C.Nonempty :=
    haveI := Measure.nonempty_of_neZero M.P.toMeasure; ⟨_, hA ⟨1, one_pos⟩ (Classical.arbitrary _)⟩
  have hZ := ivprop_measurable_Z M hμ hg
  have hX : Measurable fun ω ↦ ENNReal.ofReal (infDist (∫ᵛ x, g x ∂•μ ω) C) :=
    (continuous_infDist_pt C).measurable.comp hZ |>.ennreal_ofReal
  have h0 := ivprop_ae_zero (F := comap Subtype.val (𝓝[>] (0 : ℝ))) (c := 1) ENNReal.one_ne_top hX.aemeasurable
    (Y := fun ν ω ↦ ENNReal.ofReal (ivprop_S (ivmeasC_A M ν ω g - ∫ᵛ x, g x ∂•μ ω)))
    (fun ν ↦ Eventually.of_forall fun ω ↦ ?_) (by simpa using ivprop_conv M hμ hg one_pos)
  · filter_upwards [h0] with ω hω
    have : infDist (∫ᵛ x, g x ∂•μ ω) C = 0 :=
      le_antisymm (ENNReal.ofReal_eq_zero.1 hω) infDist_nonneg
    exact hC.closure_eq ▸ (mem_closure_iff_infDist_zero hne).2 this
  · rw [one_mul]
    refine ENNReal.ofReal_le_ofReal ((infDist_le_dist_of_mem (hA ν ω)).trans ?_)
    rw [dist_comm, dist_eq_norm]
    refine (ivprop_norm_le_S _).trans_eq ?_
    rw [← ivprop_S_neg, neg_sub]

/-- A closed condition on `∫ h dν` for a dense family `h` of integrands passes to every integrand
of the class. -/
theorem ivprop_mem_of_dense {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {K : Set X}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hK : IsCompact K) {ν : VectorMeasure X F} (hν : ∀ E, MeasurableSet E → ν E = ν (E ∩ K))
    {C : Set F} (hC : IsClosed C) {G : Set (X → ℝ)} {h : ℕ → X → ℝ}
    (hc : ∀ n, Continuous (h n))
    (hd : ∀ g ∈ G, ∀ δ > 0, ∃ n, ∀ x ∈ K, |g x - h n x| ≤ δ)
    (hn : ∀ n, ∫ᵛ x, h n x ∂•ν ∈ C) {g : X → ℝ} (hgG : g ∈ G) (hgc : Continuous g) :
    ∫ᵛ x, g x ∂•ν ∈ C := by
  have := ivuniq_isFiniteMeasure_variation ν
  suffices h : ∫ᵛ x, g x ∂•ν ∈ closure C by rwa [hC.closure_eq] at h
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  set V := ν.variation.real Set.univ
  have hV : 0 ≤ V := measureReal_nonneg
  obtain ⟨n, hn'⟩ := hd g hgG (ε / (V + 1)) (by positivity)
  refine ⟨_, hn n, ?_⟩
  rw [dist_eq_norm]
  refine (ivuniq_norm_integral_sub_le hK hν hgc (hc n) (by positivity) hn').trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

end IntermittentField
