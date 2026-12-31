module

public import AnomalousScaling.Frozen.Defs.IsShellModel
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! # The stationary potential projection: comparison of energies

For the potential projection `P` of a stationary law, `‖P F‖` is the smallest constant `c` with
`⟪F, G⟫ ≤ c ‖G‖` for every horizontal gradient `G`. A measure preserving map which commutes with
the translations up to a signed permutation of the axes maps horizontal gradients to horizontal
gradients, so it does not decrease `‖P F‖`. This is used for the isotropy and for the scaling of the
energy in (J4). -/

public section

open MeasureTheory Filter Homogenization Algsuperdiff.Probability.Stationary
open scoped RealInnerProductSpace

namespace QuenchedIntermittency.ShellGrowth

section Coordinates

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem coeFn_vectorL2Coord (F : VectorL2 d μ) :
    ∀ᵐ ω ∂μ, ∀ i, vectorL2Coord (μ := μ) i F ω = F ω i :=
  ae_all_iff.2 fun _ ↦ ContinuousLinearMap.coeFn_compLpL _ F

/-- The inner product of two vector fields is the sum over the coordinates. -/
theorem inner_eq_sum_vectorL2Coord (F G : VectorL2 d μ) :
    ⟪F, G⟫ = ∑ i, ⟪vectorL2Coord (μ := μ) i F, vectorL2Coord (μ := μ) i G⟫ := by
  simp only [L2.inner_def]
  rw [← integral_finsetSum _ fun i _ ↦ L2.integrable_inner _ _]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_vectorL2Coord F, coeFn_vectorL2Coord G] with ω h1 h2
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h1, h2]

theorem norm_sq_eq_sum_vectorL2Coord (F : VectorL2 d μ) :
    ‖F‖ ^ 2 = ∑ i, ‖vectorL2Coord (μ := μ) i F‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_vectorL2Coord]
  exact Finset.sum_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq _

/-- A vector field with prescribed coordinates. -/
theorem exists_vectorL2Coord_eq (g : Fin d → ScalarL2 μ) :
    ∃ G : VectorL2 d μ, ∀ i, vectorL2Coord (μ := μ) i G = g i := by
  have hm : MemLp (fun ω ↦ HilbertVec.ofVec fun i ↦ g i ω) 2 μ := by
    exact MemLp.of_eval_piLp fun i ↦ Lp.memLp (g i)
  refine ⟨hm.toLp _, fun i ↦ Lp.ext ?_⟩
  filter_upwards [coeFn_vectorL2Coord (hm.toLp _), hm.coeFn_toLp] with ω h1 h2
  rw [h1 i, h2]

end Coordinates

section Projection

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [AddAction (Vec d) Ω]
  [MeasurableConstVAdd (Vec d) Ω] [VAddInvariantMeasure (Vec d) Ω μ]

theorem inner_le_norm_projection {F G : VectorL2 d μ}
    (hG : G ∈ horizontalGradientRange (μ := μ) (d := d)) :
    ⟪F, G⟫ ≤ ‖stationaryPotentialProjection (μ := μ) F‖ * ‖G‖ := by
  have h := Submodule.inner_left_of_mem_orthogonal
    (Submodule.le_topologicalClosure _ hG)
    (sub_stationaryPotentialProjection_mem_orthogonal (μ := μ) F)
  rw [inner_sub_left, sub_eq_zero] at h
  exact h.trans_le (real_inner_le_norm _ _)

theorem norm_projection_le_of_forall_inner_le {F : VectorL2 d μ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ G ∈ horizontalGradientRange (μ := μ) (d := d), ⟪F, G⟫ ≤ c * ‖G‖) :
    ‖stationaryPotentialProjection (μ := μ) F‖ ≤ c := by
  set p := stationaryPotentialProjection (μ := μ) F with hp
  have hmem : p ∈ stationaryPotentialSubspace (μ := μ) (d := d) :=
    stationaryPotentialProjection_mem F
  have h1 : ⟪F, p⟫ ≤ c * ‖p‖ := by
    have hcl : IsClosed {G : VectorL2 d μ | ⟪F, G⟫ ≤ c * ‖G‖} :=
      isClosed_le (continuous_const.inner continuous_id) (continuous_const.mul continuous_norm)
    exact closure_minimal h hcl hmem
  have h2 := Submodule.inner_left_of_mem_orthogonal hmem
    (sub_stationaryPotentialProjection_mem_orthogonal (μ := μ) F)
  rw [inner_sub_left, sub_eq_zero] at h2
  have h3 : ‖p‖ * ‖p‖ ≤ c * ‖p‖ := by
    rw [← real_inner_self_eq_norm_mul_norm]
    exact h2.symm.trans_le h1
  by_contra hlt
  have hpos : 0 < ‖p‖ := hc.trans_lt (not_le.1 hlt)
  exact hlt (le_of_mul_le_mul_right h3 hpos)

variable {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [AddAction (Vec d) Ω']
  [MeasurableConstVAdd (Vec d) Ω'] [VAddInvariantMeasure (Vec d) Ω' ν]

/-- A measure preserving map which commutes with the translations up to a signed permutation of the
axes does not decrease the energy of the potential part. -/
theorem norm_projection_le_of_measurePreserving {T : Ω → Ω'} (hT : MeasurePreserving T μ ν)
    (σ : Equiv.Perm (Fin d)) {s : Fin d → ℝ} (hs : ∀ i, s i * s i = 1)
    (hequiv : ∀ (t : ℝ) (i : Fin d) (ω : Ω), T ((t • (Pi.single i 1 : Vec d)) +ᵥ ω) =
      ((t * s i) • (Pi.single (σ i) 1 : Vec d)) +ᵥ T ω)
    {F : VectorL2 d μ} {F' : VectorL2 d ν} (hF : ∀ᵐ ω ∂μ, ∀ i, F ω i = s i * F' (T ω) (σ i)) :
    ‖stationaryPotentialProjection (μ := ν) F'‖ ≤ ‖stationaryPotentialProjection (μ := μ) F‖ := by
  let C : ScalarL2 ν →ₗᵢ[ℝ] ScalarL2 μ := Lp.compMeasurePreservingₗᵢ ℝ T hT
  have hC (φ : ScalarL2 ν) : C φ =ᵐ[μ] fun ω ↦ φ (T ω) := Lp.coeFn_compMeasurePreserving φ hT
  refine norm_projection_le_of_forall_inner_le (norm_nonneg _) ?_
  rintro G' ⟨φ, hφ⟩
  obtain ⟨G, hG⟩ := exists_vectorL2Coord_eq
    fun i ↦ s i • C (vectorL2Coord (μ := ν) (σ i) G')
  have hcoordF (i : Fin d) :
      vectorL2Coord (μ := μ) i F = s i • C (vectorL2Coord (μ := ν) (σ i) F') := by
    refine Lp.ext ?_
    filter_upwards [hF, coeFn_vectorL2Coord F, Lp.coeFn_smul (s i) (C _), hC _,
      hT.quasiMeasurePreserving.ae (coeFn_vectorL2Coord F')] with ω h1 h2 h3 h4 h5
    rw [h2, h1, h3, Pi.smul_apply, h4, h5, smul_eq_mul]
  have hkoop (t : ℝ) (i : Fin d) : koopman (μ := μ) (t • (Pi.single i 1 : Vec d)) (C φ) =
      C (koopman (μ := ν) ((t * s i) • (Pi.single (σ i) 1 : Vec d)) φ) := by
    have hm := measurePreserving_const_vadd (μ := μ) (t • (Pi.single i 1 : Vec d))
    have hn := measurePreserving_const_vadd (μ := ν) ((t * s i) • (Pi.single (σ i) 1 : Vec d))
    refine Lp.ext ?_
    refine (Lp.coeFn_compMeasurePreserving (C φ) hm).trans ?_
    refine (hm.quasiMeasurePreserving.ae_eq_comp (hC φ)).trans ?_
    refine EventuallyEq.trans (.of_forall fun ω ↦ ?_) ((hC _).trans
      (hT.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving φ hn))).symm
    exact congrArg φ (hequiv t i ω)
  have hGmem : G ∈ horizontalGradientRange (μ := μ) (d := d) := by
    refine ⟨C φ, fun i ↦ ?_⟩
    rw [hG i]
    simp only [hkoop]
    have h1 : HasDerivAt (fun t : ℝ ↦ t * s i) (s i) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (s i)
    have h2 := hφ (σ i)
    rw [show (0 : ℝ) = 0 * s i from (zero_mul _).symm] at h2
    have h3 := C.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h2.scomp (0 : ℝ) h1)
    rw [map_smul] at h3
    exact h3
  have hinner (A B : ScalarL2 ν) (i : Fin d) : ⟪s i • C A, s i • C B⟫ = ⟪A, B⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right, C.inner_map_map, ← mul_assoc, hs, one_mul]
  have h1 : ⟪F', G'⟫ = ⟪F, G⟫ := by
    rw [inner_eq_sum_vectorL2Coord, inner_eq_sum_vectorL2Coord F G]
    simp only [hG, hcoordF, hinner]
    exact (Equiv.sum_comp σ fun i ↦
      ⟪vectorL2Coord (μ := ν) i F', vectorL2Coord (μ := ν) i G'⟫).symm
  have h2 : ‖G'‖ = ‖G‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_eq_sum_vectorL2Coord,
      inner_eq_sum_vectorL2Coord G G]
    simp only [hG, hinner]
    exact (Equiv.sum_comp σ fun i ↦
      ⟪vectorL2Coord (μ := ν) i G', vectorL2Coord (μ := ν) i G'⟫).symm
  rw [h1, h2]
  exact inner_le_norm_projection hGmem

end Projection

end QuenchedIntermittency.ShellGrowth
