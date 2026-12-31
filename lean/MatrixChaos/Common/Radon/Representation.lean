module

public import MatrixChaos.Common.Radon.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Positive matrix functionals are `Sym₊`-valued Radon measures

A linear map `Λ : C_c(ℝ^d) → Mat` which is positive semidefinite on nonnegative functions is
`f ↦ ∫ f Π dν` for a pair `(ν, Π)` with `IsSymPosRadon ν Π`, unique up to a `ν`-null set of `Π`.

The measure `ν` represents `tr ∘ Λ` (Riesz–Markov–Kakutani). Each scalar functional dominated by
it has a Radon–Nikodym density, which is applied to the entries and to the quadratic forms.
-/

public section

open MeasureTheory Matrix Set
open scoped CompactlySupported ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Two locally integrable functions with the same pairings against `C_c` agree a.e. -/
private lemma ae_eq_of_integral_compactlySupported
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {g g' : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : LocallyIntegrable g ν) (hg' : LocallyIntegrable g' ν)
    (h : ∀ f : C_c(EuclideanSpace ℝ (Fin d), ℝ), ∫ x, f x * g x ∂ν = ∫ x, f x * g' x ∂ν) :
    g =ᵐ[ν] g' :=
  ae_eq_of_integral_contDiff_smul_eq hg hg' fun φ hφ hs => h ⟨⟨φ, hφ.continuous⟩, hs⟩

/-- Riesz–Markov–Kakutani, as an existential statement (the construction is not unfolded). -/
private lemma exists_measure_of_nonneg (T : C_c(EuclideanSpace ℝ (Fin d), ℝ) →ₗ[ℝ] ℝ)
    (h0 : ∀ f, 0 ≤ f → 0 ≤ T f) :
    ∃ ν : Measure (EuclideanSpace ℝ (Fin d)), IsLocallyFiniteMeasure ν ∧
      ∀ f, ∫ x, f x ∂ν = T f :=
  ⟨RealRMK.rieszMeasure (PositiveLinearMap.mk₀ T h0), inferInstance,
    fun f => RealRMK.integral_rieszMeasure _ f⟩

/-- A positive functional on `C_c` dominated by a multiple of a Radon measure `ν` has a
nonnegative density with respect to `ν`. -/
private lemma exists_density_of_dominated (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure ν] (T : C_c(EuclideanSpace ℝ (Fin d), ℝ) →ₗ[ℝ] ℝ) (C : ℝ≥0)
    (h0 : ∀ f, 0 ≤ f → 0 ≤ T f) (hC : ∀ f, 0 ≤ f → T f ≤ C * ∫ x, f x ∂ν) :
    ∃ g : EuclideanSpace ℝ (Fin d) → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x) ∧
      LocallyIntegrable g ν ∧ ∀ f : C_c(EuclideanSpace ℝ (Fin d), ℝ), ∫ x, f x * g x ∂ν = T f := by
  obtain ⟨ρ, _, hρ⟩ := exists_measure_of_nonneg T h0
  let S : C_c(EuclideanSpace ℝ (Fin d), ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => C * (∫ x, f x ∂ν) - T f
      map_add' := fun f g => by
        simp only [CompactlySupportedContinuousMap.coe_add, Pi.add_apply, map_add]
        rw [integral_add f.integrable g.integrable]
        ring
      map_smul' := fun c f => by
        simp only [CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply, map_smul,
          smul_eq_mul, RingHom.id_apply, integral_const_mul]
        ring }
  obtain ⟨σ, _, hσ⟩ := exists_measure_of_nonneg S fun f hf => sub_nonneg.2 (hC f hf)
  have : IsLocallyFiniteMeasure (ρ + σ) := ⟨fun x => by
    obtain ⟨U, hxU, hU, hρU⟩ := ρ.exists_isOpen_measure_lt_top x
    obtain ⟨V, hxV, hV, hσV⟩ := σ.exists_isOpen_measure_lt_top x
    refine ⟨U ∩ V, (hU.inter hV).mem_nhds ⟨hxU, hxV⟩, ?_⟩
    rw [Measure.add_apply]
    exact ENNReal.add_lt_top.2 ⟨(measure_mono inter_subset_left).trans_lt hρU,
      (measure_mono inter_subset_right).trans_lt hσV⟩⟩
  have hρσ : ρ + σ = C • ν := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
    rw [integral_add_measure f.integrable f.integrable, integral_smul_nnreal_measure, hρ, hσ]
    change T f + (C * (∫ x, f x ∂ν) - T f) = _
    rw [NNReal.smul_def, smul_eq_mul]
    ring
  have hac : ρ ≪ ν :=
    (Measure.absolutelyContinuous_of_le (hρσ ▸ Measure.le_add_right le_rfl)).trans
      (Measure.smul_absolutelyContinuous (c := (C : ℝ≥0∞)))
  refine ⟨fun x => (ρ.rnDeriv ν x).toReal, (Measure.measurable_rnDeriv _ _).ennreal_toReal,
    fun x => ENNReal.toReal_nonneg, ?_, fun f => ?_⟩
  · refine locallyIntegrable_iff.2 fun K hK => ?_
    refine integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable ?_
    exact ((Measure.setLIntegral_rnDeriv_le K).trans_lt hK.measure_lt_top).ne
  · rw [← hρ, ← integral_rnDeriv_smul hac]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)

private lemma integrable_compactlySupported_mul
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : LocallyIntegrable g ν) (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    Integrable (fun x => f x * g x) ν :=
  hg.integrable_smul_left_of_hasCompactSupport f.continuous f.hasCompactSupport

private lemma integral_mul_sum_const_mul {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) {g : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ i, LocallyIntegrable (g i) ν) (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    ∫ x, f x * ∑ i ∈ s, c i * g i x ∂ν = ∑ i ∈ s, c i * ∫ x, f x * g i x ∂ν := by
  simp_rw [Finset.mul_sum, mul_left_comm (f _)]
  rw [integral_finsetSum _ fun i _ => (integrable_compactlySupported_mul (hg i) f).const_mul _]
  simp_rw [integral_const_mul]

/-- The densities of the entries of a positive matrix functional with respect to a measure
representing its trace. -/
private lemma exists_matrix_density {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsLocallyFiniteMeasure ν]
    (Λ : C_c(EuclideanSpace ℝ (Fin d), ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ)
    (hpos : ∀ f : C_c(EuclideanSpace ℝ (Fin d), ℝ), 0 ≤ f → (Λ f).PosSemidef)
    (hν : ∀ f, ∫ x, f x ∂ν = (Λ f).trace) (i j : Fin d) :
    ∃ g : EuclideanSpace ℝ (Fin d) → ℝ, Measurable g ∧ LocallyIntegrable g ν ∧
      ∀ f : C_c(EuclideanSpace ℝ (Fin d), ℝ), ∫ x, f x * g x ∂ν = Λ f i j := by
  let T : C_c(EuclideanSpace ℝ (Fin d), ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => (Λ f).trace + Λ f i j
      map_add' := fun f g => by
        simp only [map_add, Matrix.trace_add, Matrix.add_apply]
        ring
      map_smul' := fun c f => by
        simp only [map_smul, Matrix.trace_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hb : ∀ f, 0 ≤ f → |Λ f i j| ≤ (Λ f).trace := fun f hf =>
    posSemidef_abs_apply_le_trace (hpos f hf) i j
  obtain ⟨g, hgm, -, hgi, hg⟩ := exists_density_of_dominated ν T 2
    (fun f hf => by
      change 0 ≤ (Λ f).trace + Λ f i j
      linarith [(abs_le.1 (hb f hf)).1])
    (fun f hf => by
      change (Λ f).trace + Λ f i j ≤ _
      rw [hν]
      push_cast
      linarith [(abs_le.1 (hb f hf)).2])
  refine ⟨fun x => g x - 1, hgm.sub_const 1, hgi.sub (locallyIntegrable_const 1), fun f => ?_⟩
  simp_rw [mul_sub, mul_one]
  rw [integral_sub (integrable_compactlySupported_mul hgi f) f.integrable, hg, hν]
  change (Λ f).trace + Λ f i j - (Λ f).trace = _
  ring

/-- The quadratic forms of the matrix density are nonnegative almost everywhere. -/
private lemma ae_nonneg_quadForm_density {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsLocallyFiniteMeasure ν]
    (Λ : C_c(EuclideanSpace ℝ (Fin d), ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ)
    (hpos : ∀ f : C_c(EuclideanSpace ℝ (Fin d), ℝ), 0 ≤ f → (Λ f).PosSemidef)
    (hν : ∀ f, ∫ x, f x ∂ν = (Λ f).trace)
    {g : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hgi : ∀ i j, LocallyIntegrable (g i j) ν)
    (hg : ∀ i j, ∀ f : C_c(EuclideanSpace ℝ (Fin d), ℝ), ∫ x, f x * g i j x ∂ν = Λ f i j)
    (e : Fin d → ℝ) :
    ∀ᵐ x ∂ν, 0 ≤ ∑ p : Fin d × Fin d, e p.1 * e p.2 * g p.1 p.2 x := by
  let Q : C_c(EuclideanSpace ℝ (Fin d), ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∑ p : Fin d × Fin d, e p.1 * e p.2 * Λ f p.1 p.2
      map_add' := fun f g => by
        simp only [map_add, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        simp only [map_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring }
  have hQ : ∀ f, Q f = e ⬝ᵥ (Λ f *ᵥ e) := fun f => by
    change ∑ p : Fin d × Fin d, e p.1 * e p.2 * Λ f p.1 p.2 = _
    rw [Fintype.sum_prod_type]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨q, -, hq0, hqi, hq⟩ := exists_density_of_dominated ν Q
    (∑ p : Fin d × Fin d, |e p.1 * e p.2|).toNNReal
    (fun f hf => by
      rw [hQ]
      simpa using (hpos f hf).dotProduct_mulVec_nonneg e)
    (fun f hf => by
      rw [Real.coe_toNNReal _ (by positivity), Finset.sum_mul, hν]
      refine Finset.sum_le_sum fun p _ => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (posSemidef_abs_apply_le_trace (hpos f hf) _ _)
        (abs_nonneg _))
  have heq : (fun x => ∑ p : Fin d × Fin d, e p.1 * e p.2 * g p.1 p.2 x) =ᵐ[ν] q := by
    refine ae_eq_of_integral_compactlySupported
      (locallyIntegrable_finsetSum _ fun p _ => (hgi p.1 p.2).smul (e p.1 * e p.2))
      hqi fun f => ?_
    rw [hq, integral_mul_sum_const_mul Finset.univ (fun p : Fin d × Fin d => e p.1 * e p.2)
      (g := fun p => g p.1 p.2) (fun p => hgi p.1 p.2)]
    exact Finset.sum_congr rfl fun p _ => by rw [hg]
  filter_upwards [heq] with x hx
  rw [hx]
  exact hq0 x

/-- **Representation of positive matrix functionals.** A linear functional `Λ : C_c(ℝ^d) → Mat`
with `Λ f` positive semidefinite for `f ≥ 0` is `f ↦ ∫ f d𝓜` for a `Sym₊(d)`-valued Radon
measure `𝓜(dx) = dens x ν(dx)`. (For `d = 0` there is no density of trace one.) -/
theorem exists_isSymPosRadon_of_posFunctional (hd : 0 < d)
    (Λ : C_c(EuclideanSpace ℝ (Fin d), ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ)
    (hpos : ∀ f : C_c(EuclideanSpace ℝ (Fin d), ℝ), 0 ≤ f → (Λ f).PosSemidef) :
    ∃ (ν : Measure (EuclideanSpace ℝ (Fin d)))
      (dens : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
      IsSymPosRadon ν dens ∧
        ∀ f : C_c(EuclideanSpace ℝ (Fin d), ℝ), Λ f = matrixIntegral ν (fun x => f x • dens x) := by
  classical
  let T : C_c(EuclideanSpace ℝ (Fin d), ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => (Λ f).trace
      map_add' := fun f g => by simp only [map_add, Matrix.trace_add]
      map_smul' := fun c f => by simp only [map_smul, Matrix.trace_smul, RingHom.id_apply] }
  obtain ⟨ν, _, hν⟩ := exists_measure_of_nonneg T fun f hf => (hpos f hf).trace_nonneg
  replace hν : ∀ f : C_c(EuclideanSpace ℝ (Fin d), ℝ), ∫ x, f x ∂ν = (Λ f).trace := hν
  choose g hgm hgi hg using exists_matrix_density Λ hpos hν
  let D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun x => of fun i j => g i j x
  have hsymm : ∀ f i j, Λ f i j = Λ f j i := by
    intro f i j
    have key : ∀ h : C_c(EuclideanSpace ℝ (Fin d), ℝ), 0 ≤ h → Λ h i j = Λ h j i := fun h hh => by
      simpa using (hpos h hh).1.apply j i
    have hsplit : f = f.nnrealPart.toReal - (-f).nnrealPart.toReal := by
      ext x
      simp
    have hnn : ∀ h : C_c(EuclideanSpace ℝ (Fin d), ℝ≥0), 0 ≤ h.toReal := fun h x => by simp
    rw [hsplit, map_sub, Matrix.sub_apply, Matrix.sub_apply, key _ (hnn _), key _ (hnn _)]
  have hDsymm : ∀ᵐ x ∂ν, ∀ i j, g i j x = g j i x := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    exact ae_eq_of_integral_compactlySupported (hgi i j) (hgi j i) fun f => by
      rw [hg, hg, hsymm]
  have hDtr : ∀ᵐ x ∂ν, ∑ i, 1 * g i i x = 1 := by
    refine ae_eq_of_integral_compactlySupported (g := fun x => ∑ i, 1 * g i i x)
      (g' := fun _ => 1) (locallyIntegrable_finsetSum _ fun i _ => (hgi i i).smul (1 : ℝ))
      (locallyIntegrable_const 1) fun f => ?_
    rw [integral_mul_sum_const_mul _ _ (fun i => hgi i i)]
    simp_rw [mul_one, one_mul, hg, hν]
    rfl
  have hDquad : ∀ᵐ x ∂ν, ∀ e : Fin d → ℝ, 0 ≤ e ⬝ᵥ (D x *ᵥ e) := by
    have hexp : ∀ (e : Fin d → ℝ) x,
        e ⬝ᵥ (D x *ᵥ e) = ∑ p : Fin d × Fin d, e p.1 * e p.2 * g p.1 p.2 x := fun e x => by
      rw [Fintype.sum_prod_type]
      simp only [D, dotProduct, mulVec, of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    filter_upwards [ae_all_iff.2 fun n => ae_nonneg_quadForm_density Λ hpos hν hgi hg
      (TopologicalSpace.denseSeq (Fin d → ℝ) n)] with x hx e
    refine (TopologicalSpace.denseRange_denseSeq (Fin d → ℝ)).induction_on e ?_
      fun n => (hexp _ x).symm ▸ hx n
    exact isClosed_le continuous_const
      (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id))
  -- modify `D` on a null set
  have hgood : ∀ᵐ x ∂ν, (D x).PosSemidef ∧ (D x).trace = 1 := by
    filter_upwards [hDsymm, hDquad, hDtr] with x h1 h2 h3
    refine ⟨.of_dotProduct_mulVec_nonneg (IsHermitian.ext fun i j => ?_) fun e => ?_, ?_⟩
    · simpa [D] using h1 j i
    · simpa using h2 e
    · simpa [D, Matrix.trace] using h3
  obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  let dens := N.piecewise (fun _ => (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) D
  have hdens : ∀ᵐ x ∂ν, dens x = D x := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hx
    exact piecewise_eq_of_notMem _ _ _ hx
  have hdgood : ∀ x, (dens x).PosSemidef ∧ (dens x).trace = 1 := by
    intro x
    by_cases hx : x ∈ N
    · simp only [dens, piecewise_eq_of_mem _ _ _ hx]
      refine ⟨PosSemidef.one.smul (by positivity), ?_⟩
      rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, inv_mul_cancel₀]
      exact_mod_cast hd.ne'
    · simp only [dens, piecewise_eq_of_notMem _ _ _ hx]
      by_contra hbad
      exact hx (hsub hbad)
  have hDm : Measurable D :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => hgm i j
  refine ⟨ν, dens, ⟨inferInstance, Measurable.piecewise hNm measurable_const hDm,
    fun x => (hdgood x).1, fun x => (hdgood x).2⟩, fun f => ?_⟩
  ext i j
  change Λ f i j = ∫ x, f x * dens x i j ∂ν
  rw [← hg]
  refine integral_congr_ae ?_
  filter_upwards [hdens] with x hx
  rw [hx]
  rfl

/-- **Uniqueness.** Two `Sym₊`-valued Radon measures with the same integrals of all `f ∈ C_c`
have the same trace measure, and their densities agree almost everywhere. -/
theorem isSymPosRadon_unique {ν ν' : Measure (EuclideanSpace ℝ (Fin d))}
    {dens dens' : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (h : IsSymPosRadon ν dens) (h' : IsSymPosRadon ν' dens')
    (heq : ∀ f : C_c(EuclideanSpace ℝ (Fin d), ℝ),
      matrixIntegral ν (fun x => f x • dens x) = matrixIntegral ν' (fun x => f x • dens' x)) :
    ν = ν' ∧ dens =ᵐ[ν] dens' := by
  have := h.locallyFinite
  have := h'.locallyFinite
  have hν : ν = ν' := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
    rw [← h.trace_matrixIntegral_smul f.integrable, heq,
      h'.trace_matrixIntegral_smul f.integrable]
  subst hν
  refine ⟨rfl, ?_⟩
  have hli : ∀ {D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ},
      IsSymPosRadon ν D → ∀ i j, LocallyIntegrable (fun x => D x i j) ν := fun hD i j =>
    (locallyIntegrable_const (1 : ℝ)).mono (hD.measurable_apply i j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa using hD.abs_apply_le_one x i j)
  have hij : ∀ᵐ x ∂ν, ∀ i j, dens x i j = dens' x i j :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
      ae_eq_of_integral_compactlySupported (hli h i j) (hli h' i j) fun f =>
        congrFun (congrFun (heq f) i) j
  filter_upwards [hij] with x hx
  exact Matrix.ext hx

end MatrixChaos
