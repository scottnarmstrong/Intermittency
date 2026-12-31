module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Spectra.Moments.Cells
public import MatrixChaos.Separable.Restart.Noise
public import MatrixChaos.Frozen.Defs.energyDensity
public import MatrixChaos.Frozen.Defs.energyExponent
public import MatrixChaos.Frozen.Defs.spectraB
public import MatrixChaos.Frozen.Defs.matrixOpNorm
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import Mathlib.MeasureTheory.Measure.WithDensity
import MatrixChaos.Separable.Restart.Chaos
import MatrixChaos.Separable.Restart.Independence
import MatrixChaos.Common.Law.NullSets
import MatrixChaos.Energy.Pair.Near
import MatrixChaos.Energy.Sub.DensityBounds
import MatrixChaos.Energy.Sub.SpatialIntegral
import MatrixChaos.Energy.Restart.Integrability
import MatrixChaos.Kernel.K2
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The trace mass of the finite-time energy: the restart inequality and the independence of
the restarted masses of separated sets from each other and from the past (`12-spectra.tex:107`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 β : ℝ}
  {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}

/-- The trace of the finite-time energy measure `𝓜_t`. -/
@[expose] noncomputable def traceMass {Ω : Type*} (σS2 σΩ2 β : ℝ)
    (E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (t : ℝ≥0) (ω : Ω) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun x => ENNReal.ofReal (energyDensity σS2 σΩ2 β E t ω x).trace

theorem measurable_trace_energyDensity
    {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE : IsJointVersion hX β E) (t : ℝ≥0) :
    Measurable fun p : Ω × EuclideanSpace ℝ (Fin d) =>
      (energyDensity σS2 σΩ2 β E t p.1 p.2).trace :=
  Finset.measurable_sum _ fun i _ => Energy.measurable_energyDensity_apply hE t i i

theorem measurable_traceMass_apply
    {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE : IsJointVersion hX β E) (t : ℝ≥0) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) : Measurable fun ω => traceMass σS2 σΩ2 β E t ω A := by
  simp only [traceMass, withDensity_apply _ hA]
  exact (measurable_trace_energyDensity hE t).ennreal_ofReal.lintegral_prod_right'

private theorem trace_gram_eq (M : Matrix (Fin d) (Fin d) ℝ) :
    (Mᵀ * M).trace = ∑ i, M i ⬝ᵥ M i := by
  rw [trace_mul_comm]
  rfl

private theorem dotProduct_self_eq_sq (v : Fin d → ℝ) : v ⬝ᵥ v = euclidNorm v ^ 2 :=
  (Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))).symm

omit mΩ [IsProbabilityMeasure P] in
theorem trace_energyDensity_nonneg
    (E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (t : ℝ≥0) (ω : Ω)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ (energyDensity σS2 σΩ2 β E t ω x).trace := by
  rw [energyDensity, trace_smul, smul_eq_mul]
  rw [trace_gram_eq]
  exact mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg _)

/-- The operator norm of a transpose. -/
theorem matrixOpNorm_transpose (A : Matrix (Fin d) (Fin d) ℝ) :
    matrixOpNorm Aᵀ = matrixOpNorm A := by
  have h : Aᵀ = star A := by rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rw [matrixOpNorm, matrixOpNorm, h, map_star, ContinuousLinearMap.star_eq_adjoint,
    LinearIsometryEquiv.norm_map]

/-- `tr (Aᵗ Bᵗ B A) ≤ |A|² tr (Bᵗ B)`. -/
private theorem trace_gram_mul_le (B A : Matrix (Fin d) (Fin d) ℝ) :
    ((B * A)ᵀ * (B * A)).trace ≤ matrixOpNorm A ^ 2 * (Bᵀ * B).trace := by
  rw [trace_gram_eq, trace_gram_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : (B * A) i = Aᵀ *ᵥ B i := by
    rw [mulVec_transpose]
    rfl
  have h := Energy.euclidNorm_mulVec_le_matrixOpNorm Aᵀ (B i)
  rw [matrixOpNorm_transpose] at h
  rw [hi, dotProduct_self_eq_sq, dotProduct_self_eq_sq, ← mul_pow]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

/-- `B = (c(𝖢) + h(𝖢)) β²` for `v = a_E`. -/
theorem spectraB_energyExponent (d : ℕ) (σS2 σΩ2 β : ℝ) :
    spectraB d (energyExponent d σS2 β) = (tensorC σS2 σΩ2 + tensorH σS2 σΩ2) * β ^ 2 := by
  have hd : (d : ℝ) + 2 ≠ 0 := by positivity
  unfold spectraB energyExponent tensorB tensorC tensorH
  field_simp
  ring

/-- The restart inequality for the trace density at a point. -/
theorem trace_energyDensity_restart_le (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (s : ℝ≥0)
    {E ER : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE : IsJointVersion hX β E)
    (hER : IsJointVersion (Separable.isSepNoise_restart hX s hk₀.1) β ER) (m : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, (energyDensity σS2 σΩ2 β E (s + m) ω x).trace ≤
      Real.exp (-(spectraB d (energyExponent d σS2 β) * s)) *
        matrixOpNorm (detOneFlow σS2 σΩ2 β E s ω x) ^ 2 *
          (energyDensity σS2 σΩ2 β ER m ω (Real.exp (s : ℝ) • x)).trace := by
  filter_upwards [Separable.sepChaos_restart_ae hX hk₀ hk₀1 β s m x, hE.2 (s + m) x,
    hER.2 m (Real.exp (s : ℝ) • x), hE.2 s x] with ω h h1 h2 h3
  have he : E (s + m) ω x = ER m ω (Real.exp (s : ℝ) • x) * E s ω x := by
    rw [h1, h2, h3]
    exact h
  have hn : matrixOpNorm (detOneFlow σS2 σΩ2 β E s ω x) =
      Real.exp (β ^ 2 * tensorH σS2 σΩ2 * s / 2) * matrixOpNorm (E s ω x) := by
    simp [matrixOpNorm, detOneFlow, map_smul, norm_smul, Real.norm_eq_abs]
  rw [hn, spectraB_energyExponent d σS2 σΩ2 β, energyDensity, energyDensity, trace_smul, trace_smul, he]
  simp only [smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (trace_gram_mul_le _ _) (Real.exp_nonneg _)).trans_eq ?_
  rw [mul_pow, ← Real.exp_nat_mul, NNReal.coe_add]
  have hexp : Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * (s + m))) =
      Real.exp (-((tensorC σS2 σΩ2 + tensorH σS2 σΩ2) * β ^ 2 * s)) *
        Real.exp ((2 : ℕ) * (β ^ 2 * tensorH σS2 σΩ2 * s / 2)) *
          Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * m)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  ring

/-- Change of variables from a set to its dilation. -/
private theorem setLIntegral_comp_exp_smul (s : ℝ≥0) {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : MeasurableSet Q) {D : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hD : Measurable D) :
    (∫⁻ x in Q, D (Real.exp (s : ℝ) • x)) =
      ENNReal.ofReal (Real.exp (-(d * (s : ℝ)))) * ∫⁻ y in dilate s Q, D y := by
  have hdil : MeasurableSet (dilate s Q) := hQ.preimage (measurable_const_smul _)
  have hpre : (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (s : ℝ) • x) ⁻¹' dilate s Q = Q := by
    ext x
    change Real.exp (-(s : ℝ)) • (Real.exp (s : ℝ) • x) ∈ Q ↔ _
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  have hmap : Measure.map (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (s : ℝ) • x) volume =
      ENNReal.ofReal (Real.exp (-(d * (s : ℝ)))) • volume := by
    rw [Measure.map_addHaar_smul _ (Real.exp_ne_zero _), finrank_euclideanSpace_fin,
      abs_of_nonneg (by positivity), ← Real.exp_nat_mul, ← Real.exp_neg]
  have h := setLIntegral_map (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hdil hD
    (measurable_const_smul (Real.exp (s : ℝ)))
  rw [hpre, hmap, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul] at h
  exact h.symm

/-- The operator norm of the normalized flow is jointly measurable. -/
theorem measurable_matrixOpNorm_detOneFlow
    {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE : IsJointVersion hX β E) (s : ℝ≥0) :
    Measurable fun p : Ω × EuclideanSpace ℝ (Fin d) =>
      matrixOpNorm (detOneFlow σS2 σΩ2 β E s p.1 p.2) := by
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have h : Measurable fun p : Ω × EuclideanSpace ℝ (Fin d) =>
      detOneFlow σS2 σΩ2 β E s p.1 p.2 := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    simp only [detOneFlow, Matrix.smul_apply, smul_eq_mul]
    exact ((hE.1 s).eval.eval).const_mul _
  exact Energy.continuous_energyPair_matrixOpNorm.measurable.comp h

private theorem measurable_comp_exp_smul (s : ℝ) {F : Ω × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Measurable F) : Measurable fun p : Ω × EuclideanSpace ℝ (Fin d) =>
      F (p.1, Real.exp s • p.2) :=
  hF.comp (measurable_fst.prodMk ((measurable_const_smul (Real.exp s)).comp measurable_snd))

/-- The restart inequality for the trace density holds almost surely at almost every point. -/
private theorem ae_ae_trace_energyDensity_restart_le (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (s : ℝ≥0) {E ER : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE : IsJointVersion hX β E)
    (hER : IsJointVersion (Separable.isSepNoise_restart hX s hk₀.1) β ER) (m : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᵐ x, (energyDensity σS2 σΩ2 β E (s + m) ω x).trace ≤
      Real.exp (-(spectraB d (energyExponent d σS2 β) * s)) *
        matrixOpNorm (detOneFlow σS2 σΩ2 β E s ω x) ^ 2 *
          (energyDensity σS2 σΩ2 β ER m ω (Real.exp (s : ℝ) • x)).trace := by
  have h1 := measurable_trace_energyDensity hE (s + m)
  have h2 := measurable_matrixOpNorm_detOneFlow hE s
  have h3 := measurable_comp_exp_smul s (measurable_trace_energyDensity hER m)
  have h4 (x) := trace_energyDensity_restart_le hk₀ hk₀1 s hE hER m x
  generalize Real.exp (-(spectraB d (energyExponent d σS2 β) * s)) = c at h4 ⊢
  have hset := measurableSet_le h1 (((h2.pow_const 2).const_mul c).mul h3)
  exact (Measure.ae_ae_comm hset).2 (.of_forall h4)

/-- The mass of a set after a restart is at most the supremum of the weight times the
restarted mass of the dilated set. -/
theorem traceMass_restart_le (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (s : ℝ≥0)
    {E ER : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE : IsJointVersion hX β E)
    (hER : IsJointVersion (Separable.isSepNoise_restart hX s hk₀.1) β ER) (m : ℝ≥0)
    {Q U : Set (EuclideanSpace ℝ (Fin d))} (hQ : MeasurableSet Q) (hQU : Q ⊆ U) :
    ∀ᵐ ω ∂P, traceMass σS2 σΩ2 β E (s + m) ω Q ≤
      ENNReal.ofReal (Real.exp (-((spectraB d (energyExponent d σS2 β) + d) * s))) *
        (⨆ y ∈ U, ENNReal.ofReal (matrixOpNorm (detOneFlow σS2 σΩ2 β E s ω y) ^ 2)) *
          traceMass σS2 σΩ2 β ER m ω (dilate s Q) := by
  filter_upwards [ae_ae_trace_energyDensity_restart_le hk₀ hk₀1 s hE hER m] with ω hω
  have hD : Measurable fun y => ENNReal.ofReal (energyDensity σS2 σΩ2 β ER m ω y).trace :=
    ((measurable_trace_energyDensity hER m).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hD' : Measurable fun x => ENNReal.ofReal
      (energyDensity σS2 σΩ2 β ER m ω (Real.exp (s : ℝ) • x)).trace :=
    hD.comp (measurable_const_smul (Real.exp (s : ℝ)))
  have hW (x) (hx : x ∈ Q) := le_iSup₂ (f := fun y (_ : y ∈ U) =>
    ENNReal.ofReal (matrixOpNorm (detOneFlow σS2 σΩ2 β E s ω y) ^ 2)) x (hQU hx)
  generalize (⨆ y ∈ U, ENNReal.ofReal (matrixOpNorm (detOneFlow σS2 σΩ2 β E s ω y) ^ 2)) = W
    at hW ⊢
  generalize spectraB d (energyExponent d σS2 β) = B at hω ⊢
  have hdil : MeasurableSet (dilate s Q) := hQ.preimage (measurable_const_smul _)
  rw [traceMass, traceMass, withDensity_apply _ hQ, withDensity_apply _ hdil]
  have he : ENNReal.ofReal (Real.exp (-((B + d) * s))) =
      ENNReal.ofReal (Real.exp (-(B * s))) * ENNReal.ofReal (Real.exp (-(d * (s : ℝ)))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  rw [he, mul_right_comm (ENNReal.ofReal _) _ W, mul_assoc (_ * W),
    ← setLIntegral_comp_exp_smul s hQ hD,
    ← lintegral_const_mul _ hD']
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae hω, ae_restrict_mem hQ] with x hx hxQ
  refine (ENNReal.ofReal_le_ofReal hx).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Real.exp_nonneg _)]
  gcongr
  exact hW x hxQ

/-- The restarted mass of a bounded set is almost surely a function of the restarted chaos on
that set and of null sets. -/
private theorem exists_measurable_band_mass (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (s : ℝ≥0)
    {ER : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hER : IsJointVersion (Separable.isSepNoise_restart hX s hk₀.1) β ER) (m : ℝ≥0)
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : MeasurableSet Q) (hb : Bornology.IsBounded Q)
    {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    (hsec : ∀ x ∈ Q, Measurable[G] fun ω => ER m ω (Real.exp (s : ℝ) • x)) :
    ∃ g : Ω → ℝ≥0∞, Measurable[G] g ∧
      (fun ω => traceMass σS2 σΩ2 β ER m ω (dilate s Q)) =ᵐ[P] g := by
  classical
  let _ : MeasurableSpace Ω := mΩ
  let R := dilate s Q
  have hR : MeasurableSet R := hQ.preimage (measurable_const_smul _)
  have hRb : Bornology.IsBounded R := by
    refine (hb.smul₀ (Real.exp (s : ℝ))).subset fun y hy => ⟨Real.exp (-(s : ℝ)) • y, hy, ?_⟩
    simp only [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  let D (ω : Ω) (y : EuclideanSpace ℝ (Fin d)) := (energyDensity σS2 σΩ2 β ER m ω y).trace
  have hD : Measurable (Function.uncurry D) := measurable_trace_energyDensity hER m
  have hsecR (y : EuclideanSpace ℝ (Fin d)) : Measurable[G] fun ω => R.indicator (D ω) y := by
    by_cases hy : y ∈ R
    · have h := hsec _ hy
      simp only [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul] at h
      simp only [indicator_of_mem hy, D, energyDensity, trace, diag, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.transpose_apply]
      let _ : MeasurableSpace Ω := G
      exact Finset.measurable_fun_sum _ fun i _ => (Finset.measurable_fun_sum _ fun j _ =>
        (h.eval.eval).mul (h.eval.eval)).const_mul _
    · simp only [indicator_of_notMem hy]
      exact @measurable_const ℝ Ω _ G 0
  have hDR : Measurable (Function.uncurry fun ω => R.indicator (D ω)) := by
    convert hD.indicator (measurable_snd hR) using 1
    funext p
    by_cases hp : p.2 ∈ R <;> simp [hp, Function.uncurry]
  have : IsFiniteMeasure (volume.restrict R) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hRb.measure_lt_top (μ := volume)⟩
  obtain ⟨J, hJ, hJe⟩ := Energy.aestronglyMeasurable_spatialIntegral (P := P)
    (μ := volume.restrict R) hG hDR hsecR
  refine ⟨fun ω => ENNReal.ofReal (J ω), hJ.measurable.ennreal_ofReal, ?_⟩
  filter_upwards [hJe, Energy.ae_locallyIntegrable_energyDensity hd hS hΩ hk₀ hk₀1 hER m]
    with ω hω hi
  rw [← hω, traceMass, withDensity_apply _ hR, setIntegral_indicator hR, inter_self,
    ofReal_integral_eq_lintegral_ofReal _ (.of_forall fun y => trace_energyDensity_nonneg ER m ω y)]
  exact integrable_finsetSum _ fun i _ => ((hi i i).integrableOn_isCompact
    hRb.isCompact_closure).mono_set subset_closure

/-- Restarted masses of separated sets are independent of each other and of the past. -/
theorem lintegral_past_mul_prod_traceMass {ι : Type*} [Fintype ι] (hd : 2 ≤ d) (hS : 0 < σS2)
    (hΩ : 0 ≤ σΩ2) (hk : SatisfiesK2 k₀ 1 φ) (s : ℝ≥0)
    {ER : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hER : IsJointVersion (Separable.isSepNoise_restart hX s (hk.satisfiesK1 hd).1) β ER)
    (m : ℝ≥0) {Q : ι → Set (EuclideanSpace ℝ (Fin d))} (hQ : ∀ i, MeasurableSet (Q i))
    (hb : ∀ i, Bornology.IsBounded (Q i))
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ Q i, ∀ y ∈ Q j, Real.exp (-(s : ℝ)) ≤ ‖x - y‖)
    {a : Ω → ℝ≥0∞} (ha : Measurable[augmentedFiltration P X
      (fun u => Measurable.of_eval (hX.measurable u)) s] a) (q : ι → ℝ) :
    ∫⁻ ω, a ω * ∏ i, traceMass σS2 σΩ2 β ER m ω (dilate s (Q i)) ^ q i ∂P =
      (∫⁻ ω, a ω ∂P) * ∏ i, ∫⁻ ω, traceMass σS2 σΩ2 β ER m ω (dilate s (Q i)) ^ q i ∂P := by
  have hk1 := hk.satisfiesK1 hd
  have hk0 := Kernel.k2_apply_zero hk
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hind := Separable.iIndep_sepChaos_spatial_processes_past hX hd hk hk0 β s
    (fun i (x : Q i) => (x : EuclideanSpace ℝ (Fin d)))
    (fun i j hij x y => hsep i j hij x x.2 y y.2)
  let N := MeasurableSpace.generateFrom {S : Set Ω | MeasurableSet S ∧ P S = 0}
  let _ : MeasurableSpace Ω := mΩ
  let G (i : ι) : MeasurableSpace Ω := MeasurableSpace.comap (fun ω (v : Set.Ici s) (x : Q i) =>
    sepChaos (Separable.isSepNoise_restart hX s hk1.1) β ((v : ℝ≥0) - s)
      (Real.exp (s : ℝ) • (x : EuclideanSpace ℝ (Fin d))) ω) inferInstance
  have hG (i : ι) : G i ≤ mΩ := (Measurable.of_eval fun v => Measurable.of_eval fun x =>
    AEEqFun.measurable _).comap_le
  have hN : N ≤ mΩ := MeasurableSpace.generateFrom_le fun _ h => h.1
  have hsec (i : ι) (x) (hx : x ∈ Q i) :
      Measurable[G i ⊔ N] fun ω => ER m ω (Real.exp (s : ℝ) • x) := by
    have hc := (measurable_pi_apply (⟨x, hx⟩ : Q i)).comp ((measurable_pi_apply
      (⟨s + m, show s ≤ s + m from le_self_add⟩ : Set.Ici s)).comp (comap_measurable (fun ω (v : Set.Ici s) (x : Q i) =>
        sepChaos (Separable.isSepNoise_restart hX s hk1.1) β ((v : ℝ≥0) - s)
          (Real.exp (s : ℝ) • (x : EuclideanSpace ℝ (Fin d))) ω)))
    refine measurable_sup_nullSets_of_ae_eq (hG i)
      ((hER.1 m).comp (measurable_id.prodMk measurable_const)) hc ?_
    filter_upwards [hER.2 m (Real.exp (s : ℝ) • x)] with ω hω
    simpa only [Function.comp_apply, add_tsub_cancel_left] using hω
  choose g hg hge using fun i => exists_measurable_band_mass (hX := hX) hd hS hΩ hk1 hk0 s hER m (hQ i) (hb i)
    (sup_le (hG i) hN) (hsec i)
  let F (i : Option ι) : Ω → ℝ≥0∞ := i.elim a fun i ω => g i ω ^ q i
  have hF : iIndepFun F P := by
    refine iIndep_of_iIndep_of_le hind fun i => ?_
    cases i with
    | none => exact ha.comap_le
    | some i => exact ((hg i).pow_const (q i)).comap_le
  have hFm (i : Option ι) : Measurable (F i) := by
    cases i with
    | none => exact ha.mono ((augmentedFiltration P X _).le s) le_rfl
    | some i => exact ((hg i).pow_const (q i)).mono (sup_le (hG i) hN) le_rfl
  have h := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ F hF hFm
  simp only [Fintype.prod_option, F, Option.elim_none, Option.elim_some] at h
  have he (i : ι) := lintegral_congr_ae ((hge i).mono fun ω h => congrArg (· ^ q i) h)
  simp only [he]
  rw [← h]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_all_iff.2 hge] with ω hω
  simp only [hω]

end MatrixChaos.Spectra
