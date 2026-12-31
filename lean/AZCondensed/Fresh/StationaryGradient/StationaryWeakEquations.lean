module

public import Algsuperdiff.Probability.StationaryProjection
public import Algsuperdiff.Section3.Provider.Corrector.Realization
public import Homogenization.Sobolev.Foundations.EuclideanL2CZ
import AZCondensed.Fresh.StationaryGradient.StationaryLimit
import AZCondensed.Fresh.StationaryGradient.WeakHarmonic
import Algsuperdiff.Section3.Provider.Corrector.OmegaStream
import Homogenization.Sobolev.H1.BasicLemmas

/-! # The spatial weak equations of stationary potential and solenoidal fields -/

public section

open Homogenization MeasureTheory Filter Set
open Algsuperdiff.Probability.Stationary
open Algsuperdiff.Section3.Provider.Corrector
open scoped ENNReal

namespace AZCondensed

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [AddAction (Vec d) Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableConstVAdd (Vec d) Ω]
  [MeasurableVAdd₂ (Vec d) Ω] [VAddInvariantMeasure (Vec d) Ω μ]
  [TopologicalSpace Ω] [R1Space Ω] [BorelSpace Ω] [ContinuousVAdd (Vec d) Ω]
  [μ.InnerRegularCompactLTTop]

omit [AddAction (Vec d) Ω] [IsProbabilityMeasure μ] [MeasurableConstVAdd (Vec d) Ω]
  [MeasurableVAdd₂ (Vec d) Ω] [VAddInvariantMeasure (Vec d) Ω μ] [TopologicalSpace Ω]
  [R1Space Ω] [BorelSpace Ω] [ContinuousVAdd (Vec d) Ω] [μ.InnerRegularCompactLTTop] in
private theorem eLpNorm_two_le_geometric_of_energy
    {X : Ω → HilbertVec d} (hX : MemLp X 2 μ) (n : ℕ)
    (h : ∫ ω, ‖X ω‖ ^ 2 ∂μ ≤ ((1 / 2 : ℝ) ^ n) ^ 2) :
    eLpNorm X 2 μ ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
  rw [integral_normSq_eq_norm_sq_toLp hX] at h
  have hn : ‖hX.toLp X‖ ≤ (1 / 2 : ℝ) ^ n :=
    le_of_sq_le_sq h (by positivity)
  rw [Lp.norm_toLp] at hn
  have he := ENNReal.ofReal_le_ofReal hn
  rw [ENNReal.ofReal_toReal hX.eLpNorm_ne_top, ENNReal.ofReal_pow (by norm_num)] at he
  rw [ENNReal.ofReal_div_of_pos (by norm_num)] at he
  simpa only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div] using he

/-- The spatial realizations of the stationary potential subspace are curl-free
in distributions, with one full-probability event for all tests. -/
theorem ae_stationaryPotential_weak_curl {p : Ω → HilbertVec d}
    (hp : StronglyMeasurable p) (hp₂ : MemLp p 2 μ)
    (hpot : hp₂.toLp p ∈ stationaryPotentialSubspace (μ := μ) (d := d)) :
    ∀ᵐ ω ∂μ, ∀ (i k : Fin d) (φ : Vec d → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x, (realize p ω x).toVec i * euclideanCoordDeriv k φ x) =
        ∫ x, (realize p ω x).toVec k * euclideanCoordDeriv i φ x := by
  have he (n : ℕ) := exists_mollifyGrad_integral_normSq_sub_le hp₂ hpot
    (ε := ((1 / 2 : ℝ) ^ n) ^ 2) (by positivity)
  choose r hr φ hφm hφ₂ hErr using he
  let ρ := fun n ↦ Mollifier.ofRadius d (hr n)
  let q := fun n ↦ mollifyGrad (ρ n).toFun (φ n)
  have hq (n : ℕ) : StronglyMeasurable (q n) :=
    stronglyMeasurable_mollifyGrad (ρ n).smooth (hφm n)
  have hq₂ (n : ℕ) : MemLp (q n) 2 μ :=
    memLp_two_mollifyGrad (ρ n).compactSupport (ρ n).smooth (hφm n) (hφ₂ n)
  have hsmall (n : ℕ) : eLpNorm (q n - p) 2 μ ≤ (2⁻¹ : ℝ≥0∞) ^ n :=
    eLpNorm_two_le_geometric_of_energy ((hq₂ n).sub hp₂) n (hErr n)
  have hprim (n : ℕ) := ae_smooth_primitive_mollify (μ := μ)
    (ρ n).compactSupport (ρ n).smooth (hφm n) (hφ₂ n)
  filter_upwards [ae_local_integral_norm_realize_sub_tendsto (d := d) hp hq hsmall,
    ae_locallyIntegrable_realize (d := d) (μ := μ) hp hp₂,
    ae_all_iff.2 (fun n ↦ ae_locallyIntegrable_realize (d := d) (μ := μ) (hq n) (hq₂ n)),
    ae_all_iff.2 hprim] with ω ht hloc hqloc hprimω
  intro i k ψ hψ hψc
  have h1 := integral_coord_mul_tendsto_of_local_integral_norm hloc hqloc ht
    (contDiff_euclideanCoordDeriv hψ k).continuous (hasCompactSupport_euclideanCoordDeriv hψc k) i
  have h2 := integral_coord_mul_tendsto_of_local_integral_norm hloc hqloc ht
    (contDiff_euclideanCoordDeriv hψ i).continuous (hasCompactSupport_euclideanCoordDeriv hψc i) k
  refine tendsto_nhds_unique h1 (h2.congr fun n ↦ ?_)
  have hweak := HasWeakGradientOn.of_contDiff (U := (univ : Set (Vec d)))
    ((hprimω n).1.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))
  have hc := stationary_weakGradient_curl_pairing hweak i k hψ hψc
  change (∫ x, euclideanCoordDeriv i (realize (mollify (ρ n).toFun (φ n)) ω) x *
    euclideanCoordDeriv k ψ x) =
      ∫ x, euclideanCoordDeriv k (realize (mollify (ρ n).toFun (φ n)) ω) x *
        euclideanCoordDeriv i ψ x at hc
  have hgrad (l : Fin d) : ∀ x, euclideanCoordDeriv l
      (realize (mollify (ρ n).toFun (φ n)) ω) x = (realize (q n) ω x).toVec l :=
    fun x ↦ (hprimω n).2 x l
  simp_rw [hgrad] at hc
  exact hc.symm

omit [TopologicalSpace Ω] [R1Space Ω] [BorelSpace Ω] [ContinuousVAdd (Vec d) Ω]
  [μ.InnerRegularCompactLTTop] in
private theorem solenoidal_mollified_weak_divergence {p : Ω → HilbertVec d}
    (hp : StronglyMeasurable p) (hp₂ : MemLp p 2 μ)
    (hsol : hp₂.toLp p ∈ stationarySolenoidalSubspace (μ := μ) (d := d))
    (ρ : Mollifier d) :
    ∀ᵐ ω ∂μ, ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∑ i : Fin d, (∫ x, (realize (mollify ρ.toFun p) ω x).toVec i *
        euclideanCoordDeriv i φ x) = 0 := by
  have hD := mollifyDiv_ae_eq_zero ρ.compactSupport ρ.smooth hp hp₂ hsol
  have hm := stronglyMeasurable_mollifyDiv ρ.smooth hp
  have hprod : ∀ᵐ q ∂(volume : Measure (Vec d)).prod μ,
      mollifyDiv ρ.toFun p (q.1 +ᵥ q.2) = 0 := by
    refine (Measure.ae_prod_iff_ae_ae
      ((hm.measurable.comp measurable_vadd_pair) (measurableSet_singleton 0))).mpr ?_
    exact Eventually.of_forall fun x ↦
      (measurePreserving_const_vadd (μ := μ) x).quasiMeasurePreserving.ae hD
  have hz := Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := μ)
    (ν := volume)).quasiMeasurePreserving.ae hprod)
  filter_upwards [hz, ae_locallyIntegrable_realize (d := d) (μ := μ) hp hp₂,
    ae_all_iff.2 (fun i : Fin d ↦ ae_locallyIntegrable_realize (d := d) (μ := μ)
      (stronglyMeasurable_coordField hp i) (memLp_coordField hp hp₂ i)),
    ae_all_iff.2 (fun i : Fin d ↦ ae_locallyIntegrable_realize (d := d) (μ := μ)
      (stronglyMeasurable_mollify (continuous_kernelDeriv ρ.smooth i)
        (stronglyMeasurable_coordField hp i))
      (memLp_two_mollify (continuous_kernelDeriv ρ.smooth i)
        (integrable_kernelDeriv ρ.compactSupport ρ.smooth i)
        (stronglyMeasurable_coordField hp i) (memLp_coordField hp hp₂ i)))] with ω hω hloc hcloc hdloc
  intro ψ hψ hψc
  let v := fun i : Fin d ↦ realize (d := d) (mollify ρ.toFun (coordField p i)) ω
  have hv (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (v i) :=
    contDiff_realize_mollify_of_hasCompactSupport ρ.compactSupport ρ.smooth (hcloc i)
  have heq (i : Fin d) (x : Vec d) :
      v i x = (realize (mollify ρ.toFun p) ω x).toVec i := by
    apply mollify_coordField_eq
    have hh := hloc.integrable_smul_left_of_hasCompactSupport
      (ρ.continuous.comp (continuous_const.sub continuous_id))
      (ρ.compactSupport.comp_homeomorph (Homeomorph.subLeft x))
    refine (hh.comp_sub_left x).congr (Eventually.of_forall fun y ↦ ?_)
    change ρ.toFun (x - (x - y)) • p ((x - y) +ᵥ ω) =
      ρ.toFun y • p ((-y) +ᵥ (x +ᵥ ω))
    rw [sub_sub_cancel, vadd_vadd, neg_add_eq_sub]

  have hd (i : Fin d) (x : Vec d) :
      euclideanCoordDeriv i (v i) x =
        realize (mollify (kernelDeriv ρ.toFun i) (coordField p i)) ω x := by
    change fderiv ℝ (v i) x (basisVec i) = _
    rw [show v i = realize (mollify ρ.toFun (coordField p i)) ω from rfl, realize_mollify,
      fderiv_convolution_apply ρ.compactSupport ρ.smooth (hcloc i), ← realize_mollify]
  have hpair (i : Fin d) :
      (∫ x, (realize (mollify ρ.toFun p) ω x).toVec i * euclideanCoordDeriv i ψ x) =
        -(∫ x, realize (mollify (kernelDeriv ρ.toFun i) (coordField p i)) ω x * ψ x) := by
    have hh := HasWeakPartialDerivOn.of_contDiff (U := (univ : Set (Vec d))) (i := i)
      ((hv i).of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))) ψ hψ hψc (subset_univ _)
    rw [Measure.restrict_univ] at hh
    change (∫ x, v i x * euclideanCoordDeriv i ψ x) =
      -(∫ x, euclideanCoordDeriv i (v i) x * ψ x) at hh
    simp_rw [heq i, hd i] at hh
    exact hh
  simp_rw [hpair]
  have hint (i : Fin d) : Integrable (fun x ↦
      realize (mollify (kernelDeriv ρ.toFun i) (coordField p i)) ω x * ψ x) volume :=
    (hdloc i).integrable_smul_right_of_hasCompactSupport hψ.continuous hψc
  rw [Finset.sum_neg_distrib, ← integral_finsetSum Finset.univ (fun i _ ↦ hint i)]
  apply neg_eq_zero.mpr
  apply integral_eq_zero_of_ae
  filter_upwards [hω] with x hx
  rw [← Finset.sum_mul]
  change mollifyDiv ρ.toFun p (x +ᵥ ω) * ψ x = 0
  change mollifyDiv ρ.toFun p (x +ᵥ ω) = 0 at hx
  rw [hx, zero_mul]

/-- The spatial realizations of stationary solenoidal fields have zero weak
divergence, with one full-probability event for all tests. -/
theorem ae_stationarySolenoidal_weak_divergence {p : Ω → HilbertVec d}
    (hp : StronglyMeasurable p) (hp₂ : MemLp p 2 μ)
    (hsol : hp₂.toLp p ∈ stationarySolenoidalSubspace (μ := μ) (d := d)) :
    ∀ᵐ ω ∂μ, ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∑ i : Fin d, (∫ x, (realize p ω x).toVec i * euclideanCoordDeriv i φ x) = 0 := by
  have he (n : ℕ) := exists_radius_integral_normSq_mollify_sub_le (d := d) (μ := μ) hp hp₂
    (ε := ((1 / 2 : ℝ) ^ n) ^ 2) (by positivity)
  choose r hr hErr using he
  let ρ := fun n ↦ Mollifier.ofRadius d (hr n)
  let q := fun n ↦ mollify (ρ n).toFun p
  have hq (n : ℕ) : StronglyMeasurable (q n) := stronglyMeasurable_mollify (ρ n).continuous hp
  have hq₂ (n : ℕ) : MemLp (q n) 2 μ :=
    memLp_two_mollify (ρ n).continuous (ρ n).integrable hp hp₂
  have hsmall (n : ℕ) : eLpNorm (q n - p) 2 μ ≤ (2⁻¹ : ℝ≥0∞) ^ n :=
    eLpNorm_two_le_geometric_of_energy ((hq₂ n).sub hp₂) n (hErr n)
  filter_upwards [ae_local_integral_norm_realize_sub_tendsto (d := d) hp hq hsmall,
    ae_locallyIntegrable_realize (d := d) (μ := μ) hp hp₂,
    ae_all_iff.2 (fun n ↦ ae_locallyIntegrable_realize (d := d) (μ := μ) (hq n) (hq₂ n)),
    ae_all_iff.2 (fun n ↦ solenoidal_mollified_weak_divergence hp hp₂ hsol (ρ n))] with ω ht hloc hqloc hz
  intro φ hφ hφc
  have hlim (i : Fin d) := integral_coord_mul_tendsto_of_local_integral_norm hloc hqloc ht
    (contDiff_euclideanCoordDeriv hφ i).continuous (hasCompactSupport_euclideanCoordDeriv hφc i) i
  have hsum := tendsto_finsetSum Finset.univ (fun i _ ↦ hlim i)
  have hzero : Tendsto (fun n : ℕ ↦ ∑ i : Fin d, ∫ x,
      (realize (q n) ω x).toVec i * euclideanCoordDeriv i φ x) atTop (nhds 0) :=
    tendsto_const_nhds.congr (fun n ↦ (hz n φ hφ hφc).symm)
  exact tendsto_nhds_unique hsum hzero

end AZCondensed
