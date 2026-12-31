module

public import SpontaneousStochasticity.Scalar.Variance
import SpontaneousStochasticity.LimitSelection.InviscidFamily
import SpontaneousStochasticity.Frozen.Defs.IsStrongMarkovPathFamily
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Strong convergence of the scalar semigroups -/

public section

namespace SpontaneousStochasticity.Scalar

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess
open MarkovProcess.Semigroup MeasureTheory Set TopologicalSpace
open Interfaces.Invariance
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-- Nonnegative densities of equal mass that converge pointwise converge in `L¹`
(sections/11-dissipation.tex:129). -/
theorem scalar_square_mass_tendsto {ι X : Type*} [MeasurableSpace X] {μ : Measure X}
    {l : Filter ι} [l.IsCountablyGenerated] {q : ι → X → ℝ} {g : X → ℝ}
    (hg : Integrable g μ) (hg₀ : ∀ x, 0 ≤ g x)
    (hq : ∀ i, Integrable (q i) μ) (hq₀ : ∀ i x, 0 ≤ q i x)
    (hmass : ∀ i, (∫ x, q i x ∂μ) = ∫ x, g x ∂μ)
    (hlim : ∀ x, Tendsto (fun i => q i x) l (𝓝 (g x))) :
    Tendsto (fun i => ∫ x, |q i x - g x| ∂μ) l (𝓝 0) := by
  let deficit i := fun x => g x - min (q i x) (g x)
  have hb (i : ι) (x : X) : ‖deficit i x‖ ≤ g x := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (min_le_right _ _))]
    exact sub_le_self _ (le_min (hq₀ i x) (hg₀ x))
  have hmeas (i : ι) : AEStronglyMeasurable (deficit i) μ :=
    (hg.aemeasurable.sub ((hq i).aemeasurable.min hg.aemeasurable)).aestronglyMeasurable
  have hint (i : ι) : Integrable (deficit i) μ := hg.mono' (hmeas i) (.of_forall (hb i))
  have hD : Tendsto (fun i => ∫ x, deficit i x ∂μ) l (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence g
    · exact .of_forall hmeas
    · exact .of_forall fun i => .of_forall (hb i)
    · exact hg
    · refine .of_forall fun x => ?_
      simpa only [deficit, min_self, sub_self] using
        (tendsto_const_nhds (x := g x)).sub ((hlim x).min (tendsto_const_nhds (x := g x)))
  have he (i : ι) : (∫ x, |q i x - g x| ∂μ) = 2 * ∫ x, deficit i x ∂μ := by
    have heq (x : X) : |q i x - g x| = (q i x - g x) + 2 * deficit i x := by
      rcases le_total (q i x) (g x) with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), show deficit i x = g x - q i x by
          simp only [deficit, min_eq_left h]]
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h), show deficit i x = 0 by
          simp only [deficit, min_eq_right h, sub_self], mul_zero, add_zero]
    simp_rw [heq]
    have hsub : Integrable (fun x => q i x - g x) μ := (hq i).sub hg
    rw [integral_add hsub ((hint i).const_mul 2), integral_sub (hq i) hg,
      hmass i, sub_self, zero_add, integral_const_mul]
  simpa only [he, integral_zero, mul_zero] using hD.const_mul 2

private theorem scalar_weak_eval {d : ℕ} {ι : Type*} {l : Filter ι}
    {L : Vec d → PathLaw d} {L' : ι → Vec d → PathLaw d}
    (hL : ∀ x, Tendsto (fun i => L' i x) l (𝓝 (L x))) (T : ℝ≥0)
    (g : Vec d →ᵇ ℝ) (x : Vec d) :
    Tendsto (fun i => ∫ w, g (w T) ∂(L' i x).toMeasure) l
      (𝓝 (∫ w, g (w T) ∂(L x).toMeasure)) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hL x)
    (g.compContinuous ⟨_, ContinuousPath.continuous_eval T⟩)

private theorem scalar_squared_mean_le {d : ℕ} (p : PathLaw d) (T : ℝ≥0)
    (g : Vec d →ᵇ ℝ) :
    (∫ w, g (w T) ∂p.toMeasure) ^ 2 ≤ ∫ w, g (w T) ^ 2 ∂p.toMeasure := by
  let evalT : C(ContinuousPath (Vec d), Vec d) := ⟨_, ContinuousPath.continuous_eval T⟩
  have hc : ConvexOn ℝ univ (fun x : ℝ => x ^ 2) := (by decide : Even (2 : ℕ)).convexOn_pow
  exact hc.map_integral_le (continuous_pow 2).continuousOn isClosed_univ
    (.of_forall fun _ => mem_univ _) ((g.compContinuous evalT).integrable p.toMeasure)
    (by
      rw [show (fun x : ℝ => x ^ 2) ∘ (fun w : ContinuousPath (Vec d) => g (w T)) =
        ⇑((g ^ 2).compContinuous evalT) by
          funext w
          rw [BoundedContinuousFunction.compContinuous_apply, BoundedContinuousFunction.pow_apply]
          rfl]
      exact ((g ^ 2).compContinuous evalT).integrable p.toMeasure)

private theorem scalar_compact_strong_limit {d : ℕ} {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated]
    {L : Vec d → PathLaw d} {L' : ι → Vec d → PathLaw d}
    (hm : Measurable (fun x => (L x).toMeasure)) (hm' : ∀ i, Measurable (fun x => (L' i x).toMeasure))
    (hInv : hasDissipationLebesgueInvariance L) (hInv' : ∀ i, hasDissipationLebesgueInvariance (L' i))
    (hL : ∀ x, Tendsto (fun i => L' i x) l (𝓝 (L x)))
    {S : StronglyContinuousContractionSemigroup (ScalarL2 (Set.univ : Set (Vec d)))}
    {S' : ι → StronglyContinuousContractionSemigroup (ScalarL2 (Set.univ : Set (Vec d)))}
    (hS : isWholeSpacePathSemigroup L S) (hS' : ∀ i, isWholeSpacePathSemigroup (L' i) (S' i))
    (T : ℝ≥0) (f : ScalarL2 (Set.univ : Set (Vec d))) (g : Vec d →ᵇ ℝ)
    (hgf : (⇑g) =ᵐ[volume] f) :
    Tendsto (fun i => S' i T f) l (𝓝 (S T f)) := by
  let m := fun x => ∫ w, g (w T) ∂(L x).toMeasure
  let m' := fun i x => ∫ w, g (w T) ∂(L' i x).toMeasure
  let q := fun x => ∫ w, g (w T) ^ 2 ∂(L x).toMeasure
  let q' := fun i x => ∫ w, g (w T) ^ 2 ∂(L' i x).toMeasure
  let δ := fun i x => (m' i x - m x) ^ 2
  have hq₀ x : 0 ≤ q x := integral_nonneg fun _ => sq_nonneg _
  have hq'₀ i x : 0 ≤ q' i x := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨_, hq, hqMass⟩ := scalar_path_secondMoment hm hInv f T g g.continuous.measurable hgf
  have hq' (i : ι) : Integrable (q' i) volume ∧ (∫ x, q' i x) = ‖f‖ ^ 2 :=
    (scalar_path_secondMoment (hm' i) (hInv' i) f T g g.continuous.measurable hgf).2
  have hqLim x : Tendsto (fun i => q' i x) l (𝓝 (q x)) := scalar_weak_eval hL T (g ^ 2) x
  have hDensity := scalar_square_mass_tendsto hq hq₀ (fun i => (hq' i).1) hq'₀
    (fun i => (hq' i).2.trans hqMass.symm) hqLim
  have hδeq i : δ i =ᵐ[volume] (fun x => (S' i T f - S T f) x ^ 2) := by
    have hsub : (S' i T f - S T f : ScalarL2 (Set.univ : Set (Vec d))) =ᵐ[volume]
        (fun x => S' i T f x - S T f x) := by
      exact ((ae_restrict_iff' MeasurableSet.univ).mp (Lp.coeFn_sub _ _)).mono
        fun _ hx => hx (mem_univ _)
    filter_upwards [(hS f).2 g g.continuous.measurable hgf T,
      (hS' i f).2 g g.continuous.measurable hgf T, hsub] with x hx hx' hs
    simp only [δ, m, m', ← hx.2, ← hx'.2, hs]
  have hδInt i : Integrable (δ i) volume :=
    (((Lp.memLp (S' i T f - S T f)).integrable_sq).mono_measure
      (le_of_eq Measure.restrict_univ.symm)).congr (hδeq i).symm
  have hδLim x : Tendsto (fun i => δ i x) l (𝓝 0) := by
    have hl := scalar_weak_eval hL T g x
    simpa only [δ, m, m', sub_self, zero_pow (by decide : 2 ≠ 0)] using
      (hl.sub (tendsto_const_nhds (x := m x))).pow 2
  let trunc := fun i x => min (δ i x) (4 * q x)
  have htrunc (i : ι) (x : Vec d) : ‖trunc i x‖ ≤ 4 * q x := by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (mul_nonneg (by norm_num) (hq₀ x)))]
    exact min_le_right _ _
  have htruncInt i : Integrable (trunc i) volume :=
    (hq.const_mul 4).mono'
      (((hδInt i).aemeasurable.min (hq.const_mul 4).aemeasurable).aestronglyMeasurable)
      (.of_forall (htrunc i))
  have htruncLim : Tendsto (fun i => ∫ x, trunc i x) l (𝓝 (∫ _ : Vec d, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => 4 * q x)
    · exact .of_forall fun i => (htruncInt i).1
    · exact .of_forall fun i => .of_forall (htrunc i)
    · exact hq.const_mul 4
    · refine .of_forall fun x => ?_
      simpa only [trunc, min_eq_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (hq₀ x))] using
        (hδLim x).min (tendsto_const_nhds (x := 4 * q x))
  have hcomp (i : ι) (x : Vec d) : δ i x ≤ trunc i x + 2 * |q' i x - q x| := by
    have ha : (m' i x) ^ 2 ≤ q' i x := scalar_squared_mean_le (L' i x) T g
    have hb : (m x) ^ 2 ≤ q x := scalar_squared_mean_le (L x) T g
    have hd : δ i x ≤ 2 * q' i x + 2 * q x := by
      dsimp only [δ]
      nlinarith only [ha, hb, sq_nonneg (m' i x + m x)]
    change δ i x ≤ min (δ i x) (4 * q x) + 2 * |q' i x - q x|
    rcases le_total (δ i x) (4 * q x) with h | h
    · rw [min_eq_left h]
      linarith only [abs_nonneg (q' i x - q x)]
    · rw [min_eq_right h]
      linarith only [hd, le_abs_self (q' i x - q x)]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hu : Tendsto (fun i => (∫ x, trunc i x) + 2 * ∫ x, |q' i x - q x|) l (𝓝 0) := by
    simpa only [integral_zero, mul_zero, add_zero] using htruncLim.add (hDensity.const_mul 2)
  refine tendsto_zero_of_nonneg_sq_le (fun _ => norm_nonneg _) (fun i => ?_) hu
  rw [← scalar_integral_sq_eq, ← integral_congr_ae (hδeq i)]
  have hdiff : Integrable (fun x => q' i x - q x) volume := (hq' i).1.sub hq
  have hI := hdiff.abs.const_mul 2
  rw [← integral_const_mul, ← integral_add (htruncInt i) hI]
  exact integral_mono (hδInt i) ((htruncInt i).add hI) (hcomp i)

/-- Strong convergence of the fixed-time operators from weak convergence of invariant
probability laws (sections/11-dissipation.tex:127–134). -/
theorem scalar_strong_limit {d : ℕ} {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {L : Vec d → PathLaw d} {L' : ι → Vec d → PathLaw d}
    (hm : Measurable (fun x => (L x).toMeasure)) (hm' : ∀ i, Measurable (fun x => (L' i x).toMeasure))
    (hInv : hasDissipationLebesgueInvariance L) (hInv' : ∀ i, hasDissipationLebesgueInvariance (L' i))
    (hL : ∀ x, Tendsto (fun i => L' i x) l (𝓝 (L x)))
    {S : StronglyContinuousContractionSemigroup (ScalarL2 (Set.univ : Set (Vec d)))}
    {S' : ι → StronglyContinuousContractionSemigroup (ScalarL2 (Set.univ : Set (Vec d)))}
    (hS : isWholeSpacePathSemigroup L S) (hS' : ∀ i, isWholeSpacePathSemigroup (L' i) (S' i))
    (T : ℝ≥0) (f : ScalarL2 (Set.univ : Set (Vec d))) :
    Tendsto (fun i => S' i T f) l (𝓝 (S T f)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / 4 := by positivity
  obtain ⟨g, hgSupp, hclose, hgCont, hgMem⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (ne_of_gt (ENNReal.ofReal_pos.mpr hδ))
  let a := (⟨⟨g, hgCont⟩, hgSupp⟩ : CompactlySupportedContinuousMap (Vec d) ℝ).toBoundedContinuousFunction
  let u := hgMem.toLp g
  have hd : dist f u ≤ ε / 4 := by
    rw [dist_eq_norm, Lp.norm_def,
      eLpNorm_congr_ae ((Lp.coeFn_sub f u).trans (Filter.EventuallyEq.rfl.sub hgMem.coeFn_toLp))]
    exact ENNReal.toReal_le_of_le_ofReal hδ.le hclose
  have ha : (⇑a) =ᵐ[volume] u := by
    exact ((ae_restrict_iff' MeasurableSet.univ).mp hgMem.coeFn_toLp.symm).mono
      fun _ hx => hx (mem_univ _)
  have hlimit := scalar_compact_strong_limit hm hm' hInv hInv' hL hS hS' T u a ha
  filter_upwards [Metric.tendsto_nhds.mp hlimit (ε / 4) hδ] with i hi
  have h₁ : dist (S' i T f) (S' i T u) ≤ dist f u := (S' i).dist_apply_le T f u
  have h₂ : dist (S T u) (S T f) ≤ dist u f := S.dist_apply_le T u f
  calc
    dist (S' i T f) (S T f) ≤ dist (S' i T f) (S' i T u) +
        dist (S' i T u) (S T u) + dist (S T u) (S T f) := dist_triangle4 _ _ _ _
    _ < ε := by rw [dist_comm u f] at h₂; linarith only [h₁, h₂, hd, hi, hε]

private theorem scalar_measure_of_weakBorel {X : Type*} [MeasurableSpace X] {d : ℕ}
    {L : X → PathLaw d} (h : @Measurable _ _ inferInstance (borel (PathLaw d)) L) :
    Measurable (fun x => (L x).toMeasure) := by
  let : MeasurableSpace (PathLaw d) := borel (PathLaw d)
  let : BorelSpace (PathLaw d) := ⟨rfl⟩
  refine (Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (μ := ProbabilityMeasure.toMeasure) BorelSpace.measurable_eq isPiSystem_isOpen ?_).comp h
  intro U hU
  have hl : LowerSemicontinuous (fun p : PathLaw d => p.toMeasure U) :=
    lowerSemicontinuous_iff_le_liminf.mpr fun p =>
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto tendsto_id (show IsOpen U from hU)
  exact hl.measurable

/-- The strong limit and integrated variance for each sample of the supplied selected locus.
Hypothesis: the statement of `l.diss.invariance`(ii). -/
theorem dissipationIiStmt_cond (h_invariance : dissInvarianceIiStmt) :
    Interfaces.Scalar.dissipationIiStmt := by
  unfold Interfaces.Scalar.dissipationIiStmt
  dsimp only
  intro d hd gamma hg P A hreg L hL j f T _ theta htheta
  let sample : OmegaReg d gamma := ⟨j.1, hreg j.2⟩
  let V := Viscous.livePathLawFor hd hg
  have hV : ∀ s nu, IsViscousPathFamily hg s nu (V s nu) :=
    Viscous.livePathLawFor_isViscousPathFamily hd hg
  have hLaw := LimitSelection.isSelectedPathLaw_of_isInviscidLimitFamily hd hg hV hL j
  have hm := scalar_measure_of_weakBorel
    ((LimitSelection.measurable_isInviscidLimitFamily hd hg hV hL).comp
      (measurable_const.prodMk measurable_id : Measurable (fun x : Vec d => (j, x))))
  have hmV (nu : Ioi (0 : ℝ)) : Measurable (fun x => (V sample nu x).toMeasure) := by
    obtain ⟨K, hK⟩ := (hV sample nu).1
    exact measurable_subtype_coe.comp hK.1
  obtain ⟨hInvV, hInv⟩ := h_invariance.1 d hd gamma hg
  obtain ⟨hSV, hS⟩ := h_invariance.2 d hd gamma hg
  obtain ⟨S, hS, _⟩ := hS P A hreg L hL j
  have hthetaS : theta = fun t => S t f := scalar_pathOrbit_unique htheta (hS f).1
  subst theta
  constructor
  · intro thetaNu hthetaNu
    classical
    let S' (nu : Ioi (0 : ℝ)) := (hSV sample nu).exists.choose
    have hS' (nu : Ioi (0 : ℝ)) : isWholeSpacePathSemigroup (V sample nu) (S' nu) :=
      (hSV sample nu).exists.choose_spec
    have he (nu : Ioi (0 : ℝ)) : thetaNu nu = fun t => S' nu t f :=
      scalar_pathOrbit_unique (hthetaNu nu) (hS' nu f).1
    have hh := Filter.comap.isCountablyGenerated (𝓝[>] (0 : ℝ))
      (Subtype.val : Ioi (0 : ℝ) → ℝ)
    exact (@scalar_strong_limit d _ _ hh _ _ hm hmV (hInv P A hreg L hL j)
      (hInvV sample) hLaw S S' hS hS' T f).congr (fun nu => congrFun (he nu).symm T)
  · intro g hg' hgf
    exact scalar_variance hm (hInv P A hreg L hL j) S hS f T g hg' hgf

end SpontaneousStochasticity.Scalar
