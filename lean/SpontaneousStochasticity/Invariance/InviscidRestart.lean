module

public import SpontaneousStochasticity.Viscous.Assembly.Law
public import SpontaneousStochasticity.Frozen.Defs.IsInviscidLimitFamily
import SpontaneousStochasticity.Invariance.ViscousContinuity
import SpontaneousStochasticity.LimitSelection.InviscidFamily
import SpontaneousStochasticity.Markov.CompactError
import SpontaneousStochasticity.Markov.LimitMarkov
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Deterministic restart on the entire inviscid locus -/

public section

namespace SpontaneousStochasticity.Invariance

open Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open LimitSelection Viscous
open scoped BoundedContinuousFunction ENNReal NNReal Topology

variable {d : ℕ}

private theorem diss_tendsto_transition_error {V : ℕ → Vec d → PathLaw d}
    {L : Vec d → PathLaw d} (hL : Continuous L)
    (hV : ∀ n, Continuous (V n))
    (hweak : ∀ x, Tendsto (fun n => V n x) atTop (𝓝 (L x)))
    (x : Vec d) (t : ℝ≥0) (Xi F : ContinuousPath (Vec d) →ᵇ ℝ)
    (hlocal : ∀ K : Set (Vec d), IsCompact K → ∀ a : ℝ, 0 < a →
      ∀ᶠ n in atTop, ∀ y ∈ K,
        ‖(∫ u, F u ∂(V n y).toMeasure) - ∫ u, F u ∂(L y).toMeasure‖ ≤ a) :
    Tendsto (fun n => ∫ w, Xi w * ((∫ u, F u ∂(V n (w t)).toMeasure) -
      ∫ u, F u ∂(L (w t)).toMeasure) ∂(V n x).toMeasure) atTop (𝓝 0) := by
  have he := ContinuousPath.continuous_eval (alpha := Vec d) t
  let m (n : ℕ) := (V n x).map (ContinuousPath.eval t)
  have hlim : Tendsto m atTop (𝓝 ((L x).map (ContinuousPath.eval t))) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hweak x) he
  have htight := isTightMeasureSet_of_isCompact_closure
    (hlim.isCompact_insert_range.closure_of_subset (subset_insert _ _))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let a := ε / (2 * (‖Xi‖ + 1))
  let b := a / (2 * ‖F‖ + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨K, hK, htail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    htight (ENNReal.ofReal b) (ENNReal.ofReal_pos.mpr hb)
  filter_upwards [hlocal K hK a ha] with n hn
  have hm : (V n x).toMeasure {w | w t ∉ K} ≤ ENNReal.ofReal b := by
    have hh := htail _ ⟨m n, mem_range_self n, rfl⟩
    rwa [ProbabilityMeasure.toMeasure_map, Measure.map_apply he.measurable hK.measurableSet.compl] at hh
  have htail' : 2 * ‖F‖ * ((V n x).toMeasure {w | w t ∉ K}).toReal ≤ a := by
    calc
      _ ≤ 2 * ‖F‖ * b :=
        mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hb.le hm) (by positivity)
      _ ≤ (2 * ‖F‖ + 1) * b := mul_le_mul_of_nonneg_right (by linarith) hb.le
      _ = a := by dsimp [b]; field_simp
  rw [dist_zero_right]
  have hVb : @Measurable _ _ inferInstance (borel (PathLaw d)) (V n) :=
    (hV n).borel_measurable.mono (le_of_eq BorelSpace.measurable_eq.symm) le_rfl
  refine (Markov.limitMarkov_compactError_bound (V n) L hVb hL
    x t Xi F K hK a ha.le hn).trans_lt ?_
  calc
    _ ≤ ‖Xi‖ * (a + a) :=
      mul_le_mul_of_nonneg_left (add_le_add_right htail' a) (norm_nonneg _)
    _ < (‖Xi‖ + 1) * (a + a) :=
      mul_lt_mul_of_pos_right (lt_add_of_pos_right _ zero_lt_one) (add_pos ha ha)
    _ = ε := by dsimp [a]; field_simp; ring

private theorem diss_integral_restart_limit {V : ℕ → Vec d → PathLaw d}
    {L : Vec d → PathLaw d} (hL : Continuous L) (hV : ∀ n, Continuous (V n))
    (hweak : ∀ x, Tendsto (fun n => V n x) atTop (𝓝 (L x)))
    (hMarkov : ∀ n, ∃ K : SubMarkovKernelSemigroup (Vec d), IsStrongMarkovPathFamily (V n) K)
    (x : Vec d) (t : ℝ≥0) (Xi F : ContinuousPath (Vec d) →ᵇ ℝ)
    (hXi : Measurable[ContinuousPath.canonicalFiltration t] Xi)
    (hlocal : ∀ K : Set (Vec d), IsCompact K → ∀ a : ℝ, 0 < a →
      ∀ᶠ n in atTop, ∀ y ∈ K,
        ‖(∫ u, F u ∂(V n y).toMeasure) - ∫ u, F u ∂(L y).toMeasure‖ ≤ a) :
    (∫ w, Xi w * F (ContinuousPath.shift t w) ∂(L x).toMeasure) =
      ∫ w, Xi w * (∫ u, F u ∂(L (w t)).toMeasure) ∂(L x).toMeasure := by
  let X := Xi * F.compContinuous ⟨ContinuousPath.shift t, ContinuousPath.continuous_shift_fixed t⟩
  let U := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => ∫ u, F u ∂(L y).toMeasure)
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).comp hL)
    ‖F‖ (fun y => Markov.norm_pathLaw_integral_le (L y) F)
  let Y := Xi * U.compContinuous ⟨ContinuousPath.eval t, ContinuousPath.continuous_eval t⟩
  have htest (n : ℕ) :
      (∫ w, X w ∂(V n x).toMeasure) - (∫ w, Y w ∂(V n x).toMeasure) =
        ∫ w, Xi w * ((∫ u, F u ∂(V n (w t)).toMeasure) -
          ∫ u, F u ∂(L (w t)).toMeasure) ∂(V n x).toMeasure := by
    obtain ⟨_, hM⟩ := hMarkov n
    have h := Markov.integral_mul_of_deterministic_restart (Markov.selectedPathKernel (V n) hM.1) x t
      (Markov.deterministic_restart_of_isStrongMarkovPathFamily hM x t)
      Xi F hXi Xi.isBounded_range F.continuous.measurable F.isBounded_range
    let W := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y => ∫ u, F u ∂(V n y).toMeasure)
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).comp (hV n))
      ‖F‖ (fun y => Markov.norm_pathLaw_integral_le (V n y) F)
    let Z := Xi * W.compContinuous ⟨ContinuousPath.eval t, ContinuousPath.continuous_eval t⟩
    change (∫ w, X w ∂(V n x).toMeasure) = (∫ w, Z w ∂(V n x).toMeasure) at h
    rw [h, ← integral_sub (Z.integrable _) (Y.integrable _)]
    exact integral_congr_ae (ae_of_all _ fun w => (mul_sub (Xi w) _ _).symm)
  have hconv := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hweak x)
  have hzero := (diss_tendsto_transition_error hL hV hweak x t Xi F hlocal).congr
    (fun n => (htest n).symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hconv X).sub (hconv Y)) hzero)

/-- Locally uniform weak convergence passes deterministic restart to the entire supplied
locus by the compact replacement argument of sections/08-limit.tex:100–109. -/
theorem diss_inviscid_deterministic_restart (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {P : ProbabilityMeasure (ShellSequence d)}
    {A : Set (ShellSequence d)} {hreg : A ⊆ OmegaReg d gamma} {L : A → Vec d → PathLaw d}
    (hL : IsInviscidLimitFamily P (livePathLawFor hd hg) A hreg L) (j : A) :
    Continuous (L j) ∧
      ∀ (t : ℝ≥0) (x : Vec d) (Xi F : ContinuousPath (Vec d) →ᵇ ℝ),
        Measurable[ContinuousPath.canonicalFiltration t] Xi →
        (∫ w, Xi w * F (ContinuousPath.shift t w) ∂(L j x).toMeasure) =
          ∫ w, Xi w * (∫ u, F u ∂(L j (w t)).toMeasure) ∂(L j x).toMeasure := by
  let s : OmegaReg d gamma := ⟨j.1, hreg j.2⟩
  let nu (n : ℕ) : Ioi (0 : ℝ) :=
    ⟨1 / ((n : ℝ) + 1), by change 0 < 1 / ((n : ℝ) + 1); positivity⟩
  have hnu : Tendsto (fun n => (nu n).1) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let V (n : ℕ) := livePathLawFor hd hg s (nu n)
  have hvis := livePathLawFor_isViscousPathFamily hd hg
  have hV (n : ℕ) : Continuous (V n) := diss_viscous_pathLaw_continuous hd hg s (nu n)
  have hweak (x : Vec d) : Tendsto (fun n => V n x) atTop (𝓝 (L j x)) :=
    (isSelectedPathLaw_of_isInviscidLimitFamily hd hg hvis hL j x).comp
      (tendsto_selection_viscosity hnu)
  let : MetricSpace (ContinuousPath (Vec d)) := TopologicalSpace.metrizableSpaceMetric _
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ContinuousPath (Vec d))
  have hu (K : Set (Vec d)) (hK : IsCompact K) :
      TendstoUniformlyOn (fun n => e ∘ V n) (e ∘ L j) atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := hL.2.2.2 j K hK ε hε
    filter_upwards [hnu.eventually_lt_const hδ] with n hn x hx
    rw [dist_comm]
    exact hclose (nu n) hn x hx
  have hc : Continuous (L j) := e.isEmbedding.continuous_iff.mpr
    ((tendstoLocallyUniformly_iff_forall_isCompact.mpr hu).continuous
      (Eventually.of_forall fun n => e.continuous.comp (hV n)).frequently)
  refine ⟨hc, fun t x Xi F hXi => diss_integral_restart_limit hc hV hweak
    (fun n => (hvis s (nu n)).1) x t Xi F hXi ?_⟩
  intro K hK a ha
  let E (p : PathLaw d) := ∫ w, F w ∂p.toMeasure
  let B := E ∘ e.symm
  have hB : Continuous B :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).comp e.symm.continuous
  have hsK : IsCompact ((e ∘ L j) '' K) := hK.image (e.continuous.comp hc)
  obtain ⟨δ, hδ, hclose⟩ := Metric.mem_uniformity_dist.mp
    (hsK.uniformContinuousAt_of_continuousAt B (fun _ _ => hB.continuousAt) (Metric.dist_mem_uniformity ha))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hu K hK) δ hδ] with n hn y hy
  have hh := hclose (hn y hy) (mem_image_of_mem (e ∘ L j) hy)
  change dist (B (e (L j y))) (B (e (V n y))) < a at hh
  simpa only [B, Function.comp_apply, Homeomorph.symm_apply_apply, E, dist_comm (E (L j y)),
    dist_eq_norm] using hh.le

end SpontaneousStochasticity.Invariance
