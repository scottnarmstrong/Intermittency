module

public import MatrixChaos.Common.Radon.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import MatrixChaos.Common.Radon.Approx
import Mathlib.MeasureTheory.Integral.CompactlySupported

/-!
# Measurability of random `Sym₊`-valued Radon measures

If `ω ↦ ∫ f d𝓜_ω` is measurable for every `f ∈ C_c`, then so are the trace measure `ω ↦ ν ω` and
`ω ↦ 𝓜_ω(A)` for bounded Borel `A`. The `AEMeasurable` forms (for `𝓜` known only as an almost
sure limit) follow by applying these on the completed σ-algebra.
-/

public section

open MeasureTheory Matrix Filter Set Topology
open scoped CompactlySupported ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- A family of Radon measures on `ℝ^d` whose integrals of all `f ∈ C_c` are measurable is
measurable. -/
theorem measurable_measure_of_integral_compactlySupported
    {μ : Ω → Measure (EuclideanSpace ℝ (Fin d))} [∀ ω, IsLocallyFiniteMeasure (μ ω)]
    (hm : ∀ f : C_c(EuclideanSpace ℝ (Fin d), ℝ), Measurable fun ω => ∫ x, f x ∂μ ω) :
    Measurable μ := by
  have hopen : ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → Bornology.IsBounded U →
      Measurable fun ω => μ ω U := by
    intro U hU hb
    obtain ⟨f, -, -, -, -, hL1⟩ := exists_monotone_compactlySupported_of_isOpen hU hb
    have hreal : Measurable fun ω => (μ ω).real U := by
      refine measurable_of_tendsto_metrizable (fun k => hm (f k))
        (tendsto_pi_nhds.2 fun ω => ?_)
      have hint : Integrable (U.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)) (μ ω) :=
        (integrable_indicator_iff hU.measurableSet).2 (integrableOn_const hb.measure_lt_top.ne)
      rw [← integral_indicator_one hU.measurableSet]
      refine tendsto_iff_norm_sub_tendsto_zero.2
        (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) (hL1 (μ ω) inferInstance))
      rw [← integral_sub (f k).integrable hint]
      exact norm_integral_le_integral_norm _
    have h : (fun ω => μ ω U) = fun ω => ENNReal.ofReal ((μ ω).real U) :=
      funext fun ω => (ofReal_measureReal hb.measure_lt_top.ne).symm
    rw [h]
    exact hreal.ennreal_ofReal
  have hball : ∀ n : ℕ, Measurable fun ω =>
      (μ ω).restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) n) := by
    intro n
    have : ∀ ω, IsFiniteMeasure ((μ ω).restrict (Metric.ball 0 n)) := fun ω =>
      isFiniteMeasure_restrict.2 Metric.isBounded_ball.measure_lt_top.ne
    have h : ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U →
        Measurable fun ω => (μ ω).restrict (Metric.ball 0 n) U := by
      intro U hU
      simp_rw [Measure.restrict_apply hU.measurableSet]
      exact hopen _ (hU.inter Metric.isOpen_ball) (Metric.isBounded_ball.subset inter_subset_right)
    exact Measurable.measure_of_isPiSystem BorelSpace.measurable_eq isPiSystem_isOpen h
      (h univ isOpen_univ)
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have h : (fun ω => μ ω B) = fun ω => ⨆ n : ℕ, (μ ω).restrict (Metric.ball 0 n) B := by
    funext ω
    simp_rw [Measure.restrict_apply hB]
    rw [← Monotone.measure_iUnion, ← inter_iUnion, Metric.iUnion_ball_nat, inter_univ]
    exact fun m n hmn => inter_subset_inter_right _ (Metric.ball_subset_ball (Nat.cast_le.2 hmn))
  rw [h]
  exact .iSup fun n => (Measure.measurable_coe hB).comp (hball n)

variable {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
  {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The trace measure `ω ↦ ν ω` of a random `Sym₊`-valued Radon measure is measurable. -/
theorem measurable_traceMeasure_of_isSymPosRadon (h : ∀ ω, IsSymPosRadon (ν ω) (dens ω))
    (hm : ∀ f : C_c(EuclideanSpace ℝ (Fin d), ℝ),
      Measurable fun ω => matrixIntegral (ν ω) fun x => f x • dens ω x) :
    Measurable ν := by
  have := fun ω => (h ω).locallyFinite
  refine measurable_measure_of_integral_compactlySupported fun f => ?_
  simp_rw [fun ω => ((h ω).trace_matrixIntegral_smul (μ := ν ω) f.integrable).symm]
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_pi_apply i).comp ((measurable_pi_apply i).comp (hm f))

/-- If `ω ↦ ∫ f d𝓜_ω` is measurable for every `f ∈ C_c`, then so is `ω ↦ 𝓜_ω(A)` for every
bounded Borel set `A`. -/
theorem measurable_symRadonApply (h : ∀ ω, IsSymPosRadon (ν ω) (dens ω))
    (hm : ∀ f : C_c(EuclideanSpace ℝ (Fin d), ℝ),
      Measurable fun ω => matrixIntegral (ν ω) fun x => f x • dens ω x)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hb : Bornology.IsBounded A) :
    Measurable fun ω => symRadonApply (ν ω) (dens ω) A := by
  have := fun ω => (h ω).locallyFinite
  have hν := measurable_traceMeasure_of_isSymPosRadon h hm
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  -- `(1 + dens i j) dν` is a positive measure
  set w : Ω → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun ω x => ENNReal.ofReal (1 + dens ω x i j)
    with hw
  have hwm : ∀ ω, Measurable (w ω) := fun ω =>
    (((h ω).measurable_apply i j).const_add 1).ennreal_ofReal
  have hwr : ∀ ω x, (w ω x).toReal = 1 + dens ω x i j := fun ω x =>
    ENNReal.toReal_ofReal (by linarith [(abs_le.1 ((h ω).abs_apply_le_one x i j)).1])
  have hfin : ∀ ω, IsLocallyFiniteMeasure ((ν ω).withDensity (w ω)) := fun ω => ⟨fun x => by
    obtain ⟨U, hxU, hU, hνU⟩ := (ν ω).exists_isOpen_measure_lt_top x
    refine ⟨U, hU.mem_nhds hxU, ?_⟩
    rw [withDensity_apply _ hU.measurableSet]
    refine (setLIntegral_mono measurable_const fun y _ => ?_).trans_lt
      ((setLIntegral_const U 2).trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hνU))
    exact (ENNReal.ofReal_le_ofReal (by
      linarith [(abs_le.1 ((h ω).abs_apply_le_one y i j)).2] : 1 + dens ω y i j ≤ 2)).trans_eq
      (ENNReal.ofReal_ofNat 2)⟩
  have hρ : Measurable fun ω => (ν ω).withDensity (w ω) := by
    refine measurable_measure_of_integral_compactlySupported fun f => ?_
    have heq : ∀ ω, ∫ x, f x ∂(ν ω).withDensity (w ω) =
        (∫ x, f x ∂ν ω) + (matrixIntegral (ν ω) fun x => f x • dens ω x) i j := by
      intro ω
      rw [integral_withDensity_eq_integral_toReal_smul (hwm ω)
        (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
      change _ = _ + ∫ x, f x * dens ω x i j ∂ν ω
      rw [← integral_add f.integrable ((h ω).integrable_mul_apply f.integrable i j)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hwr, smul_eq_mul]
      ring
    simp_rw [heq]
    refine Measurable.add ?_ ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hm f)))
    simp_rw [fun ω => ((h ω).trace_matrixIntegral_smul (μ := ν ω) f.integrable).symm]
    exact Finset.measurable_sum _ fun k _ =>
      (measurable_pi_apply k).comp ((measurable_pi_apply k).comp (hm f))
  have heq : (fun ω => symRadonApply (ν ω) (dens ω) A i j) = fun ω =>
      ((ν ω).withDensity (w ω) A).toReal - (ν ω A).toReal := by
    funext ω
    have hAfin : ν ω A ≠ ⊤ := hb.measure_lt_top.ne
    have h1 : IntegrableOn (fun _ => (1 : ℝ)) A (ν ω) := integrableOn_const hAfin
    have h2 : IntegrableOn (fun x => 1 * dens ω x i j) A (ν ω) :=
      (h ω).integrable_mul_apply h1 i j
    simp_rw [one_mul] at h2
    have h3 : ((ν ω).withDensity (w ω) A).toReal = ∫ x in A, (1 + dens ω x i j) ∂ν ω := by
      rw [← measureReal_def, ← mul_one (((ν ω).withDensity (w ω)).real A), ← smul_eq_mul,
        ← setIntegral_const,
        setIntegral_withDensity_eq_setIntegral_toReal_smul (hwm ω)
          (Eventually.of_forall fun x => ENNReal.ofReal_lt_top) _ hA]
      simp_rw [hwr, smul_eq_mul, mul_one]
    change ∫ x in A, dens ω x i j ∂ν ω = _
    rw [h3, integral_add h1 h2, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    ring
  rw [heq]
  exact ((Measure.measurable_coe hA).comp hρ).ennreal_toReal.sub
    ((Measure.measurable_coe hA).comp hν).ennreal_toReal

/-- `AEMeasurable` form of `measurable_symRadonApply`, entry by entry. -/
theorem aemeasurable_symRadonApply {P : Measure Ω} (h : ∀ ω, IsSymPosRadon (ν ω) (dens ω))
    (hm : ∀ f : C_c(EuclideanSpace ℝ (Fin d), ℝ), ∀ i j,
      AEMeasurable (fun ω => (matrixIntegral (ν ω) fun x => f x • dens ω x) i j) P)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hb : Bornology.IsBounded A)
    (i j : Fin d) : AEMeasurable (fun ω => symRadonApply (ν ω) (dens ω) A i j) P := by
  have key : Measurable[NullMeasurableSpace.instMeasurableSpace (α := Ω) (μ := P)]
      fun ω => symRadonApply (ν ω) (dens ω) A :=
    measurable_symRadonApply (Ω := NullMeasurableSpace Ω P) (ν := ν) (dens := dens) h
      (fun f => Measurable.of_eval fun k => Measurable.of_eval fun l =>
        (hm f k l).nullMeasurable.measurable') hA hb
  exact NullMeasurable.aemeasurable
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp key))

/-- `AEMeasurable` form of `measurable_traceMeasure_of_isSymPosRadon`, set by set. -/
theorem aemeasurable_traceMeasure_apply {P : Measure Ω}
    (h : ∀ ω, IsSymPosRadon (ν ω) (dens ω))
    (hm : ∀ f : C_c(EuclideanSpace ℝ (Fin d), ℝ), ∀ i j,
      AEMeasurable (fun ω => (matrixIntegral (ν ω) fun x => f x • dens ω x) i j) P)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    AEMeasurable (fun ω => ν ω A) P := by
  have key : Measurable[NullMeasurableSpace.instMeasurableSpace (α := Ω) (μ := P)] ν :=
    measurable_traceMeasure_of_isSymPosRadon (Ω := NullMeasurableSpace Ω P) (dens := dens) h
      (fun f => Measurable.of_eval fun k => Measurable.of_eval fun l =>
        (hm f k l).nullMeasurable.measurable')
  exact NullMeasurable.aemeasurable ((Measure.measurable_coe hA).comp key)

end MatrixChaos
