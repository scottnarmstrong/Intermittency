module

public import LagrangianIntermittency.Paths.Measurable.Gen
public import LagrangianIntermittency.Paths.Measurable.Solution
public import AnomalousScaling.Frozen.Defs.solutionGrad
import LagrangianIntermittency.Paths.Measurable.Lin

/-!
# The Borel gradient representative `𝐆_ξ` (*Lagrangian intermittency*, Lemma 7.3, 07:73–76)

`𝐆_ξ(ω)(x)` is linear in `ξ`, zero off `□_m`, jointly Borel in `(ω, ξ, x)`, and represents
`∇u_m[ξ]` on `□_m` for every sample `ω`. It is built from the representatives of the coordinate
gradients `∇u_m[e_a]` of `Gen.lean`, the cell integrals being continuous linear functionals of the
strongly measurable `ω ↦ u_m[e_a] − ℓ_{e_a} ∈ H¹₀(□_m)`.
-/

public section

open MeasureTheory Metric Filter Topology Homogenization DivergenceFormProcess.Form AnomalousScaling
  Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace LagrangianIntermittency.Paths

variable {d : ℕ} [NeZero d]

/-- `∇u_m[e_a]` as a function: `e_a + ∇(u_m[e_a] − ℓ_{e_a})`. -/
private noncomputable def gradCoord (M : ABKModel d) (m : ℤ) (a : Fin d) (ω : ℤ → ShellField d) :
    Vec d → Vec d :=
  fun y ↦ Pi.single a 1 +
    hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (zeroTraceCoord M m a ω)) y

private theorem integrableOn_gradCoord (M : ABKModel d) (m : ℤ) (a : Fin d) (ω : ℤ → ShellField d) :
    IntegrableOn (gradCoord M m a ω) (cube 0 m) := by
  have : IsFiniteMeasure (volumeMeasureOn (cube (0 : Vec d) m)) :=
    isFiniteMeasure_restrict.2 (cube_isDomain (0 : Vec d) m).2.1.measure_lt_top.ne
  exact (integrable_const _).add ((Lp.memLp _).integrable one_le_two)

omit [NeZero d] in
/-- Coordinates of the cell integral of a Hilbert-vector `L²` field. -/
private theorem setIntegral_hilbertVectorL2ToVectorL2 {U S : Set (Vec d)}
    [IsFiniteMeasure (volumeMeasureOn U)]
    (hS : MeasurableSet S) (hSU : S ⊆ U) (i : Fin d) (f : HilbertVectorL2 U) :
    ∫ y in S, hilbertVectorL2ToVectorL2 f y i = hilbertVectorL2CoordSetIntegralCLM S hS i f := by
  have h1 : (volumeMeasureOn U).restrict S = volume.restrict S := by
    rw [volumeMeasureOn, Measure.restrict_restrict hS, Set.inter_eq_left.2 hSU]
  rw [hilbertVectorL2CoordSetIntegralCLM_apply, h1]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hSU
    (coeFn_hilbertVectorL2ToVectorL2 (U := U) f)] with y hy
  rw [hy]

private theorem measurable_setIntegral_gradCoord (M : ABKModel d) (m : ℤ) (a : Fin d) (c : Vec d)
    (r : ℝ) :
    Measurable fun ω ↦ ∫ y in closedBall c r ∩ cube 0 m, gradCoord M m a ω y := by
  have : IsFiniteMeasure (volumeMeasureOn (cube (0 : Vec d) m)) :=
    isFiniteMeasure_restrict.2 (cube_isDomain (0 : Vec d) m).2.1.measure_lt_top.ne
  have hS : MeasurableSet (closedBall c r ∩ cube (0 : Vec d) m) :=
    isClosed_closedBall.measurableSet.inter (cube_isDomain (0 : Vec d) m).1.measurableSet
  refine Measurable.of_eval fun i ↦ ?_
  have hSU : closedBall c r ∩ cube (0 : Vec d) m ⊆ cube 0 m := Set.inter_subset_right
  have : IsFiniteMeasure (volume.restrict (closedBall c r ∩ cube (0 : Vec d) m)) :=
    isFiniteMeasure_restrict.2 ((measure_mono hSU).trans_lt
      (cube_isDomain (0 : Vec d) m).2.1.measure_lt_top).ne
  have key : ∀ ω, (∫ y in closedBall c r ∩ cube 0 m, gradCoord M m a ω y) i =
      volume.real (closedBall c r ∩ cube 0 m) * (Pi.single a 1 : Vec d) i +
        hilbertVectorL2CoordSetIntegralCLM (closedBall c r ∩ cube 0 m) hS i
          (ZeroTraceSobolev.gradient (zeroTraceCoord M m a ω)) := by
    intro ω
    have hI : Integrable (fun y ↦ hilbertVectorL2ToVectorL2
        (ZeroTraceSobolev.gradient (zeroTraceCoord M m a ω)) y)
        (volume.restrict (closedBall c r ∩ cube 0 m)) :=
      (((Lp.memLp (hilbertVectorL2ToVectorL2
        (ZeroTraceSobolev.gradient (zeroTraceCoord M m a ω)))).integrable
        one_le_two : Integrable _ (volumeMeasureOn (cube (0 : Vec d) m)))).mono_measure
        (Measure.restrict_mono hSU le_rfl)
    rw [show (∫ y in closedBall c r ∩ cube 0 m, gradCoord M m a ω y) =
      ∫ y in closedBall c r ∩ cube 0 m, ((Pi.single a 1 : Vec d) + hilbertVectorL2ToVectorL2
        (ZeroTraceSobolev.gradient (zeroTraceCoord M m a ω)) y) from rfl,
      integral_add (integrable_const _) hI, setIntegral_const, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    congr 1
    rw [← setIntegral_hilbertVectorL2ToVectorL2 hS hSU i]
    exact ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin d ↦ ℝ) i).integral_comp_comm hI).symm
  simp_rw [key]
  exact measurable_const.add
    (((hilbertVectorL2CoordSetIntegralCLM (U := cube 0 m) _ hS i).continuous.comp
      ZeroTraceSobolev.gradient.continuous).comp_stronglyMeasurable
      (stronglyMeasurable_zeroTraceCoord M m a)).measurable

/-- **Lemma 7.3, the gradient representative.** There is a jointly Borel `𝐆_ξ(ω)(x)`, linear in `ξ`
and zero off `□_m`, which represents `∇u_m[ξ]` on `□_m` for every `ω` and `ξ`. -/
theorem exists_gradRepresentative (M : ABKModel d) (m : ℤ) :
    ∃ G : (ℤ → ShellField d) → Vec d → Vec d → Vec d,
      Measurable (fun q : (ℤ → ShellField d) × Vec d × Vec d ↦ G q.1 q.2.1 q.2.2) ∧
      (∀ ω x ξ η, G ω (ξ + η) x = G ω ξ x + G ω η x) ∧
      (∀ ω x (c : ℝ) ξ, G ω (c • ξ) x = c • G ω ξ x) ∧
      (∀ ω ξ, ∀ x ∉ cube (0 : Vec d) m, G ω ξ x = 0) ∧
      ∀ ω ξ, G ω ξ =ᵐ[volume.restrict (cube 0 m)]
        solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 := by
  choose Gh hmeas hzero hae using fun a : Fin d ↦ exists_borel_representative
    (cube_isDomain (0 : Vec d) m).1.measurableSet (integrableOn_gradCoord M m a)
    (measurable_setIntegral_gradCoord M m a)
  refine ⟨fun ω ξ x ↦ ∑ a, ξ a • Gh a ω x, ?_, ?_, ?_, ?_, ?_⟩
  · refine Finset.measurable_sum _ fun a _ ↦ ?_
    exact (((measurable_pi_apply a).comp (measurable_fst.comp measurable_snd)).smul
      ((hmeas a).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  · intro ω x ξ η
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · intro ω x c ξ
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  · intro ω ξ x hx
    simp [hzero _ ω x hx]
  · intro ω ξ
    have hw := solutionZeroTrace_eq_sum (cube_isDomain (0 : Vec d) m)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ
    have hlin : hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient
        (solutionZeroTrace (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0)) =
        ∑ a, ξ a • hilbertVectorL2ToVectorL2
          (ZeroTraceSobolev.gradient (zeroTraceCoord M m a ω)) := by
      rw [hw]; simp only [map_sum, map_smul]
      exact Finset.sum_congr rfl fun a _ ↦ rfl
    have h1 := Lp.coeFn_finsetSum (μ := volumeMeasureOn (cube (0 : Vec d) m)) Finset.univ
      (fun a ↦ ξ a • hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (zeroTraceCoord M m a ω)))
    have h2 : ∀ᵐ x ∂volumeMeasureOn (cube (0 : Vec d) m), ∀ a : Fin d,
        (ξ a • hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (zeroTraceCoord M m a ω))) x =
          ξ a • hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (zeroTraceCoord M m a ω)) x :=
      ae_all_iff.2 fun a ↦ Lp.coeFn_smul _ _
    filter_upwards [ae_all_iff.2 fun a ↦ hae a ω, h1, h2] with x hx hc hd
    have hξ : ξ = ∑ a, ξ a • (Pi.single a 1 : Vec d) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    change ∑ a, ξ a • Gh a ω x = ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient
      (solutionZeroTrace (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0)) x
    rw [hlin, hc, Finset.sum_apply]
    simp only [hd]
    calc ∑ a, ξ a • Gh a ω x
        = ∑ a, (ξ a • (Pi.single a 1 : Vec d) + ξ a • hilbertVectorL2ToVectorL2
            (ZeroTraceSobolev.gradient (zeroTraceCoord M m a ω)) x) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hx a]; simp only [gradCoord, smul_add]
      _ = _ := by rw [Finset.sum_add_distrib, ← hξ]

end LagrangianIntermittency.Paths
