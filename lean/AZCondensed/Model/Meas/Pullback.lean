module

public import AZCondensed.Frozen.Defs.coarseShellAverage
public import AZCondensed.Model.Law.Invariance
import AZCondensed.Model.Law.Evaluation
public import AZCondensed.Model.Series.ShellSeries
public import AZCondensed.Model.Law.Completion
import AZCondensed.Model.Basic.Domains
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Bases
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Local coefficient measurability and joint measurability after a rigid motion.
The formula for the cutoff on its good set uses the shell series. -/

public section

open MeasureTheory Homogenization Filter Topology TopologicalSpace
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Model

noncomputable section

variable {d : ℕ}

/-- The environment in the coordinates of the rigid motion x ↦ R(x+y). -/
@[expose] def pullbackShells (R : Mat d) (y : Vec d) (ω : ℤ → ShellField d) :
    ℤ → ShellField d :=
  ShellField.translateSequence y (rotateEnvironment R ω)

/-- The point sigma field on Q of the shells through L, augmented by ambient null sets. -/
@[reducible] def localShellSigma (M : ABKModel d) (L : ℤ) (Q : Set (Vec d)) :
    MeasurableSpace (ℤ → ShellField d) :=
  (⨆ k ≤ L, ⨆ x ∈ Q, MeasurableSpace.comap
    (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance) ⊔
      MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}

/-- The two choices of coefficient in Lemma 3.4. -/
@[expose] def localCoefficient (ν : ℝ) (z : Vec d) (j L : ℤ) (subtractMean : Bool)
    (ω : ℤ → ShellField d) : CoeffField d :=
  fun x ↦ coeffField ν L ω x - if subtractMean then coarseShellAverage z j L ω else 0

theorem localCoefficient_continuous (M : ABKModel d) (z : Vec d) (j L : ℤ)
    (b : Bool) (ω : ℤ → ShellField d) : Continuous (localCoefficient M.nu z j L b ω) :=
  ((shell_series_ae M).2 ω L).1.sub continuous_const

/-- A continuous coefficient on a bounded cube belongs to L². -/
theorem continuous_memLp_cube {b : CoeffField d} (hb : Continuous b) (z : Vec d) (j : ℤ) :
    MemLp b 2 (volume.restrict (cube z j)) := by
  let : IsFiniteMeasure (volume.restrict (cube z j)) :=
    isFiniteMeasure_restrict.2 (cube_isDomain z j).2.1.measure_lt_top.ne
  let : PseudoMetrizableSpace (Mat d) := inferInstanceAs (PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let : BorelSpace (Mat d) := ⟨BorelSpace.measurable_eq (α := Fin d → Fin d → ℝ)⟩
  obtain ⟨C, hC⟩ := (cube_isDomain z j).2.1.isCompact_closure.exists_bound_of_continuousOn
    hb.continuousOn
  exact MemLp.of_bound hb.aestronglyMeasurable C (ae_restrict_of_forall_mem
    (cube_isDomain z j).1.measurableSet fun x hx ↦ hC x (subset_closure hx))

private theorem measurable_Lp_of_edist {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {f : Ω → E} (hf : ∀ a : E, Measurable (fun ω ↦ edist (f ω) a)) : Measurable f := by
  apply measurable_of_isOpen
  intro U hU
  let B := {S : Set E | ∃ a : E, ∃ r : ℝ, S = Metric.ball a r ∧ S ⊆ U}
  have hB : ⋃₀ B = U := by
    ext x
    constructor
    · rintro ⟨S, ⟨a, r, rfl, hs⟩, hx⟩
      exact hs hx
    · intro hx
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hU x hx
      exact ⟨Metric.ball x r, ⟨x, r, rfl, hsub⟩, Metric.mem_ball_self hr⟩
  obtain ⟨T, hT, hTB, hTU⟩ := isOpen_sUnion_countable B (by
    rintro S ⟨a, r, rfl, -⟩
    exact Metric.isOpen_ball)
  rw [← hB, ← hTU, Set.sUnion_eq_biUnion, Set.preimage_iUnion]
  simp_rw [Set.preimage_iUnion]
  apply MeasurableSet.biUnion hT
  intro S hS
  obtain ⟨a, r, rfl, -⟩ := hTB hS
  change MeasurableSet {ω | dist (f ω) a < r}
  have hd : Measurable (fun ω ↦ dist (f ω) a) := by
    simpa only [edist_dist, ENNReal.toReal_ofReal (dist_nonneg)] using (hf a).ennreal_toReal
  exact measurableSet_lt hd measurable_const

private theorem measurable_joint_indicator {Ω : Type*} [MeasurableSpace Ω]
    {Q : Set (Vec d)} (hQ : MeasurableSet Q) (a : Ω → CoeffField d)
    (ha : ∀ ω, Continuous (a ω)) (hm : ∀ x ∈ Q, Measurable (fun ω ↦ a ω x)) :
    Measurable (fun p : Ω × Vec d ↦ Q.indicator (a p.1) p.2) := by
  classical
  let : PseudoMetrizableSpace (Mat d) := inferInstanceAs (PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hJoint : Measurable (fun p : Q × Ω ↦ a p.2 p.1) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω ↦ (ha ω).comp continuous_subtype_val) (fun x ↦ hm x x.2)
  let S : Set (Ω × Vec d) := Prod.snd ⁻¹' Q
  have hS : MeasurableSet S := measurable_snd hQ
  let g (p : S) : Q × Ω := (⟨p.1.2, p.2⟩, p.1.1)
  have hg : Measurable g :=
    (Measurable.subtype_mk (measurable_snd.comp measurable_subtype_coe)).prodMk
      (measurable_fst.comp measurable_subtype_coe)
  have hJ' : Measurable (fun p : S ↦ a p.1.1 p.1.2) := hJoint.comp hg
  refine measurable_of_restrict_of_restrict_compl (f := fun p : Ω × Vec d ↦ Q.indicator (a p.1) p.2) hS ?_ ?_
  · have heq : S.domRestrict (fun p : Ω × Vec d ↦ Q.indicator (a p.1) p.2) =
        (fun p : S ↦ a p.1.1 p.1.2) := by
      funext p
      exact Set.indicator_of_mem (s := Q) (show p.1.2 ∈ Q from p.2) (a p.1.1)
    rw [heq]
    exact hJ'
  · have hEq : Sᶜ.domRestrict (fun p : Ω × Vec d ↦ Q.indicator (a p.1) p.2) =
        fun _ ↦ (0 : Mat d) := by
      funext p
      exact Set.indicator_of_notMem (s := Q) (show p.1.2 ∉ Q from p.2) (a p.1.1)
    rw [hEq]
    exact measurable_const

private theorem measurable_toLp_joint {Ω X E : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure X} [IsFiniteMeasure μ] [IsSeparable μ]
    (a : Ω → X → E) (ha : ∀ ω, MemLp (a ω) 2 μ)
    (hm : Measurable (fun p : Ω × X ↦ a p.1 p.2)) :
    @Measurable _ (Lp E 2 μ) _ (borel _) (fun ω ↦ (ha ω).toLp (a ω)) := by
  let : MeasurableSpace (Lp E 2 μ) := borel _
  let : BorelSpace (Lp E 2 μ) := ⟨rfl⟩
  apply measurable_Lp_of_edist
  intro b
  have hmeas : Measurable (fun ω ↦ (∫⁻ x, ‖a ω x - b x‖ₑ ^ (2 : ℝ) ∂μ) ^
      (1 / 2 : ℝ)) :=
    ((hm.sub ((Lp.stronglyMeasurable b).measurable.comp measurable_snd)).enorm.pow_const _).lintegral_prod_right'.pow_const _
  have heq (ω : Ω) : edist ((ha ω).toLp (a ω)) b =
      (∫⁻ x, ‖a ω x - b x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    calc
      _ = eLpNorm (a ω - (b : X → E)) 2 μ := by
        rw [Lp.edist_def]
        exact eLpNorm_congr_ae ((ha ω).coeFn_toLp.sub Filter.EventuallyEq.rfl)
      _ = _ := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
          ((ha ω).sub (Lp.memLp b)).aestronglyMeasurable]
        norm_num
  rw [funext heq]
  exact hmeas

private theorem measurable_toLp_joint_congr {Ω X E : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure X} [IsFiniteMeasure μ] [IsSeparable μ]
    (a b : Ω → X → E) (ha : ∀ ω, MemLp (a ω) 2 μ)
    (hab : ∀ ω, a ω =ᵐ[μ] b ω)
    (hm : Measurable (fun p : Ω × X ↦ b p.1 p.2)) :
    @Measurable _ (Lp E 2 μ) _ (borel _) (fun ω ↦ (ha ω).toLp (a ω)) := by
  let hb (ω : Ω) : MemLp (b ω) 2 μ := (ha ω).ae_eq (hab ω)
  have heq : (fun ω ↦ (ha ω).toLp (a ω)) = fun ω ↦ (hb ω).toLp (b ω) := by
    funext ω
    exact MemLp.toLp_congr (ha ω) (hb ω) (hab ω)
  rw [heq]
  exact measurable_toLp_joint b hb hm

/-- L²-valued measurability of a continuous coefficient family follows from its
point evaluations on the open cube. -/
theorem measurable_continuousFieldLp {Ω : Type*} [MeasurableSpace Ω] (z : Vec d) (j : ℤ)
    (a : Ω → CoeffField d) (ha : ∀ ω, Continuous (a ω))
    (hm : ∀ x ∈ cube z j, Measurable (fun ω ↦ a ω x)) :
    @Measurable Ω (Lp (Mat d) 2 (volume.restrict (cube z j))) _ (borel _)
      (fun ω ↦ (continuous_memLp_cube (ha ω) z j).toLp (a ω)) := by
  let Q := cube z j
  let μ := volume.restrict Q
  have hQ : MeasurableSet Q := (cube_isDomain z j).1.measurableSet
  let hf : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (cube_isDomain z j).2.1.measure_lt_top.ne
  let hsep : IsSeparable μ := inferInstance
  have hJ := measurable_joint_indicator hQ a ha hm
  have hEq (ω : Ω) : a ω =ᵐ[μ] Q.indicator (a ω) := by
    filter_upwards [ae_restrict_mem hQ] with x hx
    exact (Set.indicator_of_mem hx _).symm
  exact @measurable_toLp_joint_congr Ω (Vec d) (Mat d) _
    inferInstance Matrix.normedAddCommGroup
    (inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ)))
    (Homogenization.instMeasurableSpaceMat d)
    ⟨BorelSpace.measurable_eq (α := Fin d → Fin d → ℝ)⟩
    μ hf hsep a (fun ω ↦ Q.indicator (a ω))
    (fun ω ↦ continuous_memLp_cube (ha ω) z j) hEq hJ

private theorem shellTopology_univ :
    localShellTopology (Set.univ : Set (Vec d)) = shellFieldCompactOpenTopology d := by
  let e := Homeomorph.Set.univ (Vec d)
  let inc : C((Set.univ : Set (Vec d)), Vec d) := ⟨e, e.continuous⟩
  let inv : C(Vec d, (Set.univ : Set (Vec d))) := ⟨e.symm, e.symm.continuous⟩
  let G := fun j : ShellField d ↦ (j.1.1.comp inc, j.deriv.comp inc, j.secondDeriv.comp inc)
  change TopologicalSpace.induced G _ = TopologicalSpace.induced Subtype.val _
  apply le_antisymm
  · apply (continuous_iff_le_induced (f := (Subtype.val : ShellField d → ShellAmbient d))).1
    let : TopologicalSpace (ShellField d) := TopologicalSpace.induced G inferInstance
    have hG := continuous_induced_dom (f := G) (t := inferInstance)
    have h := ((ContinuousMap.continuous_precomp inv).comp hG.fst).prodMk
      (((ContinuousMap.continuous_precomp inv).comp hG.snd.fst).prodMk
        ((ContinuousMap.continuous_precomp inv).comp hG.snd.snd))
    have heq : (fun j : ShellField d ↦
        ((G j).1.comp inv, (G j).2.1.comp inv, (G j).2.2.comp inv)) = Subtype.val := by
      funext j
      refine Prod.ext (ContinuousMap.ext fun x ↦ ?_) (Prod.ext
        (ContinuousMap.ext fun x ↦ ?_) (ContinuousMap.ext fun x ↦ ?_))
      · rfl
      · rfl
      · rfl
    rwa [← heq]
  · apply (continuous_iff_le_induced (f := G)).1
    have hJ := continuous_induced_dom (f := (Subtype.val : ShellField d → ShellAmbient d)) (t := inferInstance)
    exact ((ContinuousMap.continuous_precomp inc).comp hJ.fst).prodMk
      (((ContinuousMap.continuous_precomp inc).comp hJ.snd.fst).prodMk
        ((ContinuousMap.continuous_precomp inc).comp hJ.snd.snd))

/-- The pullback of the whole shell sequence is jointly Borel. -/
theorem measurable_pullbackShells :
    Measurable (fun p : (ℤ → ShellField d) × Vec d × Mat d ↦ pullbackShells p.2.2 p.2.1 p.1) := by
  let : BorelSpace (Mat d) := ⟨BorelSpace.measurable_eq (α := Fin d → Fin d → ℝ)⟩
  let : SecondCountableTopology (Mat d) := inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  apply Measurable.of_eval
  intro k
  rw [measurable_iff_le_map]
  change shellFieldBorelMeasurableSpace d ≤ _
  rw [shellFieldBorelMeasurableSpace, ← shellTopology_univ,
    borel_localShellTopology Set.univ isOpen_univ]
  apply iSup₂_le
  intro x _
  rw [MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.map_comp, ← measurable_iff_le_map]
  have hev : Continuous (fun q : ShellField d × Vec d ↦ q.1 q.2) :=
    ((continuous_eval : Continuous
      (fun p : C(Vec d, Mat d) × Vec d ↦ p.1 p.2))).comp
      ((continuous_subtype_val.fst.comp continuous_fst).prodMk continuous_snd)
  have hx : Continuous (fun q : Vec d × Mat d ↦ matVecMul q.2 (x + q.1)) := by
    unfold matVecMul
    fun_prop
  have h := hev.measurable.comp
    (((ShellField.measurable_shellCoordinate k).comp measurable_fst).prodMk
      (hx.measurable.comp measurable_snd))
  have hR : Measurable (fun p : (ℤ → ShellField d) × Vec d × Mat d ↦ p.2.2) :=
    measurable_snd.comp measurable_snd
  have hmul : Continuous (fun q : Mat d × Mat d ↦ q.1.transpose * q.2 * q.1) := by
    fun_prop
  exact hmul.measurable.comp (hR.prodMk h)

private theorem coarseShellAverage_measurable_of {Ω : Type*} [MeasurableSpace Ω]
    (z : Vec d) (j L : ℤ) (w : Ω → ℤ → ShellField d)
    (hw : ∀ k ≤ L, ∀ x ∈ cube z j, Measurable fun ω ↦ w ω k x) :
    Measurable (fun ω ↦ coarseShellAverage z j L (w ω)) := by
  let Q := cube z j
  let a (ω : Ω) : CoeffField d := Cutoff.finiteShellIncrement (w ω) (min j L) L
  have ha (ω : Ω) : Continuous (a ω) := by
    have heq : a ω = (fun x ↦ ∑ k ∈ Finset.Ioc (min j L) L, w ω k x) :=
      funext (Cutoff.finiteShellIncrement_apply (w ω) (min j L) L)
    rw [heq]
    exact continuous_finsetSum _ fun k _ ↦ (w ω k).1.1.continuous
  have hm (x : Vec d) (hx : x ∈ Q) : Measurable (fun ω ↦ a ω x) := by
    simp only [a, Cutoff.finiteShellIncrement_apply]
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun k ↦ ?_
    simp only [Matrix.sum_apply]
    exact Finset.measurable_sum _ fun r hr ↦ (measurable_pi_apply k).comp
      ((measurable_pi_apply i).comp (hw r (Finset.mem_Ioc.1 hr).2 x hx))
  have hQ : MeasurableSet Q := (cube_isDomain z j).1.measurableSet
  have hJ := measurable_joint_indicator hQ a ha hm
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro k
  have hmeas : Measurable (fun p : Ω × Vec d ↦ Q.indicator (a p.1) p.2 i k) :=
    (measurable_pi_apply k).comp ((measurable_pi_apply i).comp hJ)
  have H := (hmeas.stronglyMeasurable.integral_prod_right' (ν := volume.restrict Q)).measurable
  have he (ω : Ω) : (∫ x in Q, Q.indicator (a ω) x i k) = ∫ x in Q, a ω x i k :=
    setIntegral_congr_fun hQ fun x hx ↦ by rw [Set.indicator_of_mem hx]
  change Measurable (fun ω ↦ (volume Q).toReal⁻¹ * ∫ x in Q, a ω x i k)
  simp_rw [he] at H
  exact H.const_mul _

private theorem coeffField_entry_on_good (ν : ℝ) (L : ℤ) (ω : ℤ → ShellField d)
    (hω : Cutoff.LowerTailGood ω) (x : Vec d) (i k : Fin d) :
    coeffField ν L ω x i k = (ν • (1 : Mat d)) i k +
      ∑' r : ℕ, ω (L - r) x i k := by
  rw [coeffField, dite_eq_left hω, Cutoff.coefficientCutoff_apply, Matrix.add_apply,
    Cutoff.cutoff_apply_entry]

/-- Point evaluations of the cutoff coefficient and its mean-shifted version are Borel. -/
theorem measurable_localCoefficient_eval (M : ABKModel d) (z : Vec d) (j L : ℤ)
    (b : Bool) (x : Vec d) :
    Measurable (fun ω ↦ localCoefficient M.nu z j L b ω x) := by
  classical
  have hm : Measurable (fun ω ↦ coeffField M.nu L ω x) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro k
    have hg : MeasurableSet {ω : ℤ → ShellField d | Cutoff.LowerTailGood ω} :=
      Cutoff.measurableSet_lowerTailGoodSet d
    have hs : Measurable (fun ω : ℤ → ShellField d ↦
        (M.nu • (1 : Mat d)) i k + ∑' r : ℕ, ω (L - r) x i k) :=
      Measurable.const_add (Measurable.tsum fun r ↦
        (ShellField.measurable_eval_entry x i k).comp (ShellField.measurable_shellCoordinate _)) _
    have heq : (fun ω ↦ coeffField M.nu L ω x i k) = fun ω ↦
        if Cutoff.LowerTailGood ω then
          (M.nu • (1 : Mat d)) i k + ∑' r : ℕ, ω (L - r) x i k
        else (M.nu • (1 : Mat d)) i k := by
      funext ω
      by_cases h : Cutoff.LowerTailGood ω
      · rw [ite_eq_left h, coeffField_entry_on_good M.nu L ω h]
      · simp [coeffField, h]
    rw [heq]
    exact hs.ite hg measurable_const
  have hH := coarseShellAverage_measurable_of z j L id fun k _ x _ ↦
    (ShellField.measurable_eval x).comp (ShellField.measurable_shellCoordinate k)
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun k ↦ ?_
  have hi := (measurable_pi_apply k).comp ((measurable_pi_apply i).comp hm)
  cases b
  · exact hi.sub measurable_const
  · exact hi.sub ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hH))

/-- Point evaluation of the coefficient on its fixed cube is measurable after
augmenting the restriction sigma algebra by ambient null events. -/
theorem measurable_localCoefficient_eval_restrict (M : ABKModel d) (z : Vec d) (j L : ℤ)
    (b : Bool) (x : Vec d) (hx : x ∈ cube z j) :
    @Measurable _ _ (localShellSigma M L (cube z j)) _
      (fun ω ↦ localCoefficient M.nu z j L b ω x) := by
  let μ := M.P.toMeasure
  let N := {s | M.P.toMeasure s = 0}
  let m : MeasurableSpace (ℤ → ShellField d) :=
    ⨆ k ≤ L, ⨆ x ∈ cube z j, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance
  let w (ω : ℤ → ShellField d) : Mat d := fun i k ↦
    (M.nu • (1 : Mat d)) i k + ∑' r : ℕ, ω (L - r) x i k
  have he (k : ℤ) (hk : k ≤ L) (y : Vec d) (hy : y ∈ cube z j) :
      @Measurable _ _ m _ (fun ω : ℤ → ShellField d ↦ ω k y) := by
    apply measurable_iff_comap_le.2
    exact (le_iSup₂ (f := fun y (_ : y ∈ cube z j) ↦ MeasurableSpace.comap
      (fun ω : ℤ → ShellField d ↦ ω k y) inferInstance) y hy).trans
      (le_iSup₂ (f := fun l (_ : l ≤ L) ↦ ⨆ y ∈ cube z j, MeasurableSpace.comap
        (fun ω : ℤ → ShellField d ↦ ω l y) inferInstance) k hk)
  have hm : @Measurable _ _ m _ (fun ω ↦ w ω - if b then coarseShellAverage z j L ω else 0) := by
    let : MeasurableSpace (ℤ → ShellField d) := m
    have hH := coarseShellAverage_measurable_of z j L id he
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun k ↦ ?_
    have hw : Measurable (fun ω ↦ w ω i k) := by
      exact Measurable.const_add (Measurable.tsum fun (r : ℕ) ↦
        (measurable_pi_apply k).comp ((measurable_pi_apply i).comp
          (he (L - r) (sub_le_self _ (Int.natCast_nonneg r)) x hx))) _
    cases b
    · exact hw.sub measurable_const
    · exact hw.sub ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hH))
  have hae : (fun ω ↦ localCoefficient M.nu z j L b ω x) =ᵐ[μ]
      (fun ω ↦ w ω - if b then coarseShellAverage z j L ω else 0) := by
    filter_upwards [Cutoff.ae_lowerTailGood M] with ω hω
    have h : coeffField M.nu L ω x = w ω := by
      ext i k
      exact coeffField_entry_on_good M.nu L ω hω x i k
    unfold localCoefficient
    rw [h]
  intro s hs
  have hN : m ⊔ MeasurableSpace.generateFrom N = eventuallyMeasurableSpace m (ae μ) :=
    @ambientCompletion_eq_eventuallyMeasurableSpace (ℤ → ShellField d) MeasurableSpace.pi μ m
  have hh : MeasurableSet[eventuallyMeasurableSpace m (ae μ)]
      ((fun ω ↦ localCoefficient M.nu z j L b ω x) ⁻¹' s) :=
    ⟨_, hm hs, hae.preimage s⟩
  exact Eq.mp (congrArg (fun m' : MeasurableSpace (ℤ → ShellField d) ↦
    @MeasurableSet _ m' ((fun ω ↦ localCoefficient M.nu z j L b ω x) ⁻¹' s)) hN.symm) hh

/-- Lemma 3.4 (pullback). On the fixed cube the cutoff and its mean-shifted version are jointly
Borel as L² coefficients after a rigid motion, and measurable in the completed local restriction
sigma algebra without the motion. -/
theorem measurable_localCoefficient_pullback (M : ABKModel d) (z : Vec d) (j L : ℤ)
    (b : Bool) :
    let Q := cube z j
    let B (ω : ℤ → ShellField d) :=
      (continuous_memLp_cube (localCoefficient_continuous M z j L b ω) z j).toLp
        (localCoefficient M.nu z j L b ω)
    @Measurable _ (Lp (Mat d) 2 (volume.restrict Q)) _ (borel _) B ∧
    @Measurable _ (Lp (Mat d) 2 (volume.restrict Q)) (localShellSigma M L Q) (borel _) B ∧
    @Measurable ((ℤ → ShellField d) × Vec d × Mat d)
      (Lp (Mat d) 2 (volume.restrict Q)) _ (borel _)
      (fun p ↦ B (pullbackShells p.2.2 p.2.1 p.1)) ∧
    Measurable (fun p : (ℤ → ShellField d) × Vec d × Mat d ↦
      coarseShellAverage z j L (pullbackShells p.2.2 p.2.1 p.1)) := by
  intro Q B
  have hm : @Measurable _ (Lp (Mat d) 2 (volume.restrict Q)) _ (borel _) B :=
    measurable_continuousFieldLp z j _ (localCoefficient_continuous M z j L b)
      fun x _ ↦ measurable_localCoefficient_eval M z j L b x
  exact ⟨hm, @measurable_continuousFieldLp d _ (localShellSigma M L Q) z j _
    (localCoefficient_continuous M z j L b) (measurable_localCoefficient_eval_restrict M z j L b),
    hm.comp measurable_pullbackShells,
    (coarseShellAverage_measurable_of z j L id fun k _ x _ ↦
      (ShellField.measurable_eval x).comp (ShellField.measurable_shellCoordinate k)).comp
        measurable_pullbackShells⟩

end
end AZCondensed.Model
