module

public import AZCondensed.Defs.Interface.ShellTensor
public import AZCondensed.Frozen.Defs.freshTensor
public import AZCondensed.Frozen.Defs.sigmaBar
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import AZCondensed.Frozen.eq_solution_iff
import AZCondensed.Model.Basic.Domains
import AZCondensed.Model.Series.Realization
import AZCondensed.Prelim.AffineFit.Residual
import Homogenization.PDE.DirichletRHS
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Independence and sign symmetry of the normalized one-shell averages. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal BigOperators Matrix.Norms.Elementwise

namespace AZCondensed.Fresh.Multiplier2

variable {d : ℕ} [NeZero d]

/-- The normalized directional average (X_k) in the proof of Proposition 4.5. -/
@[expose] noncomputable def freshShellVector (M : ABKModel d) (m L k : ℤ)
    (U : Set (Vec d)) (η : Vec d) (ω : ℤ → ShellField d) : Vec d :=
  (sigmaBar M L)⁻¹ • matVecMul (volumeAverageMat U (oneShellTensor 0 m (ω k))).transpose η

private theorem average_zeroTrace_scalar_duality (m : ℤ) {U : Set (Vec d)}
    (hU : MeasurableSet U) (hUQ : U ⊆ cube (0 : Vec d) m) (i : Fin d) :
    let Q := cube (0 : Vec d) m
    let hQ : IsOpen Q ∧ Bornology.IsBounded Q :=
      ⟨(Model.cube_isDomain 0 m).1, (Model.cube_isDomain 0 m).2.1⟩
    ∃ G : Vec d → Vec d, Measurable G ∧ MemLp G 2 (volume.restrict Q) ∧
      ∀ (σ : ℝ) (he : IsUniformlyElliptic Q (fun _ ↦ σ • (1 : Mat d)))
        (e : Vec d) (F : VectorL2 Q),
      σ * (∫ x in U, hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient
        (solutionZeroTrace Q hQ _ he e F)) x i) = ∫ x in Q, vecDot (F x) (G x) := by
  intro Q hQ
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hQ.2.measure_lt_top.ne
  have hI : IsUniformlyElliptic Q (fun _ ↦ (1 : Mat d)) := by
    simpa only [one_smul] using Prelim.scalarIdentity_isUniformlyElliptic one_pos Q
  let H (w : ZeroTraceSobolev Q) := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w)
  let a : Vec d → Vec d := U.indicator (fun _ ↦ Pi.single i 1)
  have hc : MemLp (fun _ : Vec d ↦ (Pi.single i 1 : Vec d)) 2 (volume.restrict Q) :=
    memLp_const _
  have ha : MemLp a 2 (volume.restrict Q) := hc.indicator hU
  let A := ha.toLp a
  let v := solutionZeroTrace Q hQ (fun _ ↦ 1) hI 0 A
  let D := H v
  let hD := (Lp.aestronglyMeasurable D).aemeasurable
  refine ⟨hD.mk D, hD.measurable_mk, (Lp.memLp D).ae_eq hD.ae_eq_mk, fun σ he e F ↦ ?_⟩
  let w := solutionZeroTrace Q hQ _ he e F
  let W := H w
  have hv : (∫ x in Q, vecDot (D x) (W x)) = -(∫ x in Q, vecDot (A x) (W x)) := by
    simpa only [zero_add, show ∀ v : Vec d, matVecMul (1 : Mat d) v = v from
      Matrix.one_mulVec] using (eq_solution_iff Q hQ _ hI 0 A v).1 rfl w
  have hw := (eq_solution_iff Q hQ _ he e F w).1 rfl v
  change (∫ x in Q, vecDot (matVecMul (σ • (1 : Mat d)) (e + W x)) (D x)) =
    -(∫ x in Q, vecDot (F x) (D x)) at hw
  have hzero : (∫ x in Q, vecDot e (D x)) = 0 := by
    obtain ⟨v₀, _, hf⟩ := Model.exists_h10Function_of_isOpen hQ.1 v
    refine (integral_congr_ae ?_).trans (integral_vecDot_const_zeroTraceGrad_eq_zero v₀ e)
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v),
      v₀.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hy
    rw [show D x = _ from hx, ← hf, hy]
    exact congrArg (vecDot e) (HilbertVec.toVec_ofVec _)
  simp_rw [smul_matVecMul, show ∀ b : Vec d, matVecMul (1 : Mat d) b = b from Matrix.one_mulVec,
    vecDot_smul_left, vecDot_add_left] at hw
  rw [integral_const_mul,
    integral_add (integrableOn_vecDot_of_memVectorL2 (memLp_const e) (Lp.memLp D))
      (integrableOn_vecDot_of_memVectorL2 (Lp.memLp W) (Lp.memLp D)), hzero, zero_add] at hw
  have hswap : (∫ x in Q, vecDot (W x) (D x)) = ∫ x in Q, vecDot (D x) (W x) :=
    integral_congr_ae (.of_forall fun _ ↦ vecDot_comm _ _)
  rw [hswap, hv, mul_neg, neg_inj] at hw
  have hD₂ : (∫ x in Q, vecDot (A x) (W x)) = ∫ x in U, W x i := by
    calc
      _ = ∫ x in Q, U.indicator (fun y ↦ W y i) x := by
        apply integral_congr_ae
        filter_upwards [ha.coeFn_toLp] with x hx
        change A x = a x at hx
        rw [hx]
        by_cases h : x ∈ U
        · rw [show a x = Pi.single i 1 from Set.indicator_of_mem h _, Set.indicator_of_mem h,
            vecDot_single_left]
        · rw [show a x = 0 from Set.indicator_of_notMem h _, Set.indicator_of_notMem h,
            vecDot_zero_left]
      _ = _ := by rw [integral_indicator hU, Measure.restrict_restrict_of_subset hUQ]
  rw [hD₂] at hw
  refine hw.trans (integral_congr_ae ?_)
  filter_upwards [hD.ae_eq_mk] with x hx
  exact congrArg (vecDot (F x)) hx

omit [NeZero d] in
private theorem shell_column_memLp (m : ℤ) (j : ShellField d) (l : Fin d) :
    MemLp (fun x ↦ matVecMul (j x) (Pi.single l 1)) 2 (volume.restrict (cube (0 : Vec d) m)) := by
  let Q := cube (0 : Vec d) m
  have hb : Bornology.IsBounded Q := (Model.cube_isDomain 0 m).2.1
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hc : Continuous (fun x ↦ matVecMul (j x) (Pi.single l 1)) :=
    j.1.1.continuous.matrix_mulVec continuous_const
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable C (ae_restrict_of_ae_restrict_of_subset
    subset_closure (ae_restrict_of_forall_mem isClosed_closure.measurableSet hC))

private theorem average_fresh_shell_sum (M : ABKModel d) (m : ℤ) (g : ℕ)
    (ω : ℤ → ShellField d) {U : Set (Vec d)} (hU : MeasurableSet U) (hUQ : U ⊆ cube 0 m) :
    volumeAverageMat U (freshTensor M 0 m g ω) =
      (sigmaBar M (m - g))⁻¹ • ∑ k ∈ Finset.Ioc (m - (g : ℤ)) m,
        volumeAverageMat U (oneShellTensor 0 m (ω k)) := by
  ext i l
  let Q := cube (0 : Vec d) m
  let σ := sigmaBar M (m - g)
  let s := Finset.Ioc (m - (g : ℤ)) m
  let f (j : ShellField d) (x : Vec d) := matVecMul (j x) (Pi.single l 1)
  let F (j : ShellField d) := (shell_column_memLp m j l).toLp (f j)
  obtain ⟨G, _, hG, htest⟩ := average_zeroTrace_scalar_duality m hU hUQ i
  have hforce (j : ShellField d) :
      (∫ x in Q, vecDot (F j x) (G x)) = ∫ x in Q, vecDot (f j x) (G x) :=
    integral_congr_ae ((shell_column_memLp m j l).coeFn_toLp.mono
      fun x hx ↦ congrArg (fun y ↦ vecDot y (G x)) hx)
  have hI := Prelim.scalarIdentity_isUniformlyElliptic one_pos Q
  have hshell (j : ShellField d) :
      (∫ x in U, oneShellTensor 0 m j x i l) = ∫ x in Q, vecDot (f j x) (G x) := by
    have h := htest 1 hI 0 (F j)
    simp only [one_mul, one_smul] at h
    exact h.trans (hforce j)
  have hσ : 0 < σ := (Annealed.sigmaBar M (m - g)).2
  have h := htest σ (Prelim.scalarIdentity_isUniformlyElliptic hσ Q)
    (Pi.single l 1) (F (ShellField.sum s ω))
  change σ * (∫ x in U, freshTensor M 0 m g ω x i l) = _ at h
  have hsum : (∫ x in Q, vecDot (f (ShellField.sum s ω) x) (G x)) =
      ∑ k ∈ s, ∫ x in Q, vecDot (f (ω k) x) (G x) := by
    have he (x : Vec d) : vecDot (f (ShellField.sum s ω) x) (G x) =
        ∑ k ∈ s, vecDot (f (ω k) x) (G x) := by
      change ((ShellField.sum s ω) x).mulVec (Pi.single l 1) ⬝ᵥ G x =
        ∑ k ∈ s, (ω k x).mulVec (Pi.single l 1) ⬝ᵥ G x
      rw [ShellField.sum_apply, Matrix.sum_mulVec, sum_dotProduct]
    simp_rw [he]
    exact integral_finsetSum _ fun k _ ↦
      integrableOn_vecDot_of_memVectorL2 (shell_column_memLp m (ω k) l) hG
  rw [hforce, hsum] at h
  change (volume U).toReal⁻¹ * (∫ x in U, freshTensor M 0 m g ω x i l) =
    (σ⁻¹ • ∑ k ∈ s, volumeAverageMat U (oneShellTensor 0 m (ω k))) i l
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, volumeAverageMat, volumeAverage]
  simp_rw [hshell]
  rw [← Finset.mul_sum, ← h]
  field_simp [hσ.ne']

/-- Spatial averages of a zero-trace column can be read by a fixed weak
Dirichlet test applied to the forcing. -/
private theorem one_shell_column_integral_duality (m : ℤ) {U : Set (Vec d)}
    (hU : MeasurableSet U) (hUQ : U ⊆ cube (0 : Vec d) m) (i : Fin d) :
    ∃ G : Vec d → Vec d, Measurable G ∧
      ∀ (j : ShellField d) (l : Fin d),
        (∫ x in U, oneShellTensor 0 m j x i l) =
          ∫ x in cube (0 : Vec d) m, vecDot (matVecMul (j x) (Pi.single l 1)) (G x) := by
  let Q := cube (0 : Vec d) m
  obtain ⟨G, hG, _, htest⟩ := average_zeroTrace_scalar_duality m hU hUQ i
  refine ⟨G, hG, fun j l ↦ ?_⟩
  let f (x : Vec d) := matVecMul (j x) (Pi.single l 1)
  have hf := shell_column_memLp m j l
  let F := hf.toLp f
  have hI := Prelim.scalarIdentity_isUniformlyElliptic one_pos Q
  have h := htest 1 hI 0 F
  simp only [one_mul, one_smul] at h
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [hf.coeFn_toLp] with x hx
  exact congrArg (fun y ↦ vecDot y (G x)) hx

omit [NeZero d] in
private theorem averageMat_measurable_set (m : ℤ) {U : Set (Vec d)}
    (hU : NullMeasurableSet U volume) (hUQ : U ⊆ cube (0 : Vec d) m) :
    ∃ V : Set (Vec d), MeasurableSet V ∧ V ⊆ cube (0 : Vec d) m ∧
      ∀ F : Vec d → Mat d, volumeAverageMat U F = volumeAverageMat V F := by
  obtain ⟨V, hVU, hV, he⟩ := hU.exists_measurable_subset_ae_eq
  refine ⟨V, hV, hVU.trans hUQ, fun F ↦ ?_⟩
  ext i l
  change (volume U).toReal⁻¹ * (∫ x in U, F x i l) =
    (volume V).toReal⁻¹ * (∫ x in V, F x i l)
  rw [measure_congr he, Measure.restrict_congr_set he]

private theorem average_one_shell_measurable_odd (m : ℤ) {U : Set (Vec d)}
    (hU : NullMeasurableSet U volume) (hUQ : U ⊆ cube (0 : Vec d) m) :
    Measurable (fun j : ShellField d ↦ volumeAverageMat U (oneShellTensor 0 m j)) ∧
      ∀ j : ShellField d, volumeAverageMat U (oneShellTensor 0 m (ShellField.negate j)) =
        -volumeAverageMat U (oneShellTensor 0 m j) := by
  obtain ⟨V, hV, hVQ, heq⟩ := averageMat_measurable_set m hU hUQ
  simp_rw [heq]
  constructor
  · apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro l
    obtain ⟨G, hG, h⟩ := one_shell_column_integral_duality m hV hVQ i
    simp only [volumeAverageMat, volumeAverage]
    simp_rw [fun j ↦ h j l]
    have hEval : Continuous (fun p : ShellField d × Vec d ↦ p.1 p.2) :=
      ContinuousEval.continuous_eval.comp ((continuous_subtype_val.fst.comp continuous_fst).prodMk
        continuous_snd)
    have hDot : Continuous (fun p : Vec d × Vec d ↦ vecDot p.1 p.2) := by
      exact continuous_finsetSum _ fun i _ ↦
        ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)
    have hM : Measurable (fun p : ShellField d × Vec d ↦
        vecDot (matVecMul (p.1 p.2) (Pi.single l 1)) (G p.2)) :=
      hDot.measurable.comp ((hEval.matrix_mulVec continuous_const).measurable.prodMk
        (hG.comp measurable_snd))
    exact measurable_const.mul hM.stronglyMeasurable.integral_prod_right'.measurable
  · intro j
    ext i l
    obtain ⟨G, _, h⟩ := one_shell_column_integral_duality m hV hVQ i
    simp only [Matrix.neg_apply, volumeAverageMat, volumeAverage, h]
    simp only [ShellField.negate_apply, neg_matVecMul, vecDot_neg_left, integral_neg, mul_neg]

/-- Proposition 4.5 (symmetric independent). The normalized shell averages applied to a
deterministic vector are independent,
have sign-symmetric distributions and have zero mean. -/
theorem fresh_shell_vectors_indep_symmetric_centered (M : ABKModel d) (m L : ℤ)
    (U : Set (Vec d)) (hU : NullMeasurableSet U volume) (hUQ : U ⊆ cube 0 m)
    (η : Vec d) :
    let I := {k : ℤ // k ∈ Finset.Ioc L m}
    let X (k : I) := freshShellVector M m L k.1 U η
    iIndepFun X M.P.toMeasure ∧
      ∀ k : I, IdentDistrib (X k) (fun ω ↦ -X k ω) M.P.toMeasure M.P.toMeasure ∧
        (∫ ω, X k ω ∂M.P.toMeasure) = 0 := by
  intro I X
  obtain ⟨hm, ho⟩ := average_one_shell_measurable_odd m hU hUQ
  let f (j : ShellField d) : Vec d :=
    (sigmaBar M L)⁻¹ • matVecMul (volumeAverageMat U (oneShellTensor 0 m j)).transpose η
  have hf : Measurable f := (continuous_const_smul _).measurable.comp
    (continuous_id.matrix_transpose.matrix_mulVec continuous_const).measurable |>.comp hm
  have hX (k : I) : Measurable (X k) := hf.comp (ShellField.measurable_shellCoordinate k.1)
  refine ⟨(M.shellPrefix.independent.precomp (g := Subtype.val) Subtype.val_injective).comp
    (fun _ : I ↦ f) (fun _ ↦ hf), fun k ↦ ?_⟩
  have hneg : Measure.map (ShellField.negateSequence (d := d)) M.P.toMeasure = M.P.toMeasure :=
    congrArg ProbabilityMeasure.toMeasure M.J3.negation
  have he : X k ∘ ShellField.negateSequence = fun ω ↦ -X k ω := by
    funext ω
    change f (ShellField.negate (ω k.1)) = -f (ω k.1)
    simp only [f, ho, Matrix.transpose_neg, neg_matVecMul, smul_neg]
  have hsym : IdentDistrib (X k) (fun ω ↦ -X k ω) M.P.toMeasure M.P.toMeasure := by
    refine ⟨(hX k).aemeasurable, (hX k).neg.aemeasurable, ?_⟩
    rw [← he, ← Measure.map_map (hX k) ShellField.measurable_negateSequence, hneg]
  refine ⟨hsym, ?_⟩
  have hz := hsym.integral_eq
  rw [integral_neg] at hz
  ext i
  have hi := congrFun hz i
  rw [Pi.neg_apply] at hi
  exact CharZero.eq_neg_self_iff.mp hi

/-- The sum of the normalized one-shell vectors is the transpose of the
fresh average applied to the loading, as in the proof of Proposition 4.5. -/
theorem sum_freshShellVector_eq (M : ABKModel d) (m : ℤ) (g : ℕ) {U : Set (Vec d)}
    (hU : NullMeasurableSet U volume) (hUQ : U ⊆ cube 0 m)
    (η : Vec d) (ω : ℤ → ShellField d) :
    (∑ k ∈ Finset.Ioc (m - (g : ℤ)) m, freshShellVector M m (m - g) k U η ω) =
      matVecMul (volumeAverageMat U (freshTensor M 0 m g ω)).transpose η := by
  obtain ⟨V, hV, hVQ, heq⟩ := averageMat_measurable_set m hU hUQ
  simp only [freshShellVector, heq, average_fresh_shell_sum M m g ω hV hVQ,
    Matrix.transpose_smul, Matrix.transpose_sum, Finset.smul_sum]
  simp_rw [← smul_matVecMul, show ∀ (D : Mat d) (v : Vec d),
    matVecMul D v = D.mulVec v from fun _ _ ↦ rfl, Matrix.sum_mulVec]


end AZCondensed.Fresh.Multiplier2
