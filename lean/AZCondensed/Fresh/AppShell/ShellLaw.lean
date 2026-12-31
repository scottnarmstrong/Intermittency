module

public import AZCondensed.Fresh.AppShell.ShellTensor
public import AZCondensed.Frozen.Defs.sigmaBar
import AZCondensed.Frozen.eq_solution_iff
import AZCondensed.Prelim.DirichletMap.Linearity
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.Average

/-! The measurable dependence and sign symmetry of a one-shell response.
Adapted from `AnomalousScaling/Prelim/Shell/Solution.lean` and
`AnomalousScaling/Fresh/Shell/Displays.lean`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal RealInnerProductSpace Topology Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ}

private theorem continuous_shell_forcing {Q : Set (Vec d)} (hQ : Bornology.IsBounded Q)
    (e : Vec d) : Continuous (fun j : ShellField d ↦
      (oneShell_memLp_forcing hQ j e).toLp (fun y ↦ matVecMul (j y) e)) := by
  let : CompactSpace (closure Q) := isCompact_iff_compactSpace.1 hQ.isCompact_closure
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hQ.measure_lt_top.ne
  let G (j : ShellField d) : C(closure Q, Vec d) :=
    ⟨fun y ↦ matVecMul (j y.1) e, j.1.1.continuous.comp continuous_subtype_val |>.matrix_mulVec
      continuous_const⟩
  let F (j : ShellField d) :=
    (oneShell_memLp_forcing hQ j e).toLp (fun y ↦ matVecMul (j y) e)
  have hG : Continuous G := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have h : Continuous (fun p : ShellField d × closure Q ↦ p.1 p.2.1) :=
      ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.fst.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
    exact h.matrix_mulVec continuous_const
  have hF (j : ShellField d) : F j =ᵐ[volume.restrict Q] fun y ↦ matVecMul (j y) e :=
    (oneShell_memLp_forcing hQ j e).coeFn_toLp
  apply continuous_iff_continuousAt.2
  intro j
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim := (hG.continuousAt (x := j).tendsto)
  rw [tendsto_iff_norm_sub_tendsto_zero] at hlim
  let B : ℝ := (measureUnivNNReal (volume.restrict Q) : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹
  have hb (j' : ShellField d) : ‖F j' - F j‖ ≤ B * ‖G j' - G j‖ := by
    refine Lp.norm_le_of_ae_bound (norm_nonneg _) ?_
    have hcl : ∀ᵐ x ∂volume.restrict Q, x ∈ closure Q :=
      ae_restrict_of_ae_restrict_of_subset subset_closure (ae_restrict_mem isClosed_closure.measurableSet)
    filter_upwards [hcl, hF j', hF j, Lp.coeFn_sub (F j') (F j)] with x hx h1 h2 h3
    rw [h3, Pi.sub_apply, h1, h2]
    exact ContinuousMap.norm_coe_le_norm (G j' - G j) ⟨x, hx⟩
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hb (by simpa only [mul_zero] using (hlim.const_mul B))

variable [NeZero d]

private theorem continuous_shell_solution_gradient {Q : Set (Vec d)}
    (hQ : IsOpen Q ∧ Bornology.IsBounded Q) :
    Continuous (fun f : VectorL2 Q ↦
      ZeroTraceSobolev.gradient (solutionZeroTrace Q hQ _ (oneShell_identity_elliptic Q) 0 f)) := by
  let w (f : VectorL2 Q) := solutionZeroTrace Q hQ _ (oneShell_identity_elliptic Q) 0 f
  let D := ZeroTraceSobolev.gradient (U := Q)
  have hlin (c : ℝ) (f g : VectorL2 Q) : w (c • f + g) = c • w f + w g := by
    simpa only [w, smul_zero, zero_add] using
      (DirichletMap.solution_smul_add hQ (oneShell_identity_elliptic Q) c 0 0 f g).1
  have h0 : w 0 = 0 := by
    have h := hlin 1 0 0
    simpa only [one_smul, smul_zero, zero_add, left_eq_add] using h
  let L : VectorL2 Q →ₗ[ℝ] HilbertVectorL2 Q :=
    { toFun := fun f ↦ D (w f)
      map_add' := fun f g ↦ by
        simpa only [one_smul, map_add] using congrArg D (hlin 1 f g)
      map_smul' := fun c f ↦ by
        simpa only [add_zero, map_add, h0, map_zero, map_smul, RingHom.id_apply] using
          congrArg D (hlin c f 0) }
  have hinner (a b : HilbertVectorL2 Q) :
      ⟪a, b⟫ = ∫ y in Q, vecDot (hilbertVectorL2ToVectorL2 a y) (hilbertVectorL2ToVectorL2 b y) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 a, coeFn_hilbertVectorL2ToVectorL2 b] with y ha hb
    rw [ha, hb, HilbertVec.inner_def]
  have hbound (f : VectorL2 Q) : ‖L f‖ ≤ (d : ℝ) * ‖f‖ := by
    let a := D (w f)
    let b := vectorL2ToHilbertVectorL2 f
    have hw := (eq_solution_iff Q hQ _ (oneShell_identity_elliptic Q) 0 f (w f)).1 rfl (w f)
    have he : ⟪a, a⟫ = -⟪b, a⟫ := by
      rw [hinner, hinner, hilbertVectorL2ToVectorL2_vectorL2ToHilbertVectorL2]
      simp only [zero_add,
        show ∀ v : Vec d, matVecMul (1 : Mat d) v = v from Matrix.one_mulVec] at hw
      exact hw
    have hi := abs_real_inner_le_norm b a
    rw [← abs_neg, ← he, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), pow_two] at hi
    have hle : ‖a‖ ≤ ‖b‖ := by
      rcases (norm_nonneg a).eq_or_lt with h | h
      · rw [← h]
        exact norm_nonneg _
      · exact le_of_mul_le_mul_right hi h
    exact hle.trans ((vectorL2ToHilbertVectorL2 (U := Q)).le_opNorm f |>.trans
      (mul_le_mul_of_nonneg_right norm_vectorL2ToHilbertVectorL2_le (norm_nonneg _)))
  exact (L.mkContinuous _ hbound).continuous

theorem continuous_one_shell_gradient (z : Vec d) (m : ℤ) (e : Vec d) :
    Continuous (fun j ↦ ZeroTraceSobolev.gradient (oneShellSolution z m j e)) :=
  (continuous_shell_solution_gradient
    ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩).comp
      (continuous_shell_forcing (Model.cube_isDomain z m).2.1 e)

theorem one_shell_solution_negate (z : Vec d) (m : ℤ) (j : ShellField d) (e : Vec d) :
    oneShellSolution z m (ShellField.negate j) e = -oneShellSolution z m j e := by
  let Q := cube z m
  let hQ : IsOpen Q ∧ Bornology.IsBounded Q :=
    ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
  let F (j : ShellField d) :=
    (oneShell_memLp_forcing hQ.2 j e).toLp (fun y ↦ matVecMul (j y) e)
  have hF (j : ShellField d) : F j =ᵐ[volume.restrict Q] fun y ↦ matVecMul (j y) e :=
    (oneShell_memLp_forcing hQ.2 j e).coeFn_toLp
  have hn : F (ShellField.negate j) = -F j := by
    apply Lp.ext
    filter_upwards [hF (ShellField.negate j), hF j, Lp.coeFn_neg (F j)] with y h1 h2 h3
    rw [h1, h3, Pi.neg_apply, h2, ShellField.negate_apply, neg_matVecMul]
  let w (f : VectorL2 Q) := solutionZeroTrace Q hQ _ (oneShell_identity_elliptic Q) 0 f
  have hlin (c : ℝ) (f g : VectorL2 Q) : w (c • f + g) = c • w f + w g := by
    simpa only [w, smul_zero, zero_add] using
      (DirichletMap.solution_smul_add hQ (oneShell_identity_elliptic Q) c 0 0 f g).1
  have h0 : w 0 = 0 := by
    have h := hlin 1 0 0
    simpa only [one_smul, smul_zero, zero_add, left_eq_add] using h
  change w (F (ShellField.negate j)) = -w (F j)
  rw [hn]
  simpa only [neg_one_smul, add_zero, h0] using hlin (-1) (F j) 0

/-- Section 4 (fresh independence). The fresh summands are independent and symmetric as spatial L²
fields of column gradients, including the common deterministic diffusivity factor. -/
theorem fresh_shell_summands_indep_symmetric (M : ABKModel d) (z : Vec d) (m : ℤ) (g : ℕ) :
    let I := {k : ℤ // k ∈ Finset.Ioc (m - (g : ℤ)) m}
    let X := fun (k : I) (ω : ℤ → ShellField d) (i : Fin d) ↦
      (sigmaBar M (m - g))⁻¹ •
        ZeroTraceSobolev.gradient (oneShellSolution z m (ω k.1) (Pi.single i 1))
    iIndepFun X M.P.toMeasure ∧
      ∀ k : I, IdentDistrib (X k) (fun ω ↦ -X k ω) M.P.toMeasure M.P.toMeasure := by
  intro I X
  let f (j : ShellField d) (i : Fin d) :=
    (sigmaBar M (m - g))⁻¹ • ZeroTraceSobolev.gradient (oneShellSolution z m j (Pi.single i 1))
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro i
    have hs : Continuous (fun v : HilbertVectorL2 (cube z m) ↦
        (sigmaBar M (m - g))⁻¹ • v) := continuous_const_smul _
    exact (hs.comp (continuous_one_shell_gradient z m (Pi.single i 1))).measurable
  have hX (k : I) : Measurable (X k) := hf.comp (ShellField.measurable_shellCoordinate k.1)
  have hind := (M.shellPrefix.independent.precomp (g := Subtype.val) Subtype.val_injective).comp
    (fun _ : I ↦ f) (fun _ ↦ hf)
  refine ⟨hind, fun k ↦ ⟨(hX k).aemeasurable, (hX k).neg.aemeasurable, ?_⟩⟩
  have hneg : Measure.map (ShellField.negateSequence (d := d)) M.P.toMeasure = M.P.toMeasure :=
    congrArg ProbabilityMeasure.toMeasure M.J3.negation
  have he : X k ∘ ShellField.negateSequence = fun ω ↦ -X k ω := by
    funext ω i
    change f (ShellField.negate (ω k.1)) i = -f (ω k.1) i
    simp only [f, one_shell_solution_negate, map_neg, smul_neg]
  rw [← he, ← Measure.map_map (hX k) ShellField.measurable_negateSequence, hneg]

end AZCondensed
