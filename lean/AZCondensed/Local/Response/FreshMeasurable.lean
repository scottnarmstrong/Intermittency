module

public import AZCondensed.Frozen.Defs.freshSolutionZeroTrace
import AZCondensed.Frozen.eq_solution_iff
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CorrectorMeasurableForcing

/-! Measurability of the finite fresh-shell Dirichlet correction. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open scoped ENNReal Pointwise RealInnerProductSpace Matrix.Norms.Elementwise

namespace AZCondensed.Local.Response

variable {d : ℕ}

private theorem constantCoeff_weak_iff_inner {U : Set (Vec d)}
    [IsFiniteMeasure (volumeMeasureOn U)] (σ : ℝ) (e : Vec d) (f : VectorL2 U)
    (w : ZeroTraceSobolev U) :
    IsWeakSolution U (fun _ ↦ σ • (1 : Mat d)) e f w ↔
      ∀ v : ZeroTraceSobolev U,
        ⟪σ • (Lp.const 2 (volumeMeasureOn U) (HilbertVec.ofVec e) + ZeroTraceSobolev.gradient w),
          ZeroTraceSobolev.gradient v⟫ =
        -⟪vectorL2ToHilbertVectorL2 f, ZeroTraceSobolev.gradient v⟫ := by
  let D := ZeroTraceSobolev.gradient (U := U)
  let X := Lp.const 2 (volumeMeasureOn U) (HilbertVec.ofVec e)
  let G := fun f : VectorL2 U ↦ vectorL2ToHilbertVectorL2 f
  have hl (v : ZeroTraceSobolev U) :
      (∫ x in U, vecDot (matVecMul (σ • (1 : Mat d))
        (e + hilbertVectorL2ToVectorL2 (D w) x)) (hilbertVectorL2ToVectorL2 (D v) x)) =
        ⟪σ • (X + D w), D v⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul σ (X + D w), Lp.coeFn_add X (D w), Lp.coeFn_const 2
      (volumeMeasureOn U) (HilbertVec.ofVec e), coeFn_hilbertVectorL2ToVectorL2 (D w),
      coeFn_hilbertVectorL2ToVectorL2 (D v)] with x hs ha hX hgw hgv
    rw [hs, Pi.smul_apply, ha, Pi.add_apply, show X x = HilbertVec.ofVec e from hX,
      HilbertVec.inner_def, hgw, hgv, smul_matVecMul,
      show matVecMul (1 : Mat d) (e + (D w x).toVec) = _ from Matrix.one_mulVec _]
    rfl
  have hr (v : ZeroTraceSobolev U) :
      (∫ x in U, vecDot (f x) (hilbertVectorL2ToVectorL2 (D v) x)) = ⟪G f, D v⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [coeFn_vectorL2ToHilbertVectorL2 f, coeFn_hilbertVectorL2ToVectorL2 (D v)]
      with x hf hgv
    rw [HilbertVec.inner_def, show G f x = HilbertVec.ofVec (f x) from hf, hgv,
      HilbertVec.toVec_ofVec]
  have hh : (∀ v, (∫ x in U, vecDot (matVecMul (σ • (1 : Mat d))
      (e + hilbertVectorL2ToVectorL2 (D w) x)) (hilbertVectorL2ToVectorL2 (D v) x)) =
      -∫ x in U, vecDot (f x) (hilbertVectorL2ToVectorL2 (D v) x)) ↔
      ∀ v, ⟪σ • (X + D w), D v⟫ = -⟪G f, D v⟫ := by simp_rw [hl, hr]
  exact hh

private theorem stronglyMeasurable_constantCoeff_solution [NeZero d] {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U) (σ : ℝ)
    (hσ : IsUniformlyElliptic U (fun _ ↦ σ • (1 : Mat d))) (e : Vec d)
    {Ω : Type*} [MeasurableSpace Ω] {f : Ω → VectorL2 U} (hf : StronglyMeasurable f) :
    StronglyMeasurable (fun ω ↦ solutionZeroTrace U hU _ hσ e (f ω)) := by
  let : IsFiniteMeasure (volumeMeasureOn U) := isFiniteMeasure_restrict.2 hU.2.measure_lt_top.ne
  borelize (ZeroTraceSobolev U) (VectorL2 U : Type)
  let D := ZeroTraceSobolev.gradient (U := U)
  let X := Lp.const 2 (volumeMeasureOn U) (HilbertVec.ofVec e)
  let G := fun b : VectorL2 U ↦ vectorL2ToHilbertVectorL2 b
  have hw (b : VectorL2 U) (w : ZeroTraceSobolev U) :
      w = solutionZeroTrace U hU _ hσ e b ↔
        ∀ v : ZeroTraceSobolev U, ⟪σ • (X + D w), D v⟫ = -⟪G b, D v⟫ :=
    (eq_solution_iff U hU _ hσ e b w).trans (constantCoeff_weak_iff_inner σ e b w)
  let S : Set (VectorL2 U × ZeroTraceSobolev U) :=
    {bw | ∀ v : ZeroTraceSobolev U, ⟪σ • (X + D bw.2), D v⟫ = -⟪G bw.1, D v⟫}
  have hleft : Continuous (fun p : VectorL2 U × ZeroTraceSobolev U ↦ σ • (X + D p.2)) :=
    (continuous_const (y := σ)).smul ((continuous_const (y := X)).add
      (D.continuous.comp continuous_snd))
  have hright : Continuous (fun p : VectorL2 U × ZeroTraceSobolev U ↦ G p.1) :=
    (vectorL2ToHilbertVectorL2 (U := U)).continuous.comp continuous_fst
  have hclosed : IsClosed S := by
    unfold S
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun v ↦ isClosed_eq (hleft.inner continuous_const)
      (hright.inner continuous_const).neg
  have hinj : Set.InjOn (Prod.fst : VectorL2 U × ZeroTraceSobolev U → VectorL2 U) S := by
    rintro ⟨f, w⟩ h₁ ⟨g, v⟩ h₂ hfg
    change f = g at hfg
    subst g
    exact Prod.ext rfl (((hw f w).2 h₁).trans ((hw f v).2 h₂).symm)
  have hemb := ContinuousOn.measurableEmbedding hclosed.measurableSet continuous_fst.continuousOn hinj
  let s (f : VectorL2 U) : S := ⟨(f, solutionZeroTrace U hU _ hσ e f), (hw f _).1 rfl⟩
  have hs : Measurable s := hemb.measurable_comp_iff.1 measurable_id
  exact (measurable_subtype_coe.snd.comp (hs.comp hf.measurable)).stronglyMeasurable

private theorem exists_stronglyMeasurable_fresh_forcing (m L : ℤ) (e : Vec d)
    {U : Set (Vec d)} (hU : U = openCubeSet (originCube d m)) :
    ∃ F : (ℤ → ShellField d) → VectorL2 U, StronglyMeasurable F ∧
      ∀ ω, F ω =ᵐ[volume.restrict U] fun x ↦ matVecMul (ShellField.sum (Finset.Ioc L m) ω x) e := by
  subst U
  let F₀ := freshShellForcingL2 (originCube d m) (-1) L m e
  refine ⟨fun ω ↦ hilbertVectorL2ToVectorL2 (F₀ ω), ?_, ?_⟩
  · exact hilbertVectorL2ToVectorL2.continuous.comp_stronglyMeasurable
      (measurable_freshShellForcingL2 (originCube d m) (-1) L m e).stronglyMeasurable
  · intro ω
    have hc := (continuous_streamForcing (-1) ω L m e).neg
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 (F₀ ω),
      coeFn_toHilbertVectorL2OfVecField (memVectorL2_openCubeSet_of_continuous
        (originCube d m) hc)] with x hx hx'
    rw [hx, show F₀ ω x = _ from hx']
    change (-streamForcing (-1) ω L m e) x = _
    simp only [Pi.neg_apply, streamForcing, neg_smul, one_smul, neg_neg]
    congr 1
    ext i j
    rw [Cutoff.finiteShellIncrement_apply_entry, ShellField.sum_apply, Matrix.sum_apply]

/-- The fresh response depends measurably on the finite band of shells supplying its forcing. -/
theorem stronglyMeasurable_freshSolutionZeroTrace_centered (M : ABKModel d) (m : ℤ)
    (g : ℕ) (e : Vec d) :
    StronglyMeasurable (fun ω ↦ freshSolutionZeroTrace M 0 m g ω e) := by
  have := neZero_of_model M
  let U := cube (0 : Vec d) m
  have hQ : U = openCubeSet (originCube d m) := by change (0 : Vec d) +ᵥ openCubeSet (originCube d m) = _; rw [zero_vadd]
  let L : ℤ := m - g
  obtain ⟨F, hF, hForce⟩ := exists_stronglyMeasurable_fresh_forcing m L e hQ
  let σ := sigmaBar M L
  have hD : IsOpen U ∧ Bornology.IsBounded U :=
    ⟨(Model.cube_isDomain 0 m).1, (Model.cube_isDomain 0 m).2.1⟩
  have hσ : IsUniformlyElliptic U (fun _ ↦ σ • (1 : Mat d)) := by
    refine ⟨fun i j ↦ memLp_top_const ((σ • (1 : Mat d)) i j),
      σ, (Annealed.sigmaBar M L).2, ae_of_all _ fun _ ζ ↦ le_of_eq ?_⟩
    have h : matVecMul (1 : Mat d) ζ = ζ := Matrix.one_mulVec ζ
    rw [smul_matVecMul, h, vecDot_smul_right, vecNormSq]
  have heq (ω : ℤ → ShellField d) :
      freshSolutionZeroTrace M 0 m g ω e =
        solutionZeroTrace U hD (fun _ ↦ σ • (1 : Mat d)) hσ e (F ω) := by
    unfold freshSolutionZeroTrace
    dsimp only
    congr 1
    exact Lp.ext (MemLp.coeFn_toLp _ |>.trans (hForce ω).symm)
  simp_rw [heq]
  exact stronglyMeasurable_constantCoeff_solution hD σ hσ e hF

end AZCondensed.Local.Response
