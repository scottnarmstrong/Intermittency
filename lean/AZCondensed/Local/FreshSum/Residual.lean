module

public import AZCondensed.Local.ShellB.ComparisonData
public import AZCondensed.Maximal.FunctionB.HarmonicReplacement
import AZCondensed.Maximal.FunctionB.HarmonicCorrection
import AZCondensed.Model.Series.Realization
import AZCondensed.Prelim.AffineFit.Residual
import Algsuperdiff.Section4.Provider.ExcessDecay.HarmonicReplacement
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddValue
import Homogenization.Deterministic.ConstantCoefficientDirichletBesov.PublicTheorems
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.H1Transport
import AZCondensed.Local.ShellB.GradientMeasurable
import AZCondensed.Model.Meas.Dirichlet
import AZCondensed.Frozen.eq_solution_iff
import Algsuperdiff.Section5.Support.CubeCarrier
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CorrectorMeasurableForcing

/-! Measurability and uniqueness of the harmonic residual in the fresh comparison. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section5.Support
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Local

variable {d : ℕ}

private theorem freshSum_fresh_gradient_measurable (M : ABKModel d) (z : Vec d) (m : ℤ)
    (gap : ℕ) (ξ : Vec d) :
    StronglyMeasurable (fun ω ↦ ZeroTraceSobolev.gradient (freshSolutionZeroTrace M z m gap ω ξ)) := by
  let : NeZero d := neZero_of_model M
  let W := cube z m
  let Q := openCubeSet (originCube d m)
  have hW : IsOpen W ∧ Bornology.IsBounded W :=
    ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
  let : IsFiniteMeasure (volumeMeasureOn W) := isFiniteMeasure_restrict.2 hW.2.measure_lt_top.ne
  let L : ℤ := m - gap
  let σ := sigmaBar M L
  let a : CoeffField d := fun _ ↦ σ • (1 : Mat d)
  let ha : IsUniformlyElliptic W a :=
    Prelim.scalarIdentity_isUniformlyElliptic (Annealed.sigmaBar M L).2 W
  let a' : Lp (Mat d) 2 (volumeMeasureOn W) := Lp.const 2 (volumeMeasureOn W) (σ • (1 : Mat d))
  have haEq : a' =ᵐ[volumeMeasureOn W] a := Lp.coeFn_const ..
  have ha' := Model.uniformlyElliptic_of_ae_eq haEq.symm ha
  have hWQ : W = translateSet z Q := cubeSetAt_eq_translateSet z m
  have hT : MeasurePreserving (fun x : Vec d ↦ x - z) (volumeMeasureOn W) (volumeMeasureOn Q) := by
    rw [volumeMeasureOn, volumeMeasureOn, hWQ]
    exact measurePreserving_subRight_restrict_translateSet _ _
  let T := Lp.compMeasurePreservingₗᵢ ℝ (p := 2) (E := HilbertVec d) _ hT
  let F₀ := freshShellForcingL2 (originCube d m) (-1) L m ξ
  let F (ω : ℤ → ShellField d) : VectorL2 W :=
    hilbertVectorL2ToVectorL2 (T (F₀ (ShellField.translateSequence z ω)))
  have hF : StronglyMeasurable F :=
    (hilbertVectorL2ToVectorL2.continuous.comp T.continuous).comp_stronglyMeasurable
      (((measurable_freshShellForcingL2 (originCube d m) (-1) L m ξ).comp
        (ShellField.measurable_translateSequence z)).stronglyMeasurable)
  have hforce (ω : ℤ → ShellField d) : (F ω : Vec d → Vec d) =ᵐ[volumeMeasureOn W]
      fun x ↦ matVecMul (ShellField.sum (Finset.Ioc L m) ω x) ξ := by
    let ω' := ShellField.translateSequence z ω
    have hc := (continuous_streamForcing (-1) ω' L m ξ).neg
    have hF₀ : (F₀ ω' : Vec d → HilbertVec d) =ᵐ[volumeMeasureOn Q]
        fun x ↦ HilbertVec.ofVec ((-streamForcing (-1) ω' L m ξ) x) :=
      coeFn_toHilbertVectorL2OfVecField (memVectorL2_openCubeSet_of_continuous (originCube d m) hc)
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 (T (F₀ ω')),
      Lp.coeFn_compMeasurePreserving (F₀ ω') hT,
      hT.quasiMeasurePreserving.ae_eq_comp hF₀] with x hx hTx hx'
    rw [hx, show T (F₀ ω') x = F₀ ω' (x - z) from hTx]
    have hfx : F₀ ω' (x - z) = HilbertVec.ofVec ((-streamForcing (-1) ω' L m ξ) (x - z)) := hx'
    rw [hfx, HilbertVec.toVec_ofVec]
    simp only [Pi.neg_apply, streamForcing, neg_smul, one_smul, neg_neg]
    congr 1
    ext i j
    rw [Cutoff.finiteShellIncrement_apply_entry, ShellField.sum_apply, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    change (ShellField.translate z (ω k)) (x - z) i j = ω k x i j
    simp only [ShellField.translate_apply, sub_add_cancel]
  have hw (ω : ℤ → ShellField d) : freshSolutionZeroTrace M z m gap ω ξ =
      solutionZeroTrace W hW a' ha' ξ (F ω) := by
    have h₁ : freshSolutionZeroTrace M z m gap ω ξ = solutionZeroTrace W hW a ha ξ (F ω) := by
      unfold freshSolutionZeroTrace
      dsimp only
      congr 1
      exact Lp.ext (MemLp.coeFn_toLp _ |>.trans (hforce ω).symm)
    rw [h₁]
    apply (eq_solution_iff W hW a' ha' ξ (F ω) _).2
    intro v
    rw [← (eq_solution_iff W hW a ha ξ (F ω) _).1 rfl v]
    exact integral_congr_ae (haEq.mono fun x hx ↦ by simp only [hx])
  let D (ω : ℤ → ShellField d) : Model.DirichletData W := (ξ, F ω, ⟨a', ha'⟩)
  borelize (↥(Lp (Vec d) 2 (volumeMeasureOn W))) (↥(Lp (Mat d) 2 (volumeMeasureOn W)))
  have hD : @Measurable _ _ _ (borel _) D := by
    rw [← BorelSpace.measurable_eq]
    exact measurable_const.prodMk (hF.measurable.prodMk measurable_const)
  let P := fun ω ↦ (Model.solutionH1Graph hW (D ω)).1.2
  have hP : StronglyMeasurable P := by
    have h := (Model.dirichlet_map_borel hW).2.comp hD
    let : MeasurableSpace (h1GraphClosedSubmodule (U := W)) := borel _
    let : BorelSpace (h1GraphClosedSubmodule (U := W)) := ⟨rfl⟩
    exact continuous_snd.comp_stronglyMeasurable
      (continuous_subtype_val.comp_stronglyMeasurable h.stronglyMeasurable)
  have hP' (ω : ℤ → ShellField d) : ZeroTraceSobolev.gradient (freshSolutionZeroTrace M z m gap ω ξ) =
      P ω - (Model.dirichletAffine hW ξ).gradToHilbertVectorL2 := by
    rw [hw]
    change _ = _ + _ - _
    exact (add_sub_cancel_left _ _).symm
  simp_rw [hP']
  exact hP.sub stronglyMeasurable_const

/-- A harmonic comparison with the prescribed trace gives the canonical residual. -/
theorem freshSum_residual_eq [NeZero d] (x : Vec d) (i : ℤ)
    {w H : H1Function (cube x i)} (hH : IsWeaklyHarmonicOn (cube x i) H)
    (htr : HasZeroTraceDifferenceOn (cube x i) w H) :
    Maximal.localHarmonicResidual x i w =
      (3 : ℝ) ^ (-i) * normalizedL2On (cube x i) (fun y ↦ w y - H y) := by
  let S := cube x i
  obtain ⟨H', hH', htr', hrepr⟩ := Maximal.localHarmonicReplacement_spec x i w
  have residual (v : H1Function S) (hv : Algsuperdiff.Section4.Support.IsWeaklyHarmonicOn S v)
      (ht : HasZeroTraceDifferenceOn S w v) :
      ∃ r : H10Function S, (∀ y, r y = w y - v y) ∧
        IsZeroTraceDirichletRhsWeakSolution (identityCoeffField d) S r w.grad := by
    obtain ⟨r, hr, hg⟩ := ht
    have hg' (y : Vec d) : r.grad y = w.grad y - v.grad y := by
      rw [hg y, add_comm, add_sub_cancel_right]
    refine ⟨r, fun y ↦ by rw [hr y, add_comm, add_sub_cancel_right], ?_⟩
    intro φ
    simp only [matVecMul_identityCoeffField]
    exact (integral_vecDot_sub_left_split w.grad_memVectorL2 v.grad_memVectorL2 hg' φ).trans
      (by rw [hv φ, sub_zero])
  obtain ⟨r, hr, hR⟩ := residual H hH htr
  obtain ⟨r', hr', hR'⟩ := residual H' hH' htr'
  have he := hR'.toScalarL2_eq_of_isOpenBoundedConvexDomain
    (isOpenBoundedConvexDomain_cubeSetAt x i) (cubeSetAt_nonempty x i) hR
    (isEllipticFieldOn_identityCoeffField (Model.cube_isDomain x i).1.measurableSet)
  have he' : (fun y ↦ w y - Maximal.localHarmonicReplacement x i w y) =ᵐ[volume.restrict S]
      fun y ↦ w y - H y := by
    have hrEq : r'.toH1Function.toFun =ᵐ[volume.restrict S] r.toH1Function.toFun := by
      have h := congrArg (fun f : ScalarL2 S ↦ (f : Vec d → ℝ)) he
      exact r'.toH1Function.coeFn_toScalarL2.symm.trans
        (h.eventuallyEq.trans r.toH1Function.coeFn_toScalarL2)
    filter_upwards [hrEq, hrepr] with y hy hy'
    change r' y = r y at hy
    rw [hr' y, hr y, hy'] at hy
    exact hy
  exact congrArg ((3 : ℝ) ^ (-i) * ·) (Algsuperdiff.Section4.Provider.ExcessDecay.Schauder.normalizedL2On_congr_ae he')

/-- The residual of any Sobolev representative of the fresh comparison is
measurable up to a null set. -/
theorem aemeasurable_freshSum_residual [NeZero d] (M : ABKModel d) (z x : Vec d) (m i : ℤ)
    (gap : ℕ) (hsub : cube x i ⊆ cube z m) (η : (ℤ → ShellField d) → Vec d)
    (hη : AEMeasurable η M.P.toMeasure) (ξ : Vec d)
    (w : (ℤ → ShellField d) → H1Function (cube x i))
    (hw : ∀ ω, (w ω).toFun =ᵐ[volume.restrict (cube x i)]
      shellComparisonRemainder M z m gap ω (η ω) ξ) :
    AEMeasurable (fun ω ↦ Maximal.localHarmonicResidual x i (w ω)) M.P.toMeasure := by
  let W := cube z m
  let S := cube x i
  have hW : IsOpen W ∧ Bornology.IsBounded W :=
    ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
  let u (ρ : (ℤ → ShellField d) → Vec d) (ω : ℤ → ShellField d) :=
    solutionZeroTrace W hW (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω hW.2) (ρ ω) 0
  let v ω := freshSolutionZeroTrace M z m gap ω ξ
  let Z ω := ZeroTraceSobolev.gradient (u η ω) - ZeroTraceSobolev.gradient (v ω)
  have hu : AEStronglyMeasurable (fun ω ↦ ZeroTraceSobolev.gradient (u η ω)) M.P.toMeasure := by
    refine (ZeroTraceSobolev.gradient.continuous.comp_stronglyMeasurable
      (stronglyMeasurable_cutoffCorrection hW M m (hη.mk η) hη.measurable_mk)).aestronglyMeasurable.congr ?_
    filter_upwards [hη.ae_eq_mk] with ω hω
    dsimp [u]
    rw [hω]
  have hZ : AEStronglyMeasurable Z M.P.toMeasure :=
    hu.sub (freshSum_fresh_gradient_measurable M z m gap ξ).aestronglyMeasurable
  have hle : volumeMeasureOn S ≤ (1 : ℝ≥0∞) • volumeMeasureOn W := by
    rw [one_smul]
    exact Measure.restrict_mono_set _ hsub
  let R : HilbertVectorL2 W →L[ℝ] HilbertVectorL2 S := Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle
  have hgrad (ω : ℤ → ShellField d) : (w ω).gradToHilbertVectorL2 = R (Z ω) := by
    obtain ⟨r, hval, hgrad⟩ := Model.exists_h10Function_of_isOpen hW.1 (u η ω - v ω)
    let rs := r.toH1Function.restrict (Model.cube_isDomain x i).1 hsub
    have hval' : r.toH1Function.toFun =ᵐ[volumeMeasureOn W]
        shellComparisonRemainder M z m gap ω (η ω) ξ := by
      rw [shellComparisonRemainder_eq_sub_corrections]
      have h := r.toH1Function.coeFn_toScalarL2.symm
      rw [hval, map_sub] at h
      exact h.trans (Lp.coeFn_sub _ _)
    have hAE : (w ω).grad =ᵐ[volumeMeasureOn S] rs.grad :=
      Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq (Model.cube_isDomain x i).1
        ((hw ω).trans (hval'.filter_mono (ae_mono (Measure.restrict_mono_set _ hsub))).symm)
    have hrg := r.toH1Function.coeFn_gradToHilbertVectorL2
    rw [hgrad, map_sub] at hrg
    apply Lp.ext
    filter_upwards [(w ω).coeFn_gradToHilbertVectorL2, hAE,
      hrg.filter_mono (ae_mono (Measure.restrict_mono_set _ hsub)),
      Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle (Z ω)] with y hwg hwr hry hRy
    rw [hwg]
    change HilbertVec.ofVec ((w ω).grad y) = _
    calc
      _ = HilbertVec.ofVec (rs.grad y) := congrArg HilbertVec.ofVec hwr
      _ = R (Z ω) y := (hRy.trans hry).symm
  simp_rw [Maximal.localHarmonicResidual_eq_norm_correction, hgrad]
  exact (((Maximal.harmonicCorrectionL2 x i).continuous.comp R.continuous).comp_aestronglyMeasurable
    hZ).norm.aemeasurable.const_mul (3 ^ (-i)) |>.div_const _

end AZCondensed.Local
