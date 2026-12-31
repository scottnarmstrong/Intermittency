module

public import AZCondensed.Local.ShellB.ComparisonData
import AZCondensed.Local.ShellB.GradientMeasurable
import AZCondensed.Model.Meas.Dirichlet
import AZCondensed.Frozen.eq_solution_iff
import Algsuperdiff.Section5.Support.CubeCarrier
import AZCondensed.Prelim.AffineFit.Residual
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CorrectorMeasurableForcing
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddValue

/-! Measurability of the scalar oscillation of the fresh-shell remainder. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section5.Support
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Local

variable {d : ℕ}

private theorem shellB_fresh_value_measurable (M : ABKModel d) (z : Vec d) (m : ℤ)
    (gap : ℕ) (ξ : Vec d) :
    StronglyMeasurable (fun ω ↦ (freshSolutionZeroTrace M z m gap ω ξ).toL2) := by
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
  let P := fun ω ↦ (Model.solutionH1Graph hW (D ω)).1.1
  have hP : StronglyMeasurable P := by
    have h := (Model.dirichlet_map_borel hW).2.comp hD
    let : MeasurableSpace (h1GraphClosedSubmodule (U := W)) := borel _
    let : BorelSpace (h1GraphClosedSubmodule (U := W)) := ⟨rfl⟩
    exact continuous_fst.comp_stronglyMeasurable
      (continuous_subtype_val.comp_stronglyMeasurable h.stronglyMeasurable)
  have hP' (ω : ℤ → ShellField d) : (freshSolutionZeroTrace M z m gap ω ξ).toL2 =
      P ω - (Model.dirichletAffine hW ξ).toScalarL2 := by
    rw [hw]
    change _ = _ + _ - _
    exact (add_sub_cancel_left _ _).symm
  simp_rw [hP']
  exact hP.sub stronglyMeasurable_const

/-- The oscillation of the fresh-shell remainder is a measurable function of
the coefficient sequence and boundary slope, up to a null set. -/
theorem aemeasurable_shellComparison_oscillation (M : ABKModel d) (z x : Vec d) (m j : ℤ)
    (gap : ℕ) (hsub : cube x j ⊆ cube z m)
    (η : (ℤ → ShellField d) → Vec d) (hη : AEMeasurable η M.P.toMeasure) (ξ : Vec d) :
    AEMeasurable (fun ω ↦ oscillationScaled j (cube x j)
      (shellComparisonRemainder M z m gap ω (η ω) ξ)) M.P.toMeasure := by
  let : NeZero d := neZero_of_model M
  let W := cube z m
  let S := cube x j
  have hW : IsOpen W ∧ Bornology.IsBounded W :=
    ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
  have : IsFiniteMeasure (volumeMeasureOn S) :=
    isFiniteMeasure_restrict.2 (Model.cube_isDomain x j).2.1.measure_lt_top.ne
  let u (ρ : (ℤ → ShellField d) → Vec d) (ω : ℤ → ShellField d) := solutionZeroTrace W hW (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω hW.2) (ρ ω) 0
  let v ω := freshSolutionZeroTrace M z m gap ω ξ
  let Z ω := ZeroTraceSobolev.toL2 (u η ω) - ZeroTraceSobolev.toL2 (v ω)
  have hu : AEStronglyMeasurable (fun ω ↦ ZeroTraceSobolev.toL2 (u η ω)) M.P.toMeasure := by
    refine (ZeroTraceSobolev.toL2.continuous.comp_stronglyMeasurable
      (stronglyMeasurable_cutoffCorrection hW M m (hη.mk η) hη.measurable_mk)).aestronglyMeasurable.congr ?_
    filter_upwards [hη.ae_eq_mk] with ω hω
    dsimp [u]
    rw [hω]
  have hZ : AEStronglyMeasurable Z M.P.toMeasure :=
    hu.sub (shellB_fresh_value_measurable M z m gap ξ).aestronglyMeasurable
  have hle : volumeMeasureOn S ≤ (1 : ℝ≥0∞) • volumeMeasureOn W := by
    rw [one_smul]
    exact Measure.restrict_mono_set _ hsub
  let R : ScalarL2 W →L[ℝ] ScalarL2 S := Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle
  let C := subAverageValueCLM (U := S)
  have hrepr (ω : ℤ → ShellField d) :
      oscillationScaled j S (shellComparisonRemainder M z m gap ω (η ω) ξ) =
        (3 : ℝ) ^ (-j) * (‖C (R (Z ω))‖ / Real.sqrt (volume S).toReal) := by
    let w := shellComparisonRemainder M z m gap ω (η ω) ξ
    have heq : w = fun y ↦ ZeroTraceSobolev.toL2 (u η ω) y - ZeroTraceSobolev.toL2 (v ω) y :=
      shellComparisonRemainder_eq_sub_corrections M z m gap ω (η ω) ξ
    have hR : (R (Z ω) : Vec d → ℝ) =ᵐ[volumeMeasureOn S] w := by
      rw [heq]
      exact (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle (Z ω)).trans
        ((Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set volume hsub)).ae_eq
          (Lp.coeFn_sub _ _))
    have hC : (C (R (Z ω)) : Vec d → ℝ) =ᵐ[volumeMeasureOn S]
        fun y ↦ w y - volumeAverage S w := by
      have ha := integral_congr_ae hR
      change (↑(subAverageValueCLM (U := S) (R (Z ω))) : Vec d → ℝ) =ᵐ[_] _
      rw [subAverageValueCLM_apply, integralAverageCLM_apply]
      filter_upwards [Lp.coeFn_sub (R (Z ω)) (((volume S).toReal⁻¹ *
        (∫ x in S, R (Z ω) x ∂volume)) • oneScalarL2 (U := S)), hR,
        Lp.coeFn_smul ((volume S).toReal⁻¹ * (∫ x in S, R (Z ω) x ∂volume))
          (oneScalarL2 (U := S)), coeFn_oneScalarL2 (U := S)]
        with y h₁ h₂ h₃ h₄
      rw [h₁, Pi.sub_apply, h₂, h₃, Pi.smul_apply, show oneScalarL2 (U := S) y = (1 : ℝ) from h₄,
        smul_eq_mul, mul_one, ha]
      rfl
    change oscillationScaled j S w = _
    rw [oscillationScaled, ← Schauder.normalizedL2On_congr_ae hC,
      normalizedL2On_eq_toReal_eLpNorm_div (Lp.memLp (C (R (Z ω)))), Lp.norm_def]
  have hm : AEMeasurable (fun ω ↦ (3 : ℝ) ^ (-j) *
      (‖C (R (Z ω))‖ / Real.sqrt (volume S).toReal)) M.P.toMeasure :=
    (((C.continuous.comp R.continuous).comp_aestronglyMeasurable hZ).norm.aemeasurable.div_const _).const_mul _
  exact hm.congr (ae_of_all _ fun ω ↦ (hrepr ω).symm)

end AZCondensed.Local
