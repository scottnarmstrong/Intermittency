module

public import AnomalousScaling.Frozen.Defs.solutionGrad
public import IntermittentField.Frozen.Defs.l2OnUnitCube
public import IntermittentField.Inviscid.Measure.Interior.Quad
public import IntermittentField.Inviscid.PreA.Parameters
public import QuenchedIntermittency.Flat.Analytic.Setup.Operators
public import QuenchedIntermittency.Frozen.Defs.Flat_qiflatS1_field
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.LocalStability.Meas.Solution
import AnomalousScaling.Model.BlockLinear.Linearity
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Energy
import AnomalousScaling.Weighted.Basic.Homogeneity
import IntermittentField.Inviscid.PreA.Affine
import QuenchedIntermittency.Flat.Analytic.Step1.Bound
import QuenchedIntermittency.Flat.Analytic.Step1.Solution
import QuenchedIntermittency.Flat.Analytic.Step3.Gauge
import ScalarMultifractal.Constancy.Perturb

/-! # The energy of the reference problem as a bounded form (Lemma 10.4)

Source: `sections/10-typical.tex:80-90`. For the reference coefficient `a`, the gradient of the
solution with boundary data `ξ` and load `g` is linear in `(ξ, g)`. The normalized energy
`(ν/σ̄) ∫ t ∇u·∇u'` is a trilinear form, bounded in terms of the coarse ellipticity of `a`. For a
perturbed coefficient `a + h`, the entries of the viscous energy are values of the form. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open QuenchedIntermittency QuenchedIntermittency.Flat
open DivergenceFormProcess.Form
open scoped ENNReal

namespace ScalarMultifractal.Constancy

variable {d : ℕ}

variable [NeZero d]

/-- The data of the reference problem: the slope of the boundary values and the load. -/
abbrev Data (d : ℕ) := Vec d × (Fin d → qiLittleHolder d)

/-- The gradient of the reference solution with the given data. -/
@[expose] noncomputable def dataGrad (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (y : Data d) : Vec d → Vec d :=
  solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
    (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) y.1 (l2OnUnitCube (qiflatS1_field y.2))

/-- The gradient of the reference solution is square integrable. -/
theorem memLp_dataGrad (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (y : Data d) :
    MemLp (dataGrad ν ω y) 2 (volume.restrict (cube 0 0)) := by
  have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) 0)) :=
    isFiniteMeasure_restrict.2 (cube_isDomain 0 0).2.1.measure_lt_top.ne
  exact (memLp_const y.1).add (Lp.memLp _)

private theorem dataGrad_smul_add (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (c : ℝ) (y z : Data d) :
    dataGrad ν ω (c • y + z) =ᵐ[volume.restrict (cube 0 0)] fun x ↦ c • dataGrad ν ω y x + dataGrad ν ω z x := by
  let F (y : Data d) := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient
    (solutionZeroTrace (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
      (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) y.1 (l2OnUnitCube (qiflatS1_field y.2))))
  have hF : F (c • y + z) = c • F y + F z := by
    dsimp only [F]
    rw [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, qiflatS1_l2_add_smul,
      Model.solutionZeroTrace_smul_add, map_add, map_smul, map_add, map_smul]
  filter_upwards [Lp.coeFn_add (c • F y) (F z), Lp.coeFn_smul c (F y)] with x h₁ h₂
  change c • y.1 + z.1 + F (c • y + z) x = c • (y.1 + F y x) + (z.1 + F z x)
  rw [hF, h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_add]
  abel

private theorem integrable_form (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (y y' : Data d)
    (t : C(qiholder_Dbar d, ℝ)) :
    Integrable (fun x ↦ t (qiflatS1_clamp x) * vecDot (dataGrad ν ω y x) (dataGrad ν ω y' x))
      (volume.restrict (cube 0 0)) :=
  (LocalStability.locMeas_integrable_vecDot (memLp_dataGrad ν ω y) (memLp_dataGrad ν ω y')).bdd_mul
    (t.continuous.comp qiflatS1_continuous_clamp).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ t.norm_coe_le_norm _)

/-- The normalized energy of two solutions, tested against `t`. -/
private noncomputable def formVal (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (y y' : Data d) (t : C(qiholder_Dbar d, ℝ)) : ℝ :=
  ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 *
    ∫ x in cube (0 : Vec d) 0, t (qiflatS1_clamp x) * vecDot (dataGrad ν ω y x) (dataGrad ν ω y' x)

private theorem formVal_comm (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (y y' : Data d) (t : C(qiholder_Dbar d, ℝ)) : formVal M ν ω y y' t = formVal M ν ω y' y t := by
  simp only [formVal, vecDot_comm (dataGrad ν ω y _)]

private theorem isLinearMap_of {V : Type*} [AddCommGroup V] [Module ℝ V] {f : V → ℝ}
    (h : ∀ (c : ℝ) y z, f (c • y + z) = c * f y + f z) : IsLinearMap ℝ f := by
  have h0 : f 0 = 0 := by simpa using h 1 0 0
  exact ⟨fun y z ↦ by simpa using h 1 y z, fun c y ↦ by simpa [h0] using h c y 0⟩

private theorem formVal_left (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (y' : Data d) (t : C(qiholder_Dbar d, ℝ)) : IsLinearMap ℝ fun y ↦ formVal M ν ω y y' t := by
  refine isLinearMap_of fun c y z ↦ ?_
  have h : ∫ x in cube (0 : Vec d) 0, t (qiflatS1_clamp x) *
      vecDot (dataGrad ν ω (c • y + z) x) (dataGrad ν ω y' x) =
      ∫ x in cube (0 : Vec d) 0, (c * (t (qiflatS1_clamp x) * vecDot (dataGrad ν ω y x) (dataGrad ν ω y' x)) +
        t (qiflatS1_clamp x) * vecDot (dataGrad ν ω z x) (dataGrad ν ω y' x)) := by
    refine integral_congr_ae ((dataGrad_smul_add ν ω c y z).mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, vecDot_add_left, vecDot_smul_left]
    ring
  rw [formVal, h, integral_add ((integrable_form ν ω y y' t).const_mul c) (integrable_form ν ω z y' t),
    integral_const_mul, formVal, formVal]
  ring

private theorem formVal_test (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (y y' : Data d) : IsLinearMap ℝ (formVal M ν ω y y') := by
  refine isLinearMap_of fun c s t ↦ ?_
  simp only [formVal, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, add_mul, mul_assoc]
  rw [integral_add ((integrable_form ν ω y y' s).const_mul c) (integrable_form ν ω y y' t), integral_const_mul]
  ring

/-- **The energy form** `(y, y', t) ↦ (ν/σ̄) ∫_D t ∇u_y·∇u_{y'}` of the reference problem. -/
noncomputable def energyForm (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) :
    Data d →ₗ[ℝ] Data d →ₗ[ℝ] C(qiholder_Dbar d, ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun y y' ↦ (formVal_test M ν ω y y').mk')
    (fun y z y' ↦ LinearMap.ext fun t ↦ (formVal_left M ν ω y' t).map_add y z)
    (fun c y y' ↦ LinearMap.ext fun t ↦ (formVal_left M ν ω y' t).map_smul c y)
    (fun y y' z ↦ LinearMap.ext fun t ↦ by
      have h := (formVal_left M ν ω y t).map_add y' z
      simpa only [formVal_comm M ν ω _ y] using! h)
    (fun c y y' ↦ LinearMap.ext fun t ↦ by
      have h := (formVal_left M ν ω y t).map_smul c y'
      simpa only [formVal_comm M ν ω _ y] using! h)

theorem energyForm_apply (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (y y' : Data d)
    (t : C(qiholder_Dbar d, ℝ)) :
    energyForm M ν ω y y' t = ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 *
      ∫ x in cube (0 : Vec d) 0, t (qiflatS1_clamp x) * vecDot (dataGrad ν ω y x) (dataGrad ν ω y' x) := by
  rfl

/-- The entries of the viscous energy at a sample whose coefficient is the reference coefficient
shifted by `h` are values of the form. -/
theorem ivmeasC_A_eq_energyForm (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω ω' : ℤ → ShellField d)
    (h : SkewC2 d) {b : CoeffField d} (hb : IsUniformlyElliptic (cube (0 : Vec d) 0) b)
    (hbω : ∀ x ∈ cube (0 : Vec d) 0, b x = coeffField ν.1 0 ω x + (extendCube h.1.1 x : Mat d))
    (hbω' : ∀ x ∈ cube (0 : Vec d) 0, b x = coeffField ν.1 0 ω' x) {z : Fin d → qiLittleHolder d}
    (hz : ∀ i, (fun x ↦ z i (qiflatS1_clamp x)) =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
      TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) b hb (basisVec i) 0)
    (t : C(qiholder_Dbar d, ℝ)) (i j : Fin d) :
    ivmeasC_A M ν ω' (fun x ↦ t (qiflatS1_clamp x)) i j =
      energyForm M ν ω (basisVec i, qiflatA_mulDiv d h (z i)) (basisVec j, qiflatA_mulDiv d h (z j)) t := by
  have h0 : l2OnUnitCube (qiflatS1_field (0 : Fin d → qiLittleHolder d)) = 0 := by
    simpa using qiflatS1_l2_add_smul (1 : ℝ) (0 : Fin d → qiLittleHolder d) 0
  have hs (i : Fin d) := solutionZeroTrace_perturb
    (coeffField_isUniformlyElliptic ν.2 0 ω' (cube_isDomain 0 0).2.1) hb 0 (fun x hx ↦ by
      have he : (extendCube (0 : SkewC2 d).1.1 x : Mat d) = 0 := by
        by_cases hx' : x ∈ Metric.closedBall (0 : Vec d) (1 / 2)
        · exact dite_eq_left hx'
        · exact dite_eq_right hx'
      rw [hbω' x hx, he, add_zero]) (basisVec i) (hz i)
  have hm (i : Fin d) : qiflatA_mulDiv d 0 (z i) = 0 := by
    rw [ContinuousLinearMap.map_zero]
    rfl
  simp only [hm, h0] at hs
  rw [ivmeasC_A_apply, energyForm_apply]
  have hg (i : Fin d) : dataGrad ν ω (basisVec i, qiflatA_mulDiv d h (z i)) =
      fun x k ↦ gradMatrix ν.2 0 ω' x k i := by
    funext x
    rw [dataGrad, solutionGrad, ← solutionZeroTrace_perturb _ hb h hbω _ (hz i), hs i]
    rfl
  rw [hg, hg]
  rfl

end ScalarMultifractal.Constancy
