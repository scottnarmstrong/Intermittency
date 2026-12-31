module

public import QuenchedIntermittency.Flat.Analytic.Main.AffineError
public import AnomalousScaling.Frozen.Defs.IsShellModel
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.LocalStability.Exact.Adjoint
import AnomalousScaling.Prelim.Compare.FaceGeometry
import IntermittentField.Inviscid.Bridge.Cutoff
import IntermittentField.Inviscid.Bridge.Diffusivity
import QuenchedIntermittency.Flat.Analytic.Step1.Geometry
import IntermittentField.Second.Frac.Energy
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.Fixed.FieldStationary
import SpontaneousStochasticity.Fixed.Proposition
import SpontaneousStochasticity.Fixed.StationaryCorrector

/-! # The affine correction has a uniform first moment

Proposition 9.2(a), (07-flat.tex:61), specializes SS (4.35) at the retained
cutoff (-L), the observation scale zero, and moment order one.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open SpontaneousStochasticity SpontaneousStochasticity.Blocks
open SpontaneousStochasticity.Interfaces.Fixed
open DivergenceFormProcess.Form
open scoped ENNReal

namespace QuenchedIntermittency.Flat

variable {d : ℕ} [NeZero d]

private theorem qiflatD_corrector_weak {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    (hD : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {a b : CoeffField d}
    (ha : IsUniformlyElliptic U a) (hab : b =ᵐ[volume.restrict U] a) (e : Vec d) :
    let w := ZeroTraceSobolev.toL2 (solutionZeroTrace U hD a ha e 0)
    ∃ v : H10Function U,
      (w : Vec d → ℝ) =ᵐ[volume.restrict U] v.toH1Function.toFun ∧
        IsZeroTraceDirichletRhsWeakSolution b U v (fun x ↦ -matVecMul (b x) e) := by
  intro w
  let z := solutionZeroTrace U hD a ha e 0
  obtain ⟨v, hval, hgrad⟩ := ZeroTraceSobolev.exists_h10Function hU z
  refine ⟨v, ?_, ?_⟩
  · change ⇑(ZeroTraceSobolev.toL2 z) =ᵐ[volume.restrict U] v.toH1Function.toFun
    rw [← hval]
    exact v.toH1Function.coeFn_toScalarL2
  intro φ
  have h := (eq_solution_iff U hD a ha e 0 z).1 rfl (ZeroTraceSobolev.ofH10Function φ)
  rw [← hgrad, ZeroTraceSobolev.gradient_ofH10Function] at h
  have hco (u : H10Function U) :
      hilbertVectorL2ToVectorL2 u.toH1Function.gradToHilbertVectorL2
        =ᵐ[volume.restrict U] u.toH1Function.grad := by
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 u.toH1Function.gradToHilbertVectorL2,
      u.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hy
    rw [hx, hy]
    rfl
  have hz : (∫ x in U, vecDot (matVecMul (b x) (e + v.toH1Function.grad x))
      (φ.toH1Function.grad x)) = 0 := by
    refine (integral_congr_ae ?_).trans (h.trans ?_)
    · filter_upwards [hab, hco v, hco φ] with x hx hv hφ
      rw [hx, hv, hφ]
    · rw [neg_eq_zero]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict U)] with x hx
      simp only [hx, Pi.zero_apply, vecDot_zero_left]
  have hsplit (x : Vec d) :
      vecDot (matVecMul (b x) (e + v.toH1Function.grad x)) (φ.toH1Function.grad x) =
        vecDot (matVecMul (b x) e) (φ.toH1Function.grad x) +
        vecDot (matVecMul (b x) (v.toH1Function.grad x)) (φ.toH1Function.grad x) := by
    rw [matVecMul_add, vecDot_add_left]
  let : IsFiniteMeasure (volume.restrict U) := hU.isBoundedDomain.isFiniteMeasure_restrict_volume
  have hb (i j) := (ha.1 i j).ae_eq (hab.mono fun x hx ↦ congrArg (fun A : Mat d ↦ A i j) hx.symm)
  rw [integral_congr_ae (.of_forall hsplit), integral_add
    (LocalStability.integrable_vecDot_matVecMul hb (memLp_const e) φ.toH1Function.grad_memVectorL2)
    (LocalStability.integrable_vecDot_matVecMul hb v.toH1Function.grad_memVectorL2
      φ.toH1Function.grad_memVectorL2)] at hz
  change (∫ x in U, vecDot (matVecMul (b x) (v.toH1Function.grad x)) (φ.toH1Function.grad x)) =
    ∫ x in U, vecDot (-(matVecMul (b x) e)) (φ.toH1Function.grad x)
  simp only [vecDot_neg_left, integral_neg]
  linarith only [hz]

/-- The expected (L^2(D)) error at cutoff (-L) decays with the fixed-cutoff
exponent, uniformly over viscosities and coordinate directions. -/
theorem qiflatD_affineError_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ varsigma ∈ Set.Ioc (0 : ℝ) (1 / 4), ∃ C γA : ℝ, 0 < C ∧ 0 < γA ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γA →
        ∀ M : ABKModel d, IsShellModel M γ cstar →
        ∀ (ν : {v : ℝ // 0 < v}) (L : ℕ) (i : Fin d),
          (∫⁻ ω, qiflatD_affineError ν L ω i ∂M.P.toMeasure) ≤
            ENNReal.ofReal (C * (3 : ℝ) ^ (-varsigma * (L : ℝ))) := by
  classical
  obtain ⟨_, _, α, _, γA, _, _, _, hdef, hγA, _, H⟩ :=
    SpontaneousStochasticity.Fixed.fcCorrectorDecayStmt_holds d cstar hcstar
  obtain ⟨C, hC, HC⟩ := H 1 le_rfl
  refine ⟨α, hdef.2.1, C, γA, hC, hγA, ?_⟩
  intro γ hγ hsmall M hM ν L i
  obtain rfl : M.gamma = γ := hM.1
  let hP := ivbridge_shellLaw M hM hcstar
  let r := -(L : ℤ)
  let κ : ShellSequence d → Vec d → Mat d := fun ω x ↦ retainedShellSum r ∅ ∅ ω x
  let G : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi} :=
    ⟨Cutoff.shellIndexSigma (Set.Iic r), Cutoff.shellIndexSigma_le_borel _⟩
  have hf : isFixedCutoffField M.gamma r r κ G := by
    refine ⟨false, Or.inl ⟨rfl, rfl, ?_⟩⟩
    exact funext fun ω ↦ funext fun x ↦ (one_smul ℝ (κ ω x)).symm
  let e := basisVec i
  obtain ⟨F, _, hF, _⟩ := SpontaneousStochasticity.Fixed.fixed_field_stationary_pair hP ν hf
    (retainedShellSum_cutoff_isStationarySkewField hP r) e
  have hφ := SpontaneousStochasticity.Fixed.fixedCutoffCorrectorExistsStmt_holds d M.gamma cstar M.P hP
    κ ν r r G hf e F hF
  let φ (ω : ShellSequence d) : Vec d → ℝ := if h : ∃ f, isFixedCutoffCorrector F ω f then
    h.choose else 0
  let U := openCube (0 : Vec d) ((3 : ℝ) ^ (0 : ℤ))
  have hU : U = cube (0 : Vec d) 0 := qiflatS1_cube_eq_openCube.symm
  have hD : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty := hU ▸ cube_isDomain 0 0
  have hDom : IsOpenBoundedConvexDomain U := hU ▸ (compare_cube_domain (0 : Vec d) 0).1
  let a (ω : ShellSequence d) := coeffField ν.1 r ω
  let ha (ω) : IsUniformlyElliptic U (a ω) := coeffField_isUniformlyElliptic ν.2 r ω hD.2.1
  let w (ω : ShellSequence d) : Lp ℝ 2 (volumeMeasureOn U) :=
    ZeroTraceSobolev.toL2 (solutionZeroTrace U hD (a ω) (ha ω) e 0)
  have hw (ω : ShellSequence d) : ENNReal.ofReal ‖w ω‖ = qiflatD_affineError ν L ω i := by
    change ENNReal.ofReal ‖ZeroTraceSobolev.toL2 (solutionZeroTrace U hD (a ω) (ha ω) e 0)‖ = _
    have H (V : Set (Vec d)) (hV : V = cube (0 : Vec d) 0)
        (hd' : IsOpen V ∧ Bornology.IsBounded V ∧ V.Nonempty) (ha' : IsUniformlyElliptic V (a ω)) :
        ENNReal.ofReal ‖ZeroTraceSobolev.toL2 (solutionZeroTrace V hd' (a ω) ha' e 0)‖ =
          qiflatD_affineError ν L ω i := by subst V; rfl
    exact H U hU hD (ha ω)
  obtain ⟨hm, hfull, _⟩ := ivbridge_regEvent_properties M hM hcstar
  have hω : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ ivbridge_regEvent M := (mem_ae_iff_prob_eq_one hm).2 hfull
  have haew : ∀ᵐ ω ∂M.P.toMeasure, isFixedCutoffCorrector F ω (φ ω) ∧
      isFixedCutoffDirichletCorrector 0 (fun x ↦ ν.1 • (1 : Mat d) + κ ω x) e (w ω) := by
    filter_upwards [hω, hφ] with ω hω hφ
    refine ⟨by simpa only [φ, dite_eq_left hφ] using hφ.choose_spec, ?_⟩
    have hcoeff : (fun x ↦ ν.1 • (1 : Mat d) + κ ω x) =ᵐ[volume.restrict U] a ω := by
      exact .of_forall fun x ↦ by
        change ν.1 • (1 : Mat d) + retainedShellSum r ∅ ∅ ω x = coeffField ν.1 r ω x
        rw [retainedShellSum_eq_abk_cutoff hγ ⟨ω, hω⟩ r x,
          ivbridge_coeffField_split ν.1 r ω x, ivbridge_cutoff_eq M hγ hω r x]
    exact qiflatD_corrector_weak hDom hD (ha ω) hcoeff e
  have HB := HC M.gamma hγ hsmall M.P hP ν r r κ G hf e (vecNormSq_basisVec i) 0
    (by omega) F hF φ w haew
  rw [ENNReal.ofReal_one] at HB
  have H (ω : ShellSequence d) :
      ‖w ω‖ ≤ |fixedCutoffCorrectorSize 0 (φ ω) (w ω)| := by
    have hvol : (volume U).toReal = 1 := by rw [hU, IntermittentField.sofrac_volume_cube, ENNReal.toReal_one]
    have hnorm : normalizedL2On U (w ω) = ‖w ω‖ := by
      rw [normalizedL2On_eq_toReal_eLpNorm_div (Lp.memLp (w ω)), Lp.norm_def, hvol,
        Real.sqrt_one, div_one]
    unfold fixedCutoffCorrectorSize
    change ‖w ω‖ ≤ |(3 : ℝ) ^ (-(0 : ℤ)) *
      (SpontaneousStochasticity.Classical.normalizedCubeOscillation U (φ ω) + normalizedL2On U (w ω))|
    rw [neg_zero, zpow_zero, one_mul, hnorm]
    exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (le_abs_self _)
  have hmeas : AEStronglyMeasurable (fun ω : ShellSequence d ↦ (qiflatD_affineError ν L ω i).toReal)
      M.P.toMeasure := (qiflatD_measurable_affineError ν L i).ennreal_toReal.aestronglyMeasurable
  have hnorm (ω : ShellSequence d) : ‖(qiflatD_affineError ν L ω i).toReal‖ₑ =
      qiflatD_affineError ν L ω i := by
    rw [← hw ω, ENNReal.toReal_ofReal (norm_nonneg _), Real.enorm_eq_ofReal (norm_nonneg _)]
  calc
    _ = eLpNorm (fun ω : ShellSequence d ↦ (qiflatD_affineError ν L ω i).toReal) 1 M.P.toMeasure := by
      rw [eLpNorm_one_eq_lintegral_enorm hmeas]
      simp only [hnorm]
    _ ≤ eLpNorm (fun ω ↦ fixedCutoffCorrectorSize 0 (φ ω) (w ω)) 1 M.P.toMeasure :=
      eLpNorm_mono hmeas fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, ← hw ω,
          ENNReal.toReal_ofReal (norm_nonneg _), Real.norm_eq_abs]
        exact H ω
    _ ≤ _ := by simpa only [zero_sub, neg_neg, Int.cast_natCast, r] using HB

end QuenchedIntermittency.Flat
