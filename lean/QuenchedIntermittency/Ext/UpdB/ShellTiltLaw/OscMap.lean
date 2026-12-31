module

public import AnomalousScaling.Prelim.Shell.Solution
public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Frozen.Defs.cube
import AnomalousScaling.Fresh.Shell.Matrix
import AnomalousScaling.Model.BlockLinear.Linearity
import AnomalousScaling.Model.Solution.Poincare
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Exports.ABKCellP3
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import AnomalousScaling.TwoLevel.ChainA.Cubes
import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.AffineFit

/-! # The oscillation of the Dirichlet solution as a norm

Step D4 of `sections/13-bshells.tex`. The solution of `-Δψ = ∇·F` in `H¹₀(□_r)`, less its mean on
`□_l` and normalized, is a continuous linear function of the forcing `F ∈ L²(□_r)` with values in a
Hilbert space, and the norm of this function is `M(□_l; ψ)`. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Homogenization.Book.Ch02 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.TwoLevel
open scoped InnerProductSpace

namespace QuenchedIntermittency.ShellTiltLaw

variable {d : ℕ} [NeZero d] {U : Set (Vec d)}

/-- The solution of the Dirichlet problem for the Laplacian as a continuous linear function of the
forcing. -/
private theorem exists_solutionCLM (hU : IsOpenBoundedConvexDomain U)
    (hUd : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) :
    ∃ W : HilbertVectorL2 U →L[ℝ] ZeroTraceSobolev U,
      ∀ (f : HilbertVectorL2 U) (F : Vec d → Vec d),
        f =ᵐ[volume.restrict U] (fun x ↦ HilbertVec.ofVec (F x)) → ∀ ψ : H10Function U,
        (∀ φ : H10Function U, ∫ x in U, vecDot (ψ.grad x) (φ.grad x) =
          -∫ x in U, vecDot (F x) (φ.grad x)) → W f = ZeroTraceSobolev.ofH10Function ψ := by
  have aId := Fresh.isUniformlyElliptic_one U
  obtain ⟨C, hC, hP⟩ := Model.exists_poincare_zeroTraceSobolev hUd.1 hUd.2.1
  obtain ⟨T, hT, hTw⟩ := Prelim.Shell.exists_solutionZeroTrace_id_gradientCLM hUd aId
  let w (f : HilbertVectorL2 U) : ZeroTraceSobolev U :=
    solutionZeroTrace U hUd (fun _ ↦ 1) aId 0 (hilbertVectorL2ToVectorL2 f)
  have hlin (c : ℝ) (f g : HilbertVectorL2 U) : w (c • f + g) = c • w f + w g := by
    have h := Model.solutionZeroTrace_smul_add hUd aId c 0 0 (hilbertVectorL2ToVectorL2 f)
      (hilbertVectorL2ToVectorL2 g)
    rw [smul_zero, add_zero] at h
    simp only [w, map_add, map_smul]
    exact h
  have h0 : w 0 = 0 := by
    have h := hlin 1 0 0
    rw [one_smul, add_zero, one_smul] at h
    exact left_eq_add.1 h
  let L : HilbertVectorL2 U →ₗ[ℝ] ZeroTraceSobolev U :=
    { toFun := w
      map_add' := fun f g ↦ by simpa only [one_smul] using hlin 1 f g
      map_smul' := fun c f ↦ by simpa only [add_zero, h0, RingHom.id_apply] using hlin c f 0 }
  have hb (f : HilbertVectorL2 U) : ‖L f‖ ≤ (C + 1) * ‖f‖ := by
    have h1 : ‖ZeroTraceSobolev.gradient (w f)‖ ≤ ‖f‖ := by
      rw [← hTw]
      exact (T.le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg _) hT)
    have h2 := hP (w f)
    refine le_of_sq_le_sq ?_ (by positivity)
    change ‖w f‖ ^ 2 ≤ _
    rw [ZeroTraceSobolev.norm_sq_eq]
    have h3 := norm_nonneg (ZeroTraceSobolev.gradient (w f))
    have h4 := pow_le_pow_left₀ (norm_nonneg _) (h2.trans (mul_le_mul_of_nonneg_left h1 hC)) 2
    have h5 := pow_le_pow_left₀ h3 h1 2
    have h6 : 0 ≤ C * ‖f‖ ^ 2 := by positivity
    calc _ ≤ (C * ‖f‖) ^ 2 + ‖f‖ ^ 2 := add_le_add h4 h5
      _ ≤ ((C + 1) * ‖f‖) ^ 2 := by linarith
  refine ⟨L.mkContinuous (C + 1) hb, fun f F hf ψ hψ ↦ ?_⟩
  change w f = _
  set u := w f - ZeroTraceSobolev.ofH10Function ψ with hu
  obtain ⟨φ, hφ, hφ'⟩ := ZeroTraceSobolev.exists_h10Function hU u
  have hinner (a : HilbertVectorL2 U) (G : Vec d → Vec d)
      (ha : a =ᵐ[volume.restrict U] fun x ↦ HilbertVec.ofVec (G x)) :
      ⟪a, φ.toH1Function.gradToHilbertVectorL2⟫_ℝ = ∫ x in U, vecDot (G x) (φ.grad x) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ha, φ.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hφx
    rw [hx, hφx, HilbertVec.inner_def, HilbertVec.toVec_ofVec, hilbertifyVecField,
      HilbertVec.toVec_ofVec]
  have h1 := Prelim.Shell.solutionZeroTrace_id_inner hUd aId f u
  have h2 : ⟪ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function ψ),
      ZeroTraceSobolev.gradient u⟫_ℝ = -⟪f, ZeroTraceSobolev.gradient u⟫_ℝ := by
    rw [ZeroTraceSobolev.gradient_ofH10Function, ← hφ',
      hinner _ _ ψ.toH1Function.coeFn_gradToHilbertVectorL2, hinner f F hf]
    exact hψ φ
  have h3 : ZeroTraceSobolev.gradient u = 0 := by
    have h5 : ZeroTraceSobolev.gradient u = ZeroTraceSobolev.gradient (w f) -
        ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function ψ) := map_sub _ _ _
    refine inner_self_eq_zero (𝕜 := ℝ).1 ?_
    refine (congrArg (⟪·, ZeroTraceSobolev.gradient u⟫_ℝ) h5).trans ?_
    rw [inner_sub_left, h2]
    exact sub_eq_zero.2 h1
  have h4 : ZeroTraceSobolev.toL2 u = 0 := by
    have h := hP u
    rw [h3, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.1 h
  exact sub_eq_zero.1 (ZeroTraceSobolev.ext (h4.trans (map_zero _).symm)
    (h3.trans (map_zero _).symm))

/-- **The oscillation as a norm.** For `l ≤ r` there is a continuous linear map `Φ` on `L²(□_r)` with
values in a Hilbert space with `‖Φ F‖ = M(□_l; ψ)` whenever `ψ ∈ H¹₀(□_r)` solves `-Δψ = ∇·F`. -/
theorem exists_oscillationCLM {l r : ℤ} (hlr : l ≤ r) :
    ∃ Φ : HilbertVectorL2 (cube (0 : Vec d) r) →L[ℝ]
        Lp ℝ 2 ((volume.restrict (cube (0 : Vec d) r)).restrict (cube (0 : Vec d) l)),
      ∀ (f : HilbertVectorL2 (cube (0 : Vec d) r)) (F : Vec d → Vec d),
        f =ᵐ[volume.restrict (cube (0 : Vec d) r)] (fun x ↦ HilbertVec.ofVec (F x)) →
        ∀ ψ : H10Function (cube (0 : Vec d) r),
        (∀ φ : H10Function (cube (0 : Vec d) r),
          ∫ x in cube (0 : Vec d) r, vecDot (ψ.grad x) (φ.grad x) =
            -∫ x in cube (0 : Vec d) r, vecDot (F x) (φ.grad x)) →
        ‖Φ f‖ = cubeOscillation (cube (0 : Vec d) l) l ψ.toFun := by
  have hsub : cube (0 : Vec d) l ⊆ cube 0 r := compare_cube_mono 0 hlr
  set U := cube (0 : Vec d) r
  set Q := cube (0 : Vec d) l
  obtain ⟨W, hW⟩ := exists_solutionCLM (compare_cube_domain (0 : Vec d) r).1 (cube_isDomain 0 r)
  have hres : (volume.restrict U).restrict Q = volume.restrict Q :=
    Measure.restrict_restrict_of_subset hsub
  have hvol : 0 < (volume Q).toReal := (isBox_cube (0 : Vec d) l).volume_toReal_pos
  have hfin : IsFiniteMeasure ((volume.restrict U).restrict Q) := by
    rw [hres]
    exact isFiniteMeasure_restrict.2 (isBox_cube (0 : Vec d) l).isBounded.measure_lt_top.ne
  let one : Lp ℝ 2 ((volume.restrict U).restrict Q) := (memLp_const (1 : ℝ)).toLp _
  let R : ScalarL2 U →L[ℝ] Lp ℝ 2 ((volume.restrict U).restrict Q) :=
    LpToLpRestrictCLM (Vec d) ℝ ℝ (volume.restrict U) 2 Q
  let P : Lp ℝ 2 ((volume.restrict U).restrict Q) →L[ℝ] Lp ℝ 2 ((volume.restrict U).restrict Q) :=
    ContinuousLinearMap.id ℝ _ - (volume Q).toReal⁻¹ • (innerSL ℝ one).smulRight one
  let c : ℝ := (3 : ℝ) ^ (-l) * (Real.sqrt (volume Q).toReal)⁻¹
  refine ⟨c • P ∘L R ∘L ZeroTraceSobolev.toL2 ∘L W, fun f F hf ψ hψ ↦ ?_⟩
  have h1 : (c • P ∘L R ∘L ZeroTraceSobolev.toL2 ∘L W) f = c • P (R ψ.toH1Function.toScalarL2) := by
    have h2 := hW f F hf ψ hψ
    change c • P (R (ZeroTraceSobolev.toL2 (W f))) = _
    rw [h2, ZeroTraceSobolev.toL2_ofH10Function]
  have hR : R ψ.toH1Function.toScalarL2 =ᵐ[(volume.restrict U).restrict Q] ψ.toFun :=
    (LpToLpRestrictCLM_coeFn ℝ Q _).trans
      (ae_restrict_of_ae ψ.toH1Function.coeFn_toScalarL2)
  have hin : ⟪one, R ψ.toH1Function.toScalarL2⟫_ℝ = ∫ x in Q, ψ.toFun x := by
    rw [L2.inner_def, ← hres]
    refine integral_congr_ae ?_
    filter_upwards [hR, (memLp_const (1 : ℝ)).coeFn_toLp] with x hx hx1
    rw [hx, hx1]
    simp
  have hP : P (R ψ.toH1Function.toScalarL2) =ᵐ[(volume.restrict U).restrict Q]
      fun x ↦ ψ.toFun x - volumeAverage Q ψ.toFun := by
    have h2 : P (R ψ.toH1Function.toScalarL2) =
        R ψ.toH1Function.toScalarL2 - volumeAverage Q ψ.toFun • one := by
      simp only [P, sub_apply, ContinuousLinearMap.id_apply,
        smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hin,
        smul_smul, volumeAverage]
    rw [h2]
    filter_upwards [hR, (memLp_const (1 : ℝ)).coeFn_toLp, Lp.coeFn_sub
      (R ψ.toH1Function.toScalarL2) (volumeAverage Q ψ.toFun • one),
      Lp.coeFn_smul (volumeAverage Q ψ.toFun) one] with x hx hx1 hx2 hx3
    rw [hx2, Pi.sub_apply, hx3, Pi.smul_apply, hx, hx1, smul_eq_mul, mul_one]
  have hm : MemLp (fun x ↦ ψ.toFun x - volumeAverage Q ψ.toFun) 2 (volume.restrict Q) := by
    have := hfin
    rw [hres] at this
    exact (ψ.memL2.mono_measure (Measure.restrict_mono hsub le_rfl)).sub (memLp_const _)
  have hn : ‖P (R ψ.toH1Function.toScalarL2)‖ =
      (eLpNorm (fun x ↦ ψ.toFun x - volumeAverage Q ψ.toFun) 2 (volume.restrict Q)).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hP, hres]
  rw [h1, norm_smul, hn,
    toReal_eLpNorm_eq_sqrt_volume_mul_normalizedL2On hvol hm, cubeOscillation, Real.norm_of_nonneg
      (by positivity)]
  simp only [c]
  have := (Real.sqrt_pos.2 hvol).ne'
  field_simp

end QuenchedIntermittency.ShellTiltLaw
