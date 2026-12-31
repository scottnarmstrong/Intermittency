module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import MatrixChaos.Fields.Smooth.GaussianVersion
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import MatrixChaos.Fields.Smooth.SegmentIntegral
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Smooth isonormal fields

Apply the continuous-version theorem to every coordinate derivative. The segment identity
identifies these versions with pathwise derivatives on a single full-measure event.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff Topology

namespace MatrixChaos.Fields.Smooth

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

private noncomputable def coordDerivative (a : Fin d → ℝ) : Space d →L[ℝ] ℝ :=
  ∑ i, (PiLp.proj 2 (fun _ : Fin d => ℝ) i).smulRight (a i)

private theorem coordDerivative_apply (a : Fin d → ℝ) (v : Space d) :
    coordDerivative a v = ∑ i, v i * a i := by
  simp only [coordDerivative, sum_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.proj_apply, smul_eq_mul]

private theorem continuous_coordDerivative : Continuous (coordDerivative (d := d)) := by
  unfold coordDerivative
  exact continuous_finsetSum _ fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ (Space d) ℝ
      (PiLp.proj 2 (fun _ : Fin d => ℝ) i)).continuous.comp (continuous_apply i)

private theorem fderiv_basis_sum (F : Space d → H) (x v : Space d) :
    fderiv ℝ F x v = ∑ i, v i • fderiv ℝ F x (EuclideanSpace.single i 1) := by
  conv_lhs =>
    rw [← (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.sum_repr v, map_sum]
  simp only [EuclideanSpace.basisFun_apply, map_smul,
    OrthonormalBasis.coe_toBasis]
  rfl

omit [IsProbabilityMeasure P] in
private theorem ae_coordDerivative_apply {F : Space d → Lp ℝ 2 P} {G : Fin d → Ω → ℝ} {x : Space d}
    (hG : ∀ i, G i =ᵐ[P] fderiv ℝ F x (EuclideanSpace.single i 1)) (v : Space d) :
    (fun w => coordDerivative (fun i => G i w) v) =ᵐ[P] fderiv ℝ F x v := by
  rw [fderiv_basis_sum]
  refine ((Lp.coeFn_finsetSum _ _).trans ?_).symm
  have he (i : Fin d) : ⇑(v i • fderiv ℝ F x (EuclideanSpace.single i 1)) =ᵐ[P]
      fun w => v i * G i w := (Lp.coeFn_smul _ _).trans ((hG i).symm.mono fun _ h => congrArg (v i * ·) h)
  filter_upwards [ae_all_iff.2 he] with w hw
  rw [coordDerivative_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hw i

private theorem ae_path_segment {F : Space d → Lp ℝ 2 P}
    (hF : ContDiff ℝ 1 F) {Y : Space d → Ω → ℝ} {D : Space d → Ω → Space d →L[ℝ] ℝ}
    (hY : ∀ x, Y x =ᵐ[P] F x)
    (hDm : ∀ v, Measurable (Function.uncurry fun x w => D x w v))
    (hDa : ∀ x v, (fun w => D x w v) =ᵐ[P] fderiv ℝ F x v) (x v : Space d) :
    ∀ᵐ w ∂P, Y (x + v) w - Y x w = ∫ t in (0 : ℝ)..1, D (x + t • v) w v := by
  let f (t : ℝ) := fderiv ℝ F (x + t • v) v
  have hfc : Continuous f :=
    (hF.continuous_fderiv one_ne_zero |>.comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hfm : Integrable f (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (hfc.intervalIntegrable 0 1).1
  have hft : (∫ t in (0 : ℝ)..1, f t) = F (x + v) - F x := by
    have hg (t : ℝ) : HasDerivAt (fun s : ℝ => F (x + s • v)) (f t) t := by
      exact ((hF.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).smul_const v |>.const_add x)).congr_deriv (by simp [f])
    simpa only [zero_smul, one_smul, add_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
        (fun t _ => hg t) (hfc.intervalIntegrable _ _)
  have heq := ae_integral_l2_apply (g := fun t w => D (x + t • v) w v) hfm
    ((hDm v).comp (show Measurable (fun z : ℝ × Ω => (x + z.1 • v, z.2)) by fun_prop))
    (fun t => hDa (x + t • v) v)
  rw [← intervalIntegral.integral_of_le zero_le_one, hft] at heq
  filter_upwards [hY (x + v), hY x, Lp.coeFn_sub (F (x + v)) (F x), heq]
    with w h₁ h₂ h₃ h₄
  rw [intervalIntegral.integral_of_le zero_le_one, h₁, h₂]
  exact h₃.symm.trans h₄

private theorem segment_identity_of_dense
    {Y : Space d → ℝ} {D : Space d → Space d →L[ℝ] ℝ} (hY : Continuous Y) (hD : Continuous D)
    {s : Set (Space d × Space d)} (hs : Dense s)
    (h : ∀ p : s, Y (p.1.1 + p.1.2) - Y p.1.1 =
      ∫ t in (0 : ℝ)..1, D (p.1.1 + t • p.1.2) p.1.2) :
    ∀ x v, Y (x + v) - Y x = ∫ t in (0 : ℝ)..1, D (x + t • v) v := by
  have hleft : Continuous (fun p : Space d × Space d => Y (p.1 + p.2) - Y p.1) :=
    (hY.comp (continuous_fst.add continuous_snd)).sub (hY.comp continuous_fst)
  have hright : Continuous (fun p : Space d × Space d =>
      ∫ t in (0 : ℝ)..1, D (p.1 + t • p.2) p.2) := by
    simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      setIntegral_congr_set Ioc_ae_eq_Icc]
    refine continuous_parametric_integral_of_continuous ?_ isCompact_Icc
    exact (hD.comp (continuous_fst.fst.add (continuous_snd.smul continuous_fst.snd))).clm_apply
      continuous_fst.snd
  intro x v
  exact (Set.EqOn.closure (fun p hp => h ⟨p, hp⟩) hleft hright)
    (hs (x, v))

private noncomputable def profileJet (f : Space d → H) : List (Fin d) → Space d → H
  | [] => f
  | i :: μ => fun x => fderiv ℝ (profileJet f μ) x (EuclideanSpace.single i 1)

private theorem contDiff_profileJet {f : Space d → H} (hf : ContDiff ℝ ∞ f)
    (μ : List (Fin d)) : ContDiff ℝ ∞ (profileJet f μ) := by
  induction μ with
  | nil => exact hf
  | cons i μ ih =>
    exact (ih.contDiff_fderiv_apply (m := ∞) (by simp)).comp
      (contDiff_id.prodMk contDiff_const)


/-- A smooth Hilbert-valued profile has a smooth isonormal version, including at the level
of first derivatives. -/
theorem exists_smooth_isonormal_version {W : H → Ω → ℝ}
    (hW : IsGaussianProcess W P) (hmean : ∀ h, ∫ w, W h w ∂P = 0)
    (hcov : ∀ h k, ∫ w, W h w * W k w ∂P = inner ℝ h k)
    (hlin : ∀ (a : ℝ) h k, W (a • h + k) =ᵐ[P] fun w => a * W h w + W k w)
    {f : EuclideanSpace ℝ (Fin d) → H} (hf : ContDiff ℝ ∞ f) :
    ∃ Y : EuclideanSpace ℝ (Fin d) → Ω → ℝ,
      Measurable (Function.uncurry fun w x => Y x w) ∧
      (∀ w, ContDiff ℝ ∞ fun x => Y x w) ∧ (∀ x, Y x =ᵐ[P] W (f x)) ∧
      ∀ x v, (fun w => fderiv ℝ (fun y => Y y w) x v) =ᵐ[P] W (fderiv ℝ f x v) := by
  classical
  let U := isonormalToL2 hW hcov hlin
  have hU := isonormalToL2_ae_eval hW hcov hlin
  let F (μ : List (Fin d)) := fun x => U (profileJet f μ x)
  have hF (μ : List (Fin d)) : ContDiff ℝ ∞ (F μ) :=
    U.toContinuousLinearMap.contDiff.comp (contDiff_profileJet hf μ)
  have hFd (μ : List (Fin d)) (x v : Space d) :
      fderiv ℝ (F μ) x v = U (fderiv ℝ (profileJet f μ) x v) :=
    congrArg (fun L : Space d →L[ℝ] Lp ℝ 2 P => L v)
      (U.toContinuousLinearMap.hasFDerivAt.comp x
        ((contDiff_profileJet hf μ).differentiable (by simp) x).hasFDerivAt).fderiv
  choose Y hYm hYc hYa using fun μ : List (Fin d) =>
    exists_continuous_isonormal_version hW hmean hcov hlin
      ((contDiff_profileJet hf μ).of_le (show (1 : WithTop ℕ∞) ≤ ∞ from by simp))
  have hYF (μ : List (Fin d)) (x : Space d) : Y μ x =ᵐ[P] F μ x :=
    (hYa μ x).trans (hU _).symm
  let D (μ : List (Fin d)) (x : Space d) (w : Ω) :=
    coordDerivative (fun i => Y (i :: μ) x w)
  have hDc (μ : List (Fin d)) (w : Ω) : Continuous fun x => D μ x w :=
    continuous_coordDerivative.comp (continuous_pi fun i => hYc (i :: μ) w)
  have hDa (μ : List (Fin d)) (x v : Space d) :
      (fun w => D μ x w v) =ᵐ[P] fderiv ℝ (F μ) x v :=
    ae_coordDerivative_apply (fun i => by rw [hFd]; exact hYF (i :: μ) x) v
  have hDm (μ : List (Fin d)) (v : Space d) :
      Measurable (Function.uncurry fun x w => D μ x w v) := by
    simp only [D, coordDerivative_apply]
    exact Finset.measurable_sum _ fun i _ =>
      (measurable_const (a := v i)).mul ((hYm (i :: μ)).comp measurable_swap)
  obtain ⟨s, hs, hsd⟩ := TopologicalSpace.exists_countable_dense (Space d × Space d)
  let : Countable s := hs.to_subtype
  let good : Ω → Prop := fun w => ∀ (μ : List (Fin d)) (p : s),
    Y μ (p.1.1 + p.1.2) w - Y μ p.1.1 w = ∫ t in (0 : ℝ)..1, D μ (p.1.1 + t • p.1.2) w p.1.2
  have hgood : ∀ᵐ w ∂P, good w := by
    simp only [good, ae_all_iff]
    exact fun μ p => ae_path_segment ((hF μ).of_le (by simp)) (hYF μ) (hDm μ) (hDa μ) p.1.1 p.1.2
  let bad := toMeasurable P {w | ¬ good w}
  have hbad : MeasurableSet bad := measurableSet_toMeasurable _ _
  have hab : ∀ᵐ w ∂P, w ∉ bad := by
    have hb0 : P bad = 0 := (measure_toMeasurable _).trans (ae_iff.mp hgood)
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hb0
  have hD (w : Ω) (hw : w ∉ bad) (μ : List (Fin d)) (x : Space d) :
      HasFDerivAt (fun y => Y μ y w) (D μ x w) x := by
    have hw : good w := not_not.mp fun hb => hw (subset_toMeasurable _ _ hb)
    exact hasFDerivAt_of_segment_integral (hDc μ w)
      (segment_identity_of_dense (hYc μ w) (hDc μ w) hsd (hw μ)) x
  have hpath (w : Ω) (hw : w ∉ bad) (n : ℕ) (μ : List (Fin d)) :
      ContDiff ℝ n (fun x => Y μ x w) := by
    induction n generalizing μ with
    | zero => exact contDiff_zero.mpr (hYc μ w)
    | succ n ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      refine ⟨fun x => (hD w hw μ x).differentiableAt, fun h => ?_, ?_⟩
      · norm_cast at h
      · have heq : fderiv ℝ (fun x => Y μ x w) = fun x => D μ x w :=
          funext fun x => (hD w hw μ x).fderiv
        rw [heq]
        unfold D coordDerivative
        exact ContDiff.sum fun i _ =>
          (ContinuousLinearMap.smulRightL ℝ (Space d) ℝ
            (PiLp.proj 2 (fun _ : Fin d => ℝ) i)).contDiff.comp (ih (i :: μ))
  let Z (x : Space d) (w : Ω) := if w ∈ bad then 0 else Y [] x w
  have hZm : Measurable (Function.uncurry fun w x => Z x w) :=
    Measurable.ite (hbad.preimage measurable_fst) measurable_const (hYm [])
  refine ⟨Z, hZm, fun w => ?_, fun x => ?_, fun x v => ?_⟩
  · by_cases hw : w ∈ bad
    · simpa only [Z, ite_eq_left hw] using (contDiff_const (c := (0 : ℝ)) :
        ContDiff ℝ ∞ (fun _ : Space d => (0 : ℝ)))
    · simp only [Z, ite_eq_right hw]
      exact contDiff_infty.mpr fun n => hpath w hw n []
  · filter_upwards [hab, hYa [] x] with w hw he
    simpa only [Z, ite_eq_right hw, profileJet] using he
  · filter_upwards [hab, hDa [] x v, hU (fderiv ℝ f x v)] with w hw he hu
    have hz : (fun y => Z y w) = fun y => Y [] y w := by
      simp only [Z, ite_eq_right hw]
    rw [hz, (hD w hw [] x).fderiv, he, hFd]
    exact hu

end MatrixChaos.Fields.Smooth
