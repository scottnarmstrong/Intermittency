module

public import Homogenization.Sobolev.Foundations.Cutoff.Euclidean
public import Homogenization.Sobolev.Foundations.CoerciveH1
import AnomalousScaling.Prelim.ShellDecay.Near
import AnomalousScaling.Prelim.ShellDet.Reflection
import AnomalousScaling.Prelim.ShellLocal.Bounds
import AnomalousScaling.Prelim.ShellLocal.Interior
import Homogenization.Sobolev.Foundations.CubeDirichletH2.ReflectionDivergenceRhs
import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.LocalScaledDatumEnergy

/-!
# Local harmonic gradient bound for a divergence-form Dirichlet solution

For the adjoint in the one-shell estimate, the datum is only in `L²`.
Reflect the divergence-form equation and apply the interior estimate
where the reflected datum vanishes.
-/

public section

open Homogenization MeasureTheory Set Filter AnomalousScaling.Prelim.ShellLocal
open scoped ENNReal ContDiff

namespace AnomalousScaling.Prelim.ShellDecay

variable {d : ℕ}

theorem mem_shellBall_iff {x y : Vec d} {r : ℝ} (hr : 0 ≤ r) :
    y ∈ euclideanBall x r ↔ euclideanDist y x < r := by
  change euclideanSqDist y x < r ^ 2 ↔ _
  rw [euclideanSqDist_eq_euclideanDist_sq, sq_lt_sq, abs_of_nonneg hr,
    abs_of_nonneg (euclideanDist_nonneg _ _)]

theorem euclideanDist_triangle (x y z : Vec d) :
    euclideanDist x z ≤ euclideanDist x y + euclideanDist y z := by
  simp only [euclideanDist_eq_norm_sub_ofVec]
  have h : x - z = (x - y) + (y - z) := by abel
  change ‖HilbertVec.ofVecL d (x - z)‖ ≤
    ‖HilbertVec.ofVecL d (x - y)‖ + ‖HilbertVec.ofVecL d (y - z)‖
  rw [h, map_add]
  exact norm_add_le _ _

private theorem parent_contains_closedBall {x : Vec d}
    (hx : x ∈ openCubeSet (originCube d 0)) :
    Metric.closedBall x (1 / 2) ⊆ openCubeSet (originCube d (0 + 1)) := by
  intro y hy
  rw [mem_openCubeSet_originCube_iff] at hx ⊢
  rw [mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg (by norm_num)] at hy
  intro i
  have hh := abs_le.1 (hy i)
  have hi := hx i
  rw [Pi.sub_apply] at hh
  norm_num at hi ⊢
  constructor <;> linarith only [hi.1, hi.2, hh.1, hh.2]

/-- On a unit cube, the harmonic gradient bound based on the full energy holds
up to its faces, provided the divergence datum vanishes on the enlarged ball. -/
theorem exists_unitDirichletDivergence_harmonicBound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : H10Function (openCubeSet (originCube d 0))) {η : Vec d → Vec d},
        MemVectorL2 (openCubeSet (originCube d 0)) η →
        (∀ φ : H10Function (openCubeSet (originCube d 0)),
          ∫ x in openCubeSet (originCube d 0), vecDot (u.grad x) (φ.grad x) =
            -(∫ x in openCubeSet (originCube d 0), vecDot (η x) (φ.grad x))) →
        ∀ x ∈ openCubeSet (originCube d 0), ∀ t : ℝ, 0 < t →
          4 * (d : ℝ) * t ≤ 1 / 2 →
          (∀ᵐ y ∂volume.restrict (openCubeSet (originCube d 0) ∩
            euclideanBall x (4 * (d : ℝ) * t)), η y = 0) →
          ∀ᵐ y ∂volume.restrict (openCubeSet (originCube d 0) ∩ euclideanBall x t),
            ‖HilbertVec.ofVec (u.grad y)‖ ≤
              C * t ^ (-(d : ℝ) / 2) * ‖u.toH1Function.gradToHilbertVectorL2‖ := by
  let W := openCubeSet (originCube d 0)
  let P := openCubeSet (originCube d (0 + 1))
  have hWo : IsOpen W := isOpen_openCubeSet _
  obtain ⟨C, hC, hloc⟩ := exists_shellRep_bounds d
  let θ : ℝ := ((3 : ℝ) ^ d) ^ (1 / 2 : ℝ)
  refine ⟨C * θ, by dsimp [θ]; positivity, ?_⟩
  intro u η hη heq x hx t ht htmax hη0
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  set T : ℝ := 4 * (d : ℝ) * t
  have hT : 0 < T := by positivity
  let U := euclideanBall x T
  have hUo : IsOpen U := isOpen_euclideanBall _ _
  have hUP : U ⊆ P := (euclideanBall_subset_metricBall hT).trans
    (Metric.ball_subset_closedBall.trans
      ((Metric.closedBall_subset_closedBall htmax).trans (parent_contains_closedBall hx)))
  obtain ⟨w, -, hwg, hwe⟩ :=
    exists_h1Function_cubeDirichletOddReflectionParent_divergence_rhs_originCube
      (u := u) (sigma0 := 1) hη (fun φ => by simpa only [one_mul] using heq φ)
  let v := w.restrict hUo hUP
  let ηP := cubeDirichletOddReflectionVectorField (originCube d 0) η
  have hz : eLpNorm (fun y => HilbertVec.ofVec (η y)) 2 (volume.restrict (W ∩ U)) = 0 := by
    refine eLpNorm_eq_zero_of_ae_zero ?_
    filter_upwards [hη0] with y hy
    rw [hy]
    rfl
  have hηP : ∀ᵐ y ∂volume.restrict U, ηP y = 0 := by
    have hh := AnomalousScaling.Prelim.ShellDet.eLpNorm_oddReflection_on_ball_le (m := 0) η hx hUP
    change eLpNorm (fun y => HilbertVec.ofVec (ηP y)) 2 (volume.restrict U) ≤ _ at hh
    rw [hz, mul_zero, nonpos_iff_eq_zero, eLpNorm_eq_zero_iff two_ne_zero] at hh
    exact hh.mono fun y hy => (HilbertVec.continuousLinearEquivVec d).symm.injective hy
  have hve : WeakPoissonEquationOn U v 0 := by
    intro φ hφ hc hs
    have htst := hwe φ hφ hc (hs.trans hUP)
    rw [one_mul] at htst
    have hrestrict (F : Vec d → Vec d) :
        (∫ y in U, vecDot (F y) (euclideanGradient φ y)) =
          ∫ y in P, vecDot (F y) (euclideanGradient φ y) := by
      have hz' : ∀ y ∉ U, vecDot (F y) (euclideanGradient φ y) = 0 := fun y hy => by
        rw [euclideanGradient_eq_zero_of_notMem_tsupport (fun h => hy (hs h)),
          vecDot_zero_right]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz',
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := P)
          (fun y hy => hz' y (fun hyU => hy (hUP hyU)))]
    change (∫ y in U, vecDot (w.grad y) (euclideanGradient φ y)) = _
    rw [hrestrict, htst, ← hrestrict ηP]
    have hzero : (∫ y in U, vecDot (ηP y) (euclideanGradient φ y)) = 0 := by
      calc
        _ = ∫ _y in U, (0 : ℝ) :=
          integral_congr_ae (hηP.mono fun y hy => by rw [hy, vecDot_zero_left])
        _ = _ := integral_zero _ _
    simp [hzero]
  have hvnorm : ‖v.gradToHilbertVectorL2‖ ≤ θ * ‖u.toH1Function.gradToHilbertVectorL2‖ := by
    have hh := AnomalousScaling.Prelim.ShellDet.eLpNorm_oddReflection_on_ball_le
      (m := 0) u.grad hx hUP
    change eLpNorm (fun y => HilbertVec.ofVec
      (cubeDirichletOddReflectionVectorField (originCube d 0) u.grad y)) 2
        (volume.restrict U) ≤ _ at hh
    rw [← hwg] at hh
    have hu₂ := memHilbertVectorL2_hilbertifyVecField u.toH1Function.grad_memVectorL2
    have hfinite' := (hu₂.mono_measure
      (Measure.restrict_mono_set volume (inter_subset_left : W ∩ U ⊆ W))).eLpNorm_ne_top
    have hn := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
      hfinite') hh
    change (eLpNorm (hilbertifyVecField v.grad) 2 (volume.restrict U)).toReal ≤ _ at hn
    rw [CubeCalderonZygmund.eLpNorm_hilbertify_grad_two_eq_ofReal_norm_gradToHilbertVectorL2,
      ENNReal.toReal_ofReal (norm_nonneg _)] at hn
    simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat] at hn
    exact hn.trans (mul_le_mul_of_nonneg_left
      (shellGradient_restrict_norm_le u.toH1Function inter_subset_left) (by positivity))
  have hrep := ae_shellRep_eq_grad hUo hve (measurable_const (a := (0 : ℝ)))
    (M := 0) (fun _ => by simp) ht
  filter_upwards [ae_restrict_of_ae hrep,
    ae_restrict_mem (hWo.measurableSet.inter (isOpen_euclideanBall x t).measurableSet)]
    with y hy hyA
  have hdist := (mem_shellBall_iff ht.le).1 hyA.2
  have hsmall : Metric.closedBall y t ⊆ U := by
    intro z hz'
    have hzy : euclideanDist z y ≤ (d : ℝ) * t := by
      rw [euclideanDist_eq_norm_sub_ofVec]
      exact (HilbertVec.norm_ofVec_le_mul_norm _).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hz') (by positivity))
    apply (mem_shellBall_iff hT.le).2
    exact (euclideanDist_triangle z y x).trans_lt (by nlinarith only [hzy, hdist, hd, ht])
  have hbig : euclideanBall y (2 * t) ⊆ U := by
    intro z hz'
    have hzy := (mem_shellBall_iff (by positivity : 0 ≤ 2 * t)).1 hz'
    exact (mem_shellBall_iff hT.le).2
      ((euclideanDist_triangle z y x).trans_lt (by nlinarith only [hzy, hdist, hd, ht]))
  have hbound := (hloc U hUo v 0 0 measurable_const (fun _ => by simp) t ht y hbig).1
  rw [hy hsmall] at hbound
  change ‖HilbertVec.ofVec (w.grad y)‖ ≤ _ at hbound
  rw [hwg, cubeDirichletOddReflectionVectorField_eq_self_of_mem_openCubeSet _ _ hyA.1] at hbound
  have hn := shellGradient_restrict_norm_le v hbig
  simp only [mul_zero, add_zero] at hbound
  calc
    _ ≤ _ := hbound
    _ ≤ C * (t ^ (-(d : ℝ) / 2) * (θ * ‖u.toH1Function.gradToHilbertVectorL2‖)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hn.trans hvnorm)
        (Real.rpow_nonneg ht.le _)) hC.le
    _ = _ := by ring

end AnomalousScaling.Prelim.ShellDecay
