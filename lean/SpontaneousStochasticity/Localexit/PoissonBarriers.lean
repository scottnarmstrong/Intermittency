module

public import SpontaneousStochasticity.Localexit.RadialBarrier
public import SpontaneousStochasticity.Localexit.PoissonComparison
import SpontaneousStochasticity.Trace.Density
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.HighContrast.Coupled.Stampacchia.LevelEnergy
import Algsuperdiff.Section5.Support.ComparatorComparison
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.PenalizedBoundaryComparison
import Homogenization.Sobolev.Foundations.Cutoff.DerivativeBounds

/-! # The slab upper bound and the radial lower bound for the unit Laplacian -/

public section

namespace SpontaneousStochasticity.Localexit

open Homogenization MeasureTheory
open DivergenceFormProcess.Form Algsuperdiff.Section5.Support
open scoped ENNReal

variable {d : ℕ}

private noncomputable def localexitSlab (i : Fin d) (y x : Vec d) : ℝ :=
  1 / 8 - (1 / 2) * (x i - y i) ^ 2

private theorem localexitSlab_smooth (i : Fin d) (y : Vec d) :
    ContDiff ℝ 2 (localexitSlab i y) := by
  unfold localexitSlab
  fun_prop

private theorem localexitSlab_nonneg (i : Fin d) {y x : Vec d} (hx : x ∈ openCube y 1) :
    0 ≤ localexitSlab i y x := by
  have hi := hx i (Set.mem_univ _)
  have he : |x i - y i| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [hi.1], by linarith only [hi.2]⟩
  have hs := (sq_le_sq.mpr (he.trans_eq (abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).symm))
  unfold localexitSlab
  linarith only [hs]

private theorem localexitSlab_div (i : Fin d) (y x : Vec d) :
    vecFieldDiv (fun x j => fderiv ℝ (localexitSlab i y) x (basisVec j)) x = -1 := by
  have hcoord (j : Fin d) :
      (fun x => fderiv ℝ (localexitSlab i y) x (basisVec j)) =
        if j = i then fun x => -(x i - y i) else fun _ => 0 := by
    funext w
    have hc : DifferentiableAt ℝ (fun x : Vec d => (x i - y i) ^ 2) w := by fun_prop
    unfold localexitSlab
    rw [fderiv_const_sub, fderiv_const_mul hc]
    change -((1 / 2) * (fderiv ℝ (fun x : Vec d => (x i - y i) ^ 2) w) (basisVec j)) = _
    rw [fderiv_coord_sub_const_sq_apply_basisVec]
    split_ifs <;> ring
  unfold vecFieldDiv
  simp_rw [hcoord]
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl, fderiv_fun_neg, neg_apply, fderiv_coord_sub_const_apply_basisVec]
    simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem localexit_trace_positivePart {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (v q : H1Function U)
    (hmatch : MemH10 U (fun x => v.toFun x - q.toFun x))
    (hq : MemH10 U (fun x => max (q.toFun x) 0)) :
    MemH10 U (fun x => max (v.toFun x) 0) := by
  have h := memH10_max_sub_matched hU v q hmatch 0
  simp only [sub_zero] at h
  convert memH10_add h hq using 1
  funext x
  exact (sub_add_cancel _ _).symm

/-- The unit-cube solution with load one is at most (1/8) at every interior start. -/
theorem localexit_poisson_one_le {y : Vec d} (hd : 2 ≤ d) (w : H10Function (openCube y 1))
    (h : IsScalarForcedWeakSolution (fun _ => (1 : Mat d)) (openCube y 1)
      (fun _ => 1) w.toH1Function)
    {wRep : Vec d → ℝ} (hC : ContinuousOn wRep (openCube y 1))
    (hrep : wRep =ᵐ[volume.restrict (openCube y 1)] w.toH1Function.toFun) :
    ∀ x ∈ openCube y 1, wRep x ≤ 1 / 8 := by
  let : NeZero d := ⟨by omega⟩
  let Q := openCube y 1
  let i : Fin d := ⟨0, by omega⟩
  have hQ := Trace.trace_openCube_domain y 1
  let s := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hQ
    ((localexitSlab_smooth i y).of_le (by norm_num))
  have hs := localexit_smooth_poisson hQ (localexitSlab_smooth i y)
  simp only [localexitSlab_div, neg_neg] at hs
  have hq : MemH10 Q (fun x => max ((-s).toFun x) 0) := by
    obtain ⟨p, hp, _⟩ := exists_h1_max_sub_const hQ (-s) 0
    simp only [sub_zero] at hp
    rw [← hp]
    refine memH10_of_ae_eq_h10 hQ p 0 (ae_restrict_of_forall_mem hQ.isOpen.measurableSet ?_)
    intro x hx
    rw [hp]
    simp only [H1Function.neg_toFun, show (0 : H10Function Q).toH1Function = 0 from rfl,
      H1Function.zero_toFun, Pi.zero_apply]
    change max (-localexitSlab i y x) 0 = 0
    exact max_eq_right (neg_nonpos.mpr (localexitSlab_nonneg i hx))
  have htrace : MemH10 Q (fun x => (w.toH1Function - s).toFun x - (-s).toFun x) := by
    convert w.memH10 using 1
    funext x
    simp only [H1Function.sub_toFun, H1Function.neg_toFun]
    ring
  have hp := localexit_trace_positivePart hQ _ _ htrace hq
  have hw := localexit_poisson_compare hQ h hs (fun _ _ => le_rfl) (by
    simpa only [H1Function.sub_toFun, Pi.sub_apply] using hp)
  have hw' : ∀ᵐ x ∂volume.restrict Q, wRep x ≤ (1 / 8 : ℝ) := by
    filter_upwards [hw, hrep] with x hx he
    rw [he]
    exact hx.trans (sub_le_self _ (mul_nonneg (by norm_num) (sq_nonneg _)))
  exact le_of_ae_le_of_continuousOn hQ.isOpen hw' hC continuousOn_const

private theorem localexit_shiftedBarrier_subset (y ξ : Vec d) (hξ : euclideanNorm ξ ≤ 1 / 8) :
    euclideanClosedBall (y + ξ) (1 / 3) ⊆ openCube y 1 := by
  refine (euclideanClosedBall_subset_metricClosedBall (by norm_num)).trans ?_
  intro x hx
  have hdist : dist (y + ξ) y ≤ 1 / 8 := by
    rw [dist_eq_norm, add_sub_cancel_left]
    exact (HilbertVec.norm_le_norm_ofVec _).trans ((euclideanNorm_eq_norm_ofVec _).symm ▸ hξ)
  rw [SpontaneousStochasticity.Classical.openCube_eq_supBall y zero_lt_one, Metric.mem_ball]
  exact (dist_triangle x (y + ξ) y).trans_lt
    (lt_of_le_of_lt (add_le_add (Metric.mem_closedBall.mp hx) hdist) (by norm_num))

/-- The radial barrier gives one strictly positive lower bound on the ball of
radius (1/4) about either target center. -/
theorem localexit_poisson_bump_ge (d : ℕ) (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (y ξ : Vec d), euclideanNorm ξ ≤ 1 / 8 →
      ∀ (w : H10Function (openCube y 1)),
        IsScalarForcedWeakSolution (fun _ => (1 : Mat d)) (openCube y 1)
          (goodCubeBump (y + ξ)) w.toH1Function →
        ∀ wRep : Vec d → ℝ, ContinuousOn wRep (openCube y 1) →
          wRep =ᵐ[volume.restrict (openCube y 1)] w.toH1Function.toFun →
          ∀ x ∈ euclideanBall (y + ξ) (1 / 4), 2 * c ≤ wRep x := by
  obtain ⟨B, A, c, hB, hA, hc, h⟩ := localexit_radial_parameters d hd
  refine ⟨c, hc, ?_⟩
  intro y ξ hξ w hw wRep hC hRep x hx
  let : NeZero d := ⟨by omega⟩
  let U := openCube y 1
  let z := y + ξ
  let s := localexitRadialBarrier B A z
  let K := euclideanClosedBall z (1 / 3)
  have hK : IsCompact K := isCompact_euclideanClosedBall _ (by norm_num)
  have hKU : K ⊆ U := localexit_shiftedBarrier_subset y ξ hξ
  have hs : ContDiff ℝ 2 s := (localexitRadialBarrier_contDiff B A z).of_le (by norm_num)
  have hU := Trace.trace_openCube_domain y 1
  let S := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hU (hs.of_le (by norm_num))
  have hSol := localexit_smooth_poisson hU hs
  have hSP : MemH10 U (fun x => max (S.toFun x) 0) := by
    obtain ⟨p, hp, _⟩ := exists_h1_max_sub_const hU S 0
    simp only [sub_zero] at hp
    rw [← hp]
    refine memH10_of_compactSupport hU p hK hKU (fun x hxK => ?_)
    rw [hp]
    change max (s x) 0 = 0
    exact max_eq_right (localexitRadialBarrier_nonpos hB.le hA.le
      (fun hxB => hxK (by simpa only [K, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
        using euclideanBall_subset_euclideanClosedBall_abs _ _ hxB)))
  have hmatch : MemH10 U (fun x => (S - w.toH1Function).toFun x - S.toFun x) := by
    convert memH10_neg w.memH10 using 1
    funext t
    rw [H1Function.sub_toFun]
    ring
  have hp := localexit_trace_positivePart hU _ _ hmatch hSP
  have hcomp := localexit_poisson_compare hU hSol hw (fun t _ => (h z t).1)
    (by simpa only [H1Function.sub_toFun, Pi.sub_apply] using hp)
  have hxK : x ∈ K := by
    change euclideanSqDist x z ≤ (1 / 3 : ℝ) ^ 2
    exact (le_of_lt (show euclideanSqDist x z < (1 / 4 : ℝ) ^ 2 from hx)).trans (by norm_num)
  have hxU : x ∈ U := hKU hxK
  have hae : ∀ᵐ t ∂volume.restrict U, s t ≤ wRep t := by
    filter_upwards [hcomp, hRep] with t ht he
    rw [he]
    exact ht
  have hpt := le_of_ae_le_of_continuousOn hU.isOpen hae hs.continuous.continuousOn hC
  exact (h z x).2 hx |>.trans (hpt x hxU)

end SpontaneousStochasticity.Localexit
