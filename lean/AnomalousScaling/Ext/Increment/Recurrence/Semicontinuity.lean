module

public import AnomalousScaling.Ext.Increment.Recurrence.WindowObservable
public import AnomalousScaling.Ext.Increment.Recurrence.Observable
public import AnomalousScaling.Frozen.Defs.solutionFun
import AnomalousScaling.Ext.Increment.Continuity
import AnomalousScaling.Ext.Increment.Geometry
import AnomalousScaling.Ext.Increment.Recurrence.UniformHolder
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Model.Solution.Poincare
import AnomalousScaling.Prelim.Measurability.Stability
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Weighted.Basic.Homogeneity
import AnomalousScaling.Weighted.Basic.Pullback
import AnomalousScaling.Weighted.Defs.Continuity

/-!
# The increment observable of solutions

AZ, `sections/14-increments.tex:189-194`. On a function with a continuous representative the
increment observable is the average of the powers of the increments of the representative. Along a
uniformly convergent family of continuous fields with symmetric part `ν Id`, the affine solutions
converge at the interior points, so their increment observables converge. This is the continuity in
the field which Definition 14.1(c) asks of an observable.
-/

public section

open MeasureTheory Filter Homogenization Homogenization.Book.Ch02
open DivergenceFormProcess.Form
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open scoped ENNReal Topology RealInnerProductSpace Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ}

/-- On a function with an integrable continuous representative, the increment observable is the
window average of the powers of the increments of the representative. -/
theorem incrementObservable_eq_windowIncrementMoment {n : ℤ} (ϑ : cube (0 : Vec d) 0) {r : ℝ}
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) {e' : Vec d} (he' : vecNorm e' = 1)
    {p : ℝ} (hp : 0 ≤ p) {V : Root.Window d} (hV : n + 2 ≤ V.scale) {u v : Vec d → ℝ}
    (hvc : ContinuousOn (fun z ↦ v (matVecMul (V.rot : Mat d) (z + V.centre)))
      (cube (0 : Vec d) (V.scale - 1)))
    (hvi : IntegrableOn (fun z ↦ v (matVecMul (V.rot : Mat d) (z + V.centre)))
      (cube (0 : Vec d) (V.scale - 1)))
    (huv : (fun z ↦ u (matVecMul (V.rot : Mat d) (z + V.centre)))
      =ᵐ[volume.restrict (cube (0 : Vec d) (V.scale - 1))]
        fun z ↦ v (matVecMul (V.rot : Mat d) (z + V.centre))) :
    incrementObservable n ϑ r e' p V u =
      ENNReal.ofReal (windowIncrementMoment n ϑ r e' p V v) := by
  have : Finite (cellIndex d n (V.scale - 2)) := (finite_cellIndex d n _).to_subtype
  have := Fintype.ofFinite (cellIndex d n (V.scale - 2))
  have hr0 : 0 < r := (zpow_pos three_pos _).trans hr.1
  have hne : (0 : ℝ) < Nat.card (cellIndex d n (V.scale - 2)) := by
    have : Nonempty (cellIndex d n (V.scale - 2)) := ⟨⟨0, by
      simp only [cellIndex, Set.mem_ofPred_eq, mem_openCubeSet_originCube_iff, Pi.smul_apply,
        Pi.zero_apply, Int.cast_zero, smul_zero]
      exact fun _ ↦ ⟨by simp only [neg_mul, Left.neg_neg_iff]; positivity, by positivity⟩⟩⟩
    exact_mod_cast Nat.card_pos
  simp only [incrementObservable, windowIncrementMoment, cellAvg, finsum_eq_sum_of_fintype]
  rw [ENNReal.ofReal_div_of_pos hne, ENNReal.ofReal_natCast, Nat.card_coe_set_eq,
    ENNReal.ofReal_sum_of_nonneg fun y _ ↦ Real.rpow_nonneg (abs_nonneg _) _]
  refine congrArg (· / _) (Finset.sum_congr rfl fun y _ ↦ ?_)
  have hy := increment_points_mem (ϑ := ϑ) hV hr he' y
  have hlim (x : Vec d) (hx : x ∈ cube (0 : Vec d) (V.scale - 1)) :=
    tendsto_increment_ballAverage (cube_isDomain (0 : Vec d) (V.scale - 1)).1 hvc hvi huv hx
  rw [ballIncrement_eq (hlim _ hy.1) (hlim _ hy.2), ENNReal.ofReal_rpow_of_nonneg
    (div_nonneg (abs_nonneg _) hr0.le) hp, abs_div, abs_of_pos hr0]
  simp only [add_comm V.centre, add_right_comm _ V.centre]

/-- The motion of a window maps the coordinate cube onto the cube of the window. -/
private theorem window_motion_mapsTo (V : Root.Window d) :
    Set.MapsTo (fun z ↦ matVecMul (V.rot : Mat d) (z + V.centre)) (cube (0 : Vec d) V.scale)
      V.carrier := fun z hz ↦ by
  have h := (Weighted.carrier_baseWindow V.scale).symm.trans
    (Weighted.carrier_baseWindow_eq_preimage V)
  rw [h] at hz
  exact hz

/-- The increment observable of a function with an integrable representative which is continuous
in the cube of the window. -/
theorem incrementObservable_eq_of_continuousOn {n : ℤ} (ϑ : cube (0 : Vec d) 0) {r : ℝ}
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) {e' : Vec d} (he' : vecNorm e' = 1)
    {p : ℝ} (hp : 0 ≤ p) {V : Root.Window d} (hV : n + 2 ≤ V.scale) {u v : Vec d → ℝ}
    (hvc : ContinuousOn v V.carrier) (hvi : IntegrableOn v V.carrier)
    (huv : u =ᵐ[volume.restrict V.carrier] v) :
    incrementObservable n ϑ r e' p V u =
      ENNReal.ofReal (windowIncrementMoment n ϑ r e' p V v) := by
  have hm := measurePreserving_cubeMotion V.rot.2 V.centre
    ((Weighted.carrier_baseWindow V.scale).symm.trans (Weighted.carrier_baseWindow_eq_preimage V))
  have hc : Continuous fun z : Vec d ↦ matVecMul (V.rot : Mat d) (z + V.centre) := by
    unfold matVecMul
    fun_prop
  exact incrementObservable_eq_windowIncrementMoment ϑ hr he' hp hV
    (hvc.comp hc.continuousOn fun z hz ↦ window_motion_mapsTo V (cube_zero_sub_one_subset _ hz))
    (IntegrableOn.mono_set (hm.integrable_comp_of_integrable hvi) (cube_zero_sub_one_subset _))
    (ae_restrict_of_ae_restrict_of_subset (cube_zero_sub_one_subset _)
      (hm.quasiMeasurePreserving.ae huv))

/-- The points of the increments of a window, in space, lie in the cube of the window. -/
theorem increment_window_points_mem {n : ℤ} {ϑ : cube (0 : Vec d) 0} {r : ℝ}
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) {e' : Vec d} (he' : vecNorm e' = 1)
    {V : Root.Window d} (hV : n + 2 ≤ V.scale) (y : cellIndex d n (V.scale - 2)) :
    let x := V.centre + (latticePt n y + (3 : ℝ) ^ n • ϑ.1)
    matVecMul (V.rot : Mat d) x ∈ V.carrier ∧
      matVecMul (V.rot : Mat d) (x + r • e') ∈ V.carrier := by
  have hy := increment_points_mem (ϑ := ϑ) hV hr he' y
  have h1 := window_motion_mapsTo V (cube_zero_sub_one_subset _ hy.1)
  have h2 := window_motion_mapsTo V (cube_zero_sub_one_subset _ hy.2)
  simp only [add_comm _ V.centre, ← add_assoc] at h1 h2 ⊢
  exact ⟨h1, h2⟩

section Solutions

variable [NeZero d] {U : Set (Vec d)}

/-- An affine solution for a continuous field with symmetric part `ν Id` on `U`, as a weak
solution for a field with symmetric part `ν Id` everywhere. -/
private theorem exists_weak_affine [IsFiniteMeasure (volume.restrict U)] (hUc : IsOpenBoundedConvexDomain U)
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {ν : ℝ} {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) (hs : ∀ x ∈ U, symmPart (a x) = ν • (1 : Mat d))
    (hc : ContinuousOn a U) (ξ : Vec d) :
    ∃ a' : CoeffField d, Set.EqOn a' a U ∧ (∀ x, symmPart (a' x) = ν • (1 : Mat d)) ∧
      ContinuousOn a' U ∧ ∃ u : H1Function U,
        u.toFun =ᵐ[volume.restrict U] TwoLevel.solutionFun U hU a ha ξ 0 ∧
        ‖u.gradToHilbertVectorL2‖ ≤ ‖(Lp.const 2 (volume.restrict U) (HilbertVec.ofVec ξ) :
          HilbertVectorL2 U)‖ + ‖ZeroTraceSobolev.gradient (solutionZeroTrace U hU a ha ξ 0)‖ ∧
        IsScalarForcedWeakSolution a' U (fun _ ↦ 0) u := by
  classical
  let a' : CoeffField d := fun x ↦ if x ∈ U then a x else ν • (1 : Mat d)
  have hEq : Set.EqOn a' a U := fun x hx ↦ ite_eq_left hx
  obtain ⟨u, -, hu, hg, hweak⟩ := Weighted.exists_h1_of_isWeakSolution hUc
    ((eq_solution_iff U hU a ha ξ 0 _).1 rfl)
  refine ⟨a', hEq, fun x ↦ ?_, hc.congr hEq, u, hu, ?_, MemLp.zero, fun φ ↦ ?_⟩
  · by_cases hx : x ∈ U
    · rw [hEq hx, hs x hx]
    · have h : a' x = ν • (1 : Mat d) := ite_eq_right hx
      rw [h]
      ext i j
      by_cases hij : i = j
      · subst j
        simp [symmPart]
      · simp [symmPart, hij, Ne.symm hij]
  · set w := ZeroTraceSobolev.gradient (solutionZeroTrace U hU a ha ξ 0)
    refine le_trans (le_of_eq (congrArg norm (Lp.ext ?_))) (norm_add_le _ w)
    filter_upwards [u.coeFn_gradToHilbertVectorL2, hg,
      Lp.coeFn_add (Lp.const 2 (volume.restrict U) (HilbertVec.ofVec ξ) : HilbertVectorL2 U) w,
      Lp.coeFn_const (p := 2) (volume.restrict U) (HilbertVec.ofVec ξ),
      coeFn_hilbertVectorL2ToVectorL2 w] with x h1 h2 h3 h4 h5
    rw [h3, Pi.add_apply, h4, h1]
    change HilbertVec.ofVec (u.grad x) = _
    rw [h2, h5]
    rfl
  · rw [show (∫ x in U, (0 : ℝ) * φ.toH1Function.toFun x) = 0 by simp]
    refine (setIntegral_congr_fun hU.1.measurableSet fun x hx ↦ by rw [hEq hx]).trans
      ((hweak φ).trans ?_)
    have hzero : (fun x ↦ vecDot ((0 : VectorL2 U) x) (φ.toH1Function.grad x))
        =ᵐ[volume.restrict U] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict U)] with x hx
      rw [hx]
      exact zero_dotProduct _
    rw [integral_congr_ae hzero, integral_zero, neg_zero]

/-- The affine solutions for a continuous field with symmetric part `ν Id` have integrable
continuous representatives. -/
theorem exists_affineSolution_continuousOn (hd : 2 ≤ d) (hUc : IsOpenBoundedConvexDomain U)
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {ν : ℝ} (hν : 0 < ν) {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) (hs : ∀ x ∈ U, symmPart (a x) = ν • (1 : Mat d))
    (hc : ContinuousOn a U) (ξ : Vec d) :
    ∃ v : Vec d → ℝ, ContinuousOn v U ∧ IntegrableOn v U ∧
      v =ᵐ[volume.restrict U] TwoLevel.solutionFun U hU a ha ξ 0 := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
  obtain ⟨a', -, hs', hc', u, hu, -, hw⟩ := exists_weak_affine hUc hU ha hs hc ξ
  obtain ⟨v, hvc, hva, -⟩ := continuousOn_of_weakSolution_continuousCoeff hd hU.1 hν hs'
    (hc'.sub continuousOn_const) (show MemScalarLInfOn U (fun _ ↦ 0) from MemLp.zero) hw
  exact ⟨v, hvc, (u.memL2.integrable one_le_two).congr hva.symm, hva.trans hu⟩

variable {ι : Type*} {l : Filter ι}

private theorem tendsto_ballAverage_solution
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {ν : ℝ} (hν : 0 < ν)
    {a : ι → CoeffField d} {b : CoeffField d} (ha : ∀ k, IsUniformlyElliptic U (a k))
    (hb : IsUniformlyElliptic U b) (has : ∀ k, ∀ x ∈ U, symmPart (a k x) = ν • (1 : Mat d))
    (hab : TendstoUniformlyOn a b l U) (ξ : Vec d) :
    Tendsto (fun k ↦ ‖ZeroTraceSobolev.gradient (solutionZeroTrace U hU (a k) (ha k) ξ 0)‖) l
        (𝓝 ‖ZeroTraceSobolev.gradient (solutionZeroTrace U hU b hb ξ 0)‖) ∧
      ∀ (x : Vec d) (ρ : ℝ), Metric.ball x ρ ⊆ U →
        Tendsto (fun k ↦ ⨍ y in Metric.ball x ρ, TwoLevel.solutionFun U hU (a k) (ha k) ξ 0 y) l
          (𝓝 (⨍ y in Metric.ball x ρ, TwoLevel.solutionFun U hU b hb ξ 0 y)) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
  have hell : ∀ k, ∀ᵐ x ∂volume.restrict U, ∀ ζ : Vec d,
      ν * vecNormSq ζ ≤ vecDot ζ (matVecMul (a k x) ζ) := fun k ↦ by
    filter_upwards [ae_restrict_mem hU.1.measurableSet] with x hx ζ
    rw [← vecDot_matVecMul_symmPart, has k x hx, smul_matVecMul, vecDot_smul_right]
    refine le_of_eq (congrArg (ν * ·) ?_)
    rw [show matVecMul (1 : Mat d) ζ = ζ from Matrix.one_mulVec ζ]
    rfl
  have hG := tendsto_solutionZeroTrace_gradient hU ha hb hν hell hab ξ 0
  refine ⟨hG.norm, fun x ρ hB ↦ ?_⟩
  obtain ⟨C, -, hC⟩ := Model.exists_poincare_zeroTraceSobolev hU.1 hU.2.1
  have hL : Tendsto (fun k ↦ ZeroTraceSobolev.toL2 (solutionZeroTrace U hU (a k) (ha k) ξ 0)) l
      (𝓝 (ZeroTraceSobolev.toL2 (solutionZeroTrace U hU b hb ξ 0))) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (by simpa only [mul_zero] using
        (tendsto_iff_norm_sub_tendsto_zero.1 hG).const_mul C))
    rw [← map_sub, ← map_sub]
    exact hC _
  have hBm : MeasurableSet (Metric.ball x ρ) := Metric.isOpen_ball.measurableSet
  have hfin : (volume.restrict U) (Metric.ball x ρ) ≠ ⊤ := measure_ne_top _ _
  let P : ScalarL2 U := indicatorConstLp 2 hBm hfin (1 : ℝ)
  have hav (c : CoeffField d) (hc : IsUniformlyElliptic U c) :
      ⨍ y in Metric.ball x ρ, TwoLevel.solutionFun U hU c hc ξ 0 y =
        (⨍ y in Metric.ball x ρ, vecDot ξ y) + (volume.real (Metric.ball x ρ))⁻¹ *
          ⟪P, ZeroTraceSobolev.toL2 (solutionZeroTrace U hU c hc ξ 0)⟫ := by
    have hcv : Continuous fun y : Vec d ↦ vecDot ξ y := by
      unfold vecDot
      fun_prop
    have h1 : IntegrableOn (fun y ↦ vecDot ξ y) (Metric.ball x ρ) :=
      (hcv.continuousOn.integrableOn_compact (isCompact_closedBall x ρ)).mono_set
        Metric.ball_subset_closedBall
    have h2 : IntegrableOn (fun y ↦ ZeroTraceSobolev.toL2 (solutionZeroTrace U hU c hc ξ 0) y)
        (Metric.ball x ρ) :=
      IntegrableOn.mono_set ((Lp.memLp _).integrable one_le_two) hB
    rw [L2.inner_indicatorConstLp_one, Measure.restrict_restrict hBm, Set.inter_eq_left.2 hB]
    simp only [setAverage_eq, smul_eq_mul, TwoLevel.solutionFun]
    rw [integral_add h1 h2, mul_add]
  simp only [hav]
  exact ((tendsto_const_nhds.inner hL).const_mul _).const_add _

/-- Along a uniformly convergent family of continuous fields with symmetric part `ν Id`, the
continuous representatives of the affine solutions converge at every point of the domain. -/
theorem tendsto_affineSolution_apply (hd : 2 ≤ d) (hUc : IsOpenBoundedConvexDomain U)
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {ν : ℝ} (hν : 0 < ν)
    {a : ι → CoeffField d} {b : CoeffField d} (ha : ∀ k, IsUniformlyElliptic U (a k))
    (hb : IsUniformlyElliptic U b) (has : ∀ k, ∀ x ∈ U, symmPart (a k x) = ν • (1 : Mat d))
    (hbs : ∀ x ∈ U, symmPart (b x) = ν • (1 : Mat d)) (hac : ∀ k, ContinuousOn (a k) U)
    (hbc : ContinuousOn b U) (hab : TendstoUniformlyOn a b l U) (ξ : Vec d)
    {v : ι → Vec d → ℝ} {w : Vec d → ℝ} (hvc : ∀ k, ContinuousOn (v k) U)
    (hva : ∀ k, v k =ᵐ[volume.restrict U] TwoLevel.solutionFun U hU (a k) (ha k) ξ 0)
    (hwc : ContinuousOn w U)
    (hwa : w =ᵐ[volume.restrict U] TwoLevel.solutionFun U hU b hb ξ 0) {x : Vec d} (hx : x ∈ U) :
    Tendsto (fun k ↦ v k x) l (𝓝 (w x)) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
  obtain ⟨hN, hav⟩ := tendsto_ballAverage_solution hU hν ha hb has hab ξ
  obtain ⟨s, hs, hsU, η, hη, K, hK, H⟩ := exists_uniform_holder hd hU.1 hν hbc hx
  set c₀ := ‖(Lp.const 2 (volume.restrict U) (HilbertVec.ofVec ξ) : HilbertVectorL2 U)‖
  set N := ‖ZeroTraceSobolev.gradient (solutionZeroTrace U hU b hb ξ 0)‖
  set Q := K * (c₀ + (N + 1))
  have hQ : 0 ≤ Q := by positivity
  have hs2 : 0 < s / 2 := half_pos hs
  have hx0 : x ∈ euclideanBall x (s / 2) := center_mem_euclideanBall x hs2
  have hsub2 : euclideanBall x (s / 2) ⊆ euclideanBall x s :=
    euclideanBall_subset_euclideanBall hs2.le (half_lt_self hs)
  -- the solutions close to the limit have a common Hölder constant
  have hHol (c : CoeffField d) (hc : IsUniformlyElliptic U c)
      (hcs : ∀ y ∈ U, symmPart (c y) = ν • (1 : Mat d)) (hcc : ContinuousOn c U)
      (hcb : ∀ y ∈ U, ‖c y - b y‖ ≤ η)
      (hcN : ‖ZeroTraceSobolev.gradient (solutionZeroTrace U hU c hc ξ 0)‖ ≤ N + 1)
      (f : Vec d → ℝ) (hfc : ContinuousOn f U)
      (hfa : f =ᵐ[volume.restrict U] TwoLevel.solutionFun U hU c hc ξ 0) :
      ∀ y ∈ euclideanBall x (s / 2), |f y - f x| ≤ Q * euclideanNorm (y - x) ^ (1 / 2 : ℝ) := by
    obtain ⟨c', hEq, hs', hc', u, hu, hun, hw⟩ := exists_weak_affine hUc hU hc hcs hcc ξ
    obtain ⟨f', hfc', hfa', hfh⟩ := H c' hs' hc' (fun y hy ↦ by rw [hEq hy]; exact hcb y hy) u hw
    have hE : Set.EqOn f f' (euclideanBall x (s / 2)) := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (isOpen_euclideanBall _ _)
        (hfc.mono (hsub2.trans hsU)) hfc'
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub2.trans hsU) hfa,
        ae_restrict_of_ae_restrict_of_subset (hsub2.trans hsU) hu,
        ae_restrict_of_ae_restrict_of_subset hsub2 hfa'] with y h1 h2 h3
      rw [h1, h3, h2]
    intro y hy
    rw [hE hy, hE hx0]
    refine (hfh y hy x hx0).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hun.trans ?_) hK) (Real.rpow_nonneg (euclideanNorm_nonneg _) _))
    exact add_le_add le_rfl hcN
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  -- a radius on which the oscillations are small
  obtain ⟨ρ, hρ, hρs, hρε⟩ : ∃ ρ > (0 : ℝ), Metric.ball x ρ ⊆ euclideanBall x (s / 2) ∧
      Q * ((d : ℝ) * ρ) ^ (1 / 2 : ℝ) ≤ ε / 4 := by
    have hlim : Tendsto (fun ρ : ℝ ↦ Q * ((d : ℝ) * ρ) ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0) := by
      have h : Continuous fun ρ : ℝ ↦ Q * ((d : ℝ) * ρ) ^ (1 / 2 : ℝ) :=
        continuous_const.mul ((continuous_const.mul continuous_id).rpow_const
          fun _ ↦ Or.inr (by norm_num))
      simpa only [mul_zero, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using h.tendsto 0
    obtain ⟨t, ht, hsubt⟩ := Metric.isOpen_iff.1 (isOpen_euclideanBall x (s / 2)) x hx0
    obtain ⟨ρ, hρ⟩ := (((hlim.eventually (ge_mem_nhds (show (0 : ℝ) < ε / 4 by positivity)))
      |>.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT ht)).exists
    exact ⟨ρ, hρ.2.1, (Metric.ball_subset_ball hρ.2.2.le).trans hsubt, hρ.1⟩
  have hρU : Metric.ball x ρ ⊆ U := hρs.trans (hsub2.trans hsU)
  have hosc (f g : Vec d → ℝ) (hfc : ContinuousOn f U) (hfg : f =ᵐ[volume.restrict U] g)
      (hfh : ∀ y ∈ euclideanBall x (s / 2),
        |f y - f x| ≤ Q * euclideanNorm (y - x) ^ (1 / 2 : ℝ)) :
      |(⨍ y in Metric.ball x ρ, g y) - f x| ≤ ε / 4 := by
    have hfin : volume (Metric.ball x ρ) < ⊤ := Metric.isBounded_ball.measure_lt_top
    have hpos : 0 < volume.real (Metric.ball x ρ) := ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume ⟨x, Metric.mem_ball_self hρ⟩).ne' hfin.ne
    have hbd : ∀ y ∈ Metric.ball x ρ, ‖f y - f x‖ ≤ ε / 4 := fun y hy ↦ by
      refine (hfh y (hρs hy)).trans (le_trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (euclideanNorm_nonneg _) ?_ (by norm_num)) hQ) hρε)
      refine (euclideanNorm_le_dimension_mul_norm _).trans
        (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.1 hy).le
    have : IsFiniteMeasure (volume.restrict (Metric.ball x ρ)) :=
      isFiniteMeasure_restrict.2 hfin.ne
    have hm : AEStronglyMeasurable f (volume.restrict (Metric.ball x ρ)) :=
      (hfc.mono hρU).aestronglyMeasurable Metric.isOpen_ball.measurableSet
    have hi : IntegrableOn (fun y ↦ f y - f x) (Metric.ball x ρ) :=
      Integrable.of_bound (hm.sub aestronglyMeasurable_const) (ε / 4)
        ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono hbd)
    have hfi : IntegrableOn f (Metric.ball x ρ) := by
      refine (hi.add (integrable_const (f x))).congr (ae_of_all _ fun y ↦ ?_)
      exact sub_add_cancel _ _
    rw [← average_congr (ae_restrict_of_ae_restrict_of_subset hρU hfg), setAverage_eq,
      show f x = (volume.real (Metric.ball x ρ))⁻¹ • ∫ _ in Metric.ball x ρ, f x by
        rw [setIntegral_const, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul],
      ← smul_sub, ← integral_sub hfi (integrable_const _), smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.2 hpos), inv_mul_le_iff₀ hpos, ← Real.norm_eq_abs, mul_comm]
    exact norm_setIntegral_le_of_norm_le_const hfin hbd
  have hwosc := hosc w _ hwc hwa (hHol b hb hbs hbc
    (fun y _ ↦ by rw [sub_self, norm_zero]; exact hη.le) (by linarith only) w hwc hwa)
  filter_upwards [Metric.tendsto_nhds.1 (hav x ρ hρU) (ε / 4) (by positivity),
    hN.eventually (ge_mem_nhds (lt_add_one N)),
    Metric.tendstoUniformlyOn_iff.1 hab η hη] with k h1 h2 h3
  have hvosc := hosc (v k) _ (hvc k) (hva k) (hHol (a k) (ha k) (has k) (hac k)
    (fun y hy ↦ by rw [← dist_eq_norm, dist_comm]; exact (h3 y hy).le) h2 (v k) (hvc k) (hva k))
  rw [Real.dist_eq, abs_lt] at h1 ⊢
  rw [abs_le] at hvosc hwosc
  constructor <;> linarith only [h1.1, h1.2, hvosc.1, hvosc.2, hwosc.1, hwosc.2, hε]

end Solutions

/-- The increment observable of the affine solutions is continuous in the field, in the sense of
Definition 14.1(c): for uniform convergence of continuous fields with symmetric part `ν Id`. -/
theorem incrementObservable_affine_lsc [NeZero d] (hd : 2 ≤ d) {n : ℤ} (ϑ : cube (0 : Vec d) 0)
    {r : ℝ} (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) {e' : Vec d}
    (he' : vecNorm e' = 1) {p : ℝ} (hp : 0 ≤ p) {V : Root.Window d} (hV : n + 2 ≤ V.scale)
    {ν : ℝ} (hν : 0 < ν) {a : ℕ → CoeffField d} {b : CoeffField d}
    (ha : ∀ k, IsUniformlyElliptic V.carrier (a k)) (hb : IsUniformlyElliptic V.carrier b)
    (hac : ∀ k, ContinuousOn (a k) (closure V.carrier)) (hbc : ContinuousOn b (closure V.carrier))
    (has : ∀ k, ∀ x ∈ closure V.carrier, symmPart (a k x) = ν • (1 : Mat d))
    (hbs : ∀ x ∈ closure V.carrier, symmPart (b x) = ν • (1 : Mat d))
    (hab : ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ x ∈ closure V.carrier, ∀ i j,
      |a k x i j - b x i j| ≤ ε)
    (ξ : Vec d) {c : ℝ≥0∞}
    (hc : c < incrementObservable n ϑ r e' p V (TwoLevel.solutionFun V.carrier
      (rotCube_isDomain V.rot.2 V.centre V.scale) b hb ξ 0)) :
    ∀ᶠ k in atTop, c < incrementObservable n ϑ r e' p V (TwoLevel.solutionFun V.carrier
      (rotCube_isDomain V.rot.2 V.centre V.scale) (a k) (ha k) ξ 0) := by
  have hU := rotCube_isDomain V.rot.2 V.centre V.scale
  have hUc : IsOpenBoundedConvexDomain V.carrier :=
    isOpenBoundedConvexDomain_rotCube V.rot.2 V.centre V.scale
  have hsub : V.carrier ⊆ closure V.carrier := subset_closure
  choose v hvc hvi hva using fun k ↦ exists_affineSolution_continuousOn hd hUc hU hν (ha k)
    (fun x hx ↦ has k x (hsub hx)) ((hac k).mono hsub) ξ
  obtain ⟨w, hwc, hwi, hwa⟩ := exists_affineSolution_continuousOn hd hUc hU hν hb
    (fun x hx ↦ hbs x (hsub hx)) (hbc.mono hsub) ξ
  have hunif : TendstoUniformlyOn a b atTop V.carrier := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    filter_upwards [hab (ε / 2) (half_pos hε)] with k hk x hx
    rw [dist_comm]
    exact lt_of_le_of_lt ((dist_pi_le_iff (half_pos hε).le).2 fun i ↦
      (dist_pi_le_iff (half_pos hε).le).2 fun j ↦ hk x (hsub hx) i j) (half_lt_self hε)
  have hlim (x : Vec d) (hx : x ∈ V.carrier) : Tendsto (fun k ↦ v k x) atTop (𝓝 (w x)) :=
    tendsto_affineSolution_apply hd hUc hU hν ha hb (fun k y hy ↦ has k y (hsub hy))
      (fun y hy ↦ hbs y (hsub hy)) (fun k ↦ (hac k).mono hsub) (hbc.mono hsub) hunif ξ hvc hva
      hwc hwa hx
  have hT : Tendsto (fun k ↦ incrementObservable n ϑ r e' p V (TwoLevel.solutionFun V.carrier
      hU (a k) (ha k) ξ 0)) atTop (𝓝 (incrementObservable n ϑ r e' p V
        (TwoLevel.solutionFun V.carrier hU b hb ξ 0))) := by
    simp only [fun k ↦ incrementObservable_eq_of_continuousOn ϑ hr he' hp hV (hvc k) (hvi k)
      (hva k).symm, incrementObservable_eq_of_continuousOn ϑ hr he' hp hV hwc hwi hwa.symm]
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have : Finite (cellIndex d n (V.scale - 2)) := (finite_cellIndex d n _).to_subtype
    have := Fintype.ofFinite (cellIndex d n (V.scale - 2))
    simp only [windowIncrementMoment, cellAvg, finsum_eq_sum_of_fintype]
    refine (tendsto_finsetSum _ fun y _ ↦ ?_).div_const _
    have hy := increment_window_points_mem (ϑ := ϑ) hr he' hV y
    exact (((hlim _ hy.2).sub (hlim _ hy.1)).div_const r).abs.rpow_const (Or.inr hp)
  exact hT.eventually (lt_mem_nhds hc)

end AnomalousScaling
