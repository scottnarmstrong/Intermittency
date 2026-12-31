module

public import AnomalousScaling.Ext.Increment.PointValues
import AnomalousScaling.Ext.Increment.Continuity
import AnomalousScaling.Ext.Increment.RigidMotion
import AnomalousScaling.Ext.Increment.Specification
import AnomalousScaling.Fresh.InnerBound.Solution
import AnomalousScaling.LocalStability.Exact.Adjoint
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.Weighted.Basic.Homogeneity
import Algsuperdiff.Section5.Support.ComparatorComparison

/-!
# Boundedness of the increment observations

The maximum principle gives a deterministic bound at each scale, as used in
AZ, Section 14.2 and Proposition 14.18 Step 3.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal Pointwise

namespace AnomalousScaling

variable {d : ℕ}

private theorem increment_trace_bound [NeZero d] {ν : ℝ} (hν : 0 < ν)
    (l : ℤ) (c : Vec d) (ω : ℤ → ShellField d) (i : Fin d)
    (w : H10Function (cube c l))
    (hw : ∀ φ : H10Function (cube c l),
      ∫ x in cube c l, vecDot (matVecMul (coeffField ν l ω x) (Pi.single i 1 + w.toH1Function.grad x))
        (φ.toH1Function.grad x) = 0) :
    ∀ᵐ x ∂volume.restrict (cube c l), |w.toH1Function.toFun x| ≤ (3 : ℝ) ^ l := by
  have hc : cube c l = translateSet c (openCubeSet (originCube d l)) := by
    ext x
    rw [cube, mem_translateSet_iff_sub_mem, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
      neg_add_eq_sub]
  revert hw w
  rw [hc]
  intro w hw
  let V := openCubeSet (originCube d l)
  let v : H10Function V := H10Function.untranslate c w
  have hmp := measurePreserving_addRight_restrict_translateSet c V
  have heq (φ : H10Function V) :
      ∫ x in V, vecDot (matVecMul (coeffField ν l ω (x + c))
        (Pi.single i 1 + v.toH1Function.grad x)) (φ.toH1Function.grad x) = 0 := by
    have ht := hw (H10Function.translate φ c)
    rw [← hmp.integral_comp (measurableEmbedding_addRight c)] at ht
    simpa [v] using ht
  have hmax := frInner_abs_le_ae hν
    (fun x ζ ↦ vecDot_matVecMul_of_add_swap (coeffField_add_swap ν l ω (x + c)) ζ) heq
  have hmax' : ∀ᵐ x ∂volume.restrict V, |w.toH1Function.toFun (x + c)| ≤ (3 : ℝ) ^ l := by
    filter_upwards [hmax] with x hx
    have hs : (∑ j : Fin d, |(Pi.single i (1 : ℝ) : Vec d) j|) = 1 := by
      simp only [Pi.single_apply, apply_ite abs, abs_one, abs_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    simpa only [hs, one_mul, v, H10Function.untranslate_toH1Function, H1Function.untranslate_toFun]
      using hx
  rw [← hmp.map_eq, (measurableEmbedding_addRight c).ae_map_iff]
  exact hmax'

/-- The increment vectors are bounded uniformly in the realization and shift at a fixed scale. -/
theorem incrementVector_norm_le [NeZero d] (hd : 2 ≤ d) {ν : ℝ} (hν : 0 < ν)
    {n l : ℤ} (hl : n + 2 ≤ l) (z z' : Fin d → ℤ)
    (hz : z' - z ∈ cellIndex d n (l - 2)) (ϑ : cube (0 : Vec d) 0)
    {r : ℝ} (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
    {e' : Vec d} (he' : vecNorm e' = 1) (ω : ℤ → ShellField d) :
    vecNorm (incrementVector hν n l hl z z' hz ϑ r hr e' he' ω) ≤
      1 + 2 * Real.sqrt d * (3 : ℝ) ^ l / r := by
  classical
  let c := latticePt n z
  let U := cube c l
  let hU := cube_isDomain c l
  let hUc := LocalStability.isOpenBoundedConvexDomain_cube c l
  let : IsFiniteMeasure (volumeMeasureOn U) := hUc.isBoundedDomain.isFiniteMeasure_restrict_volume
  let a := coeffField ν l ω
  let ha := coeffField_isUniformlyElliptic hν l ω hU.2.1
  let x := latticePt n z' + (3 : ℝ) ^ n • ϑ.1
  have hr₀ : 0 < r := (zpow_pos (by norm_num) _).trans hr.1
  have hx : x ∈ U ∧ x + r • e' ∈ U := increment_endpoints_mem_cube hl hz ϑ hr₀.le hr.2 he'
  let H := incrementVector hν n l hl z z' hz ϑ r hr e' he' ω
  let B := 2 * (3 : ℝ) ^ l / r
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hcoord (i : Fin d) : |(H - e') i| ≤ B := by
    let ξ : Vec d := Pi.single i 1
    obtain ⟨v, hvc, hvi, hva⟩ := exists_cutoffSolution_continuousOn hd hUc hU hν l ω ξ
    obtain ⟨u, ⟨w, hw⟩, hua, -, hu⟩ := Weighted.exists_h1_of_isWeakSolution hUc
      ((eq_solution_iff U hU a ha ξ 0 _).1 rfl)
    have hgrad : u.grad =ᵐ[volume.restrict U] fun t ↦ ξ + w.toH1Function.grad t := by
      let A := H1Function.affineOnIsSobolevRegularDomain hUc.isSobolevRegularDomain ξ
      have huA : u.toFun = (A + w.toH1Function).toFun := by
        funext t
        rw [hw, H1Function.add_toFun]
        exact congrArg (· + w.toH1Function.toFun t)
          (H1Function.affineOnIsSobolevRegularDomain_apply hUc.isSobolevRegularDomain ξ t).symm
      have h := Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq hU.1
        (Filter.EventuallyEq.of_eq huA)
      exact h.mono fun t ht ↦ by
        rw [ht, H1Function.add_grad]
        exact congrArg (· + w.toH1Function.grad t)
          (H1Function.affineOnIsSobolevRegularDomain_grad hUc.isSobolevRegularDomain ξ t)
    have hwbound := increment_trace_bound hν l c ω i w fun φ ↦ by
      calc
        _ = ∫ t in U, vecDot (matVecMul (a t) (u.grad t)) (φ.toH1Function.grad t) := by
          apply integral_congr_ae
          filter_upwards [hgrad] with t ht
          rw [ht]
        _ = 0 := by
          rw [hu φ]
          rw [integral_eq_zero_of_ae ?_, neg_zero]
          filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict U)] with t ht
          rw [ht]
          exact zero_dotProduct _
    have hpoint : ∀ t ∈ U, |v t - t i| ≤ (3 : ℝ) ^ l := by
      apply Algsuperdiff.Section5.Support.le_of_ae_le_of_continuousOn hU.1 _ _ continuousOn_const
      · filter_upwards [hva.trans hua.symm, hwbound] with t ht hb
        rw [ht, congrFun hw t, show vecDot ξ t = t i by simp [ξ, vecDot, Pi.single_apply],
          add_sub_cancel_left]
        exact hb
      · exact (hvc.sub (continuous_apply i).continuousOn).abs
    have hi := incrementVector_eq_continuousEndpoints hν hl z z' hz ϑ hr he' ω i hvc hvi hva
    change incrementVector hν n l hl z z' hz ϑ r hr e' he' ω i =
      (v (x + r • e') - v x) / r at hi
    change |H i - e' i| ≤ B
    change H i = _ at hi
    rw [hi, ← mul_div_cancel_right₀ (e' i) hr₀.ne', ← sub_div]
    rw [abs_div, abs_of_pos hr₀]
    apply div_le_div_of_nonneg_right _ hr₀.le
    have h₀ := hpoint x hx.1
    have h₁ := hpoint (x + r • e') hx.2
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h₁
    rcases abs_le.1 h₀ with ⟨h₀l, h₀u⟩
    rcases abs_le.1 h₁ with ⟨h₁l, h₁u⟩
    exact abs_le.2 ⟨by linarith only [h₀u, h₁l], by linarith only [h₀l, h₁u]⟩
  have hnorm : vecNorm (H - e') ≤ Real.sqrt d * B := by
    rw [← Real.sqrt_sq (vecNorm_nonneg (H - e')), vecNorm_sq_eq_vecNormSq]
    unfold vecNormSq vecDot
    rw [← Real.sqrt_sq hB, ← Real.sqrt_mul (Nat.cast_nonneg d)]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ ∑ _ : Fin d, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        simpa only [pow_two] using (sq_le_sq.mpr ((hcoord i).trans_eq (abs_of_nonneg hB).symm))
      _ = _ := by simp [nsmul_eq_mul]
  change vecNorm H ≤ _
  calc
    vecNorm H = vecNorm (H - e' + e') := by rw [sub_add_cancel]
    _ ≤ vecNorm (H - e') + vecNorm e' := TwoLevel.chain_vecNorm_add_le _ _
    _ ≤ _ := by
      rw [he']
      dsimp only [B] at hnorm
      linarith only [hnorm, show Real.sqrt d * (2 * 3 ^ l / r) =
        2 * Real.sqrt d * 3 ^ l / r by ring]

/-- The increment profile is finite at every admissible scale and shift. -/
theorem incrementCellStructure_lt_top (hd : 2 ≤ d) (M : ABKModel d) (n : ℤ)
    {r : ℝ} (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
    (ϑ : cube (0 : Vec d) 0) {e' : Vec d} (he' : vecNorm e' = 1)
    {p : ℝ} (hp : 2 ≤ p) (l : {l : ℤ // n + 2 ≤ l}) :
    incrementCellStructure M n r hr ϑ e' he' p hp l < ⊤ := by
  classical
  let : NeZero d := neZero_of_model M
  let s := cellIndex d n (l.1 - 2)
  let : Fintype s := (finite_cellIndex d n (l.1 - 2)).fintype
  let B : ℝ := 1 + 2 * Real.sqrt d * (3 : ℝ) ^ l.1 / r
  let H (ω : ℤ → ShellField d) (y : s) :=
    incrementVector M.nu_pos n l.1 l.2 0 y (by simpa only [sub_zero] using y.2)
      ϑ r hr e' he' ω
  have hB (ω : ℤ → ShellField d) (y : s) : vecNorm (H ω y) ^ p ≤ B ^ p :=
    Real.rpow_le_rpow (vecNorm_nonneg _) (incrementVector_norm_le hd M.nu_pos l.2 0 y
      (by simpa only [sub_zero] using y.2) ϑ hr he' ω) (zero_le_two.trans hp)
  have havg (ω : ℤ → ShellField d) :
      cellAvg s (fun y ↦ vecNorm (H ω y) ^ p) ≤ B ^ p := by
    simp only [cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (Real.rpow_nonneg ?_ _) ?_
    · have hpos : 0 < r := (zpow_pos (by norm_num) _).trans hr.1
      dsimp only [B]
      positivity
    · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using
        (Finset.sum_le_sum fun y (_ : y ∈ (Finset.univ : Finset s)) ↦ hB ω y)
  change (∫⁻ ω, ENNReal.ofReal (cellAvg s (fun y ↦ vecNorm (H ω y) ^ p))
    ∂M.P.toMeasure) < ⊤
  refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (havg ω)).trans_lt ?_
  rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.ofReal_lt_top

end AnomalousScaling
