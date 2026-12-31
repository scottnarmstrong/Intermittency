module

public import AnomalousScaling.Ext.Statements.NegativeBesov
public import Homogenization.Sobolev.W1p.Definitions
import AnomalousScaling.Ext.Statements.CrossingTime
import AnomalousScaling.Ext.Statements.GradientEmbedding
import AnomalousScaling.Ext.Statements.WeightExpansion
import Homogenization.Besov.Negative
import Homogenization.Sobolev.Fractional.GagliardoLeBesov
import Homogenization.Sobolev.Foundations.PoincareW1p.ConvexApproxTendsto
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The means of a `W^{1,p}` function over the children of a cube

For `u ∈ W^{1,p}(Q)`, `1 ≤ p < ∞`, the mean of `u` over a child of `Q` differs from the mean over
`Q` by at most `C(d) 3^m ∑_n 3^{-n}` times the mean of `|(∇u)_T|` over the triadic subcubes `T` of
depth `n + 1`. The constant does not depend on `p`.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

private theorem tendsto_cubeAverage_mul {Q S : TriadicCube d} (hS : cubeSet S ⊆ cubeSet Q)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {F : ℕ → Vec d → ℝ} {G Φ : Vec d → ℝ} (hΦ : Measurable Φ)
    (hΦ1 : ∀ x, |Φ x| ≤ 1) (hF : ∀ n, IntegrableOn (F n) (cubeSet Q))
    (hG : IntegrableOn G (cubeSet Q))
    (h : Filter.Tendsto (fun n ↦ eLpNorm (fun x ↦ F n x - G x) p
      (volume.restrict (openCubeSet Q))) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ cubeAverage S fun x ↦ F n x * Φ x) Filter.atTop
      (nhds (cubeAverage S fun x ↦ G x * Φ x)) := by
  rw [← volume_restrict_cubeSet_eq_volume_restrict_openCubeSet] at h
  have hfin : IsFiniteMeasure (volume.restrict (cubeSet Q)) :=
    isFiniteMeasure_restrict.2 (volume_cubeSet_lt_top Q).ne
  have hb : ∀ {f : Vec d → ℝ}, IntegrableOn f (cubeSet Q) →
      IntegrableOn (fun x ↦ f x * Φ x) (cubeSet S) := fun {f} hf ↦
    (hf.mono_set hS).mul_bdd (c := 1) hΦ.aestronglyMeasurable (Filter.Eventually.of_forall hΦ1)
  set c : ℝ≥0∞ := volume.restrict (cubeSet Q) Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)
  have hc : c ≠ ∞ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _)
    rw [ENNReal.toReal_one, div_one, sub_nonneg]
    rcases eq_or_ne p ∞ with rfl | hp'
    · simp
    · have : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
      exact (div_le_one (by linarith)).2 this
  have hle : ∀ n, ∫⁻ x in cubeSet S, ‖F n x * Φ x - G x * Φ x‖ₑ ≤
      eLpNorm (fun x ↦ F n x - G x) p (volume.restrict (cubeSet Q)) * c := by
    intro n
    have hm : AEStronglyMeasurable (fun x ↦ F n x - G x) (volume.restrict (cubeSet Q)) :=
      ((hF n).sub hG).aestronglyMeasurable
    calc ∫⁻ x in cubeSet S, ‖F n x * Φ x - G x * Φ x‖ₑ
        ≤ ∫⁻ x in cubeSet S, ‖F n x - G x‖ₑ := by
          refine lintegral_mono fun x ↦ ?_
          rw [← sub_mul, enorm_mul]
          refine mul_le_of_le_one_right' ?_
          rw [Real.enorm_eq_ofReal_abs]
          simpa using hΦ1 x
      _ ≤ ∫⁻ x in cubeSet Q, ‖F n x - G x‖ₑ := lintegral_mono_set hS
      _ = eLpNorm (fun x ↦ F n x - G x) 1 (volume.restrict (cubeSet Q)) :=
          (eLpNorm_one_eq_lintegral_enorm hm).symm
      _ ≤ _ := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hm
  have hlim : Filter.Tendsto (fun n ↦ ∫⁻ x in cubeSet S, ‖F n x * Φ x - G x * Φ x‖ₑ)
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ bot_le) hle
    simpa using ENNReal.Tendsto.mul_const h (Or.inr hc)
  exact (tendsto_integral_of_L1 _ (hb hG).aestronglyMeasurable
    (Filter.Eventually.of_forall fun n ↦ hb (hF n)) hlim).const_mul _

/-- The difference of the means over two children, for a `W^{1,p}` function. -/
private theorem cubeAverage_sub_cubeAverage_eq_sum {Q R R' : TriadicCube d}
    (hR : R ∈ descendantsAtDepth Q 1) (hR' : R' ∈ descendantsAtDepth Q 1) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (u : W1pFunction (openCubeSet Q) p) {z : Vec d}
    (hz : z = cubeCenter R' - cubeCenter R) :
    cubeAverage R' u - cubeAverage R u =
      3 ^ d * ∑ i, z i * cubeAverage Q fun y ↦ u.grad y i * crossingTime R z y := by
  have hU := isOpenBoundedConvexDomain_openCubeSet Q
  have hfin : IsFiniteMeasure (volume.restrict (openCubeSet Q)) := by
    rw [← volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    exact isFiniteMeasure_restrict.2 (volume_cubeSet_lt_top Q).ne
  have hint : ∀ {f : Vec d → ℝ}, MemLp f p (volume.restrict (openCubeSet Q)) →
      IntegrableOn f (cubeSet Q) := fun {f} hf ↦ by
    rw [IntegrableOn, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    exact hf.integrable hp
  have hQ : 0 < cubeScaleFactor Q := zpow_pos (by norm_num) _
  obtain ⟨r, hr, hball⟩ : ∃ r, 0 < r ∧ Metric.closedBall (cubeCenter Q) r ⊆ openCubeSet Q := by
    refine Metric.nhds_basis_closedBall.mem_iff.1 ((isOpen_openCubeSet Q).mem_nhds fun i ↦ ?_)
    rw [cubeCenter]
    constructor <;> nlinarith
  set v : ℕ → W1pFunction (openCubeSet Q) p := fun n ↦
    W1pFunction.convexApproxSmoothW1p hU hp u (cubeCenter Q) hr n with hv
  have hv0 := W1pFunction.tendsto_convexApproxSmoothW1p_toFun_eLpNorm_sub hU hp hp' u hball hr
  have hv1 := W1pFunction.tendsto_convexApproxSmoothW1p_grad_eLpNorm_sub hU hp hp' u hball hr
  have hsmooth : ∀ n, cubeAverage R' (v n) - cubeAverage R (v n) =
      3 ^ d * ∑ i, z i * cubeAverage Q fun y ↦ (v n).grad y i * crossingTime R z y := by
    intro n
    obtain ⟨f, hf, hvf, hvg⟩ : ∃ f : Vec d → ℝ, ContDiff ℝ 1 f ∧ (v n).toFun = f ∧
        (v n).grad = fun x i ↦ fderiv ℝ f x (basisVec i) :=
      ⟨_, (contDiff_convexApproxSmoothRepresentative hU.isOpen.measurableSet
        (isConvexApproxKernel_unitConvexApproxKernel (d := d)) hp u.memLp hr
        (W1pFunction.unitConvexApproxScale_pos n)).of_le (by simp), rfl, rfl⟩
    have h := cubeAverage_sub_cubeAverage_eq hR hR' hz hf
    rw [hvf, h, hvg]
    congr 1
    have hsum : (fun y ↦ fderiv ℝ f y z * crossingTime R z y) = fun y ↦
        ∑ i, z i * (fderiv ℝ f y (basisVec i) * crossingTime R z y) := by
      funext y
      have hz' : z = ∑ i, z i • basisVec i := by
        funext j
        simp [Finset.sum_apply, basisVec_apply]
      conv_lhs => rw [hz']
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_assoc, ← hz']
    have hterm : ∀ i, IntegrableOn
        (fun y ↦ z i * (fderiv ℝ f y (basisVec i) * crossingTime R z y)) (cubeSet Q) := by
      intro i
      have h1 : IntegrableOn (fun y ↦ fderiv ℝ f y (basisVec i)) (cubeSet Q) := by
        have := hint ((v n).gradMemLp i)
        rwa [hvg] at this
      refine Integrable.const_mul (h1.mul_bdd (c := 1)
        (measurable_crossingTime R z).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ ?_)) _
      rw [Real.norm_of_nonneg (crossingTime_nonneg _ _ _)]
      exact crossingTime_le_one _ _ _
    rw [hsum, cubeAverage, integral_finsetSum _ fun i _ ↦ hterm i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, cubeAverage]
    ring
  have hone : ∀ S ∈ descendantsAtDepth Q 1, Filter.Tendsto (fun n ↦ cubeAverage S (v n))
      Filter.atTop (nhds (cubeAverage S u)) := by
    intro S hS
    simpa only [mul_one] using tendsto_cubeAverage_mul (Φ := fun _ ↦ 1)
      (cubeSet_subset_of_mem_descendantsAtDepth hS) hp measurable_const (by simp)
      (fun n ↦ hint (v n).memLp) (hint u.memLp) hv0
  refine tendsto_nhds_unique ((hone R' hR').sub (hone R hR)) ?_
  simp only [hsmooth]
  refine Filter.Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ ↦ Filter.Tendsto.const_mul _ ?_)
  refine tendsto_cubeAverage_mul le_rfl hp (measurable_crossingTime R z) (fun x ↦ ?_)
    (fun n ↦ hint ((v n).gradMemLp i)) (hint (u.gradMemLp i)) (hv1 i)
  rw [abs_of_nonneg (crossingTime_nonneg _ _ _)]
  exact crossingTime_le_one _ _ _

/-- The mean over a child and the mean over the cube, for `u ∈ W^{1,p}(Q)`. -/
theorem abs_cubeAverage_child_sub_le {Q R : TriadicCube d} (hR : R ∈ descendantsAtDepth Q 1)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (u : W1pFunction (openCubeSet Q) p) :
    ENNReal.ofReal |cubeAverage R u - cubeAverage Q u| ≤
      ENNReal.ofReal (3 ^ d * d * (12 * d + 1) * cubeScaleFactor Q) *
        ∑' n : ℕ, ENNReal.ofReal ((3 ^ n)⁻¹ *
          descendantsAverage Q (n + 1) fun T ↦ vecNorm (cubeAverageVec T u.grad)) := by
  have hQ : 0 < cubeScaleFactor Q := zpow_pos (by norm_num) _
  have hint : ∀ {f : Vec d → ℝ}, MemLp f p (volume.restrict (openCubeSet Q)) →
      IntegrableOn f (cubeSet Q) := fun {f} hf ↦ by
    have : IsFiniteMeasure (volume.restrict (openCubeSet Q)) := by
      rw [← volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
      exact isFiniteMeasure_restrict.2 (volume_cubeSet_lt_top Q).ne
    rw [IntegrableOn, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    exact hf.integrable hp
  set Y := ∑' n : ℕ, ENNReal.ofReal ((3 ^ n)⁻¹ *
    descendantsAverage Q (n + 1) fun T ↦ vecNorm (cubeAverageVec T u.grad)) with hY
  have hpair : ∀ R' ∈ descendantsAtDepth Q 1, ENNReal.ofReal |cubeAverage R u - cubeAverage R' u| ≤
      ENNReal.ofReal (3 ^ d * d * (12 * d + 1) * cubeScaleFactor Q) * Y := by
    intro R' hR'
    set z := cubeCenter R - cubeCenter R' with hz
    have hzle : ∀ i, |z i| ≤ cubeScaleFactor Q := fun i ↦
      (dist_le_pi_dist (cubeCenter R) (cubeCenter R') i).trans
        (Gagliardo.dist_le_cubeScaleFactor_of_mem_cubeSet
          (cubeSet_subset_of_mem_descendantsAtDepth hR (cubeCenter_mem R))
          (cubeSet_subset_of_mem_descendantsAtDepth hR' (cubeCenter_mem R')))
    have hzge : ∀ i, z i = 0 ∨ cubeScaleFactor Q / 3 ≤ |z i| := by
      intro i
      have hzi : z i = ((R.index i - R'.index i : ℤ) : ℝ) * (cubeScaleFactor Q / 3) := by
        rw [hz, Pi.sub_apply, cubeCenter, cubeCenter,
          cubeScaleFactor_eq_div_pow_of_mem_descendantsAtDepth hR,
          cubeScaleFactor_eq_div_pow_of_mem_descendantsAtDepth hR', pow_one]
        push_cast
        ring
      rcases eq_or_ne (R.index i - R'.index i) 0 with h0 | h0
      · left
        rw [hzi, h0, Int.cast_zero, zero_mul]
      · right
        rw [hzi, abs_mul, abs_of_pos (by positivity : 0 < cubeScaleFactor Q / 3), ← Int.cast_abs]
        exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast Int.one_le_abs h0)
    have hA : ∀ i, ENNReal.ofReal |cubeAverage Q fun y ↦ u.grad y i * crossingTime R' z y| ≤
        ENNReal.ofReal (12 * d + 1) * Y := by
      intro i
      have hg := hint (u.gradMemLp i)
      have hΦ : ∀ x, |crossingTime R' z x| ≤ 1 := fun x ↦ by
        rw [abs_of_nonneg (crossingTime_nonneg _ _ _)]
        exact crossingTime_le_one _ _ _
      refine (abs_cubeAverage_mul_le_tsum (K := 12 * d + 1) (by positivity) hg
        (hg.mul_bdd (c := 1) (measurable_crossingTime R' z).aestronglyMeasurable
          (Filter.Eventually.of_forall hΦ))
        (fun x _ ↦ (hΦ x).trans (by linarith [Nat.cast_nonneg (α := ℝ) d]))
        fun n hn T hT x hx y hy ↦ (abs_crossingTime_sub_le hn hR' hT hzge hx hy).trans
          (by gcongr; linarith)).trans ?_
      rw [hY, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun n ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity))
      exact descendantsAverage_le_descendantsAverage Q _ fun T _ ↦
        abs_apply_le_vecNorm (cubeAverageVec T u.grad) i
    rw [cubeAverage_sub_cubeAverage_eq_sum hR' hR hp hp' u hz]
    calc ENNReal.ofReal |3 ^ d * ∑ i, z i *
          cubeAverage Q fun y ↦ u.grad y i * crossingTime R' z y|
        ≤ ENNReal.ofReal (3 ^ d * ∑ i, cubeScaleFactor Q *
            |cubeAverage Q fun y ↦ u.grad y i * crossingTime R' z y|) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 ^ d)]
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ ?_)) (by positivity)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hzle i) (abs_nonneg _)
      _ = ENNReal.ofReal (3 ^ d * cubeScaleFactor Q) *
            ∑ i, ENNReal.ofReal |cubeAverage Q fun y ↦ u.grad y i * crossingTime R' z y| := by
          rw [← Finset.mul_sum, ← mul_assoc, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_sum_of_nonneg fun i _ ↦ abs_nonneg _]
      _ ≤ ENNReal.ofReal (3 ^ d * cubeScaleFactor Q) *
            ∑ _i : Fin d, ENNReal.ofReal (12 * d + 1) * Y := by
          gcongr with i
          exact hA i
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            show (3 : ℝ) ^ d * d * (12 * d + 1) * cubeScaleFactor Q =
              3 ^ d * cubeScaleFactor Q * (d * (12 * d + 1)) by ring,
            ENNReal.ofReal_mul (p := 3 ^ d * cubeScaleFactor Q) (by positivity),
            ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
          ring
  set B := ENNReal.ofReal (3 ^ d * d * (12 * d + 1) * cubeScaleFactor Q) * Y
  rcases eq_or_ne B ∞ with hB | hB
  · rw [hB]
    exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal hB]
  have hu : cubeAverage R u - cubeAverage Q u =
      descendantsAverage Q 1 fun R' ↦ cubeAverage R u - cubeAverage R' u := by
    have hD : ((descendantsAtDepth Q 1).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hR)
    rw [cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn Q 1 _ (hint u.memLp)]
    simp only [descendantsAverage, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]
    rw [inv_mul_cancel_left₀ hD]
  have hD : (0 : ℝ) < (descendantsAtDepth Q 1).card :=
    Nat.cast_pos.2 (Finset.card_pos.2 ⟨R, hR⟩)
  rw [hu]
  simp only [descendantsAverage]
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hD.le), inv_mul_le_iff₀ hD]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ B.toReal
    fun R' hR' ↦ (ENNReal.ofReal_le_iff_le_toReal hB).1 (hpair R' hR')).trans_eq (nsmul_eq_mul _ _))

end AnomalousScaling
