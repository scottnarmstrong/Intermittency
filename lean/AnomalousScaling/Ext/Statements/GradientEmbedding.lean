module

public import AnomalousScaling.Ext.Statements.NegativeBesov
public import Homogenization.Sobolev.H1
import AnomalousScaling.Ext.Statements.TriadicMoment
import Homogenization.Besov.Negative
import Homogenization.Book.Ch01.Theorems.MultiscalePoincare
import Homogenization.Sobolev.Fractional.EuclideanWspLocalization
import Homogenization.Multiscale.ProjectionConvergence
import Homogenization.Sobolev.Foundations.DifferenceQuotient
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# The Sobolev embedding of `H¹` with a negative Besov norm of the gradient

Display (C.14) of ABK26: `‖u - (u)‖_{L^q} ≤ C(d) q [∇u]_{B^{-s}_{p,1}}` on a triadic cube, for
`s ∈ (0, 1]`, `p ∈ [1, d/(1-s))` and `q ∈ [2, q*]`. The constant depends only on `d`, and grows
linearly in `q`, as printed.

ABK26 argues by duality with the Neumann problem and a Calderón-Zygmund estimate with a constant of
linear growth. The proof here uses only the `L²` inequality
`‖u - (u)‖_{L²(R)} ≤ C [∇u]_{B^{-1}_{2,1}(R)}` on all triadic subcubes `R` and the moment bound of
`TriadicMoment`.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg vecNorm_sq_eq_vecNormSq)
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

theorem abs_apply_le_vecNorm (x : Vec d) (i : Fin d) : |x i| ≤ vecNorm x := by
  refine abs_le_of_sq_le_sq ?_ (vecNorm_nonneg x)
  rw [vecNorm_sq_eq_vecNormSq, sq]
  exact Finset.single_le_sum (f := fun j ↦ x j * x j) (fun j _ ↦ mul_self_nonneg _)
    (Finset.mem_univ i)

private theorem cubeAverage_sub_sq_eq (R : TriadicCube d) {v : Vec d → ℝ}
    (hv : MemLp v 2 (normalizedCubeMeasure R)) :
    cubeAverage R (fun x ↦ (v x - cubeAverage R v) ^ 2) = cubeBesovOscillation R 2 v ^ 2 := by
  have : IsProbabilityMeasure (normalizedCubeMeasure R) := ⟨normalizedCubeMeasure_apply_univ R⟩
  rw [cubeBesovOscillation, cubeLpNorm, cubeAverage_eq_integral_normalizedCubeMeasure]
  exact (toReal_eLpNorm_two_sq_eq_integral_sq (hv.sub (memLp_const _))).symm

/-- The `L^q` bound for the means over the subcubes of one scale. -/
private theorem exists_means_fluctuation_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : TriadicCube d) (u : H1Function (openCubeSet Q)) (q : ℝ), 2 ≤ q →
      Summable (fun k ↦ cubeScaleFactor Q / 3 ^ k * cubeMeansNorm Q q u.grad k) → ∀ n,
      descendantsAverage Q n (fun S ↦ |cubeAverage S (cubeFluctuation Q fun x ↦ u x)| ^ q) ^
          (1 / q) ≤
        C * q * ∑' k, cubeScaleFactor Q / 3 ^ k * cubeMeansNorm Q q u.grad k := by
  set K : ℝ := fullVectorPoincareCubeConstant (originCube d 0) * (3 : ℝ) ^ ((d : ℝ) + 1) with hK
  have hK0 : 0 ≤ K :=
    mul_nonneg (fullVectorPoincareCubeConstant_nonneg _) (Real.rpow_nonneg (by norm_num) _)
  refine ⟨√(2 * 3 ^ d) * (K * d) + 1, by positivity, fun Q u q hq hsum n ↦ ?_⟩
  have : IsProbabilityMeasure (normalizedCubeMeasure Q) := ⟨normalizedCubeMeasure_apply_univ Q⟩
  have hu : MemLp (fun x ↦ u x) 2 (normalizedCubeMeasure Q) := u.memL2_normalizedCubeMeasure
  have hv : MemLp (cubeFluctuation Q fun x ↦ u x) 2 (normalizedCubeMeasure Q) :=
    hu.sub (memLp_const _)
  have hv0 : cubeAverage Q (cubeFluctuation Q fun x ↦ u x) = 0 := by
    unfold cubeFluctuation
    rw [cubeAverage_sub_const_of_memLp_two Q hu, sub_self]
  have hL : 0 < cubeScaleFactor Q := zpow_pos (by norm_num) _
  have hw : ∀ k : ℕ, 0 ≤ cubeScaleFactor Q / 3 ^ k := fun k ↦ by positivity
  have hmain := descendantsAverage_cubeAverage_rpow_le hv hv0 (C := K * d) (by positivity)
    (e := fun T ↦ vecNorm (cubeAverageVec T u.grad)) (fun T ↦ vecNorm_nonneg _) hw ?_ hq hsum n
  · refine hmain.trans ?_
    have hN : 0 ≤ ∑' k, cubeScaleFactor Q / 3 ^ k * cubeMeansNorm Q q u.grad k :=
      tsum_nonneg fun k ↦ mul_nonneg (hw k) (cubeMeansNorm_nonneg _ _ _ _)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by linarith)) hN
    linarith
  · intro j R hR B hB
    have hB0 : 0 ≤ B := by simpa using hB 0
    rw [cubeAverage_sub_sq_eq R (memLp_on_descendant_of_memLp hR hv)]
    refine pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ 2
    have h := Book.Ch01.Legacy.h1_descendantLocalFullCircPoincare Q u j j
      (Finset.self_mem_range_succ j) R hR
    have hconst : Book.Ch01.Legacy.fullVectorPoincareConstant Q * (3 : ℝ) ^ ((d : ℝ) + 1) = K := by
      rw [hK, fullVectorPoincareCubeConstant_eq_dimensionConstant (originCube d 0),
        ← fullVectorPoincareCubeConstant_eq_dimensionConstant Q]
    rw [hconst] at h
    refine h.trans ?_
    rw [mul_assoc K]
    refine mul_le_mul_of_nonneg_left ?_ hK0
    refine (Finset.sum_le_sum fun i _ ↦ cubeBesovCircNorm_le_of_forall_partialNorm_le R 1 2 1
      (fun x ↦ u.grad x i) (B := B) ENNReal.one_ne_top fun N ↦ ?_).trans_eq ?_
    · rw [cubeBesovCircPartialNorm, cubeBesovCircPartialSeminorm]
      simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
      refine (Finset.sum_le_sum fun n _ ↦ ?_).trans (hB (N + 1))
      rw [cubeBesovCircDepthSeminorm, cubeBesovCircDepthWeight, cubeBesovCircDepthAverage,
        Real.rpow_one, cubeScaleFactor_eq_div_pow_of_mem_descendantsAtDepth hR, div_div,
        ← pow_add, Real.sqrt_eq_rpow, ENNReal.toReal_ofNat]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ ?_ (by norm_num)) (hw _)
      · exact descendantsAverage_nonneg R n _ fun T _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      · refine descendantsAverage_le_descendantsAverage R n fun T _ ↦ ?_
        rw [Real.rpow_two, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_apply_le_vecNorm (cubeAverageVec T u.grad) i) 2
    · simp

private theorem cubeProjection_aestronglyMeasurable (Q : TriadicCube d) (n : ℕ) (v : Vec d → ℝ)
    (μ : Measure (Vec d)) : AEStronglyMeasurable (cubeProjection Q n v) μ := by
  have : Measurable (cubeProjection Q n v) := by
    unfold cubeProjection
    exact Finset.measurable_fun_sum _ fun R _ ↦
      Measurable.ite (measurableSet_cubeSet R) measurable_const measurable_const
  exact this.aestronglyMeasurable

private theorem eLpNorm_cubeProjection (Q : TriadicCube d) (n : ℕ) (v : Vec d → ℝ) {q : ℝ}
    (hq : 0 < q) :
    eLpNorm (cubeProjection Q n v) (ENNReal.ofReal q) (normalizedCubeMeasure Q) =
      ENNReal.ofReal (descendantsAverage Q n (fun S ↦ |cubeAverage S v| ^ q) ^ (1 / q)) := by
  have hD : (0 : ℝ) < (descendantsAtDepth Q n).card :=
    Nat.cast_pos.2 (Finset.card_pos.2 (descendantsAtDepth_nonempty Q n))
  have h0 : ∀ S : TriadicCube d, 0 ≤ |cubeAverage S v| ^ q := fun S ↦
    Real.rpow_nonneg (abs_nonneg _) _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq) ENNReal.ofReal_ne_top
    (cubeProjection_aestronglyMeasurable Q n v _), ENNReal.toReal_ofReal hq.le,
    ← ENNReal.ofReal_rpow_of_nonneg (descendantsAverage_nonneg Q n _ fun S _ ↦ h0 S)
      (by positivity), ← descendantsENNAverage_lintegral_normalizedCubeMeasure_eq Q n]
  congr 1
  have hS : ∀ S ∈ descendantsAtDepth Q n,
      ∫⁻ x, ‖cubeProjection Q n v x‖ₑ ^ q ∂normalizedCubeMeasure S =
        ENNReal.ofReal (|cubeAverage S v| ^ q) := by
    intro S hS
    have hae : ∀ᵐ x ∂normalizedCubeMeasure S,
        ‖cubeProjection Q n v x‖ₑ ^ q = ENNReal.ofReal (|cubeAverage S v| ^ q) := by
      rw [normalizedCubeMeasure]
      refine Measure.ae_smul_measure ?_ _
      filter_upwards [ae_restrict_mem (measurableSet_cubeSet S)] with x hx
      rw [cubeProjection_eq_cubeAverage_of_mem_descendantsAtDepth v hS hx, Real.enorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
    rw [lintegral_congr_ae hae, lintegral_const, normalizedCubeMeasure_apply_univ, mul_one]
  rw [descendantsENNAverage, descendantsAverage, Finset.sum_congr rfl hS,
    ENNReal.ofReal_mul (inv_nonneg.2 hD.le), ENNReal.ofReal_inv_of_pos hD, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun S _ ↦ h0 S]

/-- The `L^q` norm of the oscillation is bounded through the means over the subcubes. -/
theorem eLpNorm_fluctuation_le_of_means {Q : TriadicCube d} {v : Vec d → ℝ}
    (hv : IntegrableOn v (cubeSet Q)) {q : ℝ} (hq : 0 < q) {B : ℝ≥0∞}
    (h : ∀ n, ENNReal.ofReal (descendantsAverage Q n fun S ↦
      |cubeAverage S v - cubeAverage Q v| ^ q) ≤ B) :
    eLpNorm (cubeFluctuation Q v) (ENNReal.ofReal q) (normalizedCubeMeasure Q) ≤ B ^ (1 / q) := by
  have hc : ∀ S : TriadicCube d, IntegrableOn (fun _ : Vec d ↦ cubeAverage Q v) (cubeSet S) :=
    fun S ↦ integrableOn_const (volume_cubeSet_lt_top S).ne
  have hf : IntegrableOn (cubeFluctuation Q v) (cubeSet Q) := hv.sub (hc Q)
  have hlim : ∀ᵐ x ∂normalizedCubeMeasure Q, Filter.Tendsto
      (fun n ↦ cubeProjection Q n (cubeFluctuation Q v) x) Filter.atTop
      (nhds (cubeFluctuation Q v x)) := by
    rw [normalizedCubeMeasure]
    exact Measure.ae_smul_measure (ae_tendsto_cubeProjection_of_integrableOn Q _ hf) _
  have hm : AEStronglyMeasurable (cubeFluctuation Q v) (normalizedCubeMeasure Q) := by
    rw [normalizedCubeMeasure]
    exact hf.aestronglyMeasurable.smul_measure _
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n ↦ cubeProjection_aestronglyMeasurable Q n _ _) _ hm hlim).trans ?_
  refine Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun n ↦ ?_)
  rw [eLpNorm_cubeProjection Q n _ hq, ← ENNReal.ofReal_rpow_of_nonneg
    (descendantsAverage_nonneg Q n _ fun S _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (by positivity)]
  refine ENNReal.rpow_le_rpow (le_trans (le_of_eq ?_) (h n)) (by positivity)
  unfold descendantsAverage
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun S hS ↦ ?_))
  have hvS := hv.mono_set (cubeSet_subset_of_mem_descendantsAtDepth hS)
  have : cubeAverage S (cubeFluctuation Q v) = cubeAverage S v - cubeAverage Q v := by
    have h1 := cubeAverage_const S (cubeAverage Q v)
    rw [cubeAverage] at h1
    rw [cubeAverage]
    simp only [cubeFluctuation]
    rw [integral_sub hvS (hc S), mul_sub, h1, ← cubeAverage]
  rw [this]

/-- (C.14) for `s = 1` and `p = q`: `‖u - (u)_Q‖_{L^q(Q)} ≤ C(d) q [∇u]_{B^{-1}_{q,1}(Q)}` for all
`q ≥ 2`, on every triadic cube, with the normalized norm. -/
theorem exists_eLpNorm_fluctuation_le_negBesov_one (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : TriadicCube d) (u : H1Function (openCubeSet Q)) (q : ℝ), 2 ≤ q →
      eLpNorm (cubeFluctuation Q fun x ↦ u x) (ENNReal.ofReal q) (normalizedCubeMeasure Q) ≤
        ENNReal.ofReal (C * q) * negBesovESeminorm Q 1 q 1 u.grad := by
  obtain ⟨C, hC, h⟩ := exists_means_fluctuation_le d
  refine ⟨C, hC, fun Q u q hq ↦ ?_⟩
  have hq0 : 0 < q := by linarith
  have hL : 0 < cubeScaleFactor Q := zpow_pos (by norm_num) _
  rw [negBesovESeminorm_one]
  simp only [Real.rpow_one]
  set t : ℕ → ℝ := fun k ↦ cubeScaleFactor Q / 3 ^ k * cubeMeansNorm Q q u.grad k with ht
  have ht0 : ∀ k, 0 ≤ t k := fun k ↦ mul_nonneg (by positivity) (cubeMeansNorm_nonneg _ _ _ _)
  by_cases htop : ∑' k, ENNReal.ofReal (t k) = ∞
  · rw [htop, ENNReal.mul_top (by simpa using mul_pos hC hq0)]
    exact le_top
  have hsum : Summable t := by
    have := ENNReal.summable_toReal htop
    simpa only [ENNReal.toReal_ofReal (ht0 _)] using this
  rw [← ENNReal.ofReal_tsum_of_nonneg ht0 hsum, ← ENNReal.ofReal_mul (by positivity)]
  have : IsProbabilityMeasure (normalizedCubeMeasure Q) := ⟨normalizedCubeMeasure_apply_univ Q⟩
  have hv : MemLp (cubeFluctuation Q fun x ↦ u x) 2 (normalizedCubeMeasure Q) :=
    u.memL2_normalizedCubeMeasure.sub (memLp_const _)
  have hlim : ∀ᵐ x ∂normalizedCubeMeasure Q, Filter.Tendsto
      (fun n ↦ cubeProjection Q n (cubeFluctuation Q fun x ↦ u x) x) Filter.atTop
      (nhds (cubeFluctuation Q (fun x ↦ u x) x)) := by
    rw [normalizedCubeMeasure]
    exact Measure.ae_smul_measure (ae_tendsto_cubeProjection_of_integrableOn Q _
      (integrableOn_of_integrable_normalizedCubeMeasure _ (hv.integrable (by norm_num)))) _
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n ↦ cubeProjection_aestronglyMeasurable Q n _ _) _
    hv.aestronglyMeasurable hlim).trans ?_
  refine Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun n ↦ ?_)
  rw [eLpNorm_cubeProjection Q n _ hq0]
  exact ENNReal.ofReal_le_ofReal (h Q u q hq hsum n)

/-- The condition `q ≤ q* = dp/(d - (1-s)p)` in terms of the reciprocals. -/
theorem mul_inv_sub_inv_le_of_le_conjugate {s p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hps : (1 - s) * p < d) (hqs : q ≤ d * p / (d - (1 - s) * p)) :
    d * (1 / p - 1 / q) ≤ 1 - s := by
  rw [le_div_iff₀ (sub_pos.2 hps)] at hqs
  rw [div_sub_div _ _ hp.ne' hq.ne', ← mul_div_assoc, div_le_iff₀ (mul_pos hp hq)]
  linarith

/-- ABK26, (C.14), in full generality and on every triadic cube `Q`: for `s ≤ 1`, `p ≥ 1` with
`p < d/(1-s)` and `2 ≤ q ≤ q* = dp/(d - (1-s)p)`,
`‖u - (u)_Q‖_{L^q(Q)} ≤ C(d) q 3^{(1-s)m} [∇u]_{B^{-s}_{p,1}(Q)}`, with the normalized norm and
`3^m = cubeScaleFactor Q`. For `Q = □_0` this is the printed display. -/
theorem exists_eLpNorm_fluctuation_le_negBesov (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : TriadicCube d) (s p q : ℝ), s ≤ 1 → 1 ≤ p → (1 - s) * p < d →
      2 ≤ q → q ≤ d * p / (d - (1 - s) * p) → ∀ u : H1Function (openCubeSet Q),
      eLpNorm (cubeFluctuation Q fun x ↦ u x) (ENNReal.ofReal q) (normalizedCubeMeasure Q) ≤
        ENNReal.ofReal (C * q * cubeScaleFactor Q ^ (1 - s)) *
          negBesovESeminorm Q s p 1 u.grad := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_fluctuation_le_negBesov_one d
  refine ⟨C, hC, fun Q s p q hs hp hps hq hqs u ↦ (h Q u q hq).trans ?_⟩
  rw [ENNReal.ofReal_mul (p := C * q) (by positivity), mul_assoc (ENNReal.ofReal (C * q))]
  exact mul_le_mul_right (negBesovESeminorm_one_le hs (by linarith) (by linarith)
    (mul_inv_sub_inv_le_of_le_conjugate (by linarith) (by linarith) hps hqs) Q u.grad) _

end AnomalousScaling
