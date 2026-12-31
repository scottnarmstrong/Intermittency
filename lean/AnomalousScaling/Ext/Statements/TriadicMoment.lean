module

public import Homogenization.Besov.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import AnomalousScaling.Ext.Statements.TriadicTree
import Homogenization.Besov.Negative
import Homogenization.Besov.Poincare.Projection
import Homogenization.Deterministic.CoarseCaccioppoli.EnergyBridge.LocalizedEnergyProfile
import Homogenization.Deterministic.ConstantCoefficientDirichletBesov.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities

/-!
# From a multiscale `L²` bound on all subcubes to `L^q`

Suppose that on every descendant `R` of a triadic cube `Q` the oscillation of `v` in `L²(R)` is
bounded by a weighted sum over the scales of the `ℓ²` means of a nonnegative function `e` of the
cubes. Then, for every `q ≥ 2`, the `L^q` norm of the means of `v` is bounded by the same sum with
the `ℓ^q` means, times `C(d) q`. The weight of `TriadicTree` is chosen so that its norm in
`ℓ^{q/2}` is the square of that sum.
-/

public section

open MeasureTheory Homogenization
open scoped BigOperators

namespace AnomalousScaling

variable {d : ℕ}

/-! ### Functions constant on the cubes of one depth -/

/-- The function equal to `c T` on each depth-`k` descendant `T` of `Q`. -/
private noncomputable def stepFn (Q : TriadicCube d) (k : ℕ) (c : TriadicCube d → ℝ) (x : Vec d) :
    ℝ :=
  ∑ T ∈ descendantsAtDepth Q k, (cubeSet T).indicator (fun _ ↦ c T) x

private theorem stepFn_eq {Q T : TriadicCube d} {k : ℕ} (hT : T ∈ descendantsAtDepth Q k)
    (c : TriadicCube d → ℝ) {x : Vec d} (hx : x ∈ cubeSet T) : stepFn Q k c x = c T := by
  rw [stepFn, Finset.sum_eq_single_of_mem T hT, Set.indicator_of_mem hx]
  intro S hS hne
  refine Set.indicator_of_notMem (fun hxS ↦ hne ?_) _
  obtain ⟨U, -, hU⟩ := existsUnique_descendantAtDepth_mem_cubeSet k
    (cubeSet_subset_of_mem_descendantsAtDepth hT hx)
  exact (hU S ⟨hS, hxS⟩).trans (hU T ⟨hT, hx⟩).symm

private theorem integrable_stepFn (Q : TriadicCube d) (k : ℕ) (c : TriadicCube d → ℝ)
    (μ : Measure (Vec d)) [IsFiniteMeasure μ] : Integrable (stepFn Q k c) μ :=
  integrable_finsetSum _ fun T _ ↦ (integrable_const _).indicator (measurableSet_cubeSet T)

private theorem integrableOn_stepFn (Q R : TriadicCube d) (k : ℕ) (c : TriadicCube d → ℝ) :
    IntegrableOn (stepFn Q k c) (cubeSet R) := by
  have : IsFiniteMeasure (volume.restrict (cubeSet R)) := by
    have := normalizedCubeMeasure.instIsFiniteMeasure R
    exact isFiniteMeasure_restrict.2 (volume_cubeSet_lt_top R).ne
  exact integrable_stepFn Q k c _

private theorem cubeAverage_stepFn {Q R : TriadicCube d} {j n : ℕ}
    (hR : R ∈ descendantsAtDepth Q j) (c : TriadicCube d → ℝ) :
    cubeAverage R (stepFn Q (j + n) c) = descendantsAverage R n c := by
  rw [cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn R n _
    (integrableOn_stepFn Q R _ c)]
  unfold descendantsAverage
  refine congrArg _ (Finset.sum_congr rfl fun T hT ↦ ?_)
  rw [cubeAverage_congr_on_cubeSet (v := fun _ ↦ c T)
    fun x hx ↦ stepFn_eq (mem_descendantsAtDepth_add hR hT) c hx, cubeAverage_const]

private theorem cubeAverage_stepFn_nonneg (Q R : TriadicCube d) (k : ℕ) {c : TriadicCube d → ℝ}
    (hc : ∀ T, 0 ≤ c T) : 0 ≤ cubeAverage R (stepFn Q k c) :=
  mul_nonneg (inv_nonneg.2 (cubeVolume_nonneg R)) (integral_nonneg fun x ↦
    Finset.sum_nonneg fun T _ ↦ Set.indicator_nonneg (fun _ _ ↦ hc T) x)

private theorem cubeAverage_stepFn_rpow_le {Q S : TriadicCube d} {n k : ℕ}
    (hS : S ∈ descendantsAtDepth Q n) {c : TriadicCube d → ℝ} (hc : ∀ T, 0 ≤ c T) {r : ℝ}
    (hr : 1 ≤ r) :
    cubeAverage S (stepFn Q k c) ^ r ≤ cubeAverage S (stepFn Q k fun T ↦ c T ^ r) := by
  have : IsProbabilityMeasure (normalizedCubeMeasure S) := ⟨normalizedCubeMeasure_apply_univ S⟩
  have hpow : ∀ x ∈ cubeSet S, stepFn Q k (fun T ↦ c T ^ r) x = stepFn Q k c x ^ r := by
    intro x hx
    obtain ⟨T, ⟨hT, hxT⟩, -⟩ := existsUnique_descendantAtDepth_mem_cubeSet k
      (cubeSet_subset_of_mem_descendantsAtDepth hS hx)
    rw [stepFn_eq hT _ hxT, stepFn_eq hT _ hxT]
  have hae : stepFn Q k (fun T ↦ c T ^ r) =ᵐ[normalizedCubeMeasure S]
      fun x ↦ stepFn Q k c x ^ r := by
    rw [normalizedCubeMeasure]
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem (measurableSet_cubeSet S)] with x hx using hpow x hx
  rw [cubeAverage_eq_integral_normalizedCubeMeasure, cubeAverage_eq_integral_normalizedCubeMeasure,
    integral_congr_ae hae]
  exact (convexOn_rpow hr).map_integral_le
    (Real.continuous_rpow_const (by linarith)).continuousOn isClosed_Ici
    (.of_forall fun x ↦ Finset.sum_nonneg fun T _ ↦ Set.indicator_nonneg (fun _ _ ↦ hc T) x)
    (integrable_stepFn Q k c _) ((integrable_stepFn Q k _ _).congr hae)

/-! ### Summation over the scales -/

private theorem tsum_mul_rpow_le {t y : ℕ → ℝ} {r : ℝ} (hr : 1 ≤ r) (ht : ∀ k, 0 ≤ t k)
    (hy : ∀ k, 0 ≤ y k) (hts : Summable t) (hys : Summable fun k ↦ t k * y k ^ r) :
    (∑' k, t k * y k) ^ r ≤ (∑' k, t k) ^ (r - 1) * ∑' k, t k * y k ^ r := by
  have hr0 : 0 < r := by linarith
  have hθ : 0 ≤ 1 - r⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hr)
  have hN : 0 ≤ ∑' k, t k := tsum_nonneg ht
  have hZ0 : ∀ k, 0 ≤ t k * y k ^ r := fun k ↦ mul_nonneg (ht k) (Real.rpow_nonneg (hy k) _)
  have hZ : 0 ≤ ∑' k, t k * y k ^ r := tsum_nonneg hZ0
  have h : ∑' k, t k * y k ≤ (∑' k, t k) ^ (1 - r⁻¹) * (∑' k, t k * y k ^ r) ^ r⁻¹ := by
    refine Real.tsum_le_of_sum_le (fun k ↦ mul_nonneg (ht k) (hy k)) fun s ↦ ?_
    refine (Real.inner_le_weight_mul_Lp_of_nonneg s hr t y ht hy).trans ?_
    refine mul_le_mul (Real.rpow_le_rpow (Finset.sum_nonneg fun k _ ↦ ht k)
      (hts.sum_le_tsum s fun k _ ↦ ht k) hθ) (Real.rpow_le_rpow (Finset.sum_nonneg fun k _ ↦ hZ0 k)
      (hys.sum_le_tsum s fun k _ ↦ hZ0 k) (inv_nonneg.2 hr0.le))
      (Real.rpow_nonneg (Finset.sum_nonneg fun k _ ↦ hZ0 k) _) (Real.rpow_nonneg hN _)
  have h' := Real.rpow_le_rpow (tsum_nonneg fun k ↦ mul_nonneg (ht k) (hy k)) h hr0.le
  rwa [Real.mul_rpow (Real.rpow_nonneg hN _) (Real.rpow_nonneg hZ _), ← Real.rpow_mul hN,
    ← Real.rpow_mul hZ, sub_mul, one_mul, inv_mul_cancel₀ hr0.ne', Real.rpow_one] at h'

private theorem descendantsAverage_tsum {Q : TriadicCube d} {n : ℕ} {f : ℕ → TriadicCube d → ℝ}
    (hf : ∀ S ∈ descendantsAtDepth Q n, Summable fun k ↦ f k S) :
    (Summable fun k ↦ descendantsAverage Q n (f k)) ∧
      descendantsAverage Q n (fun S ↦ ∑' k, f k S) = ∑' k, descendantsAverage Q n (f k) := by
  unfold descendantsAverage
  refine ⟨(summable_sum hf).mul_left _, ?_⟩
  dsimp only
  rw [tsum_mul_left, Summable.tsum_finsetSum hf]

private theorem le_card_mul_descendantsAverage {Q S : TriadicCube d} {n : ℕ}
    (hS : S ∈ descendantsAtDepth Q n) {F : TriadicCube d → ℝ} (hF : ∀ T, 0 ≤ F T) :
    F S ≤ (descendantsAtDepth Q n).card * descendantsAverage Q n F := by
  have hD : ((descendantsAtDepth Q n).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hS)
  rw [descendantsAverage, mul_inv_cancel_left₀ hD]
  exact Finset.single_le_sum (fun T _ ↦ hF T) hS

private theorem descendantsAverage_nonneg' (Q : TriadicCube d) (n : ℕ) {F : TriadicCube d → ℝ}
    (hF : ∀ T, 0 ≤ F T) : 0 ≤ descendantsAverage Q n F :=
  descendantsAverage_nonneg Q n F fun T _ ↦ hF T

/-- From a local `L²` bound to an `L^q` bound with a constant of linear growth. Let `e T ≥ 0` be
the size of the mean of a field over the cube `T`, and suppose that on every descendant `R` of `Q`
the oscillation of `v` in `L²(R)` is at most `C` times every bound of the partial sums
`∑_n w_{j+n} (⨍_{T ⊆ R} e(T)²)^{1/2}`, with `j` the depth of `R` and `T` of depth `n` in `R`. Then
the means of `v` over the depth-`n` cubes satisfy
`‖(v)_S‖_{ℓ^q} ≤ √(2·3^d) C q ∑_k w_k (⨍_T e(T)^q)^{1/q}`, for every `n` and every `q ≥ 2`. -/
theorem descendantsAverage_cubeAverage_rpow_le {Q : TriadicCube d} {v : Vec d → ℝ}
    (hv : MemLp v 2 (normalizedCubeMeasure Q)) (hv0 : cubeAverage Q v = 0) {C : ℝ} (hC : 0 ≤ C)
    {e : TriadicCube d → ℝ} (he : ∀ T, 0 ≤ e T) {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hosc : ∀ j, ∀ R ∈ descendantsAtDepth Q j, ∀ B : ℝ,
      (∀ M : ℕ, ∑ n ∈ Finset.range M,
        w (j + n) * √(descendantsAverage R n fun T ↦ e T ^ 2) ≤ B) →
      cubeAverage R (fun x ↦ (v x - cubeAverage R v) ^ 2) ≤ (C * B) ^ 2)
    {q : ℝ} (hq : 2 ≤ q)
    (hsum : Summable fun k ↦ w k * descendantsAverage Q k (fun T ↦ e T ^ q) ^ (1 / q)) (n : ℕ) :
    descendantsAverage Q n (fun S ↦ |cubeAverage S v| ^ q) ^ (1 / q) ≤
      √(2 * 3 ^ d) * C * q *
        ∑' k, w k * descendantsAverage Q k (fun T ↦ e T ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hr : 1 ≤ q / 2 := by linarith
  have he2 : ∀ T, 0 ≤ e T ^ 2 := fun T ↦ sq_nonneg _
  have heq : ∀ T, (e T ^ 2) ^ (q / 2) = e T ^ q := fun T ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (he T)]
    congr 1
    push_cast
    ring
  have heq0 : ∀ T, 0 ≤ e T ^ q := fun T ↦ Real.rpow_nonneg (he T) _
  set x : ℕ → ℝ := fun k ↦ descendantsAverage Q k (fun T ↦ e T ^ q) ^ (1 / q) with hx
  have hx0 : ∀ k, 0 ≤ x k := fun k ↦
    Real.rpow_nonneg (descendantsAverage_nonneg' Q k heq0) _
  have hxq : ∀ k, x k ^ q = descendantsAverage Q k fun T ↦ e T ^ q := fun k ↦ by
    rw [hx, ← Real.rpow_mul (descendantsAverage_nonneg' Q k heq0), one_div,
      inv_mul_cancel₀ hq0.ne', Real.rpow_one]
  set N := ∑' k, w k * x k with hN
  have hwx : ∀ k, 0 ≤ w k * x k := fun k ↦ mul_nonneg (hw k) (hx0 k)
  have hN0 : 0 ≤ N := tsum_nonneg hwx
  set A : ℕ → TriadicCube d → ℝ := fun k S ↦ cubeAverage S (stepFn Q k fun T ↦ e T ^ 2) with hA
  have hA0 : ∀ k S, 0 ≤ A k S := fun k S ↦ cubeAverage_stepFn_nonneg Q S k he2
  have hself : Q ∈ descendantsAtDepth Q 0 := by simp [descendantsAtDepth]
  -- the moments of `A k`
  have hAq : ∀ k m, descendantsAverage Q m (fun S ↦ A k S ^ (q / 2)) ≤ x k ^ q := by
    intro k m
    refine (descendantsAverage_le_descendantsAverage Q m fun S hS ↦
      cubeAverage_stepFn_rpow_le hS he2 hr).trans (le_of_eq ?_)
    rw [← cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn Q m _
      (integrableOn_stepFn Q Q _ _), hxq]
    have := cubeAverage_stepFn (n := k) hself fun T ↦ (e T ^ 2) ^ (q / 2)
    rw [zero_add] at this
    rw [this]
    simp only [heq]
  have hAx : ∀ k m, ∀ S ∈ descendantsAtDepth Q m,
      (x k)⁻¹ ^ 2 * A k S ≤ ((descendantsAtDepth Q m).card : ℝ) ^ (2 / q) := by
    intro k m S hS
    have hcard : (0 : ℝ) ≤ (descendantsAtDepth Q m).card := Nat.cast_nonneg _
    have h := (le_card_mul_descendantsAverage hS fun T ↦ Real.rpow_nonneg (hA0 k T) (q / 2)).trans
      (mul_le_mul_of_nonneg_left (hAq k m) hcard)
    have h' := Real.rpow_le_rpow (Real.rpow_nonneg (hA0 k S) _) h (show 0 ≤ 2 / q by positivity)
    rw [← Real.rpow_mul (hA0 k S), div_mul_div_cancel₀ two_ne_zero, div_self hq0.ne',
      Real.rpow_one, Real.mul_rpow hcard (Real.rpow_nonneg (hx0 k) _), ← Real.rpow_mul (hx0 k),
      mul_div_cancel₀ _ hq0.ne', Real.rpow_two] at h'
    rcases (hx0 k).eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using Real.rpow_nonneg hcard _
    · rw [inv_pow, inv_mul_le_iff₀ (by positivity), mul_comm]
      exact h'
  set y : ℕ → TriadicCube d → ℝ := fun k S ↦ (x k)⁻¹ ^ 2 * A k S with hy
  have hy0 : ∀ k S, 0 ≤ y k S := fun k S ↦ mul_nonneg (sq_nonneg _) (hA0 k S)
  have hys : ∀ m, ∀ S ∈ descendantsAtDepth Q m, Summable fun k ↦ w k * x k * y k S := by
    intro m S hS
    exact Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hwx k) (hy0 k S))
      (fun k ↦ mul_le_mul_of_nonneg_left (hAx k m S hS) (hwx k)) (hsum.mul_right _)
  set W : TriadicCube d → ℝ := fun S ↦ C ^ 2 * N * ∑' k, w k * x k * y k S with hW
  have hW0 : ∀ S, 0 ≤ W S := fun S ↦ mul_nonneg (mul_nonneg (sq_nonneg _) hN0)
    (tsum_nonneg fun k ↦ mul_nonneg (hwx k) (hy0 k S))
  -- the means of `y k` over subcubes
  have hyavg : ∀ j m k, ∀ R ∈ descendantsAtDepth Q j,
      descendantsAverage R m (y k) = y k R := by
    intro j m k R _
    rw [hy, descendantsAverage_mul_left]
    dsimp only
    rw [hA, ← cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn R m _
      (integrableOn_stepFn Q R _ _)]
  have hWavg : ∀ j m, ∀ R ∈ descendantsAtDepth Q j,
      descendantsAverage R m W = C ^ 2 * N * ∑' k, w k * x k * y k R := by
    intro j m R hR
    rw [hW, descendantsAverage_mul_left, (descendantsAverage_tsum fun S hS ↦
      hys (j + m) S (mem_descendantsAtDepth_add hR hS)).2]
    refine congrArg _ (tsum_congr fun k ↦ ?_)
    rw [descendantsAverage_mul_left, hyavg j m k R hR]
  have hterm : ∀ j m, ∀ R ∈ descendantsAtDepth Q j,
      w (j + m) * √(descendantsAverage R m fun T ↦ e T ^ 2) =
        √(w (j + m) * x (j + m)) * √(w (j + m) * x (j + m) * y (j + m) R) := by
    intro j m R hR
    rw [← cubeAverage_stepFn hR fun T ↦ e T ^ 2, ← Real.sqrt_mul (hwx _)]
    change w (j + m) * √(A (j + m) R) = _
    rcases (hx0 (j + m)).eq_or_lt with h0 | h0
    · have h := (le_card_mul_descendantsAverage hR fun T ↦
        Real.rpow_nonneg (hA0 (j + m) T) (q / 2)).trans
        (mul_le_mul_of_nonneg_left (hAq (j + m) j) (Nat.cast_nonneg _))
      rw [← h0, Real.zero_rpow hq0.ne', mul_zero] at h
      have hz : A (j + m) R = 0 :=
        (Real.rpow_eq_zero (hA0 _ _) (by linarith)).1
          (le_antisymm h (Real.rpow_nonneg (hA0 _ _) _))
      rw [hz, ← h0]
      simp
    · have : w (j + m) * x (j + m) * (w (j + m) * x (j + m) * y (j + m) R) =
          w (j + m) ^ 2 * A (j + m) R := by
        simp only [hy]
        field_simp
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hw _)]
  -- the oscillation of the means of `v`
  have hmain := descendantsAverage_rpow_le (n := n) (Q := Q) (F := fun S ↦ cubeAverage S v)
    (W := W) hW0 (fun j m hjm R hR ↦ ?_) ?_ hq
  · -- the final computation
    have hmom : descendantsAverage Q n (fun S ↦ W S ^ (q / 2)) ≤ (C * N) ^ q := by
      have hr1 : 0 < q / 2 := by linarith
      have hCN : 0 ≤ C ^ 2 * N := mul_nonneg (sq_nonneg _) hN0
      have hyr : ∀ S ∈ descendantsAtDepth Q n,
          Summable fun k ↦ w k * x k * y k S ^ (q / 2) := by
        intro S hS
        exact Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (hwx k) (Real.rpow_nonneg (hy0 k S) _))
          (fun k ↦ mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (hy0 k S) (hAx k n S hS) hr1.le) (hwx k)) (hsum.mul_right _)
      have hpt : ∀ S ∈ descendantsAtDepth Q n, W S ^ (q / 2) ≤
          (C ^ 2 * N) ^ (q / 2) * N ^ (q / 2 - 1) * ∑' k, w k * x k * y k S ^ (q / 2) := by
        intro S hS
        rw [hW, Real.mul_rpow hCN (tsum_nonneg fun k ↦ mul_nonneg (hwx k) (hy0 k S)), mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (tsum_mul_rpow_le hr hwx (fun k ↦ hy0 k S) hsum (hyr S hS)) (Real.rpow_nonneg hCN _)
      have hmean : ∀ k, descendantsAverage Q n (fun S ↦ y k S ^ (q / 2)) ≤ 1 := by
        intro k
        have h1 : ∀ S, y k S ^ (q / 2) = (x k)⁻¹ ^ q * A k S ^ (q / 2) := by
          intro S
          rw [hy, Real.mul_rpow (sq_nonneg _) (hA0 k S), ← Real.rpow_natCast,
            ← Real.rpow_mul (inv_nonneg.2 (hx0 k))]
          congr 2
          push_cast
          ring
        simp only [h1]
        rw [descendantsAverage_mul_left]
        refine (mul_le_mul_of_nonneg_left (hAq k n)
          (Real.rpow_nonneg (inv_nonneg.2 (hx0 k)) _)).trans ?_
        rw [← Real.mul_rpow (inv_nonneg.2 (hx0 k)) (hx0 k)]
        exact Real.rpow_le_one (mul_nonneg (inv_nonneg.2 (hx0 k)) (hx0 k))
          (inv_mul_le_one) hq0.le
      refine (descendantsAverage_le_descendantsAverage Q n hpt).trans ?_
      obtain ⟨hs1, hs2⟩ := descendantsAverage_tsum hyr
      rw [descendantsAverage_mul_left, hs2]
      have hle : ∑' k, descendantsAverage Q n (fun S ↦ w k * x k * y k S ^ (q / 2)) ≤ N := by
        refine hs1.tsum_le_tsum (fun k ↦ ?_) hsum
        rw [descendantsAverage_mul_left]
        exact mul_le_of_le_one_right (hwx k) (hmean k)
      refine (mul_le_mul_of_nonneg_left hle (mul_nonneg (Real.rpow_nonneg hCN _)
        (Real.rpow_nonneg hN0 _))).trans (le_of_eq ?_)
      have e1 : N ^ (q / 2 - 1) * N = N ^ (q / 2) := by
        rcases hN0.eq_or_lt with h0 | h0
        · rw [← h0, mul_zero, Real.zero_rpow hr1.ne']
        · rw [← Real.rpow_add_one h0.ne', sub_add_cancel]
      rw [mul_assoc, e1, ← Real.mul_rpow hCN hN0,
        show C ^ 2 * N * N = (C * N) ^ (2 : ℝ) by rw [Real.rpow_two]; ring,
        ← Real.rpow_mul (mul_nonneg hC hN0), mul_div_cancel₀ _ two_ne_zero]
    have hL0 : 0 ≤ descendantsAverage Q n fun S ↦ |cubeAverage S v| ^ q :=
      descendantsAverage_nonneg' Q n fun S ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hCNq : 0 ≤ C * N := mul_nonneg hC hN0
    have hR : descendantsAverage Q n (fun S ↦ W S ^ (q / 2)) ^ (2 / q) ≤ (C * N) ^ 2 := by
      refine (Real.rpow_le_rpow (descendantsAverage_nonneg' Q n fun S ↦
        Real.rpow_nonneg (hW0 S) _) hmom (by positivity)).trans (le_of_eq ?_)
      rw [← Real.rpow_mul hCNq, mul_div_cancel₀ _ hq0.ne', Real.rpow_two]
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (descendantsAverage Q n (fun S ↦ |cubeAverage S v| ^ q) ^ (1 / q)) ^ 2
        = descendantsAverage Q n (fun S ↦ |cubeAverage S v| ^ q) ^ (2 / q) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]
          congr 1
          push_cast
          ring
      _ ≤ 2 * 3 ^ d * q ^ 2 * (C * N) ^ 2 :=
          hmain.trans (mul_le_mul_of_nonneg_left hR (by positivity))
      _ = (√(2 * 3 ^ d) * C * q * N) ^ 2 := by
          rw [show √(2 * 3 ^ d) * C * q * N = √(2 * 3 ^ d) * (C * q * N) by ring,
            mul_pow √(2 * 3 ^ d), Real.sq_sqrt (by positivity)]
          ring
  · -- the mean square oscillation on one cube
    have hvR : MemLp v 2 (normalizedCubeMeasure R) := memLp_on_descendant_of_memLp hR hv
    set c := cubeAverage R v with hc
    have hvc : MemLp (fun z ↦ v z - c) 2 (normalizedCubeMeasure R) := hvR.sub (memLp_const c)
    have hFR : descendantsAverage R m (fun S ↦ cubeAverage S v) = c :=
      (cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn R m v
        (integrableOn_of_integrable_normalizedCubeMeasure _ (hvR.integrable (by norm_num)))).symm
    have hZ : 0 ≤ ∑' k, w k * x k * y k R := tsum_nonneg fun k ↦ mul_nonneg (hwx k) (hy0 k R)
    have h1 : descendantsAverage R m (fun S ↦ (cubeAverage S v - c) ^ 2) ≤
        cubeAverage R fun z ↦ (v z - c) ^ 2 := by
      rw [cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn R m _
        (integrableOn_of_integrable_normalizedCubeMeasure _ hvc.integrable_sq)]
      refine descendantsAverage_le_descendantsAverage R m fun S hS ↦ ?_
      rw [← cubeAverage_sub_const_of_memLp_two S (memLp_on_descendant_of_memLp hS hvR) c]
      exact sq_cubeAverage_le_cubeAverage_sq_of_memLp S _ (memLp_on_descendant_of_memLp hS hvc)
    rw [hFR, hWavg j m R hR]
    refine h1.trans ((hosc j R hR (√N * √(∑' k, w k * x k * y k R)) fun M ↦ ?_).trans
      (le_of_eq ?_))
    · rw [Finset.sum_congr rfl fun i _ ↦ hterm j i R hR]
      refine (Real.sum_sqrt_mul_sqrt_le _ (fun i ↦ hwx _) fun i ↦
        mul_nonneg (hwx _) (hy0 _ _)).trans ?_
      have hshift : ∀ {f : ℕ → ℝ}, (∀ k, 0 ≤ f k) → Summable f →
          ∑ i ∈ Finset.range M, f (j + i) ≤ ∑' k, f k := by
        intro f hf hfs
        refine le_trans ?_ (hfs.sum_le_tsum (Finset.range (j + M)) fun k _ ↦ hf k)
        rw [Finset.sum_range_add]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ ↦ hf k)
      exact mul_le_mul (Real.sqrt_le_sqrt (hshift hwx hsum))
        (Real.sqrt_le_sqrt (hshift (fun k ↦ mul_nonneg (hwx k) (hy0 k R)) (hys j R hR)))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · rw [mul_pow, mul_pow, Real.sq_sqrt hN0, Real.sq_sqrt hZ, mul_assoc]
  · rw [← cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn Q n v
      (integrableOn_of_integrable_normalizedCubeMeasure _ (hv.integrable (by norm_num))), hv0]

end AnomalousScaling
