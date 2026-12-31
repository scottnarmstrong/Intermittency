module

public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Hölder bounds from a cover of a compact convex set

A Lebesgue number gives a common length for segment subdivisions. Finite
subcovering bounds the local constants before a function is chosen.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open Homogenization
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported

variable {d : ℕ}

private theorem killed_segment_chaining {K : Set (Vec d)} (hK : Convex ℝ K)
    {r : ℝ} (hr : 0 < r) {D : ℝ} (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) :
    ∃ n : ℕ, ∀ {V : Vec d → ℝ} {M : ℝ}, 0 ≤ M →
      (∀ x ∈ K, ∀ y ∈ K, dist x y < r →
        |V x - V y| ≤ M * euclideanNorm (x - y) ^ (1 / 2 : ℝ)) →
      EuclideanHolderBoundOn K (1 / 2) ((n : ℝ) * M) V := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (D / r))
  have hnR : (0 : ℝ) < n := (zero_lt_one.trans_le (le_max_left _ _)).trans hn
  have hnD : D < (n : ℝ) * r := (div_lt_iff₀ hr).1 ((le_max_right _ _).trans_lt hn)
  have hnOne : (1 : ℝ) ≤ n := (le_max_left _ _).trans hn.le
  refine ⟨n, ?_⟩
  intro V M hM hlocal x hx y hy
  let p (i : ℕ) := AffineMap.lineMap x y ((i : ℝ) / n)
  have hp (i : ℕ) (hi : i ≤ n) : p i ∈ K :=
    hK.lineMap_mem hx hy ⟨by positivity, (div_le_one hnR).2 (by exact_mod_cast hi)⟩
  have hstep (i : ℕ) : p i - p (i + 1) = ((n : ℝ)⁻¹) • (x - y) := by
    ext j
    simp only [p, AffineMap.lineMap_apply_module, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
    ring
  have hshort (i : ℕ) : dist (p i) (p (i + 1)) < r := by
    rw [dist_eq_norm, hstep, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnR.le),
      ← dist_eq_norm, ← div_eq_inv_mul]
    exact (div_lt_iff₀ hnR).2 ((hD x hx y hy).trans_lt (by rwa [mul_comm]))
  have hprice (i : ℕ) : euclideanNorm (p i - p (i + 1)) ^ (1 / 2 : ℝ) ≤
      euclideanNorm (x - y) ^ (1 / 2 : ℝ) := by
    rw [hstep, euclideanNorm_smul, abs_of_nonneg (inv_nonneg.mpr hnR.le)]
    refine Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hnR.le) (euclideanNorm_nonneg _)) ?_ (by norm_num)
    exact mul_le_of_le_one_left (euclideanNorm_nonneg _) (inv_le_one_of_one_le₀ hnOne)
  have hsum (i : ℕ) (hi : i ≤ n) :
      |V (p 0) - V (p i)| ≤ (i : ℝ) * (M * euclideanNorm (x - y) ^ (1 / 2 : ℝ)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := hlocal (p i) (hp i (Nat.le_of_succ_le hi)) (p (i + 1)) (hp _ hi) (hshort i)
      have h' := h.trans (mul_le_mul_of_nonneg_left (hprice i) hM)
      have htri := abs_sub_le (V (p 0)) (V (p i)) (V (p (i + 1)))
      push_cast
      linarith only [h', htri, ih (Nat.le_of_succ_le hi)]
  have hp0 : p 0 = x := by simp [p]
  have hpn : p n = y := by simp [p, hnR.ne']
  simpa only [hp0, hpn, mul_assoc] using hsum n le_rfl

/-- A fixed open cover and nonnegative local seminorm factors control all
pairs in a compact convex set. -/
theorem killed_holder_global_of_local {K : Set (Vec d)} (hK : IsCompact K)
    (hconv : Convex ℝ K) {ι : Type*} (U : ι → Set (Vec d)) (B : ι → ℝ)
    (ho : ∀ i, IsOpen (U i)) (hcov : K ⊆ ⋃ i, U i) (hB : ∀ i, 0 ≤ B i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Vec d → ℝ} {M : ℝ}, 0 ≤ M →
      (∀ i, EuclideanHolderBoundOn (K ∩ U i) (1 / 2) (B i * M) V) →
      EuclideanHolderBoundOn K (1 / 2) (C * M) V := by
  classical
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U ho hcov
  let W (i : s) := U i
  have hW : K ⊆ ⋃ i, W i := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hs hx)
    obtain ⟨his, hxU⟩ := Set.mem_iUnion.1 hi
    exact Set.mem_iUnion.2 ⟨⟨i, his⟩, hxU⟩
  obtain ⟨r, hr, hLeb⟩ := lebesgue_number_lemma_of_metric (c := W) hK (fun i => ho i) hW
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 hK.isBounded
  obtain ⟨n, hn⟩ := killed_segment_chaining hconv hr hD
  let L : ℝ := ∑ i ∈ s, B i
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => hB i
  refine ⟨(n : ℝ) * L, by positivity, ?_⟩
  intro V M hM hl
  rw [mul_assoc]
  apply hn (mul_nonneg hL hM)
  intro x hx y hy hxy
  obtain ⟨i, hi⟩ := hLeb x hx
  have hxi : x ∈ W i := hi (Metric.mem_ball_self hr)
  have hyi : y ∈ W i := hi (by simpa only [Metric.mem_ball, dist_comm] using hxy)
  have hBi : B i ≤ L := Finset.single_le_sum (fun j _ => hB j) i.property
  exact (hl i x ⟨hx, hxi⟩ y ⟨hy, hyi⟩).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBi hM)
      (Real.rpow_nonneg (euclideanNorm_nonneg _) _))

end SpontaneousStochasticity.Resolvent
