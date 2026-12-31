module

public import AnomalousScaling.Ext.Statements.BesovProduct
public import Homogenization.Besov.Positive.ExactOverlapEuclideanLp
public import Homogenization.Sobolev.Fractional.ExactOverlapFinitePAveraging
import AnomalousScaling.Ext.Statements.TypeP
import Homogenization.Besov.Positive.ExactOverlapEuclideanLpCoordinateBridge
import Homogenization.Sobolev.Fractional.ExactOverlapEuclideanLpComparison
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Homogenization.Sobolev.Fractional.ShellGeometry

/-!
# Sums of fields over the scales

For `k < N` let `F_k` be a vector field on `Q` which lives at the scale `ℓ_k = 3^{m-k}`: for a
number `b_k`, `‖F_k‖_{L^q} ≤ C' ℓ_k^s b_k`, and its oscillation on the overlapping cubes of the scale
`ℓ_i` is at most `C ℓ_i ℓ_k^{s-1} b_k` and at most `C ‖F_k‖_{L^q}`. Then, for `0 < s ≤ 1/2`, the norm of
`∑_k F_k` in `B^s_{q,q}` is at most `C'' s⁻¹ (∑_k b_k^q)^{1/q}`.
-/

public section

open MeasureTheory Homogenization
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

/-- The sum of the kernel over a row; `(i - k) + (k - i)` is the distance of `i` and `k`. -/
private theorem tsum_dist_le (g : ℕ → ℝ≥0∞) (i : ℕ) :
    ∑' k, g (i - k + (k - i)) ≤ 2 * ∑' k, g k := by
  rw [← Summable.sum_add_tsum_nat_add' (f := fun k ↦ g (i - k + (k - i))) (k := i)
    ENNReal.summable, two_mul]
  refine add_le_add ?_ ?_
  · rw [← Finset.sum_range_reflect]
    refine (Finset.sum_le_sum (g := fun k ↦ g (k + 1)) fun k hk ↦ ?_).trans
      ((ENNReal.sum_le_tsum (Finset.range i)).trans
        (ENNReal.tsum_comp_le_tsum_of_injective (f := fun k ↦ k + 1) (add_left_injective 1) g))
    refine le_of_eq (congrArg g ?_)
    have := Finset.mem_range.1 hk
    omega
  · refine le_of_eq (tsum_congr fun k ↦ congrArg g ?_)
    omega

/-- Schur's estimate for the kernel `3^{-s|i-k|}`. -/
theorem tsum_tsum_dist_rpow_le {s q : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hq : 1 ≤ q) (b : ℕ → ℝ≥0∞) :
    ∑' i, (∑' k, ENNReal.ofReal (((3 : ℝ) ^ (i - k + (k - i))) ^ (-s)) * b k) ^ q ≤
      ENNReal.ofReal (6 / s) ^ q * ∑' k, b k ^ q := by
  set g : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (((3 : ℝ) ^ n) ^ (-s)) with hg
  have hrow : ∀ i, ∑' k, g (i - k + (k - i)) ≤ ENNReal.ofReal (6 / s) := fun i ↦ by
    refine (tsum_dist_le g i).trans ((mul_le_mul_right (tsum_three_rpow_neg_le hs hs1) 2).trans ?_)
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have hK0 : ENNReal.ofReal (6 / s) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  calc ∑' i, (∑' k, g (i - k + (k - i)) * b k) ^ q
      ≤ ∑' i, ENNReal.ofReal (6 / s) ^ (q - 1) * ∑' k, g (i - k + (k - i)) * b k ^ q := by
        refine ENNReal.tsum_le_tsum fun i ↦ (tsum_mul_rpow_le hq _ b).trans ?_
        gcongr
        exact hrow i
    _ = ENNReal.ofReal (6 / s) ^ (q - 1) * ∑' k, (∑' i, g (k - i + (i - k))) * b k ^ q := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
        refine congrArg _ (tsum_congr fun k ↦ ?_)
        rw [ENNReal.tsum_mul_right]
        simp only [add_comm (k - _)]
    _ ≤ ENNReal.ofReal (6 / s) ^ (q - 1) * ∑' k, ENNReal.ofReal (6 / s) * b k ^ q := by
        gcongr with k
        exact hrow k
    _ = _ := by
        rw [ENNReal.tsum_mul_left, ← mul_assoc]
        congr 1
        conv_rhs => rw [← sub_add_cancel q 1, ENNReal.rpow_add _ _ hK0 ENNReal.ofReal_ne_top,
          ENNReal.rpow_one]

/-- The oscillation of a vector field at one scale is an `ℓ^q` mean of norms. -/
theorem depthENorm_eq (Q : TriadicCube d) (q : FiniteLpExponent) (F : Vec d → Vec d)
    (j : ℕ) : cubeEuclideanPositiveBesovOverlapDepthENorm Q q F j =
      finsetMeanNorm (ScalarOverlap.centersAtDepth Q j) q.exponent fun S ↦
        eLpNorm (fun x ↦ HilbertVec.ofVec (F x - ScalarOverlap.cubeAverageVec S F)) q.exponent
          (ScalarOverlap.normalizedCubeMeasure S) := by
  rw [cubeEuclideanPositiveBesovOverlapDepthENorm, finsetMeanNorm, ite_eq_right q.lt_top.ne]
  congr 2
  exact Finset.sum_attach (ScalarOverlap.centersAtDepth Q j) fun S ↦
    eLpNorm (fun x ↦ HilbertVec.ofVec (F x - ScalarOverlap.cubeAverageVec S F)) q.exponent
      (ScalarOverlap.normalizedCubeMeasure S) ^ q.exponent.toReal

/-- The triangle inequality for the oscillations at one scale. -/
private theorem depthENorm_add_le (Q : TriadicCube d) (q : FiniteLpExponent) {F G : Vec d → Vec d}
    (hF : MemLp (fun x ↦ HilbertVec.ofVec (F x)) q.exponent (normalizedCubeMeasure Q))
    (hG : MemLp (fun x ↦ HilbertVec.ofVec (G x)) q.exponent (normalizedCubeMeasure Q)) (j : ℕ) :
    cubeEuclideanPositiveBesovOverlapDepthENorm Q q (fun x ↦ F x + G x) j ≤
      cubeEuclideanPositiveBesovOverlapDepthENorm Q q F j +
        cubeEuclideanPositiveBesovOverlapDepthENorm Q q G j := by
  have hprob : IsProbabilityMeasure (normalizedCubeMeasure Q) :=
    ⟨normalizedCubeMeasure_apply_univ Q⟩
  simp only [depthENorm_eq]
  refine (finsetMeanNorm_mono _ fun S hS ↦ ?_).trans (finsetMeanNorm_add_le _ q.one_lt.le _ _)
  have hint : ∀ {H : Vec d → Vec d},
      MemLp (fun x ↦ HilbertVec.ofVec (H x)) q.exponent (normalizedCubeMeasure Q) → ∀ i,
        Integrable (fun x ↦ H x i) (ScalarOverlap.normalizedCubeMeasure S) := by
    intro H hH i
    have h1 : MemLp (fun x ↦ H x i) q.exponent (normalizedCubeMeasure Q) := by
      simpa only [HilbertVec.ofVec, PiLp.toLp_apply] using hH.eval_piLp i
    have h2 := (h1.integrable q.one_lt.le).smul_measure
      (c := ENNReal.ofReal (cubeVolume Q)) ENNReal.ofReal_ne_top
    rw [normalizedCubeMeasure, cubeMeasure, smul_smul, ← ENNReal.ofReal_mul (cubeVolume_pos Q).le,
      mul_inv_cancel₀ (cubeVolume_pos Q).ne', ENNReal.ofReal_one, one_smul] at h2
    exact Integrable.smul_measure (IntegrableOn.mono_set h2
      (ScalarOverlap.cubeSet_subset_cubeSet_of_mem_centersAtDepth hS)) ENNReal.ofReal_ne_top
  have havg : ScalarOverlap.cubeAverageVec S (fun x ↦ F x + G x) =
      ScalarOverlap.cubeAverageVec S F + ScalarOverlap.cubeAverageVec S G := by
    funext i
    simp only [Pi.add_apply, ScalarOverlap.cubeAverageVec_apply_eq_cubeAverage,
      ScalarOverlap.cubeAverage_eq_integral_normalizedCubeMeasure]
    exact integral_add (hint hF i) (hint hG i)
  refine le_trans (le_of_eq ?_) (eLpNorm_add_le q.one_lt.le)
  refine congrArg (fun f ↦ eLpNorm f _ _) (funext fun x ↦ ?_)
  change HilbertVec.ofVec _ = HilbertVec.ofVec ((F x - ScalarOverlap.cubeAverageVec S F) +
    (G x - ScalarOverlap.cubeAverageVec S G))
  rw [havg, add_sub_add_comm]

/-- Finite sums: membership in `L^q`, the norm, and the oscillations. -/
private theorem sum_fields_le (Q : TriadicCube d) (q : FiniteLpExponent) (F : ℕ → Vec d → Vec d)
    (N : ℕ) (hF : ∀ k < N, MemLp (fun x ↦ HilbertVec.ofVec (F k x)) q.exponent
      (normalizedCubeMeasure Q)) :
    MemLp (fun x ↦ HilbertVec.ofVec (∑ k ∈ Finset.range N, F k x)) q.exponent
        (normalizedCubeMeasure Q) ∧
      eLpNorm (fun x ↦ HilbertVec.ofVec (∑ k ∈ Finset.range N, F k x)) q.exponent
          (normalizedCubeMeasure Q) ≤ ∑ k ∈ Finset.range N,
        eLpNorm (fun x ↦ HilbertVec.ofVec (F k x)) q.exponent (normalizedCubeMeasure Q) ∧
      ∀ j, cubeEuclideanPositiveBesovOverlapDepthENorm Q q
          (fun x ↦ ∑ k ∈ Finset.range N, F k x) j ≤
        ∑ k ∈ Finset.range N, cubeEuclideanPositiveBesovOverlapDepthENorm Q q (F k) j := by
  induction N with
  | zero =>
    have h0 : (fun _ : Vec d ↦ HilbertVec.ofVec (0 : Vec d)) = 0 := rfl
    refine ⟨?_, ?_, fun j ↦ ?_⟩
    · simp only [Finset.range_zero, Finset.sum_empty, h0]
      exact MemLp.zero
    · simp only [Finset.range_zero, Finset.sum_empty, h0, eLpNorm_zero, le_refl]
    · have hq : 0 < q.exponent.toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans q.one_lt).ne' q.lt_top.ne
      simp [depthENorm_eq, finsetMeanNorm, q.lt_top.ne, hq]
  | succ N ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun k hk ↦ hF k (hk.trans (Nat.lt_succ_self N))
    have hN := hF N (Nat.lt_succ_self N)
    simp only [Finset.sum_range_succ]
    exact ⟨h1.add hN, (eLpNorm_add_le q.one_lt.le).trans (add_le_add h2 le_rfl),
      fun j ↦ (depthENorm_add_le Q q h1 hN j).trans (add_le_add (h3 j) le_rfl)⟩

/-- The kernel of the synthesis: `ℓ_i^{-s} min(ℓ_k^s, ℓ_i ℓ_k^{s-1}) ≤ 3^{-s|i-k|}`. -/
private theorem kernel_le {L s : ℝ} (hL : 0 < L) (hs2 : s ≤ 1 / 2) (i k : ℕ) :
    (k < i → (L / 3 ^ i) ^ (-s) * ((L / 3 ^ i) * (L / 3 ^ k) ^ (s - 1)) ≤
        ((3 : ℝ) ^ (i - k + (k - i))) ^ (-s)) ∧
      (i ≤ k → (L / 3 ^ i) ^ (-s) * (L / 3 ^ k) ^ s = ((3 : ℝ) ^ (i - k + (k - i))) ^ (-s)) := by
  have h3 : ∀ n : ℕ, (0 : ℝ) < 3 ^ n := fun n ↦ by positivity
  constructor
  · intro hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk.le
    have hn : k + n - k + (k - (k + n)) = n := by omega
    rw [hn]
    have hl : 0 < L / 3 ^ (k + n) := by positivity
    have hlk : L / 3 ^ k = L / 3 ^ (k + n) * 3 ^ n := by
      rw [pow_add]
      field_simp
    rw [hlk, Real.mul_rpow hl.le (h3 n).le]
    have h1 : (L / 3 ^ (k + n)) ^ (-s) * (L / 3 ^ (k + n) * ((L / 3 ^ (k + n)) ^ (s - 1) *
        ((3 : ℝ) ^ n) ^ (s - 1))) = ((3 : ℝ) ^ n) ^ (s - 1) := by
      have h2 : (L / 3 ^ (k + n)) ^ (-s) * (L / 3 ^ (k + n) * (L / 3 ^ (k + n)) ^ (s - 1)) = 1 := by
        rw [mul_comm (L / 3 ^ (k + n)), ← Real.rpow_add_one hl.ne', ← Real.rpow_add hl]
        rw [show -s + (s - 1 + 1) = 0 by ring, Real.rpow_zero]
      calc _ = (L / 3 ^ (k + n)) ^ (-s) * (L / 3 ^ (k + n) * (L / 3 ^ (k + n)) ^ (s - 1)) *
            ((3 : ℝ) ^ n) ^ (s - 1) := by ring
        _ = _ := by rw [h2, one_mul]
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
  · intro hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hn : i - (i + n) + (i + n - i) = n := by omega
    have hl : 0 < L / 3 ^ (i + n) := by positivity
    have hli : L / 3 ^ i = L / 3 ^ (i + n) * 3 ^ n := by
      rw [pow_add]
      field_simp
    rw [hn, hli, Real.mul_rpow hl.le (h3 n).le]
    calc _ = ((L / 3 ^ (i + n)) ^ (-s) * (L / 3 ^ (i + n)) ^ s) * ((3 : ℝ) ^ n) ^ (-s) := by ring
      _ = _ := by rw [← Real.rpow_add hl, neg_add_cancel, Real.rpow_zero, one_mul]

/-- The weight of the scale `m - i` in the seminorm. -/
private theorem weight_eq (Q : TriadicCube d) (s q : ℝ) (hq : 0 ≤ q) (i : ℕ) :
    ENNReal.ofReal (Real.rpow 3 (-(s * q * (((Q.scale - (i : ℤ) : ℤ) : ℝ))))) =
      ENNReal.ofReal ((cubeScaleFactor Q / 3 ^ i) ^ (-s)) ^ q := by
  have hl : cubeScaleFactor Q / 3 ^ i = (3 : ℝ) ^ (((Q.scale - (i : ℤ) : ℤ) : ℝ)) := by
    rw [Real.rpow_intCast, zpow_sub₀ (by norm_num), zpow_natCast]
    rfl
  rw [hl, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (by norm_num) _) _) hq,
    ← Real.rpow_mul (Real.rpow_nonneg (by norm_num) _), ← Real.rpow_mul (by norm_num),
    Real.rpow_eq_pow]
  congr 2
  ring

/-- The field `∑_k F_k` in `B^s_{q,q}`, from the bounds of its terms: the `L^q` norm and the
seminorm. -/
theorem overlapESeminorm_sum_le [NeZero d] (Q : TriadicCube d) (q : FiniteLpExponent)
    (s : FractionalOrder) (hs2 : s.1 ≤ 1 / 2) {C C' : ℝ} (hC : 0 < C) (hC' : 0 < C') (N : ℕ)
    (F : ℕ → Vec d → Vec d) (b : ℕ → ℝ≥0∞)
    (hF : ∀ k < N, MemLp (fun x ↦ HilbertVec.ofVec (F k x)) q.exponent (normalizedCubeMeasure Q))
    (h1 : ∀ k < N, eLpNorm (fun x ↦ HilbertVec.ofVec (F k x)) q.exponent (normalizedCubeMeasure Q) ≤
      ENNReal.ofReal C' * (ENNReal.ofReal ((cubeScaleFactor Q / 3 ^ k) ^ s.1) * b k))
    (h2 : ∀ k < N, ∀ i, cubeEuclideanPositiveBesovOverlapDepthENorm Q q (F k) i ≤
        ENNReal.ofReal (C * (cubeScaleFactor Q / 3 ^ i)) *
          (ENNReal.ofReal ((cubeScaleFactor Q / 3 ^ k) ^ (s.1 - 1)) * b k) ∧
      cubeEuclideanPositiveBesovOverlapDepthENorm Q q (F k) i ≤ ENNReal.ofReal C *
        eLpNorm (fun x ↦ HilbertVec.ofVec (F k x)) q.exponent (normalizedCubeMeasure Q)) :
    ENNReal.ofReal (cubeScaleFactor Q ^ (-s.1)) *
          eLpNorm (fun x ↦ HilbertVec.ofVec (∑ k ∈ Finset.range N, F k x)) q.exponent
            (normalizedCubeMeasure Q) ≤
        ENNReal.ofReal (6 * C' / s.1) *
          (∑ k ∈ Finset.range N, b k ^ q.exponent.toReal) ^ q.exponent.toReal⁻¹ ∧
      cubeEuclideanPositiveBesovOverlapESeminorm Q s q (fun x ↦ ∑ k ∈ Finset.range N, F k x) ≤
        ENNReal.ofReal (6 * (C * (1 + C')) / s.1) *
          (∑ k ∈ Finset.range N, b k ^ q.exponent.toReal) ^ q.exponent.toReal⁻¹ := by
  obtain ⟨-, hnorm, hdepth⟩ := sum_fields_le Q q F N hF
  have hs := s.2.1
  have hL := Gagliardo.cubeScaleFactor_pos' Q
  have hq : 0 < q.exponent.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans q.one_lt).ne' q.lt_top.ne
  have hq1 : 1 ≤ q.exponent.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono q.lt_top.ne q.one_lt.le
  set L := cubeScaleFactor Q
  set r := q.exponent.toReal
  set b' : ℕ → ℝ≥0∞ := fun k ↦ if k < N then b k else 0 with hb'
  set κ : ℕ → ℕ → ℝ≥0∞ := fun i k ↦ ENNReal.ofReal (((3 : ℝ) ^ (i - k + (k - i))) ^ (-s.1)) with hκ
  have hB : ∑' k, b' k ^ r = ∑ k ∈ Finset.range N, b k ^ r := by
    rw [tsum_eq_sum (s := Finset.range N) fun k hk ↦ by
      rw [hb']
      simp only [Finset.mem_range] at hk
      simp only [hk, ite_false, ENNReal.zero_rpow_of_pos hq]]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [hb', Finset.mem_range.1 hk, ite_true]
  have hsum : ∀ i, ∑ k ∈ Finset.range N, κ i k * b k ≤ ∑' k, κ i k * b' k := fun i ↦ by
    refine (le_of_eq (Finset.sum_congr rfl fun k hk ↦ ?_)).trans
      (ENNReal.sum_le_tsum (Finset.range N))
    simp only [hb', Finset.mem_range.1 hk, ite_true]
  have hschur := tsum_tsum_dist_rpow_le hs s.2.2.le hq1 b'
  rw [hB] at hschur
  have hroot : ∀ {x : ℝ≥0∞} {K : ℝ}, 0 ≤ K →
      x ≤ ENNReal.ofReal K ^ r * ∑' i, (∑' k, κ i k * b' k) ^ r →
      x ^ r⁻¹ ≤ ENNReal.ofReal (6 * K / s.1) * (∑ k ∈ Finset.range N, b k ^ r) ^ r⁻¹ := by
    intro x K hK hx
    refine (ENNReal.rpow_le_rpow (hx.trans (mul_le_mul_right hschur _))
      (inv_nonneg.2 hq.le)).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.ofReal_mul hK,
      ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq.le), ENNReal.rpow_rpow_inv hq.ne',
      show K * (6 / s.1) = 6 * K / s.1 by ring]
  constructor
  · rw [← ENNReal.rpow_rpow_inv hq.ne' (ENNReal.ofReal (L ^ (-s.1)) * _)]
    refine hroot hC'.le ?_
    refine le_trans ?_ (mul_le_mul_right (ENNReal.le_tsum 0) _)
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    refine ENNReal.rpow_le_rpow ?_ hq.le
    calc _ ≤ ENNReal.ofReal (L ^ (-s.1)) * ∑ k ∈ Finset.range N,
            ENNReal.ofReal C' * (ENNReal.ofReal ((L / 3 ^ k) ^ s.1) * b k) :=
          mul_le_mul_right (hnorm.trans (Finset.sum_le_sum fun k hk ↦
            h1 k (Finset.mem_range.1 hk))) _
      _ = ENNReal.ofReal C' * ∑ k ∈ Finset.range N, κ 0 k * b k := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have h3 := (kernel_le hL hs2 0 k).2 (Nat.zero_le k)
          rw [pow_zero, div_one] at h3
          rw [hκ]
          simp only
          rw [← h3, ENNReal.ofReal_mul (by positivity)]
          ring
      _ ≤ _ := mul_le_mul_right (hsum 0) _
  · rw [← ENNReal.rpow_rpow_inv hq.ne' (cubeEuclideanPositiveBesovOverlapESeminorm Q s q _),
      cubeEuclideanPositiveBesovOverlapESeminorm_rpow_eq_powerEnergy,
      cubeEuclideanPositiveBesovOverlapPowerEnergy_eq_tsum_depthENorm]
    refine hroot (by positivity) ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i ↦ ?_
    rw [weight_eq Q _ _ hq.le, ← ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      ← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    refine ENNReal.rpow_le_rpow ?_ hq.le
    refine le_trans ?_ (mul_le_mul_right (hsum i) _)
    refine (mul_le_mul_right (hdepth i) _).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk' := Finset.mem_range.1 hk
    have hl : ∀ n : ℕ, 0 < L / 3 ^ n := fun n ↦ by positivity
    rcases lt_or_ge k i with hki | hki
    · refine (mul_le_mul_right (h2 k hk' i).1 _).trans ?_
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      calc _ = C * ((L / 3 ^ i) ^ (-s.1) * (L / 3 ^ i * (L / 3 ^ k) ^ (s.1 - 1))) := by ring
        _ ≤ C * (1 + C') * ((3 : ℝ) ^ (i - k + (k - i))) ^ (-s.1) := by
            refine mul_le_mul ?_ ((kernel_le hL hs2 i k).1 hki) (by positivity) (by positivity)
            nlinarith
    · refine (mul_le_mul_right ((h2 k hk' i).2.trans (mul_le_mul_right (h1 k hk') _)) _).trans ?_
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      calc _ = C * C' * ((L / 3 ^ i) ^ (-s.1) * (L / 3 ^ k) ^ s.1) := by ring
        _ ≤ C * (1 + C') * ((3 : ℝ) ^ (i - k + (k - i))) ^ (-s.1) := by
            rw [(kernel_le hL hs2 i k).2 hki]
            gcongr
            linarith

end AnomalousScaling
