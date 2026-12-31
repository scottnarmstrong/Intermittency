module

public import AnomalousScaling.TwoLevel.Defs.Partition
public import AnomalousScaling.TwoLevel.Defs.Box
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.TwoLevel.ChainB.Oscillation
import AnomalousScaling.TwoLevel.ChainB.Cells
import AnomalousScaling.TwoLevel.ChainB.Geometry
import AnomalousScaling.TwoLevel.ChainB.ShellBounds

/-!
# The oscillation of the partition forcing at scales below the shell

AZ `sections/09-two-levels.tex:194-198`: for `i ≤ k` the oscillation of `𝔊_k(φ)` on `V_i(x)` about
`a = ∑_y g_{k,y}(x) ((φ)_{Ξ_{i+1}(x)} - c_{k,y}(φ))` is at most
`C 𝔰 3^{i-k} (M_{i+1}(x)² + ∑_{i+1<l≤k+2} 3^{l-k} M_l(x)²)^{1/2}`.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg vecNorm_sq_eq_vecNormSq)
open Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section4.Support (normalizedL2On normalizedL2On_sq)
open scoped Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem chain_sum_weights_le {a n k : ℤ} (h : a ≤ n) :
    ∑ t ∈ Finset.Ioc a n, (3 : ℝ) ^ (t - k) ≤ 3 / 2 * (3 : ℝ) ^ (n - k) := by
  induction n, h using Int.leInduction with
  | base =>
      rw [Finset.Ioc_self, Finset.sum_empty]
      exact mul_nonneg (by norm_num) (zpow_nonneg zero_le_three _)
  | succ n hn ih =>
      rw [show Finset.Ioc a (n + 1) = insert (n + 1) (Finset.Ioc a n) by
          ext t
          simp only [Finset.mem_Ioc, Finset.mem_insert]
          lia,
        Finset.sum_insert (by simp)]
      have e : (3 : ℝ) ^ (n + 1 - k) = 3 * (3 : ℝ) ^ (n - k) := by
        rw [show n + 1 - k = (n - k) + 1 by ring, zpow_add_one₀ (three_ne_zero' ℝ), mul_comm]
      rw [e]
      linarith only [ih]

/-- The oscillation of `𝔊_k(φ)` on `V_i(x)`, `i ≤ k`, about the value of the linearized forcing
at `x` (`09:194-198`). -/
theorem chain_oscillation_forcing_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ShellField d) (k i : ℤ) (z : Vec d) (mΞ : ℤ) (B : Set (Vec d)),
      IsBox B i → i ≤ k → B ⊆ cube z mΞ → ∀ x ∈ B, B ⊆ cube x i → ∀ φ : Vec d → ℝ,
      MemLp φ 2 (volume.restrict (cube z mΞ)) → ∀ s : ℝ, 0 ≤ s →
      (∀ w ∈ B, Root.shellWeight k j w ≤ s) →
      ∃ c : Vec d, ∫ w in B, vecNormSq (partitionForcing j k z mΞ φ w - c) ≤
        (volume B).toReal * (C * s ^ 2 * (3 : ℝ) ^ (2 * (i - k)) *
          (chainOsc z mΞ φ (i + 1) x ^ 2 +
            ∑ t ∈ Finset.Ioc (i + 1) (k + 2), (3 : ℝ) ^ (t - k) * chainOsc z mΞ φ t x ^ 2)) := by
  obtain ⟨C0, hC0, hg⟩ := chain_partitionShell_pointwise d
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Real.sqrt (6 ^ d) + Real.sqrt (12 ^ d) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨2 * 9 ^ d * C0 ^ 2 * (9 * 12 ^ d + 14 * A ^ 2 * (d : ℝ) ^ 2), by positivity,
    fun j k i z mΞ B hB hik hBΞ x hx hBx φ hφ s hs0 hs ↦ ?_⟩
  have h3k : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos three_pos _
  have h3i : (0 : ℝ) < (3 : ℝ) ^ i := zpow_pos three_pos _
  have hik' : (3 : ℝ) ^ i ≤ (3 : ℝ) ^ k := zpow_le_zpow_right₀ (by norm_num) hik
  have hBm := hB.measurableSet
  have hBfin : volume B ≠ ⊤ := hB.isBounded.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hBfin
  have hBpos := hB.volume_toReal_pos
  obtain ⟨Y, hY⟩ := chain_exists_index k hB.isBounded
  obtain ⟨c, hc⟩ : ∃ c : (Fin d → ℤ) → ℝ, c =
      fun y ↦ volumeAverage (cube (latticePt k y) (k + 1) ∩ cube z mΞ) φ := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = volumeAverage (cube x (i + 1) ∩ cube z mΞ) φ := ⟨_, rfl⟩
  have hxΞ := hBΞ hx
  have hmemB : ∀ w ∈ B, ∀ n, |w n - x n| < (3 : ℝ) ^ i / 2 := fun w hw ↦
    chain_mem_cube.1 (hBx hw)
  have hcard : Y.card ≤ 3 ^ d := by
    refine chain_card_meet (A := B) (k := k) (fun n ↦ x n - (3 : ℝ) ^ k / 2) (c := 1)
      (by norm_num) (fun w hw n ↦ ?_) fun y hy ↦ (hY y).1 hy
    have h := abs_lt.1 (hmemB w hw n)
    constructor <;> linarith only [h.1, h.2, hik']
  obtain ⟨T, hT⟩ : ∃ T : ℝ,
      T = ∑ t ∈ Finset.Ioc (i + 1) (k + 2), (3 : ℝ) ^ t * chainOsc z mΞ φ t x := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := hT ▸ Finset.sum_nonneg fun t _ ↦
    mul_nonneg (zpow_nonneg zero_le_three _) (chainOsc_nonneg _ _ _ _ _)
  have htel : ∀ y ∈ Y, |m - c y| ≤ A * T := by
    intro y hy
    obtain ⟨p, hpS, hpB⟩ := (hY y).1 hy
    have hxy : ∀ n, |x n - (3 : ℝ) ^ k * y n| ≤ (3 : ℝ) ^ (k + 1) := fun n ↦ by
      have h2 := abs_le.1 (chain_mem_support.1 hpS n)
      have h4 := abs_lt.1 (hmemB p hpB n)
      rw [zpow_add_one₀ (three_ne_zero' ℝ), abs_le]
      constructor <;> linarith only [h2.1, h2.2, h4.1, h4.2, hik', h3k]
    have h := chain_telescope (i := i) hik hxΞ ⟨p, hpS, hBΞ hpB⟩ hxy hφ
    rw [hm, hc, hA, hT]
    exact h
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C0 * (3 : ℝ) ^ (-k) * s := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ mul_nonneg (mul_nonneg hC0.le (zpow_nonneg zero_le_three _)) hs0
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = A * d * (3 : ℝ) ^ (i - k) * T := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := hL ▸ mul_nonneg (mul_nonneg (mul_nonneg hA0 (Nat.cast_nonneg d))
    (zpow_nonneg zero_le_three _)) hT0
  refine ⟨∑ y ∈ Y, (m - c y) • partitionShell j k y x, ?_⟩
  -- the variation of `g_{k,y}` on `B`
  have hgrad : ∀ y, ∀ w ∈ B,
      vecNorm (partitionShell j k y w - partitionShell j k y x) ≤
        C0 * (3 : ℝ) ^ (-(2 * k)) * s * (d * (3 : ℝ) ^ i) := by
    intro y w hw
    have hvn : vecNorm (w - x) ≤ d * (3 : ℝ) ^ i := by
      refine (chain_vecNorm_le_sum _).trans ((Finset.sum_le_sum fun n _ ↦
        (hmemB w hw n).le.trans (half_le_self h3i.le)).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hconv : Convex ℝ B := hB.isDomain.2.2
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (w - x) ∈ B := fun t ht ↦
      hconv.add_smul_sub_mem hx hw ht
    obtain ⟨e, he⟩ : ∃ e : Vec d →L[ℝ] EuclideanSpace ℝ (Fin d),
        e = ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm :
          Vec d →L[ℝ] EuclideanSpace ℝ (Fin d)) := ⟨_, rfl⟩
    have hnorm : ∀ v : Vec d, ‖e v‖ = vecNorm v := fun v ↦ by
      rw [he]
      rfl
    have hder : ∀ t : ℝ, HasDerivAt (fun t ↦ e (partitionShell j k y (x + t • (w - x))))
        (e (fderiv ℝ (partitionShell j k y) (x + t • (w - x)) (w - x))) t := fun t ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ x + t • (w - x)) (w - x) t := by
        simpa using ((hasDerivAt_id t).smul_const (w - x)).const_add x
      exact e.hasFDerivAt.comp_hasDerivAt t
        (((chain_contDiff_partitionShell j k y).differentiable one_ne_zero _).hasFDerivAt
          |>.comp_hasDerivAt t h1)
    have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        ‖e (fderiv ℝ (partitionShell j k y) (x + t • (w - x)) (w - x))‖ ≤
          C0 * (3 : ℝ) ^ (-(2 * k)) * s * (d * (3 : ℝ) ^ i) := fun t ht ↦ by
      have hp := hseg t (Set.Ico_subset_Icc_self ht)
      rw [hnorm]
      have hunit : ∀ v : Vec d,
          vecNorm (fderiv ℝ (partitionShell j k y) (x + t • (w - x)) v) ≤
            C0 * (3 : ℝ) ^ (-(2 * k)) * s * vecNorm v := fun v ↦ by
        rcases (vecNorm_nonneg v).eq_or_lt with h0 | h0
        · have hv : v = 0 := by
            have h1 : ‖v‖ ≤ 0 :=
              h0 ▸ Algsuperdiff.Frozen.Assumptions.ShellField.norm_vec_le_vecNorm v
            exact norm_le_zero_iff.1 h1
          rw [← h0, mul_zero, hv, map_zero]
          simp [Homogenization.Book.Ch02.vecNorm]
        have h1 : vecNorm ((vecNorm v)⁻¹ • v) ≤ 1 := by
          rw [chain_vecNorm_smul, abs_of_pos (inv_pos.2 h0), inv_mul_cancel₀ h0.ne']
        have h2 := (hg j k y (x + t • (w - x))).2 _ h1
        rw [map_smul, chain_vecNorm_smul, abs_of_pos (inv_pos.2 h0), inv_mul_le_iff₀ h0,
          mul_comm (vecNorm v)] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hs _ hp)
          (mul_nonneg hC0.le (zpow_nonneg zero_le_three _))) h0.le)
      exact (hunit _).trans (mul_le_mul_of_nonneg_left hvn
        (mul_nonneg (mul_nonneg hC0.le (zpow_nonneg zero_le_three _)) hs0))
    have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t _ ↦ (hder t).hasDerivWithinAt) hbound
    rwa [one_smul, zero_smul, add_zero, add_sub_cancel, ← map_sub, hnorm] at h
  have hpt : ∀ w ∈ B, vecNormSq (partitionForcing j k z mΞ φ w -
        ∑ y ∈ Y, (m - c y) • partitionShell j k y x) ≤
      2 * 9 ^ d * K ^ 2 * ((φ w - m) ^ 2 + L ^ 2) := by
    intro w hw
    have hG : partitionForcing j k z mΞ φ w = ∑ y ∈ Y, (φ w - c y) • partitionShell j k y w := by
      rw [hc]
      exact chain_tsum_eq_sum j (fun y h ↦ (hY y).2 h) hw _
    have e : partitionForcing j k z mΞ φ w - ∑ y ∈ Y, (m - c y) • partitionShell j k y x =
        ∑ y ∈ Y, ((φ w - m) • partitionShell j k y w +
          (m - c y) • (partitionShell j k y w - partitionShell j k y x)) := by
      rw [hG, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      module
    have hterm : ∀ y ∈ Y, vecNorm ((φ w - m) • partitionShell j k y w +
          (m - c y) • (partitionShell j k y w - partitionShell j k y x)) ≤
        K * (|φ w - m| + L) := by
      intro y hy
      refine (chain_vecNorm_add_le _ _).trans ?_
      rw [chain_vecNorm_smul, chain_vecNorm_smul, mul_add]
      refine add_le_add ?_ ?_
      · rw [mul_comm K]
        refine mul_le_mul_of_nonneg_left (((hg j k y w).1.trans ?_)) (abs_nonneg _)
        rw [hK]
        exact mul_le_mul_of_nonneg_left (hs w hw)
          (mul_nonneg hC0.le (zpow_nonneg zero_le_three _))
      · refine (mul_le_mul (htel y hy) (hgrad y w hw) (vecNorm_nonneg _)
          (mul_nonneg hA0 hT0)).trans_eq ?_
        have e1 : (3 : ℝ) ^ (-(2 * k)) * (3 : ℝ) ^ i = (3 : ℝ) ^ (-k) * (3 : ℝ) ^ (i - k) := by
          rw [← zpow_add₀ (three_ne_zero' ℝ), ← zpow_add₀ (three_ne_zero' ℝ)]
          congr 1
          ring
        rw [hK, hL]
        linear_combination (A * T * C0 * s * (d : ℝ)) * e1
    have h1 : vecNorm (partitionForcing j k z mΞ φ w -
          ∑ y ∈ Y, (m - c y) • partitionShell j k y x) ≤ 3 ^ d * (K * (|φ w - m| + L)) := by
      rw [e]
      refine (chain_vecNorm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (mul_nonneg hK0 (add_nonneg (abs_nonneg _) hL0))
    rw [← vecNorm_sq_eq_vecNormSq]
    refine (pow_le_pow_left₀ (vecNorm_nonneg _) h1 2).trans ?_
    have h2 : (|φ w - m| + L) ^ 2 ≤ 2 * ((φ w - m) ^ 2 + L ^ 2) := by
      rw [← sq_abs (φ w - m)]
      exact add_sq_le
    have e9 : ((3 : ℝ) ^ d) ^ 2 = 9 ^ d := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [mul_pow, mul_pow, e9]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (sq_nonneg K))
      (by positivity)).trans_eq ?_
    ring
  have hφB : MemLp φ 2 (volume.restrict B) := hφ.mono_measure (Measure.restrict_mono hBΞ le_rfl)
  have hsq : Integrable (fun w ↦ (φ w - m) ^ 2) (volume.restrict B) :=
    (hφB.sub (memLp_const m)).integrable_sq
  have hosc : ∫ w in B, (φ w - m) ^ 2 ≤
      (volume B).toReal * (12 ^ d * ((3 : ℝ) ^ (i + 1) * chainOsc z mΞ φ (i + 1) x) ^ 2) := by
    obtain ⟨hsub, hvol⟩ := chain_box_subset hB hBΞ hx
    have h := chain_normalized_sub_le hsub hBpos hvol hφ
    rw [← hm] at h
    have h' := pow_le_pow_left₀ (Algsuperdiff.Section4.Support.normalizedL2On_nonneg _ _) h 2
    rw [normalizedL2On_sq, mul_pow, Real.sq_sqrt (by positivity)] at h'
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h' hBpos.le)
    rw [volumeAverage, mul_inv_cancel_left₀ hBpos.ne']
  have hFint : Integrable (fun w ↦ vecNormSq (partitionForcing j k z mΞ φ w -
      ∑ y ∈ Y, (m - c y) • partitionShell j k y x)) (volume.restrict B) :=
    chain_integrable_vecNormSq (MemLp.sub (chain_memVectorL2_forcing j k hBm hBΞ hφ)
      (memLp_const (∑ y ∈ Y, (m - c y) • partitionShell j k y x)))
  have hint : ∫ w in B, vecNormSq (partitionForcing j k z mΞ φ w -
        ∑ y ∈ Y, (m - c y) • partitionShell j k y x) ≤
      (volume B).toReal * (2 * 9 ^ d * K ^ 2 *
        (12 ^ d * ((3 : ℝ) ^ (i + 1) * chainOsc z mΞ φ (i + 1) x) ^ 2 + L ^ 2)) := by
    have hR : Integrable (fun w ↦ (φ w - m) ^ 2 + L ^ 2) (volume.restrict B) :=
      hsq.add (integrable_const _)
    refine (setIntegral_mono_on hFint (hR.const_mul _) hBm hpt).trans ?_
    rw [integral_const_mul, integral_add hsq (integrable_const _), setIntegral_const,
      measureReal_def, smul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add hosc le_rfl) (by positivity))
      (le_of_eq ?_)
    ring
  refine hint.trans (mul_le_mul_of_nonneg_left ?_ hBpos.le)
  -- Cauchy--Schwarz for the telescoping sum
  obtain ⟨S, hS⟩ : ∃ S : ℝ,
      S = ∑ t ∈ Finset.Ioc (i + 1) (k + 2), (3 : ℝ) ^ (t - k) * chainOsc z mΞ φ t x ^ 2 :=
    ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun t _ ↦
    mul_nonneg (zpow_nonneg zero_le_three _) (sq_nonneg _)
  rw [← hS]
  have hCS : (∑ t ∈ Finset.Ioc (i + 1) (k + 2), (3 : ℝ) ^ (t - k) * chainOsc z mΞ φ t x) ^ 2 ≤
      14 * S := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.Ioc (i + 1) (k + 2))
      (r := fun t ↦ (3 : ℝ) ^ (t - k) * chainOsc z mΞ φ t x)
      (f := fun t ↦ (3 : ℝ) ^ (t - k))
      (g := fun t ↦ (3 : ℝ) ^ (t - k) * chainOsc z mΞ φ t x ^ 2)
      (fun t _ ↦ zpow_nonneg zero_le_three _)
      (fun t _ ↦ mul_nonneg (zpow_nonneg zero_le_three _) (sq_nonneg _))
      (fun t _ ↦ le_of_eq (by ring))
    rw [← hS] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hS0)
    refine (chain_sum_weights_le (by lia)).trans ?_
    rw [add_sub_cancel_left]
    norm_num
  have hTk : T = (3 : ℝ) ^ k *
      ∑ t ∈ Finset.Ioc (i + 1) (k + 2), (3 : ℝ) ^ (t - k) * chainOsc z mΞ φ t x := by
    rw [hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← mul_assoc, ← zpow_add₀ (three_ne_zero' ℝ), add_sub_cancel]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = chainOsc z mΞ φ (i + 1) x := ⟨_, rfl⟩
  rw [← hM]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (3 : ℝ) ^ (i - k) := ⟨_, rfl⟩
  have e2 : (3 : ℝ) ^ (2 * (i - k)) = R ^ 2 := by
    rw [hR, two_mul, zpow_add₀ (three_ne_zero' ℝ), sq]
  have e3 : K * (3 : ℝ) ^ (i + 1) = C0 * s * (3 * R) := by
    have e : (3 : ℝ) ^ (-k) * (3 : ℝ) ^ (i + 1) = 3 * R := by
      rw [hR, ← zpow_add₀ (three_ne_zero' ℝ), show -k + (i + 1) = (i - k) + 1 by ring,
        zpow_add_one₀ (three_ne_zero' ℝ), mul_comm]
    rw [hK]
    linear_combination (C0 * s) * e
  have e4 : K * L = C0 * s * (A * d * R *
      ∑ t ∈ Finset.Ioc (i + 1) (k + 2), (3 : ℝ) ^ (t - k) * chainOsc z mΞ φ t x) := by
    have e : (3 : ℝ) ^ (-k) * (3 : ℝ) ^ k = 1 := by
      rw [zpow_neg, inv_mul_cancel₀ h3k.ne']
    rw [hK, hL, hTk, ← hR]
    linear_combination (C0 * s * A * (d : ℝ) * R *
      ∑ t ∈ Finset.Ioc (i + 1) (k + 2), (3 : ℝ) ^ (t - k) * chainOsc z mΞ φ t x) * e
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ,
      Z = ∑ t ∈ Finset.Ioc (i + 1) (k + 2), (3 : ℝ) ^ (t - k) * chainOsc z mΞ φ t x := ⟨_, rfl⟩
  rw [← hZ] at e4 hCS
  have hlhs : 2 * 9 ^ d * K ^ 2 * (12 ^ d * ((3 : ℝ) ^ (i + 1) * M) ^ 2 + L ^ 2) =
      2 * 9 ^ d * (C0 ^ 2 * s ^ 2 * R ^ 2) *
        (9 * 12 ^ d * M ^ 2 + A ^ 2 * (d : ℝ) ^ 2 * Z ^ 2) := by
    have e5 : K ^ 2 * (12 ^ d * ((3 : ℝ) ^ (i + 1) * M) ^ 2 + L ^ 2) =
        12 ^ d * (K * (3 : ℝ) ^ (i + 1)) ^ 2 * M ^ 2 + (K * L) ^ 2 := by ring
    rw [mul_assoc (2 * 9 ^ d), e5, e3, e4]
    ring
  rw [hlhs, e2]
  have h14 : 9 * 12 ^ d * M ^ 2 + A ^ 2 * (d : ℝ) ^ 2 * Z ^ 2 ≤
      (9 * 12 ^ d + 14 * A ^ 2 * (d : ℝ) ^ 2) * (M ^ 2 + S) := by
    have h1 := mul_le_mul_of_nonneg_left hCS
      (by positivity : (0 : ℝ) ≤ A ^ 2 * (d : ℝ) ^ 2)
    have h2 : (0 : ℝ) ≤ 9 * 12 ^ d * S := mul_nonneg (by positivity) hS0
    have h3 : (0 : ℝ) ≤ 14 * A ^ 2 * (d : ℝ) ^ 2 * M ^ 2 := by positivity
    linarith only [h1, h2, h3]
  refine (mul_le_mul_of_nonneg_left h14 (by positivity)).trans_eq ?_
  ring

end AnomalousScaling.TwoLevel
