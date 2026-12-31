module

public import QuenchedIntermittency.Ext.UpdB.ShellTilt.Independence
public import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.ShellOsc
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Shell.Lattice
import AnomalousScaling.Prelim.Shell.Partition
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import Mathlib.Data.ZMod.Basic
import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.CellBound
import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.CellField
import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.Orthogonal

/-! # The fluctuation of one tilted shell

Step D4 of `sections/13-bshells.tex`, for the shell `k = 0`. The oscillation on `□_l` of the solution on
`□_r` driven by the tilted shell less its mean has a second moment of order `1`, and of order
`3^{-2l} (1 + r)` as well: the cells of a partition of unity in one residue class are independent. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Homogenization.Book.Ch02 Algsuperdiff.Section3
open Algsuperdiff.Frozen.Assumptions
open AnomalousScaling AnomalousScaling.TwoLevel
open QuenchedIntermittency.ShellTilt
open scoped ContDiff ENNReal

namespace QuenchedIntermittency.ShellTiltLaw

variable {d : ℕ}

private theorem sum_cellWeight_le (l : ℤ) (s : Finset (Fin d → ℤ)) {q b : ℝ} (hq : 0 ≤ q)
    (h : ∀ x ∈ cube (0 : Vec d) l, ∑ z ∈ s, (1 + euclideanDist x fun i ↦ (z i : ℝ)) ^ (-q) ≤ b) :
    ∑ z ∈ s, cellWeight l (fun i ↦ (z i : ℝ)) q ≤ b := by
  have hvol := (isBox_cube (0 : Vec d) l).volume_toReal_pos
  have hm : MeasurableSet (cube (0 : Vec d) l) := (compare_cube_domain (0 : Vec d) l).1.isOpen.measurableSet
  simp only [cellWeight, volumeAverage]
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun z _ ↦ integrable_cellWeight l _ hq]
  have h1 : ∫ x in cube (0 : Vec d) l, ∑ z ∈ s, (1 + euclideanDist x fun i ↦ (z i : ℝ)) ^ (-q) ≤
      ∫ _ in cube (0 : Vec d) l, b :=
    setIntegral_mono_on (integrable_finsetSum _ fun z _ ↦ integrable_cellWeight l _ hq)
      (integrableOn_const (ENNReal.toReal_pos_iff.1 hvol).2.ne) hm h
  rw [setIntegral_const, smul_eq_mul, Measure.real] at h1
  exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hvol.le)).trans_eq
    (inv_mul_cancel_left₀ hvol.ne' b)

private theorem integral_norm_sub_integral_sq_le {Ω H : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Y : Ω → H} (hY : MemLp Y 2 Q) :
    ∫ a, ‖Y a - ∫ a, Y a ∂Q‖ ^ 2 ∂Q ≤ ∫ a, ‖Y a‖ ^ 2 ∂Q := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ a, Y a ∂Q := ⟨_, rfl⟩
  have hi := hY.integrable one_le_two
  have h1 : ∫ a, inner ℝ m (Y a) ∂Q = ‖m‖ ^ 2 := by
    rw [integral_inner hi, ← hm, real_inner_self_eq_norm_sq]
  have h2 : ∫ a, ‖Y a - m‖ ^ 2 ∂Q = ∫ a, (‖Y a‖ ^ 2 - 2 * inner ℝ m (Y a) + ‖m‖ ^ 2) ∂Q :=
    integral_congr_ae (.of_forall fun a ↦ by simp only [norm_sub_sq_real, real_inner_comm])
  have h3 : Integrable (fun a ↦ ‖Y a‖ ^ 2) Q := hY.integrable_norm_pow two_ne_zero
  have h4 : Integrable (fun a ↦ 2 * inner ℝ m (Y a)) Q := (hi.const_inner m).const_mul 2
  have h5 : Integrable (fun a ↦ ‖Y a‖ ^ 2 - 2 * inner ℝ m (Y a)) Q := h3.sub h4
  rw [← hm, h2, integral_add h5 (integrable_const _), integral_sub h3 h4, integral_const_mul, h1]
  simp only [integral_const, probReal_univ, one_smul]
  nlinarith [sq_nonneg ‖m‖]

/-- The number of residue classes of cells: two cells of one class are far from each other. -/
private noncomputable def period (d : ℕ) : ℕ := ⌈6 * Real.sqrt d⌉₊ + 3

private theorem far_of_period {z w : Fin d → ℤ} (h : z ≠ w)
    (hc : (fun i ↦ (z i : ZMod (period d))) = fun i ↦ (w i : ZMod (period d))) {x y : Vec d}
    (hx : x ∈ cube (fun i ↦ (z i : ℝ)) 1) (hy : y ∈ cube (fun i ↦ (w i : ℝ)) 1) :
    6 * Real.sqrt d ≤ vecNorm (x - y) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have h1 : (period d : ℤ) ∣ w i - z i :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun hc i)
  have h2 : (period d : ℤ) ≤ |w i - z i| :=
    Int.le_of_dvd (abs_pos.2 (sub_ne_zero.2 hi.symm)) ((dvd_abs _ _).2 h1)
  have h3 : (period d : ℝ) ≤ |(w i : ℝ) - z i| := by exact_mod_cast h2
  have h4 := (compare_mem_cube.1 hx) i
  have h5 := (compare_mem_cube.1 hy) i
  have h6 : 6 * Real.sqrt d + 3 ≤ period d := by
    rw [period]
    push_cast
    gcongr
    exact Nat.le_ceil _
  refine le_trans ?_ (compare_abs_le_vecNorm (x - y) i)
  simp only [zpow_one, abs_lt] at h4 h5
  rw [Pi.sub_apply]
  rcases le_abs'.1 h3 with h7 | h7
  · exact le_trans (by linarith) (le_abs_self _)
  · exact le_trans (by linarith) (neg_le_abs _)

private theorem dist_lt_of_meet {l r : ℤ} (h : l ≤ r) (hr : 0 ≤ r) {z : Fin d → ℤ}
    (hz : ∃ y ∈ cube (0 : Vec d) r, y ∈ cube (fun i ↦ (z i : ℝ)) 1) {x : Vec d}
    (hx : x ∈ cube (0 : Vec d) l) :
    1 + euclideanDist x (fun i ↦ (z i : ℝ)) < 3 ^ (r.toNat + (1 + 3 * d) + 1) := by
  obtain ⟨y, hy, hyz⟩ := hz
  have hx' := chainA_cube_subset (0 : Vec d) h hx
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hr
  have h3 : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
  have h1 : ‖x - fun i ↦ (z i : ℝ)‖ ≤ 3 * 3 ^ n := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    have k1 := compare_mem_cube.1 hx' i
    have k2 := compare_mem_cube.1 hy i
    have k3 := compare_mem_cube.1 hyz i
    simp only [Pi.zero_apply, sub_zero, zpow_one, zpow_natCast, abs_lt] at k1 k2 k3
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have h2 : euclideanDist x (fun i ↦ (z i : ℝ)) ≤ d * (3 * 3 ^ n) := by
    rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
    exact (HilbertVec.norm_ofVec_le_mul_norm _).trans (by gcongr)
  have h4 : ((1 + 3 * d : ℕ) : ℝ) < 3 ^ (1 + 3 * d) := by
    exact_mod_cast Nat.lt_pow_self (n := 1 + 3 * d) (by norm_num : 1 < 3)
  push_cast at h4
  calc 1 + euclideanDist x (fun i ↦ (z i : ℝ)) ≤ (1 + 3 * d) * 3 ^ n := by nlinarith
    _ ≤ 3 ^ (1 + 3 * d) * 3 ^ n := by gcongr
    _ < 3 ^ (1 + 3 * d) * 3 ^ n * 3 := by
        have : (0 : ℝ) < 3 ^ (1 + 3 * d) * 3 ^ n := by positivity
        linarith
    _ = _ := by
        rw [Int.toNat_natCast]
        ring

/-- **The fluctuation of one tilted shell.** -/
theorem exists_shellOsc_variance_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l r : ℤ) (h : l ≤ r), 0 ≤ r → ∀ ξ : Vec d, vecNorm ξ = 1 →
      ∀ M : ABKModel d, PointRangeDependence M →
      ∀ (Z : Finset (Fin d → ℤ)) (A : (Fin d → ℤ) → Mat d), (∀ z ∈ Z, IsTiltMatrix (A z)) →
      ∀ β : ℝ, 0 ≤ β → β ≤ 1 / 2 →
      let T := shellTilt M β Z A
      MemLp (shellOsc h ξ) 2 T ∧
        ∫ j, ‖shellOsc h ξ j - ∫ j, shellOsc h ξ j ∂T‖ ^ 2 ∂T ≤ C ∧
        ∫ j, ‖shellOsc h ξ j - ∫ j, shellOsc h ξ j ∂T‖ ^ 2 ∂T ≤
          C * (((3 : ℝ) ^ (-l)) ^ 2 * (1 + r)) := by
  classical
  obtain ⟨C₀, hC₀, hpart⟩ := Prelim.Shell.exists_shellPartition d
  obtain ⟨C, hC, hcell⟩ := exists_cell_moment_le d hd
  obtain ⟨B, hB, hlat⟩ := Prelim.Shell.exists_shellLatticeSum_bound d (2 * d)
    (by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith)
  have : NeZero (period d) := ⟨by rw [period]; omega⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card (Fin d → ZMod (period d)) := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := hn ▸ Nat.cast_nonneg _
  refine ⟨n * (C * C₀ ^ 2) * (B + 9 ^ d * (3 + 3 * d)) + 1, by positivity,
    fun l r h hr ξ hξ M hs Z A hA β hβ hβ₁ ↦ ?_⟩
  intro T
  have hT : IsProbabilityMeasure T := isProbabilityMeasure_shellTilt hs hA hβ hβ₁
  obtain ⟨s, φ₀, -, hφ₀, hsum⟩ := hpart (fun _ ↦ -((3 : ℝ) ^ r / 2)) (3 ^ r) (by positivity)
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin d → ℤ) → Vec d → ℝ, φ = fun z ↦ if z ∈ s then φ₀ z else 0 := ⟨_, rfl⟩
  have hφ₁ (z : Fin d → ℤ) : ContDiff ℝ ∞ (φ z) ∧ tsupport (φ z) ⊆ cube (fun i ↦ (z i : ℝ)) 1 ∧
      ∀ x, ‖φ z x‖ + ‖fderiv ℝ (φ z) x‖ ≤ C₀ := by
    by_cases hz : z ∈ s
    · simpa only [hφ, hz, ite_true] using hφ₀ z hz
    · simp only [hφ, hz, ite_false]
      refine ⟨contDiff_const, by simp, fun x ↦ ?_⟩
      have : fderiv ℝ (0 : Vec d → ℝ) x = 0 := by simp
      rw [this]
      simpa using hC₀.le
  have hcomp (z : Fin d → ℤ) : HasCompactSupport (φ z) :=
    (cube_isDomain (fun i ↦ (z i : ℝ)) 1).2.1.isCompact_closure.of_isClosed_subset
      (isClosed_tsupport _) ((hφ₁ z).2.1.trans subset_closure)
  obtain ⟨t, ht⟩ : ∃ t : Finset (Fin d → ℤ), t = s.filter fun z ↦
    ∃ y ∈ cube (0 : Vec d) r, y ∈ cube (fun i ↦ (z i : ℝ)) 1 := ⟨_, rfl⟩
  let Y (z : Fin d → ℤ) (j : ShellField d) := shellOsc h ξ (cellField (φ z) (hφ₁ z).1 j)
  have hY (z : Fin d → ℤ) := hcell l r h (fun i ↦ (z i : ℝ)) ξ hξ (φ z) C₀ hC₀.le (hφ₁ z).1 (hcomp z)
    (hφ₁ z).2.1 (hφ₁ z).2.2 M hs Z A hA β hβ hβ₁
  have hdec (j : ShellField d) : shellOsc h ξ j = ∑ z ∈ t, Y z j := by
    refine shellOsc_eq_sum h t ξ _ fun x hx ↦ ?_
    have h1 : ∑ z ∈ t, φ z x = 1 := by
      have hx' : x ∈ axisCube (fun _ ↦ -((3 : ℝ) ^ r / 2)) ((3 : ℝ) ^ r) := fun i _ ↦ by
        have := compare_mem_cube.1 hx i
        simp only [Pi.zero_apply, sub_zero, abs_lt] at this
        exact ⟨this.1, by linarith [this.2]⟩
      rw [← hsum x hx', ht, Finset.sum_filter_of_ne fun z _ hz ↦ ⟨x, hx, (hφ₁ z).2.1 (by
        by_contra h2
        exact hz (image_eq_zero_of_notMem_tsupport h2))⟩]
      exact Finset.sum_congr rfl fun z hz ↦ by simp only [hφ, hz, ite_true]
    have h2 (z : Fin d → ℤ) : matVecMul (cellField (φ z) (hφ₁ z).1 j x) ξ =
        φ z x • matVecMul (j x) ξ := Matrix.smul_mulVec _ _ _
    simp only [h2]
    rw [← Finset.sum_smul, h1, one_smul]
  have hYm : MemLp (shellOsc h ξ) 2 T := by
    rw [funext hdec]
    exact memLp_finsetSum t fun z _ ↦ (hY z).1
  let W (z : Fin d → ℤ) (j : ShellField d) := Y z j - ∫ j, Y z j ∂T
  have hWm (z : Fin d → ℤ) : MemLp (W z) 2 T := (hY z).1.sub (memLp_const _)
  have hW0 (z : Fin d → ℤ) : ∫ j, W z j ∂T = 0 := by
    rw [integral_sub ((hY z).1.integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  have hsub (j : ShellField d) : shellOsc h ξ j - ∫ j, shellOsc h ξ j ∂T = ∑ z ∈ t, W z j := by
    have h1 : ∫ j, shellOsc h ξ j ∂T = ∑ z ∈ t, ∫ j, Y z j ∂T := by
      rw [← integral_finsetSum _ fun z _ ↦ (hY z).1.integrable one_le_two]
      exact integral_congr_ae (.of_forall hdec)
    rw [h1, hdec, Finset.sum_sub_distrib]
  borelize (OscSpace d l r)
  have hsig (z : Fin d → ℤ) : Measurable[fieldSigma (cube (fun i ↦ (z i : ℝ)) 1)] (W z) :=
    ((continuous_shellOsc h ξ).sub continuous_const).measurable.comp
      (measurable_cellField (hφ₁ z).1 (hφ₁ z).2.1)
  have hvar : ∫ j, ‖shellOsc h ξ j - ∫ j, shellOsc h ξ j ∂T‖ ^ 2 ∂T ≤
      n * ∑ z ∈ t, ∫ j, ‖Y z j‖ ^ 2 ∂T := by
    simp only [hsub]
    refine (integral_norm_sum_sq_le (fun z i ↦ (z i : ZMod (period d))) t (fun z _ ↦ hWm z)
      (fun z _ ↦ hW0 z) fun z _ w _ hzw hc ↦ ?_).trans ?_
    · exact indep_of_indep_of_le_left (indep_of_indep_of_le_right (indep_shellTilt hs hA hβ hβ₁
        (compare_cube_domain _ 1).1.isOpen.measurableSet (compare_cube_domain _ 1).1.isOpen.measurableSet
        fun x hx y hy ↦ far_of_period hzw hc hx hy) (hsig w).comap_le) (hsig z).comap_le
    · rw [← hn]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦
        integral_norm_sub_integral_sq_le (hY z).1) hn0
  refine ⟨hYm, hvar.trans ?_, hvar.trans ?_⟩
  · have h1 := sum_cellWeight_le l t (q := 2 * d) (by positivity) fun x _ ↦ by
      have he : ∀ v : Vec d, euclideanNorm v = vecNorm v := euclideanNorm_eq_norm_ofVec
      simpa only [euclideanDist, he] using hlat x t
    calc n * ∑ z ∈ t, ∫ j, ‖Y z j‖ ^ 2 ∂T
        ≤ n * ∑ z ∈ t, C * C₀ ^ 2 * cellWeight l (fun i ↦ (z i : ℝ)) (2 * d) := by
          gcongr with z _
          exact (hY z).2.1
      _ ≤ n * (C * C₀ ^ 2 * B) := by
          rw [← Finset.mul_sum]
          gcongr
      _ ≤ _ := by
          have : 0 ≤ n * (C * C₀ ^ 2) * (9 ^ d * (3 + 3 * d)) := by positivity
          linarith
  · have h1 := sum_cellWeight_le l t (q := d) (by positivity) fun x hx ↦
      sum_lattice_le x t (r.toNat + (1 + 3 * d)) fun z hz ↦
        by
          rw [ht] at hz
          exact dist_lt_of_meet h hr (Finset.mem_filter.1 hz).2 hx
    have h2 : (r.toNat : ℝ) = r := by exact_mod_cast Int.toNat_of_nonneg hr
    have h3 : (0 : ℝ) ≤ r := by exact_mod_cast hr
    calc n * ∑ z ∈ t, ∫ j, ‖Y z j‖ ^ 2 ∂T
        ≤ n * ∑ z ∈ t, C * C₀ ^ 2 * (((3 : ℝ) ^ (-l)) ^ 2 * cellWeight l (fun i ↦ (z i : ℝ)) d) := by
          gcongr with z _
          exact (hY z).2.2
      _ ≤ n * (C * C₀ ^ 2 * (((3 : ℝ) ^ (-l)) ^ 2 * (9 ^ d * ((3 + 3 * d) * (1 + r))))) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          gcongr
          refine h1.trans ?_
          push_cast
          rw [h2]
          gcongr
          nlinarith [mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) h3]
      _ = n * (C * C₀ ^ 2) * (9 ^ d * (3 + 3 * d)) * (((3 : ℝ) ^ (-l)) ^ 2 * (1 + r)) := by ring
      _ ≤ _ := by
          have : 0 ≤ n * (C * C₀ ^ 2) * B := by positivity
          gcongr
          linarith

end QuenchedIntermittency.ShellTiltLaw
