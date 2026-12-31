module

public import AnomalousScaling.Model.Core.Solution
public import AnomalousScaling.Model.Core.Structure
import AnomalousScaling.Model.Core.Facts
import Algsuperdiff.Section3.Cutoff.Ellipticity
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Typing facts for fresh fields and block remainders

The fresh forcing and the affine-plus-corrector differences belong to the required
`L²` spaces, and the block's lattice conditions give the cube and cell inclusions. See AZ
Definitions 3.5, 3.10 and 3.11 in `sections/03-renormalization.tex`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise Classical

namespace AnomalousScaling.Model

variable {d : ℕ}

private theorem block_mem_cube_iff {x y : Vec d} {l : ℤ} :
    y ∈ cube x l ↔ ∀ i, |y i - x i| < (1 / 2) * (3 : ℝ) ^ l := by
  rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff]
  simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply, abs_lt, neg_mul]
  constructor <;> intro h i <;> simpa only [sub_eq_neg_add] using h i

/-- A positive scalar times the identity is uniformly elliptic. -/
theorem const_isUniformlyElliptic {σ : ℝ} (hσ : 0 < σ) (U : Set (Vec d)) :
    IsUniformlyElliptic U (fun _ ↦ σ • (1 : Mat d)) := by
  refine ⟨fun i j ↦ memLp_top_const ((σ • (1 : Mat d)) i j),
    σ, hσ, ae_of_all _ fun _ ζ ↦ le_of_eq ?_⟩
  have h : matVecMul (1 : Mat d) ζ = ζ :=
    Matrix.one_mulVec ζ
  rw [smul_matVecMul, h, vecDot_smul_right, vecNormSq]

/-- The fresh forcing in AZ Definition 3.5(b) lies in `L²` on its cube. -/
theorem memLp_freshForcing (x : Vec d) (l : ℤ) (g : ℕ) (ω : ℤ → ShellField d) (ξ : Vec d) :
    MemLp (fun y ↦ matVecMul
      ((if h : Cutoff.LowerTailGood ω then ⇑(Cutoff.cutoff l ⟨ω, h⟩) else 0) y -
        (if h : Cutoff.LowerTailGood ω then ⇑(Cutoff.cutoff (l - g) ⟨ω, h⟩) else 0) y) ξ) 2
      (volume.restrict (cube x l)) := by
  split_ifs with h
  · have : IsFiniteMeasure (volume.restrict (cube x l)) :=
      isFiniteMeasure_restrict.2 (volume_cube_lt_top x l).ne
    obtain ⟨q, hq⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 3)).eventually_gt_atTop (2 * ‖x‖ + (3 : ℝ) ^ l)).exists
    have hsub : cube x l ⊆ openCubeSet (originCube d (q : ℤ)) := by
      intro y hy
      rw [mem_openCubeSet_originCube_iff, zpow_natCast]
      intro i
      have hcoord := (block_mem_cube_iff.mp hy) i
      have hx : |x i| ≤ ‖x‖ := norm_le_pi_norm x i
      have hy : |y i| < (1 / 2 : ℝ) * (3 : ℝ) ^ q := calc
        |y i| ≤ |y i - x i| + |x i| := by
          simpa only [sub_add_cancel] using abs_add_le (y i - x i) (x i)
        _ < _ := by linarith only [hcoord, hx, hq]
      rcases abs_lt.mp hy with ⟨hlo, hhi⟩
      exact ⟨by linarith only [hlo], hhi⟩
    have hentry (m : ℤ) (i j : Fin d) :
        MemLp (fun y ↦ Cutoff.cutoff m ⟨ω, h⟩ y i j) 2 (volume.restrict (cube x l)) :=
      MemLp.of_bound (Cutoff.continuous_cutoff_entry m ⟨ω, h⟩ i j).aestronglyMeasurable
        (Cutoff.cutoffLocalControl q m ⟨ω, h⟩)
        (ae_restrict_of_forall_mem (measurableSet_cube x l) fun y hy ↦
          Cutoff.abs_cutoff_entry_le_cutoffLocalControl q m ⟨ω, h⟩ (hsub hy) i j)
    refine memLp_pi_iff.mpr fun i ↦ ?_
    change MemLp (fun y ↦ ∑ j, (Cutoff.cutoff l ⟨ω, h⟩ y i j -
      Cutoff.cutoff (l - g) ⟨ω, h⟩ y i j) * ξ j) 2 (volume.restrict (cube x l))
    exact memLp_finsetSum _ fun j _ ↦ ((hentry l i j).sub (hentry (l - g) i j)).mul_const _
  · convert (MemLp.zero : MemLp (0 : Vec d → Vec d) 2 (volume.restrict (cube x l))) using 1
    ext y i
    simp [matVecMul]

/-- Restricting the two affine-plus-corrector functions gives an `L²` difference. -/
theorem memLp_affine_sub {U U' V : Set (Vec d)} (hV : V ⊆ U') (hU' : U' ⊆ U)
    (hb : Bornology.IsBounded V) (ξ ξ' : Vec d) (w : ScalarL2 U) (w' : ScalarL2 U') :
    MemLp (fun x ↦ vecDot ξ x + w x - (vecDot ξ' x + w' x)) 2 (volume.restrict V) := by
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hAffine (η : Vec d) : MemLp (vecDot η) 2 (volume.restrict V) := by
    have hc : Continuous (vecDot η) := by unfold vecDot; fun_prop
    obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
    exact MemLp.of_bound hc.aestronglyMeasurable C
      (ae_restrict_of_ae_restrict_of_subset subset_closure
        (ae_restrict_of_forall_mem isClosed_closure.measurableSet hC))
  have hw := (Lp.memLp w).mono_measure (Measure.restrict_mono_set _ (hV.trans hU'))
  have hw' := (Lp.memLp w').mono_measure (Measure.restrict_mono_set _ hV)
  exact ((hAffine ξ).add hw).sub ((hAffine ξ').add hw')

-- An integer strictly inside an odd-width interval has at least a half-unit
-- of clearance from its endpoints.
private theorem block_scaled_margin {a b : ℤ} (hab : a ≤ b) (z : ℤ)
    (hz : |(3 : ℝ) ^ a * (z : ℝ)| < (1 / 2) * (3 : ℝ) ^ b) :
    |(3 : ℝ) ^ a * (z : ℝ)| + (1 / 2) * (3 : ℝ) ^ a ≤ (1 / 2) * (3 : ℝ) ^ b := by
  let t := (b - a).toNat
  have hp : (3 : ℝ) ^ b = (3 : ℝ) ^ a * (3 : ℝ) ^ t := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hab),
      ← zpow_add₀ (by norm_num), add_sub_cancel]
  have ha : (0 : ℝ) < (3 : ℝ) ^ a := zpow_pos (by norm_num) _
  rw [hp, abs_mul, abs_of_pos ha, mul_left_comm (1 / 2)] at hz ⊢
  rw [mul_comm (1 / 2 : ℝ) ((3 : ℝ) ^ a), ← mul_add]
  have hlt : 2 * |z| < (3 : ℤ) ^ t := by
    have h := lt_of_mul_lt_mul_left hz ha.le
    exact_mod_cast (show (2 : ℝ) * |(z : ℝ)| < (3 : ℝ) ^ t by linarith only [h])
  obtain ⟨q, hq⟩ := (show Odd (3 : ℤ) by decide).pow (n := t)
  have hle : 2 * |z| + 1 ≤ (3 : ℤ) ^ t := by omega
  have hreal : (2 : ℝ) * |(z : ℝ)| + 1 ≤ (3 : ℝ) ^ t := by exact_mod_cast hle
  exact mul_le_mul_of_nonneg_left (by linarith only [hreal]) ha.le

-- A centre on the lattice at scale `max n k` has the margin of a cube at scale `k`.
private theorem block_lattice_margin {n k l z : ℤ} (hkl : k ≤ l)
    (hd : (3 : ℤ) ^ (k - n).toNat ∣ z)
    (hz : |(3 : ℝ) ^ n * (z : ℝ)| < (1 / 2) * (3 : ℝ) ^ l) :
    |(3 : ℝ) ^ n * (z : ℝ)| + (1 / 2) * (3 : ℝ) ^ k ≤ (1 / 2) * (3 : ℝ) ^ l := by
  by_cases hnk : n ≤ k
  · obtain ⟨q, rfl⟩ := hd
    have he : (3 : ℝ) ^ n * (↑((3 : ℤ) ^ (k - n).toNat * q) : ℝ) =
        (3 : ℝ) ^ k * (q : ℝ) := by
      rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ← zpow_natCast,
        Int.toNat_of_nonneg (sub_nonneg.mpr hnk), ← mul_assoc,
        ← zpow_add₀ (by norm_num), add_sub_cancel]
    rw [he] at hz ⊢
    exact block_scaled_margin hkl q hz
  · have hkn : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ n :=
      zpow_le_zpow_right₀ (by norm_num) (le_of_not_ge hnk)
    by_cases hnl : n ≤ l
    · have hhalf := mul_le_mul_of_nonneg_left hkn (by norm_num : (0 : ℝ) ≤ 1 / 2)
      exact (add_le_add_right hhalf _).trans (block_scaled_margin hnl z hz)
    · have hln : (3 : ℝ) ^ l ≤ (3 : ℝ) ^ n :=
        zpow_le_zpow_right₀ (by norm_num) (le_of_not_ge hnl)
      have hn : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos (by norm_num) _
      rw [abs_mul, abs_of_pos hn] at hz
      have hsmall : |(z : ℝ)| < 1 / 2 := by
        apply lt_of_mul_lt_mul_left _ hn.le
        exact hz.trans_le (by calc
          (1 / 2 : ℝ) * 3 ^ l ≤ (1 / 2 : ℝ) * 3 ^ n :=
            mul_le_mul_of_nonneg_left hln (by norm_num)
          _ = _ := mul_comm _ _)
      have hz0 : z = 0 := by
        have hreal : |(z : ℝ)| < 1 := hsmall.trans (by norm_num)
        have hint : |z| < (1 : ℤ) := by exact_mod_cast hreal
        exact abs_eq_zero.mp (le_antisymm (by omega) (abs_nonneg z))
      subst z
      simp only [Int.cast_zero, mul_zero, abs_zero, zero_add]
      exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) hkl) (by norm_num)

/-- A cell of a triadic subcube lies in the parent cube. -/
theorem sub_mem_cellIndex {n k l : ℤ} (hkl : k ≤ l) {w v x : Fin d → ℤ}
    (hw : w - v ∈ cellIndex d n k)
    (hv : v - x ∈ {z | (∀ i, (3 : ℤ) ^ (k - n).toNat ∣ z i) ∧ z ∈ cellIndex d n l}) :
    w - x ∈ cellIndex d n l := by
  change _ ∧ _ at hv
  refine mem_openCubeSet_originCube_iff.mpr fun i ↦ ?_
  have hw' := (mem_openCubeSet_originCube_iff.mp hw) i
  have hv' := (mem_openCubeSet_originCube_iff.mp hv.2) i
  rw [neg_mul, ← abs_lt] at hw' hv' ⊢
  simp only [Pi.smul_apply, smul_eq_mul] at hw' hv' ⊢
  have hm := block_lattice_margin hkl (hv.1 i) hv'
  simp only [Pi.sub_apply, Int.cast_sub] at hm hw' ⊢
  have ht := abs_add_le ((3 : ℝ) ^ n * ((w i : ℝ) - v i))
    ((3 : ℝ) ^ n * ((v i : ℝ) - x i))
  rw [← mul_add, sub_add_sub_cancel] at ht
  exact ht.trans_lt (by linarith only [hm, hw'])

/-- The selected subcube is measurable, has positive volume, and lies in the parent. -/
theorem subcube_subset_cube {n k k' l : ℤ} (hk' : k' ≤ k) (hkl : k ≤ l) {v x : Fin d → ℤ}
    (hv : v - x ∈ {z | (∀ i, (3 : ℤ) ^ (k - 2 - n).toNat ∣ z i) ∧
      z ∈ cellIndex d n (l - 2)}) :
    MeasurableSet (cube ((3 : ℝ) ^ n • fun i ↦ (v i : ℝ)) k') ∧
      cube ((3 : ℝ) ^ n • fun i ↦ (v i : ℝ)) k' ⊆
        cube ((3 : ℝ) ^ n • fun i ↦ (x i : ℝ)) l ∧
      0 < volume (cube ((3 : ℝ) ^ n • fun i ↦ (v i : ℝ)) k') := by
  refine ⟨measurableSet_cube _ _, ?_, volume_cube_pos _ _⟩
  intro y hy
  rw [block_mem_cube_iff] at hy ⊢
  intro i
  have hv' := (mem_openCubeSet_originCube_iff.mp hv.2) i
  rw [neg_mul, ← abs_lt] at hv'
  simp only [Pi.smul_apply, smul_eq_mul] at hv'
  have hm := block_lattice_margin (by omega : k - 2 ≤ l - 2) (hv.1 i) hv'
  simp only [Pi.sub_apply, Int.cast_sub] at hm
  have hp (s : ℤ) : (3 : ℝ) ^ s = 9 * (3 : ℝ) ^ (s - 2) := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    congr 1
    omega
  have hk : (3 : ℝ) ^ k' ≤ (3 : ℝ) ^ k := zpow_le_zpow_right₀ (by norm_num) hk'
  have hy' := hy i
  simp only [Pi.smul_apply, smul_eq_mul] at hy' ⊢
  rw [hp k] at hk
  rw [hp l]
  have ht := abs_add_le (y i - (3 : ℝ) ^ n * (v i : ℝ))
    ((3 : ℝ) ^ n * (v i : ℝ) - (3 : ℝ) ^ n * (x i : ℝ))
  rw [sub_add_sub_cancel, ← mul_sub] at ht
  have hn := abs_nonneg ((3 : ℝ) ^ n * ((v i : ℝ) - x i))
  exact ht.trans_lt (by linarith only [hy', hm, hk, hn])

end AnomalousScaling.Model
