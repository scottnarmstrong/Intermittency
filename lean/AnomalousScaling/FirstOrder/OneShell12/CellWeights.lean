module

public import AnomalousScaling.FirstOrder.Defs.Cells
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.TwoLevel.Defs.Partition
import AnomalousScaling.FirstOrder.OneShell12.CellMass
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.HomogDet.Besov

/-! # The oscillations of the cells of a shell

AZ 13:299: for each cell `y` the oscillation `m_y = M(Q;w₀)` on a cube `Q ∈ Q̃_{k⁺}(V)`
containing `Q_{k,y} ∩ V`; its mean square over the cells meeting `U` is bounded through `B⁰(U)`,
or for `U = V` through `B̄`. Also the counting of the cells which meet a cube.
-/

public section

open MeasureTheory Homogenization
open AnomalousScaling.TwoLevel (partitionSupport partitionSupport_subset_cube)
open scoped ENNReal Pointwise

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- A cell support which meets `x + □_t` has its centre close to `x`. -/
private theorem oneShell_abs_sub_lt_of_meets {k t : ℤ} {w : Fin d → ℤ} {x : Vec d}
    (h : (partitionSupport k w ∩ cube x t).Nonempty) (i : Fin d) :
    |(3 : ℝ) ^ k * w i - x i| < 3 / 4 * (3 : ℝ) ^ k + (3 : ℝ) ^ t / 2 := by
  obtain ⟨p, hp, hpx⟩ := h
  have h1 : (3 : ℝ) ^ k * w i - 3 / 4 * (3 : ℝ) ^ k ≤ p i ∧
      p i ≤ (3 : ℝ) ^ k * w i + 3 / 4 * (3 : ℝ) ^ k := hp i (Set.mem_univ i)
  have h2 := (norm_le_pi_norm (p - x) i).trans_lt (mem_cube_iff_norm_sub_lt.1 hpx)
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt] at h2
  rw [abs_lt]
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

/-- At most `(3 · 3^{(t-k)_+})^d` cell supports of scale `k` meet a cube of scale `t`. -/
theorem oneShell_card_cells_le {k t : ℤ} {x : Vec d} {Y : Finset (Fin d → ℤ)}
    (hY : ∀ w ∈ Y, (partitionSupport k w ∩ cube x t).Nonempty) :
    Y.card ≤ (3 * 3 ^ (t - k).toNat) ^ d := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos three_pos _
  set n := (t - k).toNat with hn
  have hbox := fo_finite_ncard_intBox
    (fun i ↦ x i / (3 : ℝ) ^ k - (3 / 4 + (3 : ℝ) ^ (t - k) / 2)) (3 * 3 ^ n)
  rw [← Set.ncard_coe_finset]
  refine le_trans (Set.ncard_le_ncard ?_ hbox.1) hbox.2
  intro w hw i
  have h := abs_lt.1 (oneShell_abs_sub_lt_of_meets (hY w hw) i)
  have ht : (3 : ℝ) ^ t = (3 : ℝ) ^ (t - k) * (3 : ℝ) ^ k := by
    rw [← zpow_add₀ (three_ne_zero' ℝ), sub_add_cancel]
  have e : x i / (3 : ℝ) ^ k * (3 : ℝ) ^ k = x i := div_mul_cancel₀ _ h3.ne'
  have hpow : (3 : ℝ) ^ (t - k) ≤ (3 : ℝ) ^ n := by
    rw [← zpow_natCast (3 : ℝ) n]
    exact zpow_le_zpow_right₀ (by norm_num) (by lia)
  have h1n : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hlow : x i / (3 : ℝ) ^ k - (3 / 4 + (3 : ℝ) ^ (t - k) / 2) < w i := by
    refine lt_of_mul_lt_mul_right ?_ h3.le
    rw [sub_mul, e]
    linear_combination h.1 + (1 / 2 : ℝ) * ht
  refine ⟨hlow, ?_⟩
  have hup : (w i : ℝ) < x i / (3 : ℝ) ^ k + (3 / 4 + (3 : ℝ) ^ (t - k) / 2) := by
    refine lt_of_mul_lt_mul_right ?_ h3.le
    rw [add_mul, e]
    linear_combination h.2 + (1 / 2 : ℝ) * ht
  push_cast
  linarith only [hup, hpow, h1n]

/-- Over the triadic subcubes of scale `l ≥ k + 2` of a cube, each cell support of scale `k` is
met at most `2^d` times. -/
theorem oneShell_sum_subcube_cells_le {k l : ℤ} (hkl : k + 2 ≤ l) (x : Vec d)
    (Y : Finset (Fin d → ℤ)) (Z : Finset (Fin d → ℤ))
    (Yz : (Fin d → ℤ) → Finset (Fin d → ℤ))
    (hsub : ∀ z ∈ Z, Yz z ⊆ Y)
    (hmeet : ∀ z ∈ Z, ∀ w ∈ Yz z, (partitionSupport k w ∩ cube (x + latticePt l z) l).Nonempty)
    {f : (Fin d → ℤ) → ℝ} (hf : ∀ w, 0 ≤ f w) :
    ∑ z ∈ Z, ∑ w ∈ Yz z, f w ≤ 2 ^ d * ∑ w ∈ Y, f w := by
  classical
  have h : ∀ z ∈ Z, ∑ w ∈ Yz z, f w = ∑ w ∈ Y, if w ∈ Yz z then f w else 0 := fun z hz ↦ by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (hsub z hz)]
  rw [Finset.sum_congr rfl h, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf w)
  have h3 : (0 : ℝ) < (3 : ℝ) ^ l := zpow_pos three_pos _
  have hbox := fo_finite_ncard_intBox
    (fun i ↦ ((3 : ℝ) ^ k * w i - x i) / (3 : ℝ) ^ l - 1) 2
  have hcard : (Z.filter fun z ↦ w ∈ Yz z).card ≤ 2 ^ d := by
    rw [← Set.ncard_coe_finset]
    refine le_trans (Set.ncard_le_ncard ?_ hbox.1) hbox.2
    intro z hz i
    obtain ⟨hz, hw⟩ := Finset.mem_filter.1 hz
    have h := abs_lt.1 (oneShell_abs_sub_lt_of_meets (hmeet z hz w hw) i)
    have e1 : (x + latticePt l z) i = x i + (3 : ℝ) ^ l * z i := rfl
    rw [e1] at h
    have hk9 : 9 * (3 : ℝ) ^ k ≤ (3 : ℝ) ^ l := by
      rw [show (9 : ℝ) = 3 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (three_ne_zero' ℝ)]
      exact zpow_le_zpow_right₀ (by norm_num) (by lia)
    have e : ((3 : ℝ) ^ k * w i - x i) / (3 : ℝ) ^ l * (3 : ℝ) ^ l =
        (3 : ℝ) ^ k * w i - x i := div_mul_cancel₀ _ h3.ne'
    have hk0 : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos three_pos _
    have hlow : ((3 : ℝ) ^ k * w i - x i) / (3 : ℝ) ^ l - 1 < z i := by
      refine lt_of_mul_lt_mul_right ?_ h3.le
      rw [sub_mul, e]
      linarith only [h.1, h.2, hk9, hk0]
    have hup : (z i : ℝ) < ((3 : ℝ) ^ k * w i - x i) / (3 : ℝ) ^ l + 1 := by
      refine lt_of_mul_lt_mul_right ?_ h3.le
      rw [add_mul, e]
      linarith only [h.1, h.2, hk9, hk0]
    refine ⟨hlow, ?_⟩
    push_cast
    linarith only [hup]
  exact_mod_cast hcard

/-- A cube of `Q̃_{k⁺}(V)` containing `Q_{k,w} ∩ V`. -/
private theorem oneShell_exists_containing (xV : Vec d) (mV k : ℤ)
    (w : Fin d → ℤ) :
    ∃ z ∈ foCentres d (foPlus mV k) mV, cube (latticePt k w) (k + 1) ∩ cube xV mV ⊆
      cube (xV + latticePt (foPlus mV k - 1) z) (foPlus mV k) := by
  rcases le_or_gt (k + 2) mV with h | h
  · have hp : foPlus mV k = k + 2 := min_eq_left h
    rw [hp]
    refine exists_foCentres_superset h Set.inter_subset_right fun p hp q hq ↦ ?_
    have h1 := mem_cube_iff_norm_sub_lt.1 hp.1
    have h2 := mem_cube_iff_norm_sub_lt.1 hq.1
    rw [norm_sub_rev] at h2
    rw [show k + 2 - 1 = k + 1 by ring]
    refine (norm_sub_le_norm_sub_add_norm_sub p (latticePt k w) q).trans ?_
    linarith only [h1, h2]
  · have hp : foPlus mV k = mV := min_eq_right h.le
    rw [hp]
    have h0 : latticePt (d := d) (mV - 1) 0 = 0 := funext fun i ↦ by simp [latticePt]
    refine ⟨0, ?_, ?_⟩
    · change cube (latticePt (mV - 1) 0) mV ⊆ cube 0 mV
      rw [h0]
    · rw [h0, add_zero]
      exact Set.inter_subset_right

/-- `|Q̃_{k⁺}(V)| ≤ 3^d 3^{d(m_V-k)}`. -/
private theorem oneShell_ncard_foCentres_plus_le {mV k : ℤ} (hk : k ≤ mV) :
    (foCentres d (foPlus mV k) mV).ncard ≤ (3 * 3 ^ (mV - k).toNat) ^ d := by
  have hkp : k ≤ foPlus mV k := le_min (by lia) hk
  have hp : foPlus mV k ≤ mV := min_le_right _ _
  have h : (cellIndex d (foPlus mV k - 1) mV).ncard = (3 ^ d) ^ (mV - (foPlus mV k - 1)).toNat := by
    rw [ncard_cellIndex_eq (by lia), descendantsAtScale_eq_descendantsAtDepth
      (originCube d mV) (by change foPlus mV k - 1 ≤ mV; lia), descendantsAtDepth_card]
    rfl
  refine (Set.ncard_le_ncard (foCentres_subset_cellIndex _ _)
    (finite_cellIndex_of_le (by lia))).trans ?_
  rw [h, ← pow_succ', ← pow_mul, ← pow_mul, mul_comm d]
  exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by lia))

private theorem oneShell_cubeOscillation_nonneg (Q : Set (Vec d)) (l : ℤ) (φ : Vec d → ℝ) :
    0 ≤ cubeOscillation Q l φ :=
  mul_nonneg (zpow_nonneg zero_le_three _)
    (Algsuperdiff.Section4.Support.normalizedL2On_nonneg _ _)

/-- The sum of the squares of the cell oscillations, through `B⁰_φ(U)`. -/
private theorem oneShell_weights_local {xV y : Vec d} {mV k t : ℤ} (hU : cube y t ⊆ cube xV mV)
    {z : (Fin d → ℤ) → Fin d → ℤ} (hz : ∀ w, z w ∈ foCentres d (foPlus mV k) mV)
    (hmeet : ∀ w, ∀ p ∈ partitionSupport k w, p ∈ cube xV mV →
      p ∈ cube (xV + latticePt (foPlus mV k - 1) (z w)) (foPlus mV k))
    {Y : Finset (Fin d → ℤ)} (hY : ∀ w ∈ Y, (partitionSupport k w ∩ cube y t).Nonempty)
    {φ : Vec d → ℝ} {a : ℝ} (ha : 0 ≤ a) (h : foB0 xV mV k y t φ ≤ ENNReal.ofReal a) :
    ∑ w ∈ Y, cubeOscillation (cube (xV + latticePt (foPlus mV k - 1) (z w)) (foPlus mV k))
        (foPlus mV k) φ ^ 2 ≤
      (81 : ℝ) ^ d * ((3 : ℝ) ^ (t - k).toNat) ^ d * a ^ 2 := by
  have hle : ∀ w ∈ Y, cubeOscillation
      (cube (xV + latticePt (foPlus mV k - 1) (z w)) (foPlus mV k)) (foPlus mV k) φ ≤ a :=
    fun w hw ↦ by
      obtain ⟨p, hpS, hpU⟩ := hY w hw
      have h0 : (0 : ℝ) < (3 : ℝ) ^ (k + 1) := zpow_pos three_pos _
      have hmem : (xV + latticePt (foPlus mV k - 1) (z w), foPlus mV k) ∈
          foCubes xV mV k y t :=
        Or.inl ⟨rfl, ⟨z w, hz w, rfl⟩, p, hmeet w p hpS (hU hpU), p, hpU, 0,
          fun _ _ ↦ ⟨neg_lt_zero.2 h0, h0⟩, add_zero p⟩
      refine (ENNReal.ofReal_le_ofReal_iff ha).1 (le_trans ?_ h)
      have h1 : ENNReal.ofReal (cubeOscillation
          (cube (xV + latticePt (foPlus mV k - 1) (z w)) (foPlus mV k)) (foPlus mV k) φ) ≤
          foB0 xV mV k y t φ :=
        le_iSup₂ (f := fun (q : Vec d × ℤ) (_ : q ∈ foCubes xV mV k y t) ↦
          ENNReal.ofReal (cubeOscillation (cube q.1 q.2) q.2 φ))
          (xV + latticePt (foPlus mV k - 1) (z w), foPlus mV k) hmem
      exact h1
  refine (Finset.sum_le_card_nsmul Y _ (a ^ 2) fun w hw ↦
    pow_le_pow_left₀ (oneShell_cubeOscillation_nonneg _ _ _) (hle w hw) 2).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h81 : (3 : ℝ) ^ d ≤ 81 ^ d := pow_le_pow_left₀ zero_le_three (by norm_num) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h81 (by positivity))
  rw [← mul_pow]
  exact_mod_cast oneShell_card_cells_le hY

/-- The mean square of the oscillations over `Q̃_{k⁺}(V)`, through `B̄_φ`. -/
private theorem oneShell_sum_cubes_le [NeZero d] {s : ℝ} {xV : Vec d} {mV k : ℤ}
    (hne : (foCentres d (foPlus mV k) mV).Nonempty) {φ : Vec d → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : foBbar s xV mV k φ ≤ ENNReal.ofReal a) :
    ∑ u ∈ (finite_foCentres (d := d) (min_le_right (k + 2) mV)).toFinset,
        cubeOscillation (cube (xV + latticePt (foPlus mV k - 1) u) (foPlus mV k))
          (foPlus mV k) φ ^ 2 ≤
      (foCentres d (foPlus mV k) mV).ncard * a ^ 2 := by
  have hp : foPlus mV k ≤ mV := min_le_right _ _
  set N := (foCentres d (foPlus mV k) mV).ncard with hN
  have hN0 : 0 < N := (Set.ncard_pos (finite_foCentres hp)).2 hne
  have h2 := pow_le_pow_left' h 2
  rw [foBbar, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one, ← hN,
    ENNReal.div_le_iff_le_mul (Or.inl (by exact_mod_cast hN0.ne'))
      (Or.inl (ENNReal.natCast_ne_top N)),
    finsum_mem_eq_finite_toFinset_sum _ (finite_foCentres hp)] at h2
  have h3 := (Finset.sum_le_sum (s := (finite_foCentres (d := d) hp).toFinset) fun u _ ↦
    pow_le_pow_left' (show ENNReal.ofReal (cubeOscillation
        (cube (xV + latticePt (foPlus mV k - 1) u) (foPlus mV k)) (foPlus mV k) φ) ≤
      foOsc s (xV + latticePt (foPlus mV k - 1) u) (foPlus mV k) φ from le_self_add) 2).trans h2
  simp only [← ENNReal.ofReal_pow (oneShell_cubeOscillation_nonneg _ _ _)] at h3
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _, ← ENNReal.ofReal_pow ha,
    ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))] at h3
  rw [mul_comm]
  exact h3

/-- The sum of the squares of the cell oscillations of `V`, through `B̄_φ`: each cube of
`Q̃_{k⁺}(V)` contains boundedly many cells. -/
private theorem oneShell_weights_global [NeZero d] {s : ℝ} {xV : Vec d} {mV k : ℤ} (hk : k ≤ mV)
    {z : (Fin d → ℤ) → Fin d → ℤ} (hz : ∀ w, z w ∈ foCentres d (foPlus mV k) mV)
    (hmeet : ∀ w, ∀ p ∈ partitionSupport k w, p ∈ cube xV mV →
      p ∈ cube (xV + latticePt (foPlus mV k - 1) (z w)) (foPlus mV k))
    {Y : Finset (Fin d → ℤ)} (hY : ∀ w ∈ Y, (partitionSupport k w ∩ cube xV mV).Nonempty)
    {φ : Vec d → ℝ} {a : ℝ} (ha : 0 ≤ a) (h : foBbar s xV mV k φ ≤ ENNReal.ofReal a) :
    ∑ w ∈ Y, cubeOscillation (cube (xV + latticePt (foPlus mV k - 1) (z w)) (foPlus mV k))
        (foPlus mV k) φ ^ 2 ≤
      (81 : ℝ) ^ d * ((3 : ℝ) ^ (mV - k).toNat) ^ d * a ^ 2 := by
  classical
  have hp : foPlus mV k ≤ mV := min_le_right _ _
  have hkp : k ≤ foPlus mV k := le_min (by lia) hk
  have hp2 : foPlus mV k ≤ k + 2 := min_le_left _ _
  set M : (Fin d → ℤ) → ℝ := fun u ↦
    cubeOscillation (cube (xV + latticePt (foPlus mV k - 1) u) (foPlus mV k)) (foPlus mV k) φ
    with hM
  change ∑ w ∈ Y, M (z w) ^ 2 ≤ _
  set P := (finite_foCentres (d := d) hp).toFinset with hP
  have hsum : ∑ u ∈ P, M u ^ 2 ≤ (foCentres d (foPlus mV k) mV).ncard * a ^ 2 :=
    oneShell_sum_cubes_le ⟨_, hz 0⟩ ha h
  have hmaps : ∀ w ∈ Y, z w ∈ P := fun w _ ↦ (finite_foCentres hp).mem_toFinset.2 (hz w)
  have hfib : ∑ w ∈ Y, M (z w) ^ 2 ≤ 27 ^ d * ∑ u ∈ P, M u ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to' hmaps fun u ↦ M u ^ 2, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hcard := oneShell_card_cells_le (d := d) (k := k) (t := foPlus mV k)
      (x := xV + latticePt (foPlus mV k - 1) u) (Y := Y.filter fun w ↦ z w = u) fun w hw ↦ by
        obtain ⟨hwY, he⟩ := Finset.mem_filter.1 hw
        obtain ⟨p, hpS, hpV⟩ := hY w hwY
        exact ⟨p, hpS, he ▸ hmeet w p hpS hpV⟩
    have h27 : 3 * 3 ^ (foPlus mV k - k).toNat ≤ 27 :=
      (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by norm_num : 0 < 3)
        (show (foPlus mV k - k).toNat ≤ 2 by lia))).trans (by norm_num)
    exact_mod_cast hcard.trans (Nat.pow_le_pow_left h27 d)
  have hN : ((foCentres d (foPlus mV k) mV).ncard : ℝ) ≤ (3 * (3 : ℝ) ^ (mV - k).toNat) ^ d := by
    exact_mod_cast oneShell_ncard_foCentres_plus_le (d := d) hk
  refine hfib.trans ((mul_le_mul_of_nonneg_left (hsum.trans
    (mul_le_mul_of_nonneg_right hN (sq_nonneg _))) (by positivity)).trans_eq ?_)
  rw [show (81 : ℝ) ^ d = 27 ^ d * 3 ^ d by rw [← mul_pow]; norm_num, mul_pow]
  ring

/-- **AZ 13:299**: the oscillations `m_w` of the cells. The cube of the cell `w` is that of
index `z w`; its oscillation bounds the mass of `φ - c_w` on the cell, and the sum of the squares
over the cells meeting `U` is bounded through `B⁰_φ(U)`, or through `B̄_φ` when `U = V`. -/
theorem oneShell_cell_weights [NeZero d] (s : ℝ) (xV : Vec d) {mV k : ℤ} (hk : k ≤ mV)
    {y : Vec d} {t : ℤ} (hU : cube y t ⊆ cube xV mV) :
    ∃ z : (Fin d → ℤ) → Fin d → ℤ, (∀ w, z w ∈ foCentres d (foPlus mV k) mV) ∧
      (∀ φ : Vec d → ℝ, MemLp φ 2 (volume.restrict (cube xV mV)) →
        ∀ (w : Fin d → ℤ) (B : Set (Vec d)), B ⊆ cube xV mV →
          ∫ p in B ∩ cube (latticePt k w) (k + 1),
              |φ p - volumeAverage (cube (latticePt k w) (k + 1) ∩ cube xV mV) φ| ≤
            ((3 : ℝ) ^ (k + 2)) ^ d * (3 : ℝ) ^ (k + 2) *
              cubeOscillation (cube (xV + latticePt (foPlus mV k - 1) (z w)) (foPlus mV k))
                (foPlus mV k) φ) ∧
      ∀ (Y : Finset (Fin d → ℤ)), (∀ w ∈ Y, (partitionSupport k w ∩ cube y t).Nonempty) →
        ∀ (φ : Vec d → ℝ) (a : ℝ), 0 ≤ a →
          (foB0 xV mV k y t φ ≤ ENNReal.ofReal a ∨
            (y = xV ∧ t = mV ∧ foBbar s xV mV k φ ≤ ENNReal.ofReal a)) →
          ∑ w ∈ Y, cubeOscillation
              (cube (xV + latticePt (foPlus mV k - 1) (z w)) (foPlus mV k))
              (foPlus mV k) φ ^ 2 ≤
            (81 : ℝ) ^ d * ((3 : ℝ) ^ (t - k).toNat) ^ d * a ^ 2 := by
  choose z hz hsub using fun w ↦ oneShell_exists_containing (d := d) xV mV k w
  have hp2 : foPlus mV k ≤ k + 2 := min_le_left _ _
  -- the cell support in `V` lies in the cube of the cell
  have hmeet : ∀ w, ∀ p ∈ partitionSupport k w, p ∈ cube xV mV →
      p ∈ cube (xV + latticePt (foPlus mV k - 1) (z w)) (foPlus mV k) := fun w p hp hpV ↦
    hsub w ⟨partitionSupport_subset_cube k w hp, hpV⟩
  refine ⟨z, hz, fun φ hφ w B hB ↦ ?_, fun Y hY φ a ha h ↦ ?_⟩
  · have hcV : cube (xV + latticePt (foPlus mV k - 1) (z w)) (foPlus mV k) ⊆ cube xV mV :=
      foCentres_cube_subset (hz w) xV
    have hφc := hφ.mono_measure (Measure.restrict_mono hcV le_rfl)
    have hBE : B ∩ cube (latticePt k w) (k + 1) ⊆
        cube (latticePt k w) (k + 1) ∩ cube xV mV := fun p hp ↦ ⟨hp.2, hB hp.1⟩
    refine (oneShell_integral_abs_sub_average_le hBE (hsub w) hφc).trans ?_
    rw [(compare_cube_domain _ (foPlus mV k)).2.2.2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (pow_le_pow_left₀ (zpow_nonneg zero_le_three _)
        (zpow_le_zpow_right₀ (by norm_num) hp2) _)
      (zpow_le_zpow_right₀ (by norm_num) hp2) (zpow_nonneg zero_le_three _)
      (pow_nonneg (zpow_nonneg zero_le_three _) _)) (oneShell_cubeOscillation_nonneg _ _ _)
  · rcases h with h | ⟨hy, ht, h⟩
    · exact oneShell_weights_local hU hz hmeet hY ha h
    · subst y t
      exact oneShell_weights_global hk hz hmeet hY ha h

end AnomalousScaling.FirstOrder
