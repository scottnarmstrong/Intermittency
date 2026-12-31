module

public import AnomalousScaling.FirstOrder.Defs.Cells
public import AnomalousScaling.TwoLevel.Defs.Partition
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainB.Geometry
import AnomalousScaling.TwoLevel.ChainB.Oscillation

/-!
# The oscillation of `φ` about the constants of the partition forcing

AZ §13, proof of Lemma `l.fo.shell`(a), `sections/13-first-order.tex:86-90`: for a cube `W` of
scale `n ≤ k` in `V` and a lattice point `y` whose set `S_{k,y}` meets `W`, the constant
`c_y = (φ)_{Q_{k,y} ∩ V}` satisfies `‖φ - c_y‖_{L̲²(W)} ≤ C 3^k B^0_φ(W)`. The means are compared
through a cube of `Q̃_{k^+}(V)` which contains `Q_{k,y} ∩ V` and, if `n < k`, along a chain of
cubes from `W` to it.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support (normalizedL2On normalizedL2On_sq)
open AnomalousScaling.TwoLevel (partitionSupport)
open scoped ENNReal Pointwise

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- A set of diameter at most `3^{k+1}` in `V` lies in a cube of `Q̃_{k^+}(V)`. -/
theorem foShell_exists_superset {xV : Vec d} {mV k : ℤ} {S : Set (Vec d)}
    (hS : S ⊆ cube xV mV) (hdiam : ∀ p ∈ S, ∀ q ∈ S, ‖p - q‖ ≤ (3 : ℝ) ^ (k + 1)) :
    ∃ z ∈ foCentres d (foPlus mV k) mV,
      S ⊆ cube (xV + latticePt (foPlus mV k - 1) z) (foPlus mV k) := by
  rcases le_or_gt (k + 2) mV with h | h
  · have e : foPlus mV k = k + 2 := min_eq_left h
    rw [e]
    refine exists_foCentres_superset h hS fun p hp q hq ↦ ?_
    rw [show k + 2 - 1 = k + 1 by ring]
    exact hdiam p hp q hq
  · have e : foPlus mV k = mV := min_eq_right h.le
    have h0 : latticePt (mV - 1) (0 : Fin d → ℤ) = 0 := by
      funext i
      simp [latticePt]
    rw [e]
    refine ⟨0, ?_, ?_⟩
    · change cube (latticePt (mV - 1) 0) mV ⊆ cube 0 mV
      rw [h0]
    · rwa [h0, add_zero]

/-- The two bounds for a part `A` of a cube `Q` of scale `l` with `M(Q;φ) ≤ b`. -/
private theorem foShell_part_le {A : Set (Vec d)} {q : Vec d} {l : ℤ} (hA : A ⊆ cube q l)
    {φ : Vec d → ℝ} (hφ : MemLp φ 2 (volume.restrict (cube q l))) {b : ℝ}
    (hb : cubeOscillation (cube q l) l φ ≤ b) :
    (∫ p in A, (φ p - volumeAverage (cube q l) φ) ^ 2) ≤
        ((3 : ℝ) ^ l) ^ d * ((3 : ℝ) ^ l * b) ^ 2 ∧
      ∀ N : ℝ, 0 < (volume A).toReal → ((3 : ℝ) ^ l) ^ d ≤ N * (volume A).toReal →
        (volumeAverage A φ - volumeAverage (cube q l) φ) ^ 2 ≤ N * ((3 : ℝ) ^ l * b) ^ 2 := by
  set Q := cube q l with hQ
  set m := volumeAverage Q φ with hm
  have h3 : (0 : ℝ) < (3 : ℝ) ^ l := zpow_pos three_pos _
  have hQvol : (volume Q).toReal = ((3 : ℝ) ^ l) ^ d := (compare_cube_domain q l).2.2.2
  have hQfin : volume Q ≠ ⊤ := (compare_cube_domain q l).2.2.1
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hQfin
  have hint : Integrable (fun p ↦ (φ p - m) ^ 2) (volume.restrict Q) :=
    (hφ.sub (memLp_const m)).integrable_sq
  have hQint : (∫ p in Q, (φ p - m) ^ 2) ≤ ((3 : ℝ) ^ l) ^ d * ((3 : ℝ) ^ l * b) ^ 2 := by
    have e : normalizedL2On Q (fun p ↦ φ p - m) =
        (3 : ℝ) ^ l * cubeOscillation Q l φ := by
      rw [cubeOscillation, ← hm, zpow_neg, mul_inv_cancel_left₀ h3.ne']
    have h0 : 0 ≤ normalizedL2On Q (fun p ↦ φ p - m) :=
      Algsuperdiff.Section4.Support.normalizedL2On_nonneg _ _
    have hle : normalizedL2On Q (fun p ↦ φ p - m) ≤ (3 : ℝ) ^ l * b := by
      rw [e]
      exact mul_le_mul_of_nonneg_left hb h3.le
    have h := pow_le_pow_left₀ h0 hle 2
    rw [normalizedL2On_sq, volumeAverage, hQvol, inv_mul_le_iff₀ (pow_pos h3 d)] at h
    exact h
  have hAint : (∫ p in A, (φ p - m) ^ 2) ≤ ((3 : ℝ) ^ l) ^ d * ((3 : ℝ) ^ l * b) ^ 2 :=
    (setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      hA.eventuallyLE).trans hQint
  refine ⟨hAint, fun N hpos hN ↦ ?_⟩
  have hAfin : volume A ≠ ⊤ := ne_top_of_le_ne_top hQfin (measure_mono hA)
  have hAm : MemLp φ 2 (volume.restrict A) := hφ.mono_measure (Measure.restrict_mono hA le_rfl)
  have hsplit := AnomalousScaling.TwoLevel.chain_sq_split hAfin hpos hAm m
  have h1 : (volumeAverage A φ - m) ^ 2 ≤ volumeAverage A fun p ↦ (φ p - m) ^ 2 := by
    rw [hsplit]
    exact le_add_of_nonneg_left (mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (integral_nonneg fun _ ↦ sq_nonneg _))
  refine h1.trans ?_
  rw [volumeAverage, inv_mul_le_iff₀ hpos]
  refine hAint.trans ((mul_le_mul_of_nonneg_right hN (sq_nonneg _)).trans_eq ?_)
  ring

/-- A cube of scale `n` inside a cube of scale `L` has its centre in the middle part. -/
private theorem foShell_centre_le {w q : Vec d} {n L : ℤ} (hnL : n ≤ L)
    (h : cube w n ⊆ cube q L) (i : Fin d) : |w i - q i| ≤ ((3 : ℝ) ^ L - (3 : ℝ) ^ n) / 2 := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos three_pos _
  have h3' : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ L := zpow_le_zpow_right₀ (by norm_num) hnL
  by_contra hc
  rw [not_le] at hc
  set δ : ℝ := max 0 ((3 : ℝ) ^ L / 2 - |w i - q i|) with hδ
  have hδ0 : 0 ≤ δ := le_max_left _ _
  have hδn : δ < (3 : ℝ) ^ n / 2 :=
    max_lt (half_pos h3) (by linarith only [hc])
  set e : ℝ := if 0 ≤ w i - q i then δ else -δ with he
  have heabs : |e| = δ := by
    rw [he]
    split_ifs
    · exact abs_of_nonneg hδ0
    · rw [abs_neg, abs_of_nonneg hδ0]
  have hmem : w + Pi.single i e ∈ cube w n := by
    rw [mem_cube_iff_norm_sub_lt, add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs, heabs]
    exact hδn
  have h' := (norm_le_pi_norm (w + Pi.single i e - q) i).trans_lt
    (mem_cube_iff_norm_sub_lt.1 (h hmem))
  rw [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same, Real.norm_eq_abs,
    show w i + e - q i = (w i - q i) + e by ring] at h'
  have hsum : |(w i - q i) + e| = |w i - q i| + δ := by
    rw [he]
    split_ifs with hs
    · rw [abs_of_nonneg hs, abs_of_nonneg (add_nonneg hs hδ0)]
    · rw [not_le] at hs
      rw [abs_of_neg hs, abs_of_nonpos (by linarith only [hs, hδ0])]
      ring
  rw [hsum] at h'
  have := le_max_right 0 ((3 : ℝ) ^ L / 2 - |w i - q i|)
  rw [← hδ] at this
  linarith only [h', this]

private theorem foShell_cube_subset_of_le {c q : Vec d} {n L : ℤ} (hnL : n ≤ L)
    (h : ∀ i, |c i - q i| ≤ ((3 : ℝ) ^ L - (3 : ℝ) ^ n) / 2) : cube c n ⊆ cube q L := by
  have h3' : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ L := zpow_le_zpow_right₀ (by norm_num) hnL
  refine foCube_subset_cube ?_
  have hn : ‖c - q‖ ≤ ((3 : ℝ) ^ L - (3 : ℝ) ^ n) / 2 :=
    (pi_norm_le_iff_of_nonneg (by linarith only [h3'])).2 fun i ↦ by
      rw [Pi.sub_apply, Real.norm_eq_abs]
      exact h i
  linarith only [hn]

/-- The chain of cubes from `W = w + □_n` to a cube `q + □_L` containing it. -/
private theorem foShell_chain {w q : Vec d} {n L : ℤ} (hnL : n ≤ L)
    (h : cube w n ⊆ cube q L) {φ : Vec d → ℝ} (hφ : MemLp φ 2 (volume.restrict (cube q L)))
    {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ (c : Vec d) (i : ℤ), cube w n ⊆ cube c i → cube c i ⊆ cube q L → n ≤ i → i ≤ L →
      cubeOscillation (cube c i) i φ ≤ b) :
    |volumeAverage (cube w n) φ - volumeAverage (cube q L) φ| ≤
      (2 * Real.sqrt (3 ^ d) + 1) * ((3 : ℝ) ^ L * b) := by
  set A : ℝ := 2 * Real.sqrt (3 ^ d) with hA
  have hA0 : 0 ≤ A := by positivity
  have key : ∀ i, n ≤ i → i ≤ L → ∃ c : Vec d, cube w n ⊆ cube c i ∧
      (∀ a, |c a - q a| ≤ ((3 : ℝ) ^ L - (3 : ℝ) ^ i) / 2) ∧
      |volumeAverage (cube w n) φ - volumeAverage (cube c i) φ| ≤ A * ((3 : ℝ) ^ i * b) := by
    intro i hi
    induction i, hi using Int.leInduction with
    | base =>
      intro _
      refine ⟨w, subset_rfl, foShell_centre_le hnL h, ?_⟩
      rw [sub_self, abs_zero]
      exact mul_nonneg hA0 (mul_nonneg (zpow_nonneg zero_le_three _) hb0)
    | succ i hni ih =>
      intro hiL
      have hiL' : i ≤ L := by lia
      obtain ⟨c, hwc, hcq, hmean⟩ := ih hiL'
      have h3i : (0 : ℝ) < (3 : ℝ) ^ i := zpow_pos three_pos _
      have e3 : (3 : ℝ) ^ (i + 1) = 3 * (3 : ℝ) ^ i := by
        rw [zpow_add_one₀ (three_ne_zero' ℝ), mul_comm]
      set r : ℝ := ((3 : ℝ) ^ L - (3 : ℝ) ^ (i + 1)) / 2 with hr
      have hr0 : 0 ≤ r := by
        have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hiL
        linarith only [this, hr]
      set c' : Vec d := fun a ↦ max (q a - r) (min (q a + r) (c a)) with hc'
      have hc'q : ∀ a, |c' a - q a| ≤ r := fun a ↦ by
        have h1 : q a - r ≤ c' a := le_max_left _ _
        have h2 : c' a ≤ q a + r :=
          max_le (by linarith only [hr0]) (min_le_left _ _)
        rw [abs_le]
        constructor <;> linarith only [h1, h2]
      have hcc' : cube c i ⊆ cube c' (i + 1) := by
        refine foShell_cube_subset_of_le (by lia) fun a ↦ ?_
        have h1 := abs_le.1 (hcq a)
        have e : ((3 : ℝ) ^ (i + 1) - (3 : ℝ) ^ i) / 2 = (3 : ℝ) ^ i := by
          rw [e3]
          ring
        have hr' : ((3 : ℝ) ^ L - (3 : ℝ) ^ i) / 2 = r + (3 : ℝ) ^ i := by
          rw [hr, e3]
          ring
        rw [hr'] at h1
        rw [e, abs_le]
        rcases le_total (c a) (q a - r) with hlow | hlow
        · have : c' a = q a - r := max_eq_left ((min_le_right _ _).trans hlow)
          rw [this]
          constructor <;> linarith only [h1.1, h1.2, hlow, h3i]
        rcases le_total (c a) (q a + r) with hhigh | hhigh
        · have : c' a = c a := by
            simp only [hc', min_eq_right hhigh, max_eq_right hlow]
          rw [this, sub_self]
          constructor <;> linarith only [h3i]
        · have : c' a = q a + r := by
            simp only [hc', min_eq_left hhigh]
            exact max_eq_right (by linarith only [hr0])
          rw [this]
          constructor <;> linarith only [h1.1, h1.2, hhigh, h3i]
      have hc'sub : cube c' (i + 1) ⊆ cube q L := foShell_cube_subset_of_le hiL hc'q
      refine ⟨c', hwc.trans hcc', hc'q, ?_⟩
      have hosc := hb c' (i + 1) (hwc.trans hcc') hc'sub (by lia) hiL
      have hvol : (volume (cube c i)).toReal = ((3 : ℝ) ^ i) ^ d := (compare_cube_domain c i).2.2.2
      have h2 := (foShell_part_le hcc'
        (hφ.mono_measure (Measure.restrict_mono hc'sub le_rfl)) hosc).2 (3 ^ d)
        (by rw [hvol]; positivity) (by rw [hvol, e3, mul_pow])
      have h3' : |volumeAverage (cube c i) φ - volumeAverage (cube c' (i + 1)) φ| ≤
          Real.sqrt (3 ^ d) * ((3 : ℝ) ^ (i + 1) * b) := by
        refine abs_le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity)]
        exact h2
      refine (abs_sub_le _ (volumeAverage (cube c i) φ) _).trans
        ((add_le_add hmean h3').trans ?_)
      have hn : 0 ≤ Real.sqrt (3 ^ d) * ((3 : ℝ) ^ i * b) := by positivity
      rw [e3, hA]
      linarith only [hn]
  obtain ⟨c, -, hcq, hmean⟩ := key L hnL le_rfl
  have hsub : cube c L ⊆ cube q L := foShell_cube_subset_of_le le_rfl hcq
  have hvol : (volume (cube c L)).toReal = ((3 : ℝ) ^ L) ^ d := (compare_cube_domain c L).2.2.2
  have hosc := hb q L h subset_rfl hnL le_rfl
  have h2 := (foShell_part_le hsub hφ hosc).2 1 (by rw [hvol]; positivity)
    (by rw [hvol, one_mul])
  rw [one_mul] at h2
  have h3' := abs_le_of_sq_le_sq h2 (mul_nonneg (zpow_nonneg zero_le_three _) hb0)
  refine (abs_sub_le _ (volumeAverage (cube c L) φ) _).trans
    ((add_le_add hmean h3').trans_eq ?_)
  ring

/-- **`13:86-90`**: on a cube `W` of scale `n ≤ k` in `V`, the oscillation of `φ` about the
constant of a cell whose set `S_{k,y}` meets `W` is at most `C 3^k` times the oscillations. -/
theorem foShell_integral_sub_cell_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (xV : Vec d) (mV k : ℤ), k ≤ mV → ∀ φ : Vec d → ℝ,
      MemLp φ 2 (volume.restrict (cube xV mV)) → ∀ (w : Vec d) (n : ℤ), n ≤ k →
      cube w n ⊆ cube xV mV → ∀ b : ℝ, 0 ≤ b →
      (∀ q ∈ foCubes xV mV k w n, cubeOscillation (cube q.1 q.2) q.2 φ ≤ b) →
      ∀ y : Fin d → ℤ, (partitionSupport k y ∩ cube w n).Nonempty →
        (∫ p in cube w n, (φ p -
            volumeAverage (cube (latticePt k y) (k + 1) ∩ cube xV mV) φ) ^ 2) ≤
          C * ((3 : ℝ) ^ n) ^ d * ((3 : ℝ) ^ k * b) ^ 2 := by
  set D : ℝ := 2 * Real.sqrt (3 ^ d) + 1 with hD
  set N : ℝ := 36 ^ d with hN
  set M : ℝ := 9 ^ d * 81 + 4 * N * 81 + D ^ 2 * 81 + 1 with hM
  have hN0 : 0 < N := by positivity
  have hM0 : 0 < M := by positivity
  refine ⟨3 * (M + M + N * 81), by positivity,
    fun xV mV k hk φ hφ w n hnk hwV b hb0 hb y hmeet ↦ ?_⟩
  set V := cube xV mV with hV
  set W := cube w n with hW
  set Q := cube (latticePt k y) (k + 1) with hQ
  set E := Q ∩ V with hE
  set L := foPlus mV k with hL
  set c := volumeAverage E φ with hc
  have h3k : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos three_pos _
  have hkL : k ≤ L := le_min (by lia) hk
  have hLmV : L ≤ mV := min_le_right _ _
  have h3L : (3 : ℝ) ^ L ≤ 9 * (3 : ℝ) ^ k := by
    refine (zpow_le_zpow_right₀ (by norm_num) (min_le_left (k + 2) mV)).trans_eq ?_
    rw [zpow_add₀ (three_ne_zero' ℝ), mul_comm]
    norm_num
  have h3L0 : (0 : ℝ) < (3 : ℝ) ^ L := zpow_pos three_pos _
  have hWvol : (volume W).toReal = ((3 : ℝ) ^ n) ^ d := (compare_cube_domain w n).2.2.2
  have hWfin : volume W ≠ ⊤ := (compare_cube_domain w n).2.2.1
  obtain ⟨p, hpS, hpW⟩ := id hmeet
  have hnbhd : p ∈ foNbhd k W := by
    have h0 : (0 : ℝ) < (3 : ℝ) ^ (k + 1) := zpow_pos three_pos _
    exact ⟨p, hpW, 0, fun _ _ ↦ ⟨neg_lt_zero.2 h0, h0⟩, add_zero p⟩
  have hbig : ∀ z ∈ foCentres d L mV, p ∈ cube (xV + latticePt (L - 1) z) L →
      (xV + latticePt (L - 1) z, L) ∈ foCubes xV mV k w n := fun z hz hp ↦
    Or.inl ⟨rfl, ⟨z, hz, rfl⟩, p, hp, hnbhd⟩
  have hsize : ((3 : ℝ) ^ L) ^ d ≤ N * ((3 : ℝ) ^ k / 4) ^ d := by
    rw [hN, ← mul_pow]
    exact pow_le_pow_left₀ h3L0.le (by linarith only [h3L]) d
  have hLb : ∀ {K : ℝ}, 0 ≤ K → K * ((3 : ℝ) ^ L * b) ^ 2 ≤ K * 81 * ((3 : ℝ) ^ k * b) ^ 2 := by
    intro K hK
    have h : (3 : ℝ) ^ L * b ≤ 9 * ((3 : ℝ) ^ k * b) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h3L hb0
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg h3L0.le hb0) h 2)
      hK).trans_eq ?_
    ring
  -- the cube of `Q̃_{k^+}(V)` containing `Q_{k,y} ∩ V`
  have hEdiam : ∀ u ∈ E, ∀ v ∈ E, ‖u - v‖ ≤ (3 : ℝ) ^ (k + 1) := fun u hu v hv ↦ by
    have h1 := mem_cube_iff_norm_sub_lt.1 hu.1
    have h2 := mem_cube_iff_norm_sub_lt.1 hv.1
    have h := norm_sub_le_norm_sub_add_norm_sub u (latticePt k y) v
    rw [norm_sub_rev (latticePt k y) v] at h
    linarith only [h, h1, h2]
  obtain ⟨z, hz, hEz⟩ := foShell_exists_superset (k := k) (S := E) Set.inter_subset_right hEdiam
  rw [← hL] at hz hEz
  set qh := xV + latticePt (L - 1) z with hqh
  have hqhV : cube qh L ⊆ V := foCentres_cube_subset hz xV
  have hφqh : MemLp φ 2 (volume.restrict (cube qh L)) :=
    hφ.mono_measure (Measure.restrict_mono hqhV le_rfl)
  have hpE : p ∈ E := ⟨AnomalousScaling.TwoLevel.partitionSupport_subset_cube k y hpS, hwV hpW⟩
  have hoscqh : cubeOscillation (cube qh L) L φ ≤ b := hb _ (hbig z hz (hEz hpE))
  have hEvol : ((3 : ℝ) ^ k / 4) ^ d ≤ (volume E).toReal :=
    AnomalousScaling.TwoLevel.chain_volume_cell_inter_box (AnomalousScaling.TwoLevel.isBox_cube xV mV) hk
      ⟨p, hpS, hwV hpW⟩
  have hEpos : 0 < (volume E).toReal := (pow_pos (div_pos h3k four_pos) d).trans_le hEvol
  set m₁ := volumeAverage (cube qh L) φ with hm₁
  have h1 : (m₁ - c) ^ 2 ≤ N * 81 * ((3 : ℝ) ^ k * b) ^ 2 := by
    have h := (foShell_part_le hEz hφqh hoscqh).2 N hEpos
      (hsize.trans (mul_le_mul_of_nonneg_left hEvol hN0.le))
    rw [sub_sq_comm]
    exact h.trans (hLb hN0.le)
  -- a constant close to `φ` on `W` and to the mean on the large cube
  obtain ⟨m, hmW, hmm⟩ : ∃ m : ℝ,
      (∫ u in W, (φ u - m) ^ 2) ≤ M * ((3 : ℝ) ^ n) ^ d * ((3 : ℝ) ^ k * b) ^ 2 ∧
        (m - m₁) ^ 2 ≤ M * ((3 : ℝ) ^ k * b) ^ 2 := by
    have hMa : 9 ^ d * 81 ≤ M := by
      have : 0 ≤ 4 * N * 81 + D ^ 2 * 81 := by positivity
      linarith only [this, hM]
    have hMb : 4 * N * 81 ≤ M := by
      have : 0 ≤ 9 ^ d * 81 + D ^ 2 * 81 := by positivity
      linarith only [this, hM]
    have hMc : D ^ 2 * 81 ≤ M := by
      have : 0 ≤ 9 ^ d * 81 + 4 * N * 81 := by positivity
      linarith only [this, hM]
    have hM1 : 1 ≤ M := by
      have : 0 ≤ 9 ^ d * 81 + 4 * N * 81 + D ^ 2 * 81 := by positivity
      linarith only [this, hM]
    have hX : 0 ≤ ((3 : ℝ) ^ k * b) ^ 2 := sq_nonneg _
    rcases hnk.eq_or_lt with hn | hn
    · have hWdiam : ∀ u ∈ W, ∀ v ∈ W, ‖u - v‖ ≤ (3 : ℝ) ^ (k + 1) := fun u hu v hv ↦ by
        have h1 := mem_cube_iff_norm_sub_lt.1 hu
        have h2 := mem_cube_iff_norm_sub_lt.1 hv
        have h := norm_sub_le_norm_sub_add_norm_sub u w v
        rw [norm_sub_rev w v] at h
        have h3n : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ (k + 1) :=
          zpow_le_zpow_right₀ (by norm_num) (by lia)
        linarith only [h, h1, h2, h3n]
      obtain ⟨z', hz', hWz⟩ := foShell_exists_superset (k := k) (S := W) hwV hWdiam
      rw [← hL] at hz' hWz
      set q' := xV + latticePt (L - 1) z' with hq'
      have hq'V : cube q' L ⊆ V := foCentres_cube_subset hz' xV
      have hφq' : MemLp φ 2 (volume.restrict (cube q' L)) :=
        hφ.mono_measure (Measure.restrict_mono hq'V le_rfl)
      have hoscq' : cubeOscillation (cube q' L) L φ ≤ b := hb _ (hbig z' hz' (hWz hpW))
      refine ⟨volumeAverage (cube q' L) φ, ?_, ?_⟩
      · refine (foShell_part_le hWz hφq' hoscq').1.trans ?_
        refine (hLb (by positivity)).trans (mul_le_mul_of_nonneg_right ?_ hX)
        have h9 : ((3 : ℝ) ^ L) ^ d ≤ 9 ^ d * ((3 : ℝ) ^ n) ^ d := by
          rw [← mul_pow, hn]
          exact pow_le_pow_left₀ h3L0.le h3L d
        refine (mul_le_mul_of_nonneg_right h9 (by norm_num : (0 : ℝ) ≤ 81)).trans ?_
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right hMa (by positivity)
      · set Z := Q ∩ W with hZ
        have hZvol : ((3 : ℝ) ^ k / 4) ^ d ≤ (volume Z).toReal :=
          AnomalousScaling.TwoLevel.chain_volume_cell_inter_box (AnomalousScaling.TwoLevel.isBox_cube w n) (by lia) hmeet
        have hZpos : 0 < (volume Z).toReal := (pow_pos (div_pos h3k four_pos) d).trans_le hZvol
        have hZN := hsize.trans (mul_le_mul_of_nonneg_left hZvol hN0.le)
        have ha := ((foShell_part_le (A := Z) (Set.inter_subset_right.trans hWz) hφq' hoscq').2 N
          hZpos hZN).trans (hLb hN0.le)
        have hc' := ((foShell_part_le (A := Z)
          ((Set.inter_subset_inter_right _ hwV).trans hEz) hφqh hoscqh).2 N hZpos hZN).trans
          (hLb hN0.le)
        rw [← hm₁] at hc'
        have h4 : (volumeAverage (cube q' L) φ - m₁) ^ 2 ≤
            4 * N * 81 * ((3 : ℝ) ^ k * b) ^ 2 := by
          nlinarith only [ha, hc', sq_nonneg ((volumeAverage Z φ - volumeAverage (cube q' L) φ) +
            (volumeAverage Z φ - m₁))]
        exact h4.trans (mul_le_mul_of_nonneg_right hMb hX)
    · have hWQ : W ⊆ Q := by
        intro u hu
        rw [AnomalousScaling.TwoLevel.chain_mem_cell]
        intro a
        have h1 := AnomalousScaling.TwoLevel.chain_mem_support.1 hpS a
        have h2 := (norm_le_pi_norm (u - w) a).trans_lt (mem_cube_iff_norm_sub_lt.1 hu)
        have h3 := (norm_le_pi_norm (p - w) a).trans_lt (mem_cube_iff_norm_sub_lt.1 hpW)
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt] at h2 h3
        rw [abs_le] at h1
        have h3n : (3 : ℝ) ^ n * 3 ≤ (3 : ℝ) ^ k := by
          rw [← zpow_add_one₀ (three_ne_zero' ℝ)]
          exact zpow_le_zpow_right₀ (by norm_num) (by lia)
        rw [abs_lt]
        constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h3n, h3k]
      have hWqh : W ⊆ cube qh L := (Set.subset_inter hWQ hwV).trans hEz
      have hmemW : (w, n) ∈ foCubes xV mV k w n :=
        Or.inr ⟨hn, subset_rfl, hwV, le_rfl, (hnk.trans hkL)⟩
      refine ⟨volumeAverage W φ, ?_, ?_⟩
      · refine (foShell_part_le subset_rfl
          (hφ.mono_measure (Measure.restrict_mono hwV le_rfl)) (hb _ hmemW)).1.trans ?_
        have h3n : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ k := zpow_le_zpow_right₀ (by norm_num) hnk
        have h : ((3 : ℝ) ^ n * b) ^ 2 ≤ ((3 : ℝ) ^ k * b) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (zpow_nonneg zero_le_three _) hb0)
            (mul_le_mul_of_nonneg_right h3n hb0) 2
        refine (mul_le_mul_of_nonneg_left h (by positivity)).trans
          (mul_le_mul_of_nonneg_right ?_ hX)
        exact le_mul_of_one_le_left (by positivity) hM1
      · have h := foShell_chain (hnk.trans hkL) hWqh hφqh hb0 fun c' i h1 h2 h3 h4 ↦
          hb (c', i) (Or.inr ⟨hn, h1, h2.trans hqhV, h3, h4⟩)
        have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
        rw [sq_abs, mul_pow, ← hD, ← hm₁] at h'
        exact (h'.trans (hLb (sq_nonneg D))).trans (mul_le_mul_of_nonneg_right hMc hX)
  -- conclusion
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.2 hWfin
  have hφW : MemLp φ 2 (volume.restrict W) := hφ.mono_measure (Measure.restrict_mono hwV le_rfl)
  have hint : ∀ a : ℝ, Integrable (fun u ↦ (φ u - a) ^ 2) (volume.restrict W) := fun a ↦
    (hφW.sub (memLp_const a)).integrable_sq
  set K : ℝ := (m - m₁) ^ 2 + (m₁ - c) ^ 2 with hK
  have hpt : ∀ u, (φ u - c) ^ 2 ≤ 3 * (φ u - m) ^ 2 + 3 * K := fun u ↦ by
    rw [hK]
    nlinarith only [sq_nonneg ((φ u - m) - (m - m₁)), sq_nonneg ((m - m₁) - (m₁ - c)),
      sq_nonneg ((φ u - m) - (m₁ - c))]
  have h2 := integral_mono (hint c) (((hint m).const_mul 3).add (integrable_const (3 * K))) hpt
  rw [integral_add' ((hint m).const_mul 3) (integrable_const _), integral_const_mul,
    integral_const, measureReal_restrict_apply_univ, measureReal_def, hWvol, smul_eq_mul] at h2
  have hKle : K ≤ (M + N * 81) * ((3 : ℝ) ^ k * b) ^ 2 := by
    rw [hK, add_mul]
    exact add_le_add hmm h1
  have hv : 0 ≤ ((3 : ℝ) ^ n) ^ d := by positivity
  have h3' := mul_le_mul_of_nonneg_left hKle hv
  refine h2.trans ?_
  linarith only [hmW, h3']

end AnomalousScaling.FirstOrder
