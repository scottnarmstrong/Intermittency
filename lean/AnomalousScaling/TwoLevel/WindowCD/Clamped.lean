module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.HomogDet.Besov

/-!
# Clamped cubes and the averaging of local integrals

The geometry of AZ Lemma 9.5(d) (`l.two.window`, 09:299–311): the lattice centres `y` of scale
`l` whose cube of scale `l + 1` lies in `Ξ`, the choice of such a cube around a point of `Ξ`, and
the exchange of the average over the point with the integral over the cube.
-/

public section

open MeasureTheory Homogenization
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- The centres `y ∈ z + 3^l ℤ^d` of the clamped cubes `y + □_{l+1} ⊆ z + □_m`. -/
noncomputable def twoCDCentres (z : Vec d) (l m : ℤ) : Finset (Vec d) := by
  classical
  exact ((finite_cellIndex d l m).toFinset.image
    fun n ↦ z + (3 : ℝ) ^ l • fun a ↦ (n a : ℝ)).filter fun y ↦ cube y (l + 1) ⊆ cube z m

theorem twoCD_mem_centres {z y : Vec d} {l m : ℤ} :
    y ∈ twoCDCentres z l m ↔ (∃ n ∈ cellIndex d l m, z + (3 : ℝ) ^ l • (fun a ↦ (n a : ℝ)) = y) ∧
      cube y (l + 1) ⊆ cube z m := by
  classical
  simp only [twoCDCentres, Finset.mem_filter, Finset.mem_image, Set.Finite.mem_toFinset]

theorem twoCD_card_centres_le (z : Vec d) {l m : ℤ} (hlm : l ≤ m) :
    (twoCDCentres z l m).card ≤ 3 ^ (d * (m - l).toNat) := by
  classical
  have h : (finite_cellIndex d l m).toFinset.card = 3 ^ (d * (m - l).toNat) := by
    rw [← Set.ncard_eq_toFinset_card _ (finite_cellIndex d l m), ncard_cellIndex_eq hlm]
    have hscale : (originCube d m).scale = m := rfl
    rw [descendantsAtScale_eq_descendantsAtDepth (originCube d m) (hscale ▸ hlm),
      descendantsAtDepth_card, hscale, ← pow_mul]
  rw [← h]
  unfold twoCDCentres
  exact (Finset.card_filter_le _ _).trans Finset.card_image_le

private theorem twoCD_mem_cube {x w : Vec d} {l : ℤ} :
    w ∈ cube x l ↔ ∀ a, |w a - x a| < (3 : ℝ) ^ l / 2 := by
  rw [chain_cube_eq_pi, Set.mem_univ_pi]
  refine forall_congr' fun a ↦ ?_
  rw [Set.mem_Ioo, abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith only [h1, h2]

/-- One coordinate of the clamping: `K = (3^{m-l} - 3)/2`. -/
private theorem twoCD_clamp {K : ℤ} (hK : 0 ≤ K) {t : ℝ} (ht : |t| < K + 3 / 2) :
    ∃ n : ℤ, |n| ≤ K ∧ |t - n| < 3 / 2 ∧
      ∀ s : ℝ, |s - t| < 1 / 2 → |s| < K + 3 / 2 → |s - n| < 3 / 2 := by
  have hr := abs_le.1 (abs_sub_round t)
  have ht' := abs_lt.1 ht
  have hKr : (0 : ℝ) ≤ K := by exact_mod_cast hK
  rcases lt_or_ge (round t) (-K) with h | h
  · have h' : (round t : ℝ) ≤ -K - 1 := by exact_mod_cast (show round t ≤ -K - 1 by omega)
    refine ⟨-K, by rw [abs_neg, abs_of_nonneg hK], ?_, fun s hs hs' ↦ ?_⟩
    · push_cast
      exact abs_lt.2 ⟨by linarith only [ht'.1], by linarith only [h', hr.2]⟩
    · push_cast
      have h1 := abs_lt.1 hs
      have h2 := abs_lt.1 hs'
      exact abs_lt.2 ⟨by linarith only [h2.1], by linarith only [h', hr.2, h1.2]⟩
  rcases le_or_gt (round t) K with h2 | h2
  · refine ⟨round t, abs_le.2 ⟨h, h2⟩, (abs_sub_round t).trans_lt (by norm_num), fun s hs _ ↦ ?_⟩
    have h1 := abs_lt.1 hs
    exact abs_lt.2 ⟨by linarith only [hr.1, h1.1], by linarith only [hr.2, h1.2]⟩
  · have h' : (K : ℝ) + 1 ≤ round t := by exact_mod_cast (show K + 1 ≤ round t by omega)
    refine ⟨K, (abs_of_nonneg hK).le, ?_, fun s hs hs' ↦ ?_⟩
    · exact abs_lt.2 ⟨by linarith only [h', hr.1], by linarith only [ht'.2]⟩
    · have h1 := abs_lt.1 hs
      have h3 := abs_lt.1 hs'
      exact abs_lt.2 ⟨by linarith only [h', hr.1, h1.1], by linarith only [h3.2]⟩

/-- Around every point `x'` of `Ξ` there is a clamped cube containing `(x' + □_l) ∩ Ξ` and
contained in `x' + □_{l+2}`. -/
theorem twoCD_exists_centre {z x' : Vec d} {l m : ℤ} (hlm : l < m) (hx : x' ∈ cube z m) :
    ∃ y ∈ twoCDCentres z l m, cube x' l ∩ cube z m ⊆ cube y (l + 1) ∧
      cube y (l + 1) ⊆ cube x' (l + 2) := by
  set b : ℝ := (3 : ℝ) ^ l with hb
  have hb0 : 0 < b := zpow_pos three_pos _
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℤ, 0 ≤ K ∧ 2 * K + 3 = 3 ^ (m - l).toNat := by
    have hodd : Odd ((3 : ℤ) ^ (m - l).toNat) := Odd.pow (by decide)
    obtain ⟨k, hk⟩ := hodd
    have h3 : (3 : ℤ) ^ 1 ≤ 3 ^ (m - l).toNat := pow_le_pow_right₀ (by norm_num) (by omega)
    exact ⟨k - 1, by omega, by omega⟩
  have hm : (3 : ℝ) ^ m / 2 = (K + 3 / 2) * b := by
    have h1 : (3 : ℝ) ^ m = (3 : ℝ) ^ (m - l).toNat * b := by
      rw [hb, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ three_ne_zero,
        sub_add_cancel]
    have h2 : (3 : ℝ) ^ (m - l).toNat = 2 * (K : ℝ) + 3 := by exact_mod_cast hK.symm
    rw [h1, h2]
    ring
  have hl1 : (3 : ℝ) ^ (l + 1) / 2 = 3 / 2 * b := by
    rw [zpow_add_one₀ three_ne_zero]
    ring
  have hl2 : (3 : ℝ) ^ (l + 2) / 2 = 9 / 2 * b := by
    rw [zpow_add₀ three_ne_zero, ← hb, zpow_two]
    ring
  have hdiv (w : Vec d) (a : Fin d) : (w a - z a) / b * b = w a - z a := div_mul_cancel₀ _ hb0.ne'
  have habs (s r : ℝ) : |s| < r ↔ |s * b| < r * b := by
    rw [abs_mul, abs_of_pos hb0, mul_lt_mul_iff_left₀ hb0]
  have hx' := twoCD_mem_cube.1 hx
  have ht (a : Fin d) : |(x' a - z a) / b| < K + 3 / 2 := by
    rw [habs, hdiv, ← hm]
    exact hx' a
  choose n hn hnt hns using fun a ↦ twoCD_clamp hK0 (ht a)
  let y : Vec d := z + b • fun a ↦ (n a : ℝ)
  have hy (a : Fin d) : y a = z a + b * n a := rfl
  have hyz : cube y (l + 1) ⊆ cube z m := by
    intro w hw
    rw [twoCD_mem_cube] at hw ⊢
    intro a
    have h1 := hw a
    rw [hl1, hy] at h1
    have h2 : |b * (n a : ℝ)| ≤ K * b := by
      rw [abs_mul, abs_of_pos hb0, mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn a) hb0.le
    rw [hm]
    have h3 := abs_lt.1 h1
    have h4 := abs_le.1 h2
    exact abs_lt.2 ⟨by linarith only [h3.1, h4.1], by linarith only [h3.2, h4.2]⟩
  have hmem : n ∈ cellIndex d l m := by
    change (b • fun a ↦ (n a : ℝ)) ∈ openCubeSet (originCube d m)
    rw [mem_openCubeSet_originCube_iff]
    intro a
    have h2 : |b * (n a : ℝ)| < (3 : ℝ) ^ m / 2 := by
      rw [abs_mul, abs_of_pos hb0, mul_comm, hm]
      have : |(n a : ℝ)| ≤ K := by exact_mod_cast hn a
      exact mul_lt_mul_of_pos_right (by linarith only [this]) hb0
    have h3 := abs_lt.1 h2
    simp only [Pi.smul_apply, smul_eq_mul]
    constructor <;> linarith only [h3.1, h3.2]
  refine ⟨y, twoCD_mem_centres.2 ⟨⟨n, hmem, rfl⟩, hyz⟩, ?_, ?_⟩
  · intro w hw
    rw [twoCD_mem_cube]
    intro a
    have h1 := twoCD_mem_cube.1 hw.1 a
    have h2 := twoCD_mem_cube.1 hw.2 a
    have hs : |(w a - z a) / b - (x' a - z a) / b| < 1 / 2 := by
      rw [habs, sub_mul, hdiv, hdiv, sub_sub_sub_cancel_right, one_div_mul_eq_div]
      exact h1
    have hs' : |(w a - z a) / b| < K + 3 / 2 := by
      rw [habs, hdiv, ← hm]
      exact h2
    have h := (habs _ _).1 (hns a _ hs hs')
    rw [sub_mul, hdiv] at h
    rw [hl1, hy, ← sub_sub, mul_comm b]
    exact h
  · intro w hw
    rw [twoCD_mem_cube] at hw ⊢
    intro a
    have h1 := hw a
    rw [hl1, hy] at h1
    have h2 := (habs _ _).1 (hnt a)
    rw [sub_mul, hdiv] at h2
    have h3 := abs_lt.1 h1
    have h4 := abs_lt.1 h2
    rw [hl2]
    exact abs_lt.2 ⟨by linarith only [h3.1, h4.2, hb0], by linarith only [h3.2, h4.1, hb0]⟩

/-- Averaging local integrals over the points of `U` costs the volume of the local cube. -/
theorem twoCD_lintegral_local_le {U Ξ S : Set (Vec d)} (hS : MeasurableSet S) (r : ℤ)
    (hΞ : MeasurableSet Ξ) (hU : MeasurableSet U) (hsub : ∀ x ∈ U, cube x r ∩ Ξ ⊆ S)
    {g : Vec d → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict S)) :
    ∫⁻ x in U, ∫⁻ w in cube x r ∩ Ξ, g w ≤
      volume (openCubeSet (originCube d r)) * ∫⁻ w in S, g w := by
  let G := hg.mk g
  have hG : Measurable G := hg.measurable_mk
  let Q := openCubeSet (originCube d r)
  have hQ : MeasurableSet Q := (isOpen_openCubeSet _).measurableSet
  let F : Vec d → Vec d → ℝ≥0∞ := fun x w ↦ S.indicator G w * Q.indicator 1 (w - x)
  have hF : Measurable (Function.uncurry F) :=
    ((hG.indicator hS).comp measurable_snd).mul
      ((measurable_one.indicator hQ).comp (measurable_snd.sub measurable_fst))
  have hcube (x : Vec d) : MeasurableSet (cube x r) := (isBox_cube x r).measurableSet
  have hinner (x : Vec d) (hx : x ∈ U) : ∫⁻ w in cube x r ∩ Ξ, g w ≤ ∫⁻ w, F x w := by
    rw [lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset (hsub x hx) hg.ae_eq_mk),
      ← lintegral_indicator ((hcube x).inter hΞ)]
    refine lintegral_mono fun w ↦ ?_
    by_cases hw : w ∈ cube x r ∩ Ξ
    · have hwQ : w - x ∈ Q := by
        have h := hw.1
        rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at h
        exact h
      simp only [F, Set.indicator_of_mem hw, Set.indicator_of_mem (hsub x hx hw),
        Set.indicator_of_mem hwQ, Pi.one_apply, mul_one, G, le_refl]
    · simp only [Set.indicator_of_notMem hw, zero_le]
  calc
    _ ≤ ∫⁻ x in U, ∫⁻ w, F x w := lintegral_mono_ae (ae_restrict_of_forall_mem hU hinner)
    _ ≤ ∫⁻ x, ∫⁻ w, F x w := setLIntegral_le_lintegral _ _
    _ = ∫⁻ w, ∫⁻ x, F x w := lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ w, volume Q * S.indicator G w := by
      refine lintegral_congr fun w ↦ ?_
      simp only [F]
      rw [lintegral_const_mul _ (f := fun x ↦ Q.indicator (1 : Vec d → ℝ≥0∞) (w - x))
          ((measurable_one.indicator hQ).comp (measurable_const.sub measurable_id)),
        lintegral_sub_left_eq_self (Q.indicator (1 : Vec d → ℝ≥0∞)) w,
        lintegral_indicator_one hQ, mul_comm]
    _ = volume Q * ∫⁻ w in S, g w := by
      rw [lintegral_const_mul _ (hG.indicator hS), lintegral_indicator hS,
        lintegral_congr_ae hg.ae_eq_mk]

end AnomalousScaling.TwoLevel
