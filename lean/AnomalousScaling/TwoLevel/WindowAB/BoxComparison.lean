module

public import AnomalousScaling.TwoLevel.Defs.Partition
public import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import AnomalousScaling.TwoLevel.Window.Oscillation
import Mathlib.Algebra.Order.Round

/-!
# Off-grid boxes in an affine window

The geometry in AZ (09:289–291) transfers oscillation bounds from lattice-centred
windows to every box, up to a dimension-dependent factor.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem windowAB_grid_cover {z x : Vec d} {m k : ℤ} (hkm : k ≤ m)
    (hx : x ∈ cube z m) :
    ∃ j : Fin d → ℤ, ∃ y ∈ cube z m,
      y = z + (3 : ℝ) ^ k • (fun a ↦ (j a : ℝ)) ∧ ∀ a, |x a - y a| ≤ (3 : ℝ) ^ k / 2 := by
  let a := (3 : ℝ) ^ k
  let N := (3 : ℤ) ^ (m - k).toNat
  have ha : 0 < a := zpow_pos three_pos _
  have hN : Odd N := (show Odd (3 : ℤ) by decide).pow
  obtain ⟨K, hK⟩ := hN
  have hscale : (3 : ℝ) ^ m = a * (N : ℝ) := by
    nth_rw 1 [show m = k + ((m - k).toNat : ℤ) by omega]
    rw [zpow_add₀ three_ne_zero, zpow_natCast]
    simp only [N, a, Int.cast_pow, Int.cast_ofNat]
  let j := fun b ↦ round ((x b - z b) / a)
  let y := z + a • (fun b ↦ (j b : ℝ))
  have hdist (b : Fin d) : |x b - y b| ≤ a / 2 := by
    have hr := abs_sub_round ((x b - z b) / a)
    have hsub : x b - y b = a * ((x b - z b) / a - (j b : ℝ)) := by
      change x b - (z b + a * (j b : ℝ)) = _
      field_simp
      ring
    rw [hsub, abs_mul, abs_of_pos ha]
    simpa only [← mul_div_assoc, mul_one, j] using mul_le_mul_of_nonneg_left hr ha.le
  refine ⟨j, y, ?_, rfl, hdist⟩
  rw [chain_cube_eq_pi] at hx ⊢
  intro b hb
  have hxb := hx b hb
  rw [Set.mem_Ioo, hscale] at hxb ⊢
  have hK' : (N : ℝ) = 2 * (K : ℝ) + 1 := by exact_mod_cast hK
  have hsub : y b = z b + a * (j b : ℝ) := rfl
  have hd := abs_le.mp (hdist b)
  have hlo : (-(K : ℝ) - 1) < (j b : ℝ) := by
    apply (mul_lt_mul_iff_of_pos_left ha).1
    rw [hsub] at hd
    rw [hK'] at hxb
    nlinarith only [hxb.1, hd.2]
  have hhi : (j b : ℝ) < (K : ℝ) + 1 := by
    apply (mul_lt_mul_iff_of_pos_left ha).1
    rw [hsub] at hd
    rw [hK'] at hxb
    nlinarith only [hxb.2, hd.1]
  have hlo' : -K - 1 < j b := by exact_mod_cast hlo
  have hhi' : j b < K + 1 := by exact_mod_cast hhi
  have hlow : -(K : ℝ) ≤ (j b : ℝ) := by exact_mod_cast (show -K ≤ j b by omega)
  have hhigh : (j b : ℝ) ≤ K := by exact_mod_cast (show j b ≤ K by omega)
  rw [hsub, hK']
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hlow ha.le, ha]
  · linarith only [mul_le_mul_of_nonneg_left hhigh ha.le, ha]

private theorem windowAB_box_volume {B : Set (Vec d)} {i : ℤ} (hB : IsBox B i) :
    ((3 : ℝ) ^ i / 4) ^ d ≤ (volume B).toReal ∧ (volume B).toReal ≤ ((3 : ℝ) ^ i) ^ d := by
  obtain ⟨a, b, rfl, hab⟩ := hB
  have hp : (0 : ℝ) ≤ (3 : ℝ) ^ i / 4 := by positivity
  have hlen k := hp.trans (hab k).1
  rw [Real.volume_pi_Ioo_toReal fun k ↦ sub_nonneg.mp (hlen k)]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    And.intro
      (Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ ↦ hp) (fun k _ ↦ (hab k).1))
      (Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ ↦ hlen _) (fun k _ ↦ (hab k).2))

private theorem windowAB_compare_boxes {U B : Set (Vec d)} {i j : ℤ}
    (hU : IsBox U j) (hB : IsBox B i) (hsub : B ⊆ U) (hij : j ≤ i + 1)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U)) :
    cubeOscillation B i f ≤ 3 * Real.sqrt (12 ^ d) * cubeOscillation U j f := by
  have h3 : 0 < (3 : ℝ) ^ i := zpow_pos three_pos _
  have hji : (3 : ℝ) ^ j ≤ 3 * (3 : ℝ) ^ i := by
    rw [← zpow_one_add₀ three_ne_zero]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hspan : (3 : ℝ) ^ (j - i) ≤ 3 := by
    have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show j - i ≤ 1 by omega)
    simpa only [zpow_one] using h
  have hvol : (volume U).toReal / (volume B).toReal ≤ 12 ^ d := by
    apply (div_le_iff₀ hB.volume_toReal_pos).2
    refine (windowAB_box_volume hU).2.trans ?_
    have hpow := pow_le_pow_left₀ (zpow_nonneg three_pos.le j) hji d
    calc
      _ ≤ (3 * (3 : ℝ) ^ i) ^ d := hpow
      _ = 12 ^ d * (((3 : ℝ) ^ i / 4) ^ d) := by rw [← mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (windowAB_box_volume hB).1 (by positivity)
  have hM : 0 ≤ cubeOscillation U j f :=
    mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)
  exact (cubeOscillation_le_of_subset_box hU hB hsub hf).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul hspan (Real.sqrt_le_sqrt hvol)
      (Real.sqrt_nonneg _) (by norm_num)) hM)

/-- A bound on the grid-centred windows propagates to all boxes of scale at least
`c' - 1`. Here the grid is written relative to the centre of the domain. -/
theorem two_window_box_bound {z : Vec d} {m c' : ℤ} (hc : c' < m) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (cube z m))) {Z : ℝ}
    (hgrid : ∀ (j : Fin d → ℤ), let y := z + (3 : ℝ) ^ (c' - 2) • (fun a ↦ (j a : ℝ))
      y ∈ cube z m → ∀ l ∈ Set.Icc c' m, cubeOscillation (cube y l ∩ cube z m) l f ≤ Z)
    {B : Set (Vec d)} {i : ℤ} (hB : IsBox B i) (hsub : B ⊆ cube z m) (hi : c' - 1 ≤ i) :
    cubeOscillation B i f ≤ 3 * Real.sqrt (12 ^ d) *
      max Z (cubeOscillation (cube z m) m f) := by
  by_cases him : m ≤ i
  · exact (windowAB_compare_boxes (isBox_cube z m) hB hsub (by omega) hf).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  have hBox := hB
  obtain ⟨lo, up, hU, hlen⟩ := hB
  let x : Vec d := fun a ↦ (lo a + up a) / 2
  have hxB : x ∈ B := by
    rw [hU]
    intro a _
    have h : 0 < (3 : ℝ) ^ i := zpow_pos three_pos _
    exact ⟨by dsimp only [x]; linarith only [(hlen a).1, h],
      by dsimp only [x]; linarith only [(hlen a).1, h]⟩
  obtain ⟨j, y, hy, hey, hd⟩ := windowAB_grid_cover (k := c' - 2) (by omega) (hsub hxB)
  have hBsub : B ⊆ cube y (i + 1) ∩ cube z m := by
    intro w hw
    refine ⟨?_, hsub hw⟩
    rw [hU] at hw
    rw [chain_cube_eq_pi]
    intro a ha
    have hwa : lo a < w a ∧ w a < up a := hw a ha
    have h3 : 0 < (3 : ℝ) ^ i := zpow_pos three_pos _
    have hsc : (3 : ℝ) ^ (c' - 2) ≤ (3 : ℝ) ^ i :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hnext : (3 : ℝ) ^ (i + 1) = 3 * (3 : ℝ) ^ i := by rw [zpow_add_one₀ three_ne_zero, mul_comm]
    have hda := abs_le.mp (hd a)
    simp only [x] at hda
    rw [Set.mem_Ioo, hnext]
    exact ⟨by linarith only [hwa.1, hda.1, (hlen a).2, hsc, h3],
      by linarith only [hwa.2, hda.2, (hlen a).2, hsc, h3]⟩
  have hbox : IsBox (cube y (i + 1) ∩ cube z m) (i + 1) := by
    simpa only [min_eq_left (show i + 1 ≤ m by omega)] using isBox_cube_inter hy (i + 1)
  have hF := hf.mono_measure (Measure.restrict_mono
    (Set.inter_subset_right : cube y (i + 1) ∩ cube z m ⊆ cube z m) le_rfl)
  have hG := hgrid j (hey ▸ hy) (i + 1) ⟨by omega, by omega⟩
  rw [← hey] at hG
  exact (windowAB_compare_boxes hbox hBox hBsub le_rfl hF).trans
    (mul_le_mul_of_nonneg_left (hG.trans (le_max_left _ _)) (by positivity))

/-- The box bound also controls the averaged oscillation at those scales. -/
theorem two_window_averaged_le_of_boxes {z : Vec d} {m k : ℤ} (hkm : k ≤ m)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (cube z m))) {Z : ℝ} (hZ : 0 ≤ Z)
    (hboxes : ∀ (B : Set (Vec d)) (i : ℤ), IsBox B i → B ⊆ cube z m → k ≤ i →
      cubeOscillation B i f ≤ Z)
    {U : Set (Vec d)} {j l : ℤ} (hU : IsBox U j) (hsub : U ⊆ cube z m) (hl : k ≤ l) :
    averagedOscillation z m l f U ≤ Z := by
  let G := fun x ↦ cubeOscillation (cube x l ∩ cube z m) (min l m) f ^ 2
  have hint : IntegrableOn G U := integrableOn_sq_cubeOscillation_cube_inter z m l hf hsub
  have hconst : IntegrableOn (fun _ : Vec d ↦ Z ^ 2) U :=
    integrableOn_const (hU.isBounded.measure_lt_top.ne)
  have hle (x : Vec d) (hx : x ∈ U) : G x ≤ Z ^ 2 := by
    have h := hboxes _ _ (isBox_cube_inter (hsub hx) l) Set.inter_subset_right (le_min hl hkm)
    exact pow_le_pow_left₀ (mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)) h 2
  have hmono := setIntegral_mono_on hint hconst hU.measurableSet hle
  have havg : volumeAverage U G ≤ Z ^ 2 := by
    unfold volumeAverage
    refine (mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 ENNReal.toReal_nonneg)).trans_eq ?_
    rw [setIntegral_const, measureReal_def, smul_eq_mul, inv_mul_cancel_left₀ hU.volume_toReal_pos.ne']
  exact (Real.sqrt_le_sqrt havg).trans_eq (Real.sqrt_sq hZ)

end AnomalousScaling.TwoLevel
