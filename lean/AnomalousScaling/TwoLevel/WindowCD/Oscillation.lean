module

public import AnomalousScaling.TwoLevel.WindowCD.Clamped
public import AnomalousScaling.TwoLevel.Defs.Partition
public import AnomalousScaling.Root.ExpB.CubeFamilies
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section4.Support.NormalizedL2
import AnomalousScaling.TwoLevel.WindowCD.Energy
import AnomalousScaling.TwoLevel.WindowAB.Poincare
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import AnomalousScaling.TwoLevel.Window.Oscillation
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-!
# Oscillations of the solution below the root scale

The deterministic estimate of AZ Lemma 9.5(d) (`l.two.window`, 09:299–318): the coarse Poincaré
inequality on clamped cubes and averaging below the root scale, and the bound of part (b) at the
remaining scales.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open AnomalousScaling.Root
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem twoCD_box_volume {U : Set (Vec d)} {i : ℤ} (hU : IsBox U i) :
    ((3 : ℝ) ^ i / 4) ^ d ≤ (volume U).toReal ∧ (volume U).toReal ≤ ((3 : ℝ) ^ i) ^ d := by
  obtain ⟨a, b, rfl, h⟩ := hU
  have h3 : (0 : ℝ) < (3 : ℝ) ^ i := zpow_pos three_pos _
  rw [Real.volume_pi_Ioo_toReal fun k ↦ by linarith only [h3, (h k).1]]
  have hpow (c : ℝ) : c ^ d = ∏ _k : Fin d, c := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow, hpow]
  exact ⟨Finset.prod_le_prod₀ (fun _ _ ↦ (div_pos h3 four_pos).le) fun k _ ↦ (h k).1,
    Finset.prod_le_prod₀ (fun k _ ↦ (div_pos h3 four_pos).le.trans (h k).1) fun k _ ↦ (h k).2⟩

/-- The coarse Poincaré inequality on the clamped cubes, averaged over the points of
`Ξ_k(x) = (x + □_k) ∩ Ξ`. -/
private theorem twoCD_averaged_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (z x : Vec d) (m l k : ℤ),
      x ∈ cube z m → l + 2 ≤ m → l + 3 ≤ k →
      ∀ u : H1Function (cube z m),
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z m) u 0 →
      ∀ Λ : ℝ, 0 ≤ Λ → (∀ y ∈ twoCDCentres z l m,
        (lowerEllipticity (1 / 8) (.finite 2) 1 y (l + 1) (coeffField M.nu m ω))⁻¹ ≤ Λ) →
      averagedOscillation z m l u.toFun (cube x k ∩ cube z m) ^ 2 ≤
        C * Λ * (M.nu * volumeAverage (cube x (min (k + 1) (m + 1)) ∩ cube z m)
          fun w ↦ vecNormSq (u.grad w)) := by
  obtain ⟨Cp, hCp, Hp⟩ := exists_two_poincare d
  let K : ℝ := 9 * 12 ^ d * Cp
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K * 3 ^ d * 12 ^ d, by positivity, ?_⟩
  intro M ω z x m l k hx hlm hlk u hu Λ hΛ hell
  let a : CoeffField d := coeffField M.nu m ω
  let Ξ := cube z m
  let U := cube x k ∩ Ξ
  let j := min (k + 1) (m + 1)
  let S := cube x j ∩ Ξ
  let g := fun w ↦ vecNormSq (u.grad w)
  have hg0 (w : Vec d) : 0 ≤ g w := vecNormSq_nonneg _
  have hgΞ : IntegrableOn g Ξ := twoCD_integrable_vecNormSq_grad u
  have hΞbox : IsBox Ξ m := isBox_cube z m
  have hUbox : IsBox U (min k m) := isBox_cube_inter hx k
  have hSbox : IsBox S (min j m) := isBox_cube_inter hx j
  have hUΞ : U ⊆ Ξ := Set.inter_subset_right
  have hSΞ : S ⊆ Ξ := Set.inter_subset_right
  have hsub : ∀ x' ∈ U, cube x' (l + 2) ∩ Ξ ⊆ S := by
    intro x' hx' w hw
    refine ⟨?_, hw.2⟩
    have h1 : w ∈ cube x' (l + 2) := hw.1
    have h2 : x' ∈ cube x k := hx'.1
    have h3 : w ∈ cube z m := hw.2
    have h4 : x ∈ cube z m := hx
    rw [chain_cube_eq_pi, Set.mem_univ_pi] at h1 h2 h3 h4 ⊢
    intro b
    have e1 := h1 b
    have e2 := h2 b
    have e3 := h3 b
    have e4 := h4 b
    rw [Set.mem_Ioo] at e1 e2 e3 e4 ⊢
    rcases le_total (k + 1) (m + 1) with hkm | hkm
    · rw [show j = k + 1 from min_eq_left hkm, zpow_add_one₀ three_ne_zero]
      have hr : (3 : ℝ) ^ (l + 2) ≤ 3 ^ k := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hk0 : (0 : ℝ) < 3 ^ k := zpow_pos three_pos _
      constructor <;> linarith only [e1.1, e1.2, e2.1, e2.2, hr, hk0]
    · rw [show j = m + 1 from min_eq_right hkm, zpow_add_one₀ three_ne_zero]
      have hm0 : (0 : ℝ) < 3 ^ m := zpow_pos three_pos _
      constructor <;> linarith only [e3.1, e3.2, e4.1, e4.2, hm0]
  have haell : IsUniformlyElliptic Ξ a :=
    coeffField_isUniformlyElliptic M.nu_pos m ω hΞbox.isBounded
  let v : ℝ := (3 : ℝ) ^ (l + 1)
  have hv : 0 < v := zpow_pos three_pos _
  let A := K * Λ * M.nu * (v ^ d)⁻¹
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (mul_nonneg hK.le hΛ) M.nu_pos.le) (by positivity)
  have hpoint : ∀ x' ∈ U, cubeOscillation (cube x' l ∩ Ξ) (min l m) u.toFun ^ 2 ≤
      A * ∫ w in cube x' (l + 2) ∩ Ξ, g w := by
    intro x' hx'
    obtain ⟨y, hy, hBQ, hQx⟩ := twoCD_exists_centre (show l < m by omega) hx'.2
    have hQΞ : cube y (l + 1) ⊆ Ξ := (twoCD_mem_centres.1 hy).2
    have hQbox := isBox_cube y (l + 1)
    have hBbox : IsBox (cube x' l ∩ Ξ) l := by
      simpa only [min_eq_left (show l ≤ m by omega)] using isBox_cube_inter (hUΞ hx') l
    rw [min_eq_left (show l ≤ m by omega)]
    have hopen : IsOpen (cube y (l + 1)) := hQbox.isDomain.isOpen
    have hP := Hp y (l + 1) a (coeffField_isUniformlyElliptic M.nu_pos m ω hQbox.isBounded)
      M.nu M.nu_pos (.of_forall fun w ↦ FirstOrder.osa_symmPart_coeffField M.nu m ω w)
      (u.restrict hopen hQΞ)
      (Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict hopen hQΞ hu)
    change cubeOscillation (cube y (l + 1)) (l + 1) u.toFun ^ 2 ≤
      Cp * (lowerEllipticity (1 / 8) (.finite 2) 1 y (l + 1) a)⁻¹ *
        (M.nu * volumeAverage (cube y (l + 1)) g) at hP
    have hcmp := cubeOscillation_le_of_subset_box (F := u.toFun) hQbox hBbox hBQ
      (u.memL2.mono_measure (Measure.restrict_mono hQΞ le_rfl))
    have hratio : (volume (cube y (l + 1))).toReal / (volume (cube x' l ∩ Ξ)).toReal ≤ 12 ^ d := by
      have hlow := (twoCD_box_volume hBbox).1
      have hpos : (0 : ℝ) < ((3 : ℝ) ^ l / 4) ^ d :=
        pow_pos (div_pos (zpow_pos three_pos _) four_pos) _
      rw [div_le_iff₀ (hpos.trans_le hlow), chain_volume_cube]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hlow (by positivity))
      rw [← mul_pow, zpow_add_one₀ three_ne_zero]
      congr 1
      ring
    have hosc0 (W : Set (Vec d)) (i : ℤ) : 0 ≤ cubeOscillation W i u.toFun :=
      mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)
    have hsq : cubeOscillation (cube x' l ∩ Ξ) l u.toFun ^ 2 ≤
        9 * 12 ^ d * cubeOscillation (cube y (l + 1)) (l + 1) u.toFun ^ 2 := by
      have h := pow_le_pow_left₀ (hosc0 _ _) hcmp 2
      rw [add_sub_cancel_left, zpow_one, mul_pow, mul_pow,
        Real.sq_sqrt (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      exact mul_le_mul (by norm_num) hratio
        (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (by norm_num)
    have hint : volumeAverage (cube y (l + 1)) g ≤
        (v ^ d)⁻¹ * ∫ w in cube x' (l + 2) ∩ Ξ, g w := by
      unfold volumeAverage
      rw [chain_volume_cube]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact setIntegral_mono_set (hgΞ.mono_set Set.inter_subset_right) (.of_forall hg0)
        (Set.subset_inter hQx hQΞ).eventuallyLE
    have hav0 : 0 ≤ volumeAverage (cube y (l + 1)) g :=
      mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg hg0)
    calc
      _ ≤ 9 * 12 ^ d * (Cp * (lowerEllipticity (1 / 8) (.finite 2) 1 y (l + 1) a)⁻¹ *
          (M.nu * volumeAverage (cube y (l + 1)) g)) :=
        hsq.trans (mul_le_mul_of_nonneg_left hP (by positivity))
      _ ≤ 9 * 12 ^ d * (Cp * Λ *
          (M.nu * ((v ^ d)⁻¹ * ∫ w in cube x' (l + 2) ∩ Ξ, g w))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left (hell y hy) hCp.le)
          (mul_le_mul_of_nonneg_left hint M.nu_pos.le) (mul_nonneg M.nu_pos.le hav0)
          (mul_nonneg hCp.le hΛ)) (by positivity)
      _ = _ := by dsimp only [A, K]; ring
  -- average over `x'`
  have hI : 0 ≤ ∫ w in S, g w := integral_nonneg hg0
  have hMint := integrableOn_sq_cubeOscillation_cube_inter z m l u.memL2 hUΞ
  have hr3 : (volume (openCubeSet (originCube d (l + 2)))).toReal = ((3 : ℝ) ^ (l + 2)) ^ d := by
    rw [volume_openCubeSet_toReal]
    rfl
  have hrtop : volume (openCubeSet (originCube d (l + 2))) ≠ ⊤ := by
    intro h
    rw [h, ENNReal.toReal_top] at hr3
    exact (pow_pos (zpow_pos three_pos _) d).ne hr3
  have hmain : ∫ x' in U, cubeOscillation (cube x' l ∩ Ξ) (min l m) u.toFun ^ 2 ≤
      A * (((3 : ℝ) ^ (l + 2)) ^ d * ∫ w in S, g w) := by
    have hR : 0 ≤ A * (((3 : ℝ) ^ (l + 2)) ^ d * ∫ w in S, g w) :=
      mul_nonneg hA (mul_nonneg (by positivity) hI)
    rw [← ENNReal.ofReal_le_ofReal_iff hR,
      ofReal_integral_eq_lintegral_ofReal hMint (.of_forall fun _ ↦ sq_nonneg _)]
    have hloc (W : Set (Vec d)) (hW : W ⊆ Ξ) :
        ENNReal.ofReal (∫ w in W, g w) = ∫⁻ w in W, ENNReal.ofReal (g w) :=
      ofReal_integral_eq_lintegral_ofReal (hgΞ.mono_set hW) (.of_forall hg0)
    calc
      _ ≤ ∫⁻ x' in U, ENNReal.ofReal A * ∫⁻ w in cube x' (l + 2) ∩ Ξ, ENNReal.ofReal (g w) := by
        refine lintegral_mono_ae (ae_restrict_of_forall_mem hUbox.measurableSet fun x' hx' ↦ ?_)
        rw [← hloc _ Set.inter_subset_right, ← ENNReal.ofReal_mul hA]
        exact ENNReal.ofReal_le_ofReal (hpoint x' hx')
      _ = ENNReal.ofReal A *
          ∫⁻ x' in U, ∫⁻ w in cube x' (l + 2) ∩ Ξ, ENNReal.ofReal (g w) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal A * (volume (openCubeSet (originCube d (l + 2))) *
          ∫⁻ w in S, ENNReal.ofReal (g w)) :=
        mul_le_mul' le_rfl (twoCD_lintegral_local_le hSbox.measurableSet (l + 2)
          hΞbox.measurableSet hUbox.measurableSet hsub
          (hgΞ.mono_set hSΞ).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      _ = _ := by
        rw [← hloc S hSΞ, ← ENNReal.ofReal_toReal hrtop, hr3,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hA]
  have hUpos := hUbox.volume_toReal_pos
  have hSpos := hSbox.volume_toReal_pos
  have hSU : (volume S).toReal ≤ 12 ^ d * (volume U).toReal := by
    have h1 := (twoCD_box_volume hSbox).2
    have h2 := (twoCD_box_volume hUbox).1
    have h3 : (3 : ℝ) ^ min j m ≤ 12 * ((3 : ℝ) ^ min k m / 4) := by
      have : (3 : ℝ) ^ min j m ≤ 3 ^ (min k m + 1) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [zpow_add_one₀ three_ne_zero] at this
      linarith only [this]
    refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity)))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (zpow_nonneg three_pos.le _) h3 d
  have havg0 : 0 ≤ volumeAverage U fun x' ↦
      cubeOscillation (cube x' l ∩ Ξ) (min l m) u.toFun ^ 2 :=
    mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg fun _ ↦ sq_nonneg _)
  change Real.sqrt (volumeAverage U fun x' ↦
    cubeOscillation (cube x' l ∩ Ξ) (min l m) u.toFun ^ 2) ^ 2 ≤
    K * 3 ^ d * 12 ^ d * Λ * (M.nu * volumeAverage S g)
  rw [Real.sq_sqrt havg0]
  have hIS : ∫ w in S, g w = (volume S).toReal * volumeAverage S g := by
    unfold volumeAverage
    rw [mul_inv_cancel_left₀ hSpos.ne']
  have hS0 : 0 ≤ volumeAverage S g := mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) hI
  have hscale : A * ((3 : ℝ) ^ (l + 2)) ^ d = K * 3 ^ d * Λ * M.nu := by
    have h : (3 : ℝ) ^ (l + 2) = 3 * v := by
      dsimp only [v]
      rw [show l + 2 = (l + 1) + 1 by ring, zpow_add_one₀ three_ne_zero (l + 1), mul_comm]
    dsimp only [A]
    rw [h, mul_pow]
    field_simp
  change (volume U).toReal⁻¹ * (∫ x' in U, cubeOscillation (cube x' l ∩ Ξ) (min l m) u.toFun ^ 2) ≤
    K * 3 ^ d * 12 ^ d * Λ * (M.nu * volumeAverage S g)
  rw [inv_mul_le_iff₀ hUpos]
  refine hmain.trans ?_
  rw [← mul_assoc A, hscale, hIS]
  have h0 : 0 ≤ K * 3 ^ d * Λ * M.nu * volumeAverage S g :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hΛ) M.nu_pos.le) hS0
  calc
    _ = (volume S).toReal * (K * 3 ^ d * Λ * M.nu * volumeAverage S g) := by ring
    _ ≤ (12 ^ d * (volume U).toReal) * (K * 3 ^ d * Λ * M.nu * volumeAverage S g) :=
      mul_le_mul_of_nonneg_right hSU h0
    _ = _ := by ring

private theorem twoCD_geometric_tsum_le (i : ℤ) :
    ∑' l : {l : ℤ // l ≤ i}, ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((i - l : ℤ) : ℝ))) ≤ 2 := by
  let r : ℝ := (3 : ℝ) ^ (-(3 / 2 : ℝ))
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr : r ≤ 1 / 2 := by
    have : r ≤ (3 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_neg_one] at this
    linarith only [this]
  let e : ℕ ≃ {l : ℤ // l ≤ i} :=
    { toFun := fun n ↦ ⟨i - n, by omega⟩
      invFun := fun l ↦ (i - l.1).toNat
      left_inv := fun n ↦ by simp only [sub_sub_cancel, Int.toNat_natCast]
      right_inv := fun l ↦ Subtype.ext (by have := l.2; simp only; omega) }
  rw [← e.tsum_eq]
  have h (n : ℕ) : ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((i - (e n).1 : ℤ) : ℝ))) =
      ENNReal.ofReal r ^ n := by
    have hn : i - (e n).1 = n := sub_sub_cancel _ _
    rw [hn, Int.cast_natCast, Real.rpow_mul_natCast (by norm_num), ENNReal.ofReal_pow hr0]
  simp only [h]
  have h2 : ENNReal.ofReal r ≤ 2⁻¹ := by
    refine (ENNReal.ofReal_le_ofReal hr).trans_eq ?_
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [ENNReal.tsum_geometric, ← inv_inv (2 : ℝ≥0∞), ENNReal.inv_le_inv]
  exact ENNReal.one_sub_inv_two.symm.le.trans (tsub_le_tsub le_rfl h2)

/-- The families of clamped cubes used in the inverse-ellipticity sum: those of scale `l ≤ c' - 2`,
whose centres lie in `3^l ℤ^d` when the centre of `Ξ` lies in `3^{c'-2} ℤ^d`. -/
@[expose] noncomputable def twoCDFamily (z : Vec d) (c' m l : ℤ) : Finset (Vec d) :=
  if l ≤ c' - 2 then twoCDCentres z l m else ∅

/-- The sum `𝒲` of AZ (09:314). -/
@[expose] noncomputable def twoCDEllipticitySum [NeZero d] (M : ABKModel d) (z : Vec d)
    (c' m : ℤ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ∑' l : Set.Iic (c' + 1), ENNReal.ofReal ((3 : ℝ) ^ (-((c' + 1 - l : ℤ) : ℝ))) *
    ⨆ y : twoCDFamily z c' m l, rootInverseEllipticity M 1 y l (l + 1) m ω

/-- AZ Lemma 9.5(d), deterministically: `Y₁` bounds the energy of (c) and `Yb` the averaged
oscillations at the scales `l ≥ c' - 1`. -/
theorem exists_two_window_oscillation (d : ℕ) [NeZero d] {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ γ₁ A : ℝ, γ₁ ∈ Set.Ioc 0 (1 / 4) ∧ 2 ≤ A ∧
      ∀ γ : ℝ, γ ≤ γ₁ → ∀ M : ABKModel d, IsShellModel M γ cstar →
      ∀ (ω : ℤ → ShellField d) (z x : Vec d) (m c c' i k : ℤ),
      x ∈ cube z m → c ≤ c' → c' < m → c' < i → i ≤ k → k ≤ m + 1 →
      ∀ u : H1Function (cube z m),
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z m) u 0 →
      ∀ Y1 Yb : ℝ≥0∞,
      (∀ j : ℤ, c' < j → j ≤ m + 1 →
        ENNReal.ofReal ((sigmaBar M c) ^ (-(1 / 2 : ℝ)) * Real.sqrt M.nu *
          normalizedL2On (cube x j ∩ cube z m) fun y ↦ vecNorm (u.grad y)) ≤ Y1) →
      (∀ l : ℤ, c' - 1 ≤ l →
        ENNReal.ofReal (averagedOscillation z m l u.toFun (cube x k ∩ cube z m)) ≤ 1 + Yb) →
      ∑' l : {l : ℤ // l ≤ i}, ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((i - l : ℤ) : ℝ)) *
          averagedOscillation z m l u.toFun (cube x k ∩ cube z m) ^ 2) ≤
        (ENNReal.ofReal A *
          (Y1 * (1 + twoCDEllipticitySum M z c' m ω) ^ (1 / 2 : ℝ) + (1 + Yb))) ^ 2 := by
  obtain ⟨C, hC, HC⟩ := twoCD_averaged_le d
  obtain ⟨_, _, Hd⟩ := Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨γd, hγd, Hσ⟩ := Hd cstar hcstar
  refine ⟨γd, 2 * C + 2, hγd, by linarith only [hC], ?_⟩
  intro γ hγ M hM ω z x m c c' i k hx hcc hcm hci hik hkm u hu Y1 Yb hgrad hhigh
  set A := 2 * C + 2 with hA
  set Wsum := twoCDEllipticitySum M z c' m ω with hWsum
  have hA2 : 2 ≤ A := by linarith only [hA, hC]
  have hA0 : ENNReal.ofReal A ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith only [hA2])).ne'
  have hroot : (1 + Wsum) ^ (1 / 2 : ℝ) ≠ 0 := by
    rw [Ne, ENNReal.rpow_eq_zero_iff_of_pos (by norm_num)]
    exact (zero_lt_one.trans_le le_self_add).ne'
  by_cases htop : Y1 = ⊤ ∨ Yb = ⊤
  · have h : Y1 * (1 + Wsum) ^ (1 / 2 : ℝ) + (1 + Yb) = ⊤ := by
      rcases htop with h | h
      · rw [h, ENNReal.top_mul hroot, top_add]
      · rw [h, add_top, add_top]
    rw [h, ENNReal.mul_top hA0, ENNReal.top_pow two_ne_zero]
    exact le_top
  have hY1 : Y1 ≠ ⊤ := fun h ↦ htop (.inl h)
  have hγ0 : 0 ≤ γ := hM.1 ▸ M.shellPrefix.gamma_pos.le
  have hσ (n : ℤ) : 0 < sigmaBar M n := (Annealed.sigmaBar M n).2
  let U := cube x k ∩ cube z m
  let term := fun l : ℤ ↦ ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((i - l : ℤ) : ℝ)) *
    averagedOscillation z m l u.toFun U ^ 2)
  let W := fun l : ℤ ↦ ⨆ y : twoCDFamily z c' m l, rootInverseEllipticity M 1 y l (l + 1) m ω
  let w := fun l : ℤ ↦ ENNReal.ofReal ((3 : ℝ) ^ (-((c' + 1 - l : ℤ) : ℝ)))
  have hlow (l : ℤ) (hl : l ≤ c' - 2) : term l ≤ ENNReal.ofReal (2 * C) * Y1 ^ 2 * (w l * W l) := by
    have hfam : twoCDFamily z c' m l = twoCDCentres z l m := ite_eq_left hl
    have hWtop : W l ≠ ⊤ := by
      refine ne_top_of_le_ne_top
        (b := ∑ y ∈ twoCDFamily z c' m l, rootInverseEllipticity M 1 y l (l + 1) m ω) ?_ ?_
      · exact ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.ofReal_ne_top
      · exact iSup_le fun y ↦ Finset.single_le_sum
          (f := fun y ↦ rootInverseEllipticity M 1 y l (l + 1) m ω) (fun _ _ ↦ zero_le) y.2
    set Λ := (W l).toReal / sigmaBar M l with hΛ
    have hΛ0 : 0 ≤ Λ := div_nonneg ENNReal.toReal_nonneg (hσ l).le
    have hell : ∀ y ∈ twoCDCentres z l m,
        (lowerEllipticity (1 / 8) (.finite 2) 1 y (l + 1) (coeffField M.nu m ω))⁻¹ ≤ Λ := by
      intro y hy
      have hy' : y ∈ twoCDFamily z c' m l := hfam ▸ hy
      have h : rootInverseEllipticity M 1 y l (l + 1) m ω ≤ W l :=
        le_iSup (fun y : twoCDFamily z c' m l ↦ rootInverseEllipticity M 1 y l (l + 1) m ω)
          ⟨y, hy'⟩
      have h' := (ENNReal.ofReal_le_iff_le_toReal hWtop).1 h
      change sigmaBar M l * _ ≤ _ at h'
      rw [hΛ, le_div_iff₀ (hσ l), mul_comm]
      exact h'
    have hav := HC M ω z x m l k hx (by omega) (by omega) u hu Λ hΛ0 hell
    have hjc : c' < min (k + 1) (m + 1) := by omega
    have hg := hgrad _ hjc (min_le_right _ _)
    set S := cube x (min (k + 1) (m + 1)) ∩ cube z m
    set G := volumeAverage S fun y ↦ vecNormSq (u.grad y) with hG
    have hG0 : 0 ≤ G := mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (integral_nonneg fun y ↦ vecNormSq_nonneg _)
    have hnorm : normalizedL2On S (fun y ↦ vecNorm (u.grad y)) = Real.sqrt G := by
      unfold normalizedL2On
      simp only [vecNorm_sq_eq_vecNormSq, hG]
    rw [hnorm, Real.rpow_neg (hσ c).le, ← Real.sqrt_eq_rpow] at hg
    have hg' := (ENNReal.ofReal_le_iff_le_toReal hY1).1 hg
    have hνG : M.nu * G ≤ sigmaBar M c * Y1.toReal ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hg' 2
      rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt (hσ c).le, Real.sq_sqrt M.nu_pos.le,
        Real.sq_sqrt hG0, mul_assoc, inv_mul_le_iff₀ (hσ c)] at h
      exact h
    have hratio : sigmaBar M c ≤ 2 * (3 : ℝ) ^ (γ * ((c' + 1 - l : ℤ) : ℝ)) * sigmaBar M l := by
      have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ (γ * ((c' + 1 - l : ℤ) : ℝ)) :=
        Real.one_le_rpow (by norm_num)
          (mul_nonneg hγ0 (by exact_mod_cast (show 0 ≤ c' + 1 - l by omega)))
      rcases le_total l c with hlc | hlc
      · have h := ((Hσ γ M hM).2 hγ l c hlc).2.1
        change sigmaBar M c ≤ 2 * (3 : ℝ) ^ (γ * ((c : ℝ) - l)) * sigmaBar M l at h
        refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) zero_le_two) (hσ l).le)
        refine mul_le_mul_of_nonneg_left ?_ hγ0
        exact_mod_cast (show c - l ≤ c' + 1 - l by omega)
      · have h := ((Hσ γ M hM).2 hγ c l hlc).1
        change 1 / 2 * sigmaBar M c ≤ sigmaBar M l at h
        have h2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 zero_le_two) (hσ l).le
        linarith only [h, h2]
    have hweight : (3 : ℝ) ^ (-(3 / 2 : ℝ) * ((i - l : ℤ) : ℝ)) *
        (3 : ℝ) ^ (γ * ((c' + 1 - l : ℤ) : ℝ)) ≤ (3 : ℝ) ^ (-((c' + 1 - l : ℤ) : ℝ)) := by
      rw [← Real.rpow_add three_pos]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h1 : ((c' + 1 - l : ℤ) : ℝ) ≤ ((i - l : ℤ) : ℝ) := by
        exact_mod_cast (show c' + 1 - l ≤ i - l by omega)
      have h2 : (0 : ℝ) ≤ ((c' + 1 - l : ℤ) : ℝ) := by
        exact_mod_cast (show 0 ≤ c' + 1 - l by omega)
      have h3 := mul_le_mul_of_nonneg_right (hγ.trans hγd.2) h2
      linarith only [h1, h2, h3]
    have hreal : (3 : ℝ) ^ (-(3 / 2 : ℝ) * ((i - l : ℤ) : ℝ)) *
        averagedOscillation z m l u.toFun U ^ 2 ≤
        (2 * C) * Y1.toReal ^ 2 * ((3 : ℝ) ^ (-((c' + 1 - l : ℤ) : ℝ)) * (W l).toReal) := by
      have hW0 : 0 ≤ (W l).toReal := ENNReal.toReal_nonneg
      have h1 : averagedOscillation z m l u.toFun U ^ 2 ≤
          2 * C * Y1.toReal ^ 2 * (W l).toReal * (3 : ℝ) ^ (γ * ((c' + 1 - l : ℤ) : ℝ)) := by
        refine hav.trans ?_
        calc
          _ ≤ C * Λ * (sigmaBar M c * Y1.toReal ^ 2) :=
            mul_le_mul_of_nonneg_left hνG (mul_nonneg hC.le hΛ0)
          _ ≤ C * Λ * ((2 * (3 : ℝ) ^ (γ * ((c' + 1 - l : ℤ) : ℝ)) * sigmaBar M l) *
              Y1.toReal ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hratio (sq_nonneg _))
              (mul_nonneg hC.le hΛ0)
          _ = _ := by
            rw [hΛ]
            field_simp [(hσ l).ne']
      refine (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by norm_num) _)).trans ?_
      have h0 : 0 ≤ 2 * C * Y1.toReal ^ 2 * (W l).toReal :=
        mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hW0
      calc
        _ = (2 * C * Y1.toReal ^ 2 * (W l).toReal) *
            ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((i - l : ℤ) : ℝ)) *
              (3 : ℝ) ^ (γ * ((c' + 1 - l : ℤ) : ℝ))) := by ring
        _ ≤ (2 * C * Y1.toReal ^ 2 * (W l).toReal) * (3 : ℝ) ^ (-((c' + 1 - l : ℤ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hweight h0
        _ = _ := by ring
    refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) (sq_nonneg _)),
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * C),
      ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hY1,
      ENNReal.ofReal_toReal hWtop]
  have hhi (l : ℤ) (hl : c' - 1 ≤ l) : term l ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((i - l : ℤ) : ℝ))) * (1 + Yb) ^ 2 := by
    have h0 : 0 ≤ averagedOscillation z m l u.toFun U := Real.sqrt_nonneg _
    dsimp only [term]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _), ENNReal.ofReal_pow h0]
    exact mul_le_mul' le_rfl (pow_le_pow_left' (hhigh l hl) 2)
  have hsum : ∑' l : {l : ℤ // l ≤ i}, term l ≤
      ENNReal.ofReal (2 * C) * Y1 ^ 2 * Wsum + 2 * (1 + Yb) ^ 2 := by
    have hsplit (l : {l : ℤ // l ≤ i}) : term l ≤
        (Set.Iic (c' - 2)).indicator (fun l ↦ ENNReal.ofReal (2 * C) * Y1 ^ 2 * (w l * W l)) l.1 +
          ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((i - l : ℤ) : ℝ))) * (1 + Yb) ^ 2 := by
      by_cases hl : l.1 ≤ c' - 2
      · rw [Set.indicator_of_mem (Set.mem_Iic.2 hl)]
        exact (hlow _ hl).trans le_self_add
      · exact (hhi _ (by omega)).trans le_add_self
    refine (ENNReal.tsum_le_tsum hsplit).trans ?_
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
    refine add_le_add ?_ (mul_le_mul' (twoCD_geometric_tsum_le i) le_rfl)
    refine (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      ((Set.Iic (c' - 2)).indicator fun l ↦
        ENNReal.ofReal (2 * C) * Y1 ^ 2 * (w l * W l))).trans ?_
    have hW : Wsum = ∑' l : ℤ, (Set.Iic (c' + 1)).indicator (fun l ↦ w l * W l) l :=
      tsum_subtype (Set.Iic (c' + 1)) fun l ↦ w l * W l
    rw [hW, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun l ↦ ?_
    by_cases hl : l ∈ Set.Iic (c' - 2)
    · have hl' : l ∈ Set.Iic (c' + 1) := Set.mem_Iic.2 (by have := Set.mem_Iic.1 hl; omega)
      rw [Set.indicator_of_mem hl, Set.indicator_of_mem hl']
    · rw [Set.indicator_of_notMem hl]
      exact zero_le
  refine hsum.trans ?_
  have hsq : ((1 + Wsum) ^ (1 / 2 : ℝ)) ^ 2 = 1 + Wsum := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hAA : ENNReal.ofReal (2 * C) ≤ ENNReal.ofReal A ^ 2 ∧ (2 : ℝ≥0∞) ≤ ENNReal.ofReal A ^ 2 := by
    rw [← ENNReal.ofReal_pow (by linarith only [hA2])]
    have h : A ≤ A ^ 2 := le_self_pow₀ (by linarith only [hA2]) two_ne_zero
    refine ⟨ENNReal.ofReal_le_ofReal (by linarith only [h, hA]), ?_⟩
    rw [← ENNReal.ofReal_ofNat (n := 2)]
    exact ENNReal.ofReal_le_ofReal (hA2.trans h)
  rw [mul_pow]
  calc
    _ ≤ ENNReal.ofReal A ^ 2 * (Y1 ^ 2 * (1 + Wsum)) + ENNReal.ofReal A ^ 2 * (1 + Yb) ^ 2 := by
      refine add_le_add ?_ (mul_le_mul' hAA.2 le_rfl)
      rw [mul_assoc]
      exact mul_le_mul' hAA.1 (mul_le_mul' le_rfl le_add_self)
    _ = ENNReal.ofReal A ^ 2 * ((Y1 * (1 + Wsum) ^ (1 / 2 : ℝ)) ^ 2 + (1 + Yb) ^ 2) := by
      rw [mul_pow Y1, hsq, mul_add (ENNReal.ofReal A ^ 2)]
    _ ≤ _ := mul_le_mul' le_rfl (pow_add_pow_le zero_le zero_le two_ne_zero)

end AnomalousScaling.TwoLevel
