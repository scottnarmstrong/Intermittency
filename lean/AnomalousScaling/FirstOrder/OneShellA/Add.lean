module

public import AnomalousScaling.FirstOrder.Defs.Cells
import AnomalousScaling.FirstOrder.Shell.Small
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-!
# Sums in the oscillation quantities of a shell

The quantities `B_φ(U)` and `B̄_φ` of `sections/13-first-order.tex:60-64` are quasi-subadditive in
`φ`. Step 2 of the proof of Proposition `p.oneshell`(a) (`13:472`) uses this for
`φ = Ψ⁺ + Ψ⁻`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support (normalizedL2On_add_le)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

private theorem osa_fracSeminorm_add_le (s : ℝ) (U : Set (Vec d)) {g h : Vec d → Vec d}
    (hg : AEMeasurable g (volume.restrict U)) (hh : AEMeasurable h (volume.restrict U)) :
    fracSeminorm s U (g + h) ≤ 2 * (fracSeminorm s U g + fracSeminorm s U h) := by
  rw [foShell_fracSeminorm_congr s (hg.ae_eq_mk.add hh.ae_eq_mk),
    foShell_fracSeminorm_congr s hg.ae_eq_mk, foShell_fracSeminorm_congr s hh.ae_eq_mk]
  have hg' := hg.measurable_mk
  have hh' := hh.measurable_mk
  generalize hg.mk g = g at hg' ⊢
  generalize hh.mk h = h at hh' ⊢
  set W : Vec d → Vec d → ℝ≥0∞ := fun x y ↦
    ENNReal.ofReal (Book.Ch02.vecNorm (x - y)) ^ (-((d : ℝ) + 2 * s)) with hW
  have hWm : Measurable fun q : Vec d × Vec d ↦ W q.1 q.2 := by
    refine (ENNReal.measurable_ofReal.comp ?_).pow_const _
    exact (((PiLp.continuous_toLp 2 _).comp
      (continuous_fst.sub continuous_snd)).norm).measurable
  set I : (Vec d → Vec d) → Vec d → Vec d → ℝ≥0∞ := fun F x y ↦
    ENNReal.ofReal (vecNormSq (F x - F y)) * W x y with hI
  have hIm : ∀ F : Vec d → Vec d, Measurable F →
      Measurable fun q : Vec d × Vec d ↦ I F q.1 q.2 := fun F hF ↦ by
    refine (ENNReal.measurable_ofReal.comp ?_).mul hWm
    have hsq : Continuous fun v : Vec d ↦ vecNormSq v := by
      unfold vecNormSq vecDot
      fun_prop
    exact hsq.measurable.comp ((hF.comp measurable_fst).sub (hF.comp measurable_snd))
  have hpt : ∀ x y, I (g + h) x y ≤ 2 * I g x y + 2 * I h x y := fun x y ↦ by
    have hsq : vecNormSq ((g + h) x - (g + h) y) ≤
        2 * vecNormSq (g x - g y) + 2 * vecNormSq (h x - h y) := by
      simp only [vecNormSq, vecDot, Pi.add_apply, Pi.sub_apply, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by
        nlinarith only [sq_nonneg (g x i - g y i - (h x i - h y i))]
    have h2 := ENNReal.ofReal_le_ofReal hsq
    rw [ENNReal.ofReal_add (mul_nonneg zero_le_two (vecNormSq_nonneg _))
      (mul_nonneg zero_le_two (vecNormSq_nonneg _)), ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at h2
    simp only [hI, ← mul_assoc, ← add_mul]
    exact mul_le_mul' h2 le_rfl
  have htwo : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have hint : (∫⁻ x in U, ∫⁻ y in U, I (g + h) x y) ≤
      2 * (∫⁻ x in U, ∫⁻ y in U, I g x y) + 2 * ∫⁻ x in U, ∫⁻ y in U, I h x y := by
    have hgm : Measurable fun x ↦ ∫⁻ y in U, I g x y := (hIm g hg').lintegral_prod_right'
    rw [← lintegral_const_mul' _ _ htwo, ← lintegral_const_mul' _ _ htwo,
      ← lintegral_add_left (hgm.const_mul 2)]
    refine lintegral_mono fun x ↦ ?_
    rw [← lintegral_const_mul' _ _ htwo, ← lintegral_const_mul' _ _ htwo,
      ← lintegral_add_left (f := fun y ↦ 2 * I g x y)
        (Measurable.const_mul ((hIm g hg').comp (measurable_prodMk_left (x := x))) 2)]
    exact lintegral_mono fun y ↦ hpt x y
  have hroot : ∀ a : ℝ≥0∞, (2 * a) ^ (1 / 2 : ℝ) ≤ 2 * a ^ (1 / 2 : ℝ) := fun a ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact mul_le_mul' ((ENNReal.rpow_le_rpow_of_exponent_le one_le_two
      (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (ENNReal.rpow_one _)) le_rfl
  unfold fracSeminorm
  refine (ENNReal.rpow_le_rpow (z := 1 / 2) (mul_le_mul' (le_refl (volume U)⁻¹) hint)
    (by norm_num)).trans ?_
  rw [mul_add, mul_left_comm, mul_left_comm (volume U)⁻¹ 2 (∫⁻ x in U, ∫⁻ y in U, I h x y),
    mul_add]
  exact (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)).trans
    (add_le_add (hroot _) (hroot _))

variable [NeZero d]

private theorem osa_foOsc_add_le (s : ℝ) (x : Vec d) (l : ℤ) {φ ψ : Vec d → ℝ}
    (hφ : MemLp φ 2 (volume.restrict (cube x l))) (hψ : MemLp ψ 2 (volume.restrict (cube x l))) :
    foOsc s x l (fun y ↦ φ y + ψ y) ≤ 2 * (foOsc s x l φ + foOsc s x l ψ) := by
  have hfin : IsFiniteMeasure (volume.restrict (cube x l)) :=
    isFiniteMeasure_restrict.2 (compare_cube_domain x l).2.2.1
  have hM : cubeOscillation (cube x l) l (fun y ↦ φ y + ψ y) ≤
      cubeOscillation (cube x l) l φ + cubeOscillation (cube x l) l ψ := by
    have hav : volumeAverage (cube x l) (fun y ↦ φ y + ψ y) =
        volumeAverage (cube x l) φ + volumeAverage (cube x l) ψ := by
      simp only [volumeAverage]
      rw [integral_add (hφ.integrable one_le_two) (hψ.integrable one_le_two), mul_add]
    unfold cubeOscillation
    rw [← mul_add, hav]
    refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg zero_le_three _)
    have h := normalizedL2On_add_le (W := cube x l)
      (hφ.sub (memLp_const (volumeAverage (cube x l) φ)))
      (hψ.sub (memLp_const (volumeAverage (cube x l) ψ)))
    refine le_of_eq_of_le (congrArg _ (funext fun y ↦ ?_)) h
    simp only [Pi.sub_apply]
    ring
  have hv : ∀ f : Vec d → ℝ, MemLp f 2 (volume.restrict (cube x l)) →
      AEMeasurable (fun y ↦ (Pi.single 0 (f y) : Vec d)) (volume.restrict (cube x l)) :=
    fun f hf ↦ (continuous_single (A := fun _ : Fin d ↦ ℝ) 0).measurable.comp_aemeasurable
      hf.aestronglyMeasurable.aemeasurable
  have hF := osa_fracSeminorm_add_le s (cube x l) (hv φ hφ) (hv ψ hψ)
  have he : (fun y ↦ (Pi.single 0 (φ y + ψ y) : Vec d)) =
      (fun y ↦ (Pi.single 0 (φ y) : Vec d)) + fun y ↦ (Pi.single 0 (ψ y) : Vec d) :=
    funext fun y ↦ Pi.single_add (f := fun _ : Fin d ↦ ℝ) 0 (φ y) (ψ y)
  rw [← he] at hF
  have key : ∀ a b K f g : ℝ≥0∞,
      a + b + K * (2 * (f + g)) ≤ 2 * (a + K * f + (b + K * g)) := fun a b K f g ↦ by
    calc a + b + K * (2 * (f + g)) ≤ 2 * (a + b) + K * (2 * (f + g)) :=
          add_le_add (le_mul_of_one_le_left' one_le_two) le_rfl
      _ = _ := by ring
  unfold foOsc
  exact (add_le_add ((ENNReal.ofReal_le_ofReal hM).trans ENNReal.ofReal_add_le)
    (mul_le_mul' le_rfl hF)).trans (key _ _ _ _ _)

/-- `B_{φ+ψ}(U) ≤ 2 (B_φ(U) + B_ψ(U))`. -/
theorem foB_add_le (s : ℝ) (xV : Vec d) (mV k : ℤ) (y : Vec d) (t : ℤ) {φ ψ : Vec d → ℝ}
    (hφ : MemLp φ 2 (volume.restrict (cube xV mV)))
    (hψ : MemLp ψ 2 (volume.restrict (cube xV mV))) :
    foB s xV mV k y t (fun p ↦ φ p + ψ p) ≤
      2 * (foB s xV mV k y t φ + foB s xV mV k y t ψ) := by
  refine iSup₂_le fun q hq ↦ ?_
  have hsub := Measure.restrict_mono (μ := volume) (foCubes_subset hq) le_rfl
  refine (osa_foOsc_add_le s q.1 q.2 (hφ.mono_measure hsub) (hψ.mono_measure hsub)).trans ?_
  exact mul_le_mul' le_rfl (add_le_add
    (le_iSup₂ (f := fun q (_ : q ∈ foCubes xV mV k y t) ↦ foOsc s q.1 q.2 φ) q hq)
    (le_iSup₂ (f := fun q (_ : q ∈ foCubes xV mV k y t) ↦ foOsc s q.1 q.2 ψ) q hq))

/-- `B̄_{φ+ψ} ≤ 4 (B̄_φ + B̄_ψ)`. -/
theorem foBbar_add_le (s : ℝ) (xV : Vec d) (mV k : ℤ) {φ ψ : Vec d → ℝ}
    (hφ : MemLp φ 2 (volume.restrict (cube xV mV)))
    (hψ : MemLp ψ 2 (volume.restrict (cube xV mV))) :
    foBbar s xV mV k (fun p ↦ φ p + ψ p) ≤ 4 * (foBbar s xV mV k φ + foBbar s xV mV k ψ) := by
  set L := foPlus mV k with hL
  have hLm : L ≤ mV := min_le_right _ _
  have hfin := finite_foCentres (d := d) hLm
  unfold foBbar
  rw [← hL, finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
    finsum_mem_eq_finite_toFinset_sum _ hfin]
  set N : ℝ≥0∞ := ((foCentres d L mV).ncard : ℝ≥0∞)
  set a : (Fin d → ℤ) → ℝ≥0∞ := fun z ↦ foOsc s (xV + latticePt (L - 1) z) L φ with ha
  set b : (Fin d → ℤ) → ℝ≥0∞ := fun z ↦ foOsc s (xV + latticePt (L - 1) z) L ψ with hb
  have hterm : ∀ z ∈ hfin.toFinset,
      foOsc s (xV + latticePt (L - 1) z) L (fun p ↦ φ p + ψ p) ^ 2 ≤
        16 * (a z ^ 2 + b z ^ 2) := by
    intro z hz
    have hsub := Measure.restrict_mono (μ := volume)
      (foCentres_cube_subset (hfin.mem_toFinset.1 hz) xV) le_rfl
    have h := osa_foOsc_add_le s (xV + latticePt (L - 1) z) L (hφ.mono_measure hsub)
      (hψ.mono_measure hsub)
    have hmax : a z + b z ≤ 2 * max (a z) (b z) := by
      rw [two_mul]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)
    have hsq : max (a z) (b z) ^ 2 ≤ a z ^ 2 + b z ^ 2 := by
      rcases le_total (a z) (b z) with h' | h'
      · rw [max_eq_right h']
        exact le_add_self
      · rw [max_eq_left h']
        exact le_self_add
    refine (pow_le_pow_left' (h.trans (mul_le_mul' le_rfl hmax)) 2).trans ?_
    rw [← mul_assoc, mul_pow, show ((2 : ℝ≥0∞) * 2) ^ 2 = 16 by norm_num]
    exact mul_le_mul' le_rfl hsq
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have h16 : (16 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 4 := by
    rw [show (16 : ℝ≥0∞) = 4 ^ (2 : ℝ) by norm_num, ← ENNReal.rpow_mul]
    norm_num
  refine (ENNReal.rpow_le_rpow (ENNReal.div_le_div_right hsum N) (by norm_num)).trans ?_
  rw [mul_div_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), h16,
    ENNReal.add_div]
  exact mul_le_mul' le_rfl (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num))

end AnomalousScaling.FirstOrder
