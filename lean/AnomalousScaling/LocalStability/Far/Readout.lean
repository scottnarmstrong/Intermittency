module

public import AnomalousScaling.LocalStability.Exact.Readout
public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.Block.Defect12.Indicator
import AnomalousScaling.FirstOrder.Shell.Glue
import AnomalousScaling.LocalStability.Far.Forcing
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainB.Gagliardo
import AnomalousScaling.Prelim.HomogDet2.FracSeminorm
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# The fractional estimate for the readout flux

The cube-supported polynomial defining `readoutFlux` may jump tangentially
across a face. Its fractional seminorm at index (1/8) is nevertheless finite
and has the normalization used at AZ `sections/12-local-stability.tex:369`.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg vecNorm_sq_eq_vecNormSq)
open scoped ENNReal

namespace AnomalousScaling.LocalStability

private theorem far_readout_kernel_tail (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Vec d) (r : ℝ), 0 < r →
      (∫⁻ y in {y | r < ‖x - y‖},
        ENNReal.ofReal (vecNorm (x - y)) ^ (-((d : ℝ) + 1 / 4))) ≤
        ENNReal.ofReal (C * r ^ (-(1 / 4 : ℝ))) := by
  let β := (d : ℝ) + 1 / 4
  let G : Vec d → ℝ := fun w ↦ (Set.Ioi (1 : ℝ)).indicator (fun t ↦ t ^ (-β)) ‖w‖
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  let : Nontrivial (Vec d) := ⟨0, 1, fun h ↦ zero_ne_one (congrFun h (0 : Fin d))⟩
  have hG : Integrable G := by
    change Integrable (fun w : Vec d ↦ (Set.Ioi (1 : ℝ)).indicator (fun t ↦ t ^ (-β)) ‖w‖)
    rw [integrable_fun_norm_addHaar volume, Module.finrank_fin_fun]
    have h₀ : IntegrableOn (fun t : ℝ ↦ t ^ (-(5 / 4 : ℝ))) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    refine (h₀.integrable_indicator measurableSet_Ioi).integrableOn.congr_fun ?_ measurableSet_Ioi
    intro t ht
    change (Set.Ioi (1 : ℝ)).indicator (fun t ↦ t ^ (-(5 / 4 : ℝ))) t =
      t ^ (d - 1) • (Set.Ioi (1 : ℝ)).indicator (fun t ↦ t ^ (-β)) t
    change 0 < t at ht
    by_cases h : t ∈ Set.Ioi (1 : ℝ)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, smul_eq_mul, ← Real.rpow_natCast,
        ← Real.rpow_add ht]
      congr 1
      rw [Nat.cast_sub hd]
      dsimp [β]
      push_cast
      ring
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, smul_zero]
  have hG₀ (w : Vec d) : 0 ≤ G w :=
    Set.indicator_nonneg (fun t (_ : t ∈ Set.Ioi (1 : ℝ)) ↦
      Real.rpow_nonneg (zero_le_one.trans (le_of_lt ‹(1 : ℝ) < t›)) _) _
  refine ⟨∫ w, G w, integral_nonneg hG₀, ?_⟩
  intro x r hr
  have hle (y : Vec d) (hy : y ∈ {y | r < ‖x - y‖}) :
      ENNReal.ofReal (vecNorm (x - y)) ^ (-β) ≤
        ENNReal.ofReal (r ^ (-β) * G (r⁻¹ • (y - x))) := by
    have hnorm : r < ‖y - x‖ := by rwa [norm_sub_rev]
    have hn : 0 < ‖y - x‖ := hr.trans hnorm
    have harg : 1 < ‖r⁻¹ • (y - x)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_eq_div]
      exact (one_lt_div hr).2 hnorm
    dsimp [G]
    rw [Set.indicator_of_mem (show ‖r⁻¹ • (y - x)‖ ∈ Set.Ioi (1 : ℝ) from harg), norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
      Real.mul_rpow (inv_nonneg.2 hr.le) hn.le, Real.inv_rpow hr.le, ← mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hr _).ne', one_mul, ← ENNReal.ofReal_rpow_of_pos hn,
      ENNReal.rpow_neg, ENNReal.rpow_neg]
    refine ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by dsimp [β]; positivity))
    rw [norm_sub_rev]
    exact Algsuperdiff.Frozen.Assumptions.ShellField.norm_vec_le_vecNorm _
  have hm : MeasurableSet {y : Vec d | r < ‖x - y‖} :=
    measurableSet_lt measurable_const (measurable_const.sub measurable_id).norm
  refine ((setLIntegral_mono' hm hle).trans (lintegral_mono' Measure.restrict_le_self le_rfl)).trans_eq ?_
  have hsub : (∫⁻ y : Vec d, ENNReal.ofReal (r ^ (-β) * G (r⁻¹ • (y - x)))) =
      ∫⁻ y : Vec d, ENNReal.ofReal (r ^ (-β) * G (r⁻¹ • y)) := by
    simpa only [sub_eq_add_neg] using
      lintegral_add_right_eq_self (fun y : Vec d ↦ ENNReal.ofReal (r ^ (-β) * G (r⁻¹ • y))) (-x)
  have hg : Integrable (fun y : Vec d ↦ r ^ (-β) * G (r⁻¹ • y)) :=
    (hG.comp_smul (inv_ne_zero hr.ne')).const_mul _
  rw [hsub, ← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ fun y ↦
    mul_nonneg (Real.rpow_nonneg hr.le _) (hG₀ _)), integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume G hr.le, Module.finrank_fin_fun, smul_eq_mul]
  congr 1
  rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hr]
  have he : -β + (d : ℝ) = -(1 / 4 : ℝ) := by dsimp [β]; ring
  rw [he, mul_comm]

private theorem far_readout_indicator_sq (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) (l : ℤ),
      let χ := (cube z l).indicator (fun _ ↦ (1 : ℝ))
      fracSeminorm (1 / 8) (cube z (l + 1)) (fun x ↦ Pi.single (0 : Fin d) (χ x)) ^ 2 ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (-((l : ℝ) + 1) / 4)) := by
  obtain ⟨K, hK, htest⟩ := Block.blk_exists_indicator_test d
  obtain ⟨J, hJ, hindex⟩ := exists_fracSeminorm_le_of_index_le d
  let a := (3 : ℝ) ^ d
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨(J * K / a) ^ 2, sq_nonneg _, ?_⟩
  intro z l χ
  let U := cube z (l + 1)
  let e : Vec d := Pi.single 0 1
  let ψ : Vec d → Vec d := fun x ↦ ((cube z l).indicator (fun _ ↦ a) x - 1) • e
  let g : Vec d → Vec d := fun x ↦ Pi.single 0 (χ x)
  have he : vecNormSq e = 1 := by simp [e, vecNormSq, vecDot, Pi.single_apply]
  have he' : vecNorm e ≤ 1 := by
    rw [← Real.sqrt_sq (vecNorm_nonneg _), vecNorm_sq_eq_vecNormSq, he, Real.sqrt_one]
  obtain ⟨-, hfin, hn⟩ := htest z l e he'
  have hψ : fracSeminorm (1 / 4) U ψ ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (-((l : ℝ) + 1) / 4)) := by
    apply (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).1
    rw [ENNReal.toReal_ofReal (by positivity)]
    push_cast at hn
    have hh : fracFullNorm (1 / 4) (l + 1) U ψ ≤ K * 3 ^ (-((l : ℝ) + 1) / 4) := by
      convert hn using 1
      congr 2
      ring
    refine le_trans ?_ hh
    exact le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg zero_le_three _) (Real.sqrt_nonneg _))
  have hg (x y : Vec d) : ψ x - ψ y = a • (g x - g y) := by
    have hh (w : Vec d) : (cube z l).indicator (fun _ ↦ a) w = a * χ w := by
      by_cases hw : w ∈ cube z l <;> simp [χ, hw]
    simp only [ψ, hh, g, ← sub_smul]
    have hg' (t : ℝ) : Pi.single (0 : Fin d) t = t • e := by
      ext k
      by_cases hk : k = 0 <;> simp [e, hk]
    rw [hg', hg', ← sub_smul, smul_smul]
    congr 1
    ring
  have hnorm : ∀ t : ℝ, fracSeminorm t U ψ =
      ENNReal.ofReal a * fracSeminorm t U g := by
    intro t
    have hpt (x y : Vec d) :
        ENNReal.ofReal (vecNormSq (ψ x - ψ y)) =
          ENNReal.ofReal (a ^ 2) * ENNReal.ofReal (vecNormSq (g x - g y)) := by
      rw [hg, vecNormSq_smul, ENNReal.ofReal_mul (sq_nonneg _)]
    unfold fracSeminorm
    simp_rw [hpt, mul_assoc,
      lintegral_const_mul' (ENNReal.ofReal (a ^ 2)) _ ENNReal.ofReal_ne_top]
    rw [mul_left_comm, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_pow ha.le,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hstep := hindex 1 (one_mem _) z (l + 1) (1 / 4) (1 / 8) (by norm_num) (by norm_num) ψ
  rw [compare_rotCube_one] at hstep
  change fracSeminorm (1 / 8) U ψ ≤ _ at hstep
  have hpow : ENNReal.ofReal (J * (3 : ℝ) ^ (((1 / 4 : ℝ) - 1 / 8) * ↑(l + 1))) *
      ENNReal.ofReal (K * (3 : ℝ) ^ (-((l : ℝ) + 1) / 4)) =
        ENNReal.ofReal (J * K * (3 : ℝ) ^ (-((l : ℝ) + 1) / 8)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    rw [mul_mul_mul_comm, ← Real.rpow_add three_pos]
    congr 2
    ring
  have h1 := hstep.trans ((mul_le_mul_right hψ _).trans_eq hpow)
  rw [hnorm] at h1
  have h2 : fracSeminorm (1 / 8) U g ≤ ENNReal.ofReal ((J * K / a) *
      (3 : ℝ) ^ (-((l : ℝ) + 1) / 8)) := by
    refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.2 ha)
      ENNReal.ofReal_ne_top).1 ?_
    refine h1.trans_eq ?_
    rw [← ENNReal.ofReal_mul ha.le]
    congr 1
    field_simp
  refine (pow_le_pow_left' h2 2).trans_eq ?_
  rw [← ENNReal.ofReal_pow (by positivity), mul_pow, ← Real.rpow_mul_natCast zero_le_three]
  congr 2
  push_cast
  ring_nf

private theorem far_readout_extend_sq (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) (l : ℤ) (g : Vec d → Vec d) (B : ℝ),
      Measurable g → (∀ x ∉ cube z l, g x = 0) →
      (∀ x ∈ cube z l, vecNormSq (g x) ≤ B ^ 2) →
      ∀ V : Set (Vec d), volume V ≠ 0 → volume V ≠ ∞ →
        volume V * fracSeminorm (1 / 8) V g ^ 2 ≤
          volume (cube z (l + 1)) * fracSeminorm (1 / 8) (cube z (l + 1)) g ^ 2 +
            ENNReal.ofReal (C * B ^ 2 * (3 : ℝ) ^ (-(l : ℝ) / 4)) * volume (cube z l) := by
  obtain ⟨K, hK, htail⟩ := far_readout_kernel_tail d
  refine ⟨2 * K * (2 : ℝ) ^ (1 / 4 : ℝ), by positivity, ?_⟩
  intro z l g B hgm hg hB V hV₀ hV₁
  let W := cube z l
  let U := cube z (l + 1)
  have hWU : W ⊆ U := compare_cube_mono z (by omega)
  have hUpos : 0 < (volume U).toReal := by
    change 0 < (volume (cube z (l + 1))).toReal
    rw [(compare_cube_domain z (l + 1)).2.2.2]
    positivity
  have hU₀ : volume U ≠ 0 := (ENNReal.toReal_pos_iff.mp hUpos).1.ne'
  have hU₁ : volume U ≠ ∞ := (compare_cube_domain z (l + 1)).2.2.1
  have hm : MeasurableSet U := (compare_cube_domain z (l + 1)).1.isOpen.measurableSet
  have hWm : MeasurableSet W := (compare_cube_domain z l).1.isOpen.measurableSet
  let k (x y : Vec d) := ENNReal.ofReal (vecNorm (x - y)) ^ (-((d : ℝ) + 1 / 4))
  let p (x y : Vec d) := ENNReal.ofReal (vecNormSq (g x - g y)) * k x y
  have hvs (v w : Vec d) : vecNormSq (v - w) = vecNormSq (w - v) := by
    unfold vecNormSq vecDot
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.sub_apply]
    ring
  have hs : ∀ x y, p x y = p y x := by
    intro x y
    have hh : vecNorm (x - y) = vecNorm (y - x) := by
      rw [← Real.sqrt_sq (vecNorm_nonneg (x - y)), ← Real.sqrt_sq (vecNorm_nonneg (y - x)),
        vecNorm_sq_eq_vecNormSq, vecNorm_sq_eq_vecNormSq, hvs]
    simp only [p, k, hvs (g x) (g y), hh]
  have hmeas : Measurable (fun xy : Vec d × Vec d ↦ p xy.1 xy.2) := by
    have hsq := TwoLevel.chain_continuous_vecNormSq (d := d)
    have hnorm (w : Vec d) : vecNorm w = Real.sqrt (vecNormSq w) := by
      rw [← vecNorm_sq_eq_vecNormSq, Real.sqrt_sq (vecNorm_nonneg _)]
    simp only [p, k, hnorm]
    exact (hsq.measurable.comp ((hgm.comp measurable_fst).sub (hgm.comp measurable_snd))).ennreal_ofReal.mul
      ((hsq.comp (continuous_fst.sub continuous_snd)).sqrt.measurable.ennreal_ofReal.pow_const _)
  have hZ (x : Vec d) (hx : x ∈ Uᶜ) : g x = 0 := hg x fun h ↦ hx (hWU h)
  let r := (3 : ℝ) ^ l / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hsep (x : Vec d) (hx : x ∈ W) (y : Vec d) (hy : y ∈ Uᶜ) : r < ‖x - y‖ := by
    have hx' : dist x z < r := Metric.mem_ball.1 (Block.blk_cube_eq_ball z l ▸ hx)
    have hy' : (3 : ℝ) ^ (l + 1) / 2 ≤ dist y z := by
      by_contra! h
      apply hy
      change y ∈ cube z (l + 1)
      rw [Block.blk_cube_eq_ball]
      exact Metric.mem_ball.2 h
    have ht := dist_triangle y x z
    rw [dist_comm y x, dist_eq_norm x y] at ht
    rw [zpow_add₀ three_ne_zero] at hy'
    norm_num at hy'
    dsimp [r] at hx' ⊢
    linarith only [hx', hy', ht, zpow_pos (three_pos : (0 : ℝ) < 3) l]
  let D := ENNReal.ofReal (B ^ 2 * (K * r ^ (-(1 / 4 : ℝ))))
  have hcross : (∫⁻ x in U, ∫⁻ y in Uᶜ, p x y) ≤ D * volume W := by
    have hh (x : Vec d) : (∫⁻ y in Uᶜ, p x y) ≤ W.indicator (fun _ ↦ D) x := by
      by_cases hx : x ∈ W
      · rw [Set.indicator_of_mem hx]
        have hpt (y : Vec d) (hy : y ∈ Uᶜ) : p x y ≤ ENNReal.ofReal (B ^ 2) * k x y := by
          simp only [p, hZ y hy, sub_zero]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hB x hx)) _
        refine (setLIntegral_mono' hm.compl hpt).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have hsub : Uᶜ ⊆ {y | r < ‖x - y‖} := fun y hy ↦ hsep x hx y hy
        refine (mul_le_mul_right ((lintegral_mono_set hsub).trans (htail x r hr)) _).trans_eq ?_
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      · rw [Set.indicator_of_notMem hx]
        have hzero : (∫⁻ y in Uᶜ, p x y) = 0 := by
          refine (setLIntegral_congr_fun hm.compl fun y hy ↦ ?_).trans lintegral_zero
          simp [p, hg x hx, hZ y hy, vecNormSq, vecDot]
        rw [hzero]
    refine (lintegral_mono hh).trans (le_trans
      (lintegral_mono' Measure.restrict_le_self le_rfl) ?_)
    rw [lintegral_indicator hWm, lintegral_const, Measure.restrict_apply_univ]
  have hswap : (∫⁻ x in Uᶜ, ∫⁻ y in U, p x y) = ∫⁻ x in U, ∫⁻ y in Uᶜ, p x y := by
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    exact lintegral_congr fun x ↦ lintegral_congr fun y ↦ hs y x
  have hcc : (∫⁻ x in Uᶜ, ∫⁻ y in Uᶜ, p x y) = 0 := by
    refine (setLIntegral_congr_fun hm.compl fun x hx ↦ ?_).trans lintegral_zero
    refine (setLIntegral_congr_fun hm.compl fun y hy ↦ ?_).trans lintegral_zero
    simp [p, hZ x hx, hZ y hy, vecNormSq, vecDot]
  have hsplit : (∫⁻ x, ∫⁻ y, p x y) =
      (∫⁻ x in U, ∫⁻ y in U, p x y) + 2 * ∫⁻ x in U, ∫⁻ y in Uᶜ, p x y := by
    rw [← lintegral_add_compl (fun x ↦ ∫⁻ y, p x y) hm]
    have hinner (x : Vec d) : (∫⁻ y, p x y) =
        (∫⁻ y in U, p x y) + ∫⁻ y in Uᶜ, p x y := (lintegral_add_compl (p x) hm).symm
    simp_rw [hinner]
    have hleft : Measurable (fun x ↦ ∫⁻ y in U, p x y) := hmeas.lintegral_prod_right
    rw [lintegral_add_left hleft, lintegral_add_left hleft, hswap, hcc, add_zero, add_assoc, two_mul]
  have hraw (A : Set (Vec d)) (hA₀ : volume A ≠ 0) (hA₁ : volume A ≠ ∞) :
      (∫⁻ x in A, ∫⁻ y in A, p x y) = volume A * fracSeminorm (1 / 8) A g ^ 2 := by
    simpa only [p, k, show (2 : ℝ) * (1 / 8) = 1 / 4 by norm_num] using
      FirstOrder.foShell_lintegral_eq_fracSeminorm hA₀ hA₁ (1 / 8) g
  rw [← hraw V hV₀ hV₁, ← hraw U hU₀ hU₁]
  refine ((lintegral_mono' Measure.restrict_le_self fun x ↦
    lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq hsplit).trans ?_
  refine add_le_add_right ((mul_le_mul_right hcross _).trans_eq ?_) _
  rw [← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
  congr 2
  dsimp [D, r]
  rw [div_eq_mul_inv, Real.mul_rpow (zpow_nonneg zero_le_three _) (by norm_num),
    Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    neg_neg, ← Real.rpow_intCast, ← Real.rpow_mul zero_le_three]
  rw [show (l : ℝ) * -(1 / 4) = -(l : ℝ) / 4 by ring]
  ring

/-- The (1/8)-seminorm of the readout flux with the source normalization
(3^{l/8}mathfrak h_{1/8}(mathbf F_zeta;U_l)) (AZ `12:369`). -/
theorem exists_far_readoutFlux_frac_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (L' l : ℤ) (ζ : Vec d), vecNormSq ζ = 1 →
      let V := cube z l
      let W := cube z L'
      ENNReal.ofReal ((3 : ℝ) ^ ((l : ℝ) / 8)) * fracSeminorm (1 / 8) V (readoutFlux z L' ζ) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (((l : ℝ) - L') / 8) *
          (Real.sqrt ((volume V).toReal * (volume W).toReal))⁻¹) := by
  obtain ⟨K, hK, hχ⟩ := far_readout_indicator_sq d
  obtain ⟨P, hP, hprod⟩ := exists_far_fracSeminorm_smul_sq_le d
  obtain ⟨T, hT, htail⟩ := far_readout_extend_sq d
  let R := (3 : ℝ) ^ d * (2 * 15 ^ 2 * K + P * 18 ^ 2 * (3 : ℝ) ^ (7 / 4 : ℝ)) + T * 15 ^ 2
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨Real.sqrt R, Real.sqrt_pos.2 hR, ?_⟩
  intro z L' l ζ hζ V W
  let U := cube z (L' + 1)
  let s := (3 : ℝ) ^ L'
  let a := (volume W).toReal⁻¹
  have hs : 0 < s := zpow_pos three_pos _
  have hvol (k : ℤ) : (volume (cube z k)).toReal = ((3 : ℝ) ^ k) ^ d :=
    (compare_cube_domain z k).2.2.2
  have hV : 0 < (volume V).toReal := by rw [show V = cube z l from rfl, hvol]; positivity
  have hW : 0 < (volume W).toReal := by rw [show W = cube z L' from rfl, hvol]; positivity
  have ha : 0 < a := inv_pos.2 hW
  have hU₀ : 0 < (volume U).toReal := by rw [show U = cube z (L' + 1) from rfl, hvol]; positivity
  have hUfin : volume U ≠ ∞ := (compare_cube_domain z (L' + 1)).2.2.1
  have hVfin : volume V ≠ ∞ := (compare_cube_domain z l).2.2.1
  have hWfin : volume W ≠ ∞ := (compare_cube_domain z L').2.2.1
  let f : Vec d → Vec d := fun x i ↦ 6 * s⁻¹ ^ 2 * a * ζ i * ((x i - z i) ^ 2 - s ^ 2 / 4)
  let χ := W.indicator (fun _ ↦ (1 : ℝ))
  have hs₁ : (3 : ℝ) ^ (L' + 1) = 3 * s := by rw [zpow_add₀ three_ne_zero]; norm_num; ring
  have hcoord (x : Vec d) (hx : x ∈ U) (i : Fin d) : |x i - z i| ≤ 3 * s / 2 := by
    have hh : dist x z < (3 : ℝ) ^ (L' + 1) / 2 :=
      Metric.mem_ball.1 (Block.blk_cube_eq_ball z (L' + 1) ▸ hx)
    rw [hs₁] at hh
    exact (Real.dist_eq _ _ ▸ dist_le_pi_dist x z i).trans hh.le
  have hquadratic (x : Vec d) (hx : x ∈ U) :
      vecNormSq (f x) ≤ (15 * a) ^ 2 := by
    nth_rw 1 [← mul_one ((15 * a) ^ 2)]
    rw [← hζ, vecNormSq, vecNormSq, vecDot, vecDot, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpos : 0 ≤ 6 * s⁻¹ ^ 2 * a := by positivity
    have hsquare := pow_le_pow_left₀ (abs_nonneg _) (hcoord x hx i) 2
    rw [sq_abs] at hsquare
    have hbound : |(x i - z i) ^ 2 - s ^ 2 / 4| ≤ (5 / 2 : ℝ) * s ^ 2 := by
      exact abs_le.2 ⟨by nlinarith only [sq_nonneg (x i - z i), sq_nonneg s],
        by nlinarith only [hsquare, sq_nonneg s]⟩
    have hh : |f x i| ≤ (15 * a) * |ζ i| := by
      dsimp [f]
      rw [abs_mul, abs_mul, abs_of_nonneg hpos]
      refine (mul_le_mul_of_nonneg_left hbound (mul_nonneg hpos (abs_nonneg _))).trans_eq ?_
      field_simp
      ring
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rwa [mul_pow, sq_abs, sq_abs, pow_two (f x i), pow_two (ζ i)] at hsq
  have hLipschitz (x : Vec d) (hx : x ∈ U) (y : Vec d) (hy : y ∈ U) :
      vecNormSq (f x - f y) ≤ (18 * s⁻¹ * a) ^ 2 * vecNormSq (x - y) := by
    simp only [vecNormSq, vecDot, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpos : 0 ≤ 6 * s⁻¹ ^ 2 * a := by positivity
    have hζi : |ζ i| ≤ 1 := by
      refine abs_le_of_sq_le_sq ?_ zero_le_one
      rw [one_pow, ← hζ, vecNormSq, vecDot, pow_two]
      exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (ζ j)) (Finset.mem_univ _)
    have hxy : |(x i - z i) + (y i - z i)| ≤ 3 * s :=
      (abs_add_le _ _).trans (by linarith only [hcoord x hx i, hcoord y hy i])
    have hh : |f x i - f y i| ≤ (18 * s⁻¹ * a) * |x i - y i| := by
      have he : f x i - f y i =
          (6 * s⁻¹ ^ 2 * a) * ζ i * ((x i - y i) * ((x i - z i) + (y i - z i))) := by
        dsimp [f]
        ring
      rw [he, abs_mul, abs_mul ((6 * s⁻¹ ^ 2 * a) : ℝ), abs_mul (x i - y i), abs_of_nonneg hpos]
      refine (mul_le_mul (mul_le_of_le_one_right hpos hζi)
        (mul_le_mul_of_nonneg_left hxy (abs_nonneg _)) (by positivity) hpos).trans_eq ?_
      field_simp
      ring
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hh 2
    simpa only [mul_pow, sq_abs, pow_two (f x i - f y i), pow_two (x i - y i),
      Pi.sub_apply] using hsq
  have heq : readoutFlux z L' ζ = fun x ↦ χ x • f x := by
    funext x i
    by_cases hx : x ∈ W
    · have hpow : (3 : ℝ) ^ (-2 * L') = s⁻¹ ^ 2 := by
        dsimp [s]
        rw [show -2 * L' = -L' * 2 by ring, zpow_mul, zpow_neg, zpow_ofNat]
      have hpow' : (3 : ℝ) ^ (2 * L') = s ^ 2 := by
        dsimp [s]
        rw [mul_comm, zpow_mul, zpow_ofNat]
      change x ∈ cube z L' at hx
      simp only [readoutFlux, Set.indicator_of_mem hx, χ, W, one_smul, f, hpow, hpow', a]
    · have hx' : x ∉ cube z L' := hx
      simp only [readoutFlux, Set.indicator_of_notMem hx', χ, W, zero_smul, Pi.zero_apply]
  have hχm : Measurable χ := measurable_const.indicator (compare_cube_domain z L').1.isOpen.measurableSet
  have hfm : Measurable f := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    dsimp [f]
    fun_prop
  have hgm : Measurable (readoutFlux z L' ζ) := heq ▸ hχm.smul hfm
  have hgzero (x : Vec d) (hx : x ∉ W) : readoutFlux z L' ζ x = 0 := Set.indicator_of_notMem hx _
  have hWU : W ⊆ U := compare_cube_mono z (by omega)
  have hgB (x : Vec d) (hx : x ∈ W) : vecNormSq (readoutFlux z L' ζ x) ≤ (15 * a) ^ 2 := by
    rw [heq]
    change vecNormSq (χ x • f x) ≤ _
    rw [show χ x = 1 from Set.indicator_of_mem hx _, one_smul]
    exact hquadratic x (hWU hx)
  have hnear := hprod z (L' + 1) χ f (15 * a) (18 * s⁻¹ * a) hχm hquadratic hLipschitz
  rw [← heq] at hnear
  have hind := hχ z L'
  have hone : (volume U)⁻¹ * (∫⁻ x in U, ENNReal.ofReal (χ x ^ 2)) ≤ 1 := by
    have hi (x : Vec d) : ENNReal.ofReal (χ x ^ 2) ≤ 1 := by
      by_cases hx : x ∈ W <;> simp [χ, hx]
    refine (mul_le_mul_right (lintegral_mono hi) _).trans ?_
    rw [lintegral_const, Measure.restrict_apply_univ, one_mul,
      ENNReal.inv_mul_cancel (ENNReal.toReal_pos_iff.mp hU₀).1.ne' hUfin]
  let B₀ : ℝ := 2 * 15 ^ 2 * K + P * 18 ^ 2 * (3 : ℝ) ^ (7 / 4 : ℝ)
  let Z := (3 : ℝ) ^ (-(L' : ℝ) / 4)
  have hZ : 0 < Z := Real.rpow_pos_of_pos three_pos _
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hind' : fracSeminorm (1 / 8) U (fun x ↦ Pi.single (0 : Fin d) (χ x)) ^ 2 ≤
      ENNReal.ofReal (K * Z) := by
    refine hind.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hK))
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hnear' : fracSeminorm (1 / 8) U (readoutFlux z L' ζ) ^ 2 ≤ ENNReal.ofReal (B₀ * a ^ 2 * Z) := by
    have hb : ENNReal.ofReal (P * (18 * s⁻¹ * a) ^ 2 * (3 : ℝ) ^ ((7 / 4 : ℝ) * ↑(L' + 1))) *
        (volume U)⁻¹ * (∫⁻ x in U, ENNReal.ofReal (χ x ^ 2)) ≤
        ENNReal.ofReal (P * (18 * s⁻¹ * a) ^ 2 * (3 : ℝ) ^ ((7 / 4 : ℝ) * ↑(L' + 1))) := by
      rw [mul_assoc]
      exact mul_le_of_le_one_right zero_le hone
    refine hnear.trans ((add_le_add (mul_le_mul_right hind' _) hb).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (15 * a) ^ 2),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have he : s⁻¹ ^ 2 * (3 : ℝ) ^ ((7 / 4 : ℝ) * ↑(L' + 1)) =
        (3 : ℝ) ^ (7 / 4 : ℝ) * Z := by
      dsimp [s, Z]
      rw [← zpow_neg, ← Real.rpow_intCast, ← Real.rpow_mul_natCast zero_le_three,
        ← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
      congr 1
      push_cast
      ring
    dsimp [B₀]
    simp only [mul_pow]
    linear_combination (P * 18 ^ 2 * a ^ 2) * he
  have huv : volume U = ENNReal.ofReal ((3 : ℝ) ^ d * (volume W).toReal) := by
    rw [← ENNReal.ofReal_toReal hUfin]
    congr 1
    change (volume (cube z (L' + 1))).toReal = (3 : ℝ) ^ d * (volume (cube z L')).toReal
    rw [hvol, hvol, hs₁, mul_pow]
  have hwv : volume W = ENNReal.ofReal (volume W).toReal :=
    (ENNReal.ofReal_toReal hWfin).symm
  have hvv : volume V = ENNReal.ofReal (volume V).toReal :=
    (ENNReal.ofReal_toReal hVfin).symm
  have hraw := htail z L' (readoutFlux z L' ζ) (15 * a) hgm hgzero hgB V
    (ENNReal.toReal_pos_iff.mp hV).1.ne' hVfin
  have hlim : volume V * fracSeminorm (1 / 8) V (readoutFlux z L' ζ) ^ 2 ≤
      ENNReal.ofReal (R * a * Z) := by
    refine hraw.trans ((add_le_add_left (mul_le_mul_right hnear' _) _).trans_eq ?_)
    change volume U * _ + _ * volume W = _
    rw [huv, hwv, ENNReal.toReal_ofReal hW.le, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (3 : ℝ) ^ d * (volume W).toReal),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ T * (15 * a) ^ 2 * Z),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp [R, B₀, a]
    field_simp
  let A := Real.sqrt R * (3 : ℝ) ^ (-(L' : ℝ) / 8) *
    (Real.sqrt ((volume V).toReal * (volume W).toReal))⁻¹
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hsquare : (volume V).toReal * A ^ 2 = R * a * Z := by
    dsimp [A, a, Z]
    rw [mul_pow, mul_pow, Real.sq_sqrt hR.le, inv_pow, Real.sq_sqrt (mul_nonneg hV.le hW.le),
      ← Real.rpow_mul_natCast zero_le_three]
    rw [show -(L' : ℝ) / 8 * (2 : ℕ) = -(L' : ℝ) / 4 by norm_num; ring]
    field_simp
  have hle : fracSeminorm (1 / 8) V (readoutFlux z L' ζ) ≤ ENNReal.ofReal A := by
    refine (ENNReal.rpow_le_rpow_iff (z := 2) (by norm_num)).1 ?_
    change _ ^ ((2 : ℕ) : ℝ) ≤ _ ^ ((2 : ℕ) : ℝ)
    rw [ENNReal.rpow_natCast, ENNReal.rpow_natCast]
    refine (ENNReal.mul_le_mul_iff_right (ENNReal.toReal_pos_iff.mp hV).1.ne' hVfin).1 ?_
    rw [hvv]
    rw [← ENNReal.ofReal_pow hA, ← ENNReal.ofReal_mul hV.le, hsquare, ← hvv]
    exact hlim
  refine (mul_le_mul_right hle _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_three _)]
  congr 1
  dsimp [A]
  rw [← mul_assoc, mul_left_comm _ (Real.sqrt R), ← Real.rpow_add three_pos]
  congr 3
  ring

end AnomalousScaling.LocalStability
