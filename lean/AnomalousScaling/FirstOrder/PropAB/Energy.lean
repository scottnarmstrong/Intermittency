module

public import AnomalousScaling.FirstOrder.Defs.Cells
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.FirstOrder.Defs.Displays
import AnomalousScaling.FirstOrder.PropAB.Whole
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.Prelim.Compare.Pairing

/-!
# Forced problems of one shell: the energy of a forced solution

AZ `(e.fo.energy)` (`sections/13-first-order.tex:168`, proof `13:171`): the energy of a forced
solution on the cube two scales below is bounded by its oscillation and the amplitude of the
forcing. On a cube of scale below the shell this is `(e.fo.cacc)`; otherwise one subtracts the
solution of the problem with zero boundary values, bounded by `l.fo.propagation`(b).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn normalizedL2On normalizedL2On_add_le
  normalizedL2On_neg volumeAverage_le_of_subset)
open Homogenization.Book.Ch02 (vecNorm vecNorm_sq_eq_vecNormSq)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- The energy on the concentric cube `n` scales below. -/
private theorem foProp_energy_subcube (σ ν : ℝ) (x : Vec d) {k l : ℤ} (n : ℕ) (h : k + n = l)
    {G : Vec d → Vec d} (hG : MemVectorL2 (cube x l) G) :
    foEnergy σ ν (cube x k) G ≤ ((3 : ℝ) ^ d) ^ n * foEnergy σ ν (cube x l) G := by
  set c : ℝ := ((3 : ℝ) ^ d) ^ n with hc
  have hc1 : 1 ≤ c := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hc0 : 0 ≤ c := zero_le_one.trans hc1
  have hvol : ∀ j : ℤ, 0 < (volume (cube x j)).toReal := fun j ↦ by
    rw [(compare_cube_domain x j).2.2.2]
    exact pow_pos (zpow_pos three_pos _) _
  have hratio : (volume (cube x l)).toReal / (volume (cube x k)).toReal = c := by
    rw [div_eq_iff (hvol k).ne', (compare_cube_domain x l).2.2.2,
      (compare_cube_domain x k).2.2.2, ← h, zpow_add₀ three_ne_zero, zpow_natCast, mul_pow,
      mul_comm, hc, ← pow_mul, ← pow_mul, mul_comm n]
  have havg := volumeAverage_le_of_subset (f := fun y ↦ vecNormSq (G y))
    (compare_cube_mono x (show k ≤ l by lia)) (hvol l) (hvol k) (fun _ ↦ vecNormSq_nonneg _)
    (integrableOn_vecDot_of_memVectorL2 hG hG)
  rw [hratio] at havg
  have hsqrt : Real.sqrt c ≤ c := Real.sqrt_le_iff.2 ⟨hc0, le_self_pow₀ hc1 two_ne_zero⟩
  have h2 := (Real.sqrt_le_sqrt havg).trans
    ((Real.sqrt_mul hc0 _).le.trans (mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)))
  simp only [foEnergy, normalizedL2On, vecNorm_sq_eq_vecNormSq]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
    (inv_nonneg.2 (Real.sqrt_nonneg _))).trans_eq ?_
  ring

/-- The energy of a sum of gradients. -/
private theorem foProp_energy_add (σ ν : ℝ) {U : Set (Vec d)} {F G : Vec d → Vec d}
    (hF : MemVectorL2 U F) (hG : MemVectorL2 U G) :
    foEnergy σ ν U (fun y ↦ F y + G y) ≤ 2 * (foEnergy σ ν U F + foEnergy σ ν U G) := by
  have hint : ∀ H : Vec d → Vec d, MemVectorL2 U H → IntegrableOn (fun y ↦ vecNormSq (H y)) U :=
    fun H hH ↦ integrableOn_vecDot_of_memVectorL2 hH hH
  have h0 : ∀ H : Vec d → Vec d, 0 ≤ volumeAverage U fun y ↦ vecNormSq (H y) := fun H ↦
    mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg fun _ ↦ vecNormSq_nonneg _)
  have hle : (volumeAverage U fun y ↦ vecNormSq (F y + G y)) ≤
      2 * ((volumeAverage U fun y ↦ vecNormSq (F y)) +
        volumeAverage U fun y ↦ vecNormSq (G y)) := by
    have h := integral_mono (hint _ (hF.add hG)) (((hint F hF).add (hint G hG)).const_mul 2)
      fun y ↦ vecNormSq_add_le (F y) (G y)
    simp only [Pi.add_apply] at h
    rw [integral_const_mul, integral_add (hint F hF) (hint G hG)] at h
    unfold volumeAverage
    refine (mul_le_mul_of_nonneg_left h (inv_nonneg.2 ENNReal.toReal_nonneg)).trans_eq ?_
    ring
  have hsqrt : Real.sqrt (volumeAverage U fun y ↦ vecNormSq (F y + G y)) ≤
      2 * (Real.sqrt (volumeAverage U fun y ↦ vecNormSq (F y)) +
        Real.sqrt (volumeAverage U fun y ↦ vecNormSq (G y))) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, hle.trans ?_⟩
    have h1 := Real.sq_sqrt (h0 F)
    have h2 := Real.sq_sqrt (h0 G)
    have h3 := mul_nonneg (Real.sqrt_nonneg (volumeAverage U fun y ↦ vecNormSq (F y)))
      (Real.sqrt_nonneg (volumeAverage U fun y ↦ vecNormSq (G y)))
    nlinarith only [h1, h2, h3, h0 F, h0 G]
  simp only [foEnergy, normalizedL2On, vecNorm_sq_eq_vecNormSq]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _))
    (inv_nonneg.2 (Real.sqrt_nonneg _))).trans_eq ?_
  ring

/-- The oscillation of `v - z` is at most that of `v` plus the size of `z`. -/
private theorem foProp_oscillation_sub_le (x : Vec d) (t : ℤ) {v z : Vec d → ℝ}
    (hv : MemLp v 2 (volume.restrict (cube x t))) (hz : MemLp z 2 (volume.restrict (cube x t))) :
    cubeOscillation (cube x t) t (fun y ↦ v y - z y) ≤
      cubeOscillation (cube x t) t v + (3 : ℝ) ^ (-t) * normalizedL2On (cube x t) z := by
  have : IsFiniteMeasure (volume.restrict (cube x t)) :=
    isFiniteMeasure_restrict.2 (compare_cube_domain x t).2.2.1
  have hvol : (volume (cube x t)).toReal ≠ 0 := by
    rw [(compare_cube_domain x t).2.2.2]
    exact (pow_pos (zpow_pos three_pos _) _).ne'
  have havg : volumeAverage (cube x t) (fun y ↦ v y - z y) =
      volumeAverage (cube x t) v - volumeAverage (cube x t) z := by
    unfold volumeAverage
    rw [integral_sub (hv.integrable one_le_two) (hz.integrable one_le_two), mul_sub]
  have hvar : normalizedL2On (cube x t) (fun y ↦ z y - volumeAverage (cube x t) z) ≤
      normalizedL2On (cube x t) z :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (foVariance_le hvol hz)
      (inv_nonneg.2 ENNReal.toReal_nonneg))
  have h := normalizedL2On_add_le (W := cube x t)
    (f := fun y ↦ v y - volumeAverage (cube x t) v)
    (g := fun y ↦ -(z y - volumeAverage (cube x t) z))
    (hv.sub (memLp_const _)) (hz.sub (memLp_const _)).neg
  rw [normalizedL2On_neg] at h
  have he : (fun y ↦ v y - z y - volumeAverage (cube x t) (fun y ↦ v y - z y)) =
      fun y ↦ (v y - volumeAverage (cube x t) v) + -(z y - volumeAverage (cube x t) z) :=
    funext fun y ↦ by rw [havg]; ring
  unfold cubeOscillation
  rw [he, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h.trans (add_le_add le_rfl hvar))
    (zpow_nonneg zero_le_three _)

/-- **`(e.fo.energy)`** (`13:168`): let `-∇·η∇v = ∇·g` in `U = x + □_t`, where `g` has amplitude
`θ` at the shell `k` on `U`, with `ε(U;η) ≤ 1` and, if `t ≥ k`, `ε(Q;η) ≤ 1` for
`Q ∈ 𝒬_k(U)`. If `U'` is the concentric cube of scale `t - 2`, then
`𝖾(U';v) ≤ C (M(U;v) + θ (1 + 3^{s(t-k)_+} ε(U;η)))`. -/
theorem fo_energy (d : ℕ) [NeZero d] {s : ℝ} (hs : 0 < s) (hs8 : s ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (t k : ℤ) (η : CoeffField d),
      IsUniformlyElliptic (cube x t) η →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ y ∂volume.restrict (cube x t), symmPart (η y) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ (g : Vec d → Vec d) (θ : ℝ), HasFoAmplitude σ s θ x t k g →
      ∀ v : H1Function (cube x t), IsDivFormWeakSolutionOn η (cube x t) v g →
        foError (s / 8) σ x t η ≤ 1 →
        (k ≤ t → ∀ z ∈ cellIndex d k t, foError (s / 8) σ (x + latticePt k z) k η ≤ 1) →
        foEnergy σ ν (cube x (t - 2)) v.grad ≤
          C * (cubeOscillation (cube x t) t v.toFun +
            θ * (1 + (3 : ℝ) ^ (s * max ((t : ℝ) - k) 0) * foError (s / 8) σ x t η)) := by
  obtain ⟨C₁, hC₁, Hw⟩ := fo_propagation_whole d hs (hs8.trans (by norm_num))
  obtain ⟨C₂, hC₂, Hc⟩ := fo_cacc d hs hs8
  set L : ℝ := (3 : ℝ) ^ d with hL
  have hL1 : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  set C : ℝ := 2 * L * C₂ * (1 + C₁) + 2 * L ^ 2 * C₁ with hC
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, fun x t k η hη ν hν hsymm σ hσ g θ hamp v hv hε hcells ↦ ?_⟩
  obtain ⟨hg, hgfin, hone, -⟩ := id hamp
  have hf0 : 0 ≤ foForcing σ s x t g := foForcing_nonneg hσ.le ..
  have hg0 : 0 ≤ σ⁻¹ * normalizedL2On (cube x t) (fun y ↦ vecNorm (g y)) :=
    mul_nonneg (inv_nonneg.2 hσ.le) (Real.sqrt_nonneg _)
  have hθ : 0 ≤ θ :=
    le_trans (add_nonneg hg0 (mul_nonneg (Real.rpow_nonneg zero_le_three _) hf0)) hone
  set F : ℝ := 1 + (3 : ℝ) ^ (s * max ((t : ℝ) - k) 0) * foError (s / 8) σ x t η with hF
  have hF1 : 1 ≤ F := le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg zero_le_three _)
    (foError_nonneg (div_pos hs (by norm_num)) ..))
  have hθF : θ ≤ θ * F := le_mul_of_one_le_right hθ hF1
  have hθF0 : 0 ≤ θ * F := hθ.trans hθF
  set M := cubeOscillation (cube x t) t v.toFun with hM
  have hM0 : 0 ≤ M := mul_nonneg (zpow_nonneg zero_le_three _) (Real.sqrt_nonneg _)
  have hmono : cube x (t - 1) ⊆ cube x t := compare_cube_mono x (by lia)
  -- from the cube of scale `t - 1` to that of scale `t - 2`
  have hstep : ∀ w : H1Function (cube x t),
      foEnergy σ ν (cube x (t - 2)) w.grad ≤ L * foEnergy σ ν (cube x (t - 1)) w.grad := fun w ↦ by
    have h := foProp_energy_subcube σ ν x (k := t - 2) (l := t - 1) 1 (by lia) (G := w.grad)
      (w.grad_memVectorL2.mono_measure (Measure.restrict_mono hmono le_rfl))
    rwa [pow_one] at h
  rcases lt_or_ge t k with htk | hkt
  · have hmax : max ((t : ℝ) - k) 0 = 0 :=
      max_eq_right (sub_nonpos.2 (by exact_mod_cast htk.le))
    rw [hmax, mul_zero, neg_zero, Real.rpow_zero, one_mul] at hone
    have hf : foForcing σ s x t g ≤ θ := (le_add_of_nonneg_left hg0).trans hone
    have h := Hc x t η hη ν hν hsymm σ hσ g hg hgfin v hv hε
    refine (hstep v).trans ((mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hf.trans hθF)) hC₂.le)) hL0.le).trans ?_)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (add_nonneg hM0 hθF0)
    have h1 : L * C₂ ≤ 2 * L * C₂ * (1 + C₁) := by
      have h2 : 0 ≤ L * C₂ := (mul_pos hL0 hC₂).le
      nlinarith only [h2, mul_nonneg h2 hC₁.le]
    exact h1.trans (le_add_of_nonneg_right (by positivity))
  · obtain ⟨z, hz⟩ := compare_exists_dirichlet (compare_cube_domain x t).1
      (compare_cube_domain x t).2.1 hη hg
    have hmax : max ((t : ℝ) - k) 0 = (t : ℝ) - k :=
      max_eq_left (sub_nonneg.2 (by exact_mod_cast hkt))
    obtain ⟨hze, hzn⟩ := Hw x t k hkt η hη ν hν hsymm σ hσ g θ hamp z hz (hcells hkt)
    rw [← hmax, mul_assoc, ← hF] at hzn
    set w : H1Function (cube x t) := v - z.toH1Function with hw
    -- `v - z` solves the unforced equation
    have hwsol : IsDivFormWeakSolutionOn η (cube x t) w (fun _ ↦ 0) := by
      intro φ
      have hint : ∀ u : H1Function (cube x t), IntegrableOn
          (fun y ↦ vecDot (matVecMul (η y) (u.grad y)) (φ.toH1Function.grad y)) (cube x t) :=
        fun u ↦ integrableOn_vecDot_of_memVectorL2
          (compare_memVectorL2_flux hη u.grad_memVectorL2) φ.toH1Function.grad_memVectorL2
      have h1 : (fun y ↦ vecDot (matVecMul (η y) (w.grad y)) (φ.toH1Function.grad y)) =
          fun y ↦ vecDot (matVecMul (η y) (v.grad y)) (φ.toH1Function.grad y) -
            vecDot (matVecMul (η y) (z.toH1Function.grad y)) (φ.toH1Function.grad y) := by
        funext y
        rw [hw, H1Function.sub_grad]
        simp only [Pi.sub_apply, matVecMul, vecDot, mul_sub, Finset.sum_sub_distrib, sub_mul]
      have h2 : (fun y ↦ vecDot ((fun _ ↦ (0 : Vec d)) y) (φ.toH1Function.grad y)) =
          fun _ ↦ (0 : ℝ) := by
        funext y
        simp [vecDot]
      rw [h1, h2, integral_sub (hint v) (hint z.toH1Function), hv φ, hz φ, sub_self,
        integral_zero, neg_zero]
    have hfrac : fracSeminorm s (cube x t) (fun _ ↦ (0 : Vec d)) = 0 := by
      simp [fracSeminorm, vecNormSq, vecDot]
    have hforce : foForcing σ s x t (fun _ ↦ (0 : Vec d)) = 0 := by
      simp [foForcing, hfrac]
    have hwe := Hc x t η hη ν hν hsymm σ hσ (fun _ ↦ 0) MemLp.zero'
      (by rw [hfrac]; exact ENNReal.zero_ne_top) w hwsol hε
    rw [hforce, add_zero] at hwe
    have hosc : cubeOscillation (cube x t) t w.toFun ≤ M + C₁ * (θ * F) := by
      have h := foProp_oscillation_sub_le x t v.memL2 z.toH1Function.memL2
      rw [hw, H1Function.sub_toFun]
      exact h.trans (add_le_add le_rfl hzn)
    have hsum : v.grad = fun y ↦ w.grad y + z.toH1Function.grad y := by
      funext y
      rw [hw, H1Function.sub_grad]
      exact (sub_add_cancel _ _).symm
    have h2e : ∀ u : H1Function (cube x t),
        MemVectorL2 (cube x (t - 2)) u.grad := fun u ↦
      u.grad_memVectorL2.mono_measure
        (Measure.restrict_mono (compare_cube_mono x (by lia)) le_rfl)
    have hadd := foProp_energy_add σ ν (h2e w) (h2e z.toH1Function)
    rw [← hsum] at hadd
    have hw2 : foEnergy σ ν (cube x (t - 2)) w.grad ≤ L * (C₂ * (M + C₁ * (θ * F))) :=
      (hstep w).trans (mul_le_mul_of_nonneg_left
        (hwe.trans (mul_le_mul_of_nonneg_left hosc hC₂.le)) hL0.le)
    have hz2 : foEnergy σ ν (cube x (t - 2)) z.toH1Function.grad ≤ L ^ 2 * (C₁ * (θ * F)) :=
      (foProp_energy_subcube σ ν x 2 (by lia) z.toH1Function.grad_memVectorL2).trans
        (mul_le_mul_of_nonneg_left (hze.trans (mul_le_mul_of_nonneg_left hθF hC₁.le))
          (sq_nonneg _))
    refine hadd.trans ((mul_le_mul_of_nonneg_left (add_le_add hw2 hz2) zero_le_two).trans ?_)
    have h1 : 0 ≤ (2 * L * C₂ * C₁ + 2 * L ^ 2 * C₁) * M := mul_nonneg (by positivity) hM0
    have h2 : 0 ≤ 2 * L * C₂ * (θ * F) := mul_nonneg (by positivity) hθF0
    rw [hC]
    linear_combination h1 + h2

end AnomalousScaling.FirstOrder
