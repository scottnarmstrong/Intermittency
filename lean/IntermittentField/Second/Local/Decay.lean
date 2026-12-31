module

public import IntermittentField.Second.Local.Whole

import IntermittentField.Second.Local.Heat
import IntermittentField.Second.Spectrum.Smooth
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Lemma 13.3, the decay (e.second.decay) (`sections/10-second.tex:116-124`)

For `|z| ≤ 2√d s` the bounds follow from the integrability of the transforms. Further out, the
transforms are the multipliers `p_k p_l/|p|²`, `p_k p_l p_{l'}/|p|⁴` and `p_a p_k p_l p_{l'}/|p|⁴`
applied to the covariance, which is compactly supported (`soloc_far`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Matrix Real
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

variable {d : ℕ} {M : ABKModel d} {μ₀ : Measure (ShellField d)}

/-- The far field of the multiplier `∏_r p_{ι r} / |p|^{2k+2}` applied to the covariance `𝖪`. -/
private theorem soloc_far_K (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀)
    (hs : PointRangeDependence M) (hR : IsRotationInvariant M) (hd : 2 ≤ d) {n : ℕ}
    (ι : Fin n → Fin d) (k : ℕ) (h1 : 2 * (k + 1) < d + n) (h2 : n ≤ 2 * k + 2)
    (h3 : 2 * k + 2 ≤ n + 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b l c : Fin d,
      (∀ (z : Vec d), Integrable fun p : Vec d ↦ cos (p ⬝ᵥ z) *
        (((∏ r, p (ι r)) / (p ⬝ᵥ p) ^ (k + 1)) * sospecKhat μ₀ a b l c p)) ∧
      (∀ (z : Vec d), Integrable fun p : Vec d ↦ sin (p ⬝ᵥ z) *
        (((∏ r, p (ι r)) / (p ⬝ᵥ p) ^ (k + 1)) * sospecKhat μ₀ a b l c p)) ∧
      ∀ z : Vec d, 2 * √d < ‖z‖ →
        |∫ p : Vec d, cos (p ⬝ᵥ z) *
          (((∏ r, p (ι r)) / (p ⬝ᵥ p) ^ (k + 1)) * sospecKhat μ₀ a b l c p)| ≤
            C * ‖z‖ ^ (2 * (k : ℝ) + 2 - d - n) ∧
        |∫ p : Vec d, sin (p ⬝ᵥ z) *
          (((∏ r, p (ι r)) / (p ⬝ᵥ p) ^ (k + 1)) * sospecKhat μ₀ a b l c p)| ≤
            C * ‖z‖ ^ (2 * (k : ℝ) + 2 - d - n) := by
  obtain ⟨C, hC0, hC⟩ := soloc_far ι k h1
  set N : Fin d → Fin d → Fin d → Fin d → ℝ := fun a b l c ↦
    ∫ w : Vec d, |sospecK μ₀ a b l c w| with hN
  have hN0 : ∀ a b l c, 0 ≤ N a b l c := fun _ _ _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
  set S : ℝ := ∑ a, ∑ b, ∑ l, ∑ c, N a b l c with hS
  have hNS : ∀ a b l c, N a b l c ≤ S := by
    intro a b l c
    refine le_trans ?_ (Finset.single_le_sum
      (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun l _ ↦
        Finset.sum_nonneg fun c _ ↦ hN0 a b l c) (Finset.mem_univ a))
    refine le_trans ?_ (Finset.single_le_sum
      (fun b _ ↦ Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun c _ ↦ hN0 a b l c)
      (Finset.mem_univ b))
    refine le_trans ?_ (Finset.single_le_sum
      (fun l _ ↦ Finset.sum_nonneg fun c _ ↦ hN0 a b l c) (Finset.mem_univ l))
    exact Finset.single_le_sum (fun c _ ↦ hN0 a b l c) (Finset.mem_univ c)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
    Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun c _ ↦ hN0 a b l c
  refine ⟨C * S, mul_nonneg hC0 hS0, fun a b l c ↦ ?_⟩
  set m : Vec d → ℝ := fun p ↦ (∏ r, p (ι r)) / (p ⬝ᵥ p) ^ (k + 1) with hm
  set K : Vec d → ℝ := sospecKhat μ₀ a b l c with hK
  have hKi : Integrable K := soloc_Khat_integrable hlaw hs hR a b l c
  have hKc : Continuous K := soloc_Khat_continuous hlaw hs a b l c
  have hKd : Integrable fun p ↦ K p / Book.Ch02.vecNorm p := soloc_div_integrable hd hKc hKi
  have hdot0 : ∀ p : Vec d, 0 ≤ p ⬝ᵥ p := fun p ↦
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hmle : ∀ p : Vec d, |m p| ≤ 1 + (Book.Ch02.vecNorm p)⁻¹ := by
    intro p
    have h0 : 0 ≤ Book.Ch02.vecNorm p := (norm_nonneg _).trans (sospec_norm_le_vecNorm p)
    rcases eq_or_ne p 0 with rfl | hp
    · have : m 0 = 0 := by simp [hm, zero_pow]
      rw [this, abs_zero]
      exact add_nonneg zero_le_one (inv_nonneg.2 h0)
    have hv := soloc_vecNorm_pos hp
    have hprod : |∏ r, p (ι r)| ≤ Book.Ch02.vecNorm p ^ n := by
      rw [Finset.abs_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦
        soloc_abs_le_vecNorm p (ι r)).trans_eq ?_
      simp
    have e : |m p| ≤ Book.Ch02.vecNorm p ^ n / Book.Ch02.vecNorm p ^ (2 * k + 2) := by
      rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul, soloc_vecNorm_sq]
      simp only [hm, abs_div, abs_of_nonneg (pow_nonneg (hdot0 p) _)]
      exact div_le_div_of_nonneg_right hprod (pow_nonneg (hdot0 p) _)
    refine e.trans ?_
    rcases (show 2 * k + 2 = n ∨ 2 * k + 2 = n + 1 by omega) with h | h
    · rw [h, div_self (pow_ne_zero _ hv.ne')]
      exact le_add_of_nonneg_right (inv_nonneg.2 h0)
    · rw [h, pow_succ, div_mul_cancel_left₀ (pow_ne_zero _ hv.ne')]
      exact le_add_of_nonneg_left zero_le_one
  have hmm : Measurable m := by
    have : Measurable fun p : Vec d ↦ p ⬝ᵥ p := by unfold dotProduct; fun_prop
    exact (Finset.measurable_prod _ fun r _ ↦ measurable_pi_apply (ι r)).div (this.pow_const _)
  have hmK : Integrable fun p ↦ m p * K p := by
    refine (hKi.norm.add hKd.norm).mono' (hmm.mul hKc.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    have h0 : 0 ≤ Book.Ch02.vecNorm p := (norm_nonneg _).trans (sospec_norm_le_vecNorm p)
    rw [norm_mul, Pi.add_apply, Real.norm_eq_abs (m p), norm_div (K p), Real.norm_of_nonneg h0]
    refine (mul_le_mul_of_nonneg_right (hmle p) (norm_nonneg _)).trans_eq ?_
    ring
  have htrig : ∀ (φ : ℝ → ℝ), Continuous φ → (∀ t, |φ t| ≤ 1) → ∀ z : Vec d,
      Integrable fun p : Vec d ↦ φ (p ⬝ᵥ z) * (m p * K p) := by
    intro φ hφ hφ1 z
    refine hmK.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall fun p ↦ by
      simpa using hφ1 _)
    exact (hφ.comp (by unfold dotProduct; fun_prop :
      Continuous fun p : Vec d ↦ p ⬝ᵥ z)).aestronglyMeasurable
  refine ⟨htrig cos continuous_cos abs_cos_le_one, htrig sin continuous_sin abs_sin_le_one,
    fun z hz ↦ ?_⟩
  have hz0 : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) hz
  have hzv : ‖z‖ ≤ Book.Ch02.vecNorm z := sospec_norm_le_vecNorm z
  have hzz : z ⬝ᵥ z = Book.Ch02.vecNorm z ^ 2 := (soloc_vecNorm_sq z).symm
  have hzz0 : 0 < z ⬝ᵥ z := by rw [hzz]; exact pow_pos (hz0.trans_le hzv) 2
  have hghat : ∀ p : Vec d, ∫ w : Vec d, Complex.exp (-((p ⬝ᵥ w : ℝ) : ℂ) * Complex.I) *
      (sospecK μ₀ a b l c w : ℂ) = (K p : ℂ) := fun p ↦
    sospec_fourier_eq hlaw hs hR a b l c p
  have hfar := hC (sospecK μ₀ a b l c) (sospec_K_contDiff hlaw a b l c).continuous
    (sospec_K_compactSupport hlaw hs a b l c) (by
      simp only [hghat, Complex.norm_real]
      refine hmK.norm.congr (Filter.Eventually.of_forall fun p ↦ ?_)
      simp only [hm, norm_mul, norm_div, Real.norm_of_nonneg (pow_nonneg (hdot0 p) _),
        Real.norm_eq_abs]) z hzz0 (by
      intro w hw
      have hwv : Book.Ch02.vecNorm w < √d := not_le.1 fun h ↦
        hw (sospec_K_support hlaw h hs a b l c)
      have htri : Book.Ch02.vecNorm z ≤ Book.Ch02.vecNorm (z - w) + Book.Ch02.vecNorm w := by
        unfold Book.Ch02.vecNorm
        rw [WithLp.toLp_sub]
        exact norm_le_norm_sub_add _ _
      have h4 : Book.Ch02.vecNorm z / 2 ≤ Book.Ch02.vecNorm (z - w) := by linarith
      rw [hzz, ← soloc_vecNorm_sq]
      have h5 := pow_le_pow_left₀ (by linarith [norm_nonneg z]) h4 2
      rw [div_pow] at h5
      linarith)
  simp only [hghat] at hfar
  set I : ℂ := ∫ p : Vec d, Complex.exp (Complex.I * (p ⬝ᵥ z : ℝ)) * ((m p : ℝ) : ℂ) * (K p : ℂ)
    with hI
  have hIi : Integrable fun p : Vec d ↦
      Complex.exp (Complex.I * (p ⬝ᵥ z : ℝ)) * ((m p : ℝ) : ℂ) * (K p : ℂ) := by
    refine (hmK.ofReal (𝕜 := ℂ)).bdd_mul (c := 1)
      (f := fun p : Vec d ↦ Complex.exp (Complex.I * (p ⬝ᵥ z : ℝ))) ?_
      (Filter.Eventually.of_forall fun p ↦ ?_) |>.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    · exact (by unfold dotProduct; fun_prop : Continuous fun p : Vec d ↦
        Complex.exp (Complex.I * (p ⬝ᵥ z : ℝ))).aestronglyMeasurable
    · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    · simp only [Complex.coe_algebraMap, Complex.ofReal_mul, mul_assoc]
  have hre : I.re = ∫ p : Vec d, cos (p ⬝ᵥ z) * (m p * K p) := by
    refine (integral_re hIi).symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_))
    simp only [RCLike.re_to_complex, mul_comm Complex.I, mul_assoc, ← Complex.ofReal_mul,
      Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
  have him : I.im = ∫ p : Vec d, sin (p ⬝ᵥ z) * (m p * K p) := by
    refine (integral_im hIi).symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_))
    simp only [RCLike.im_to_complex, mul_comm Complex.I, mul_assoc, ← Complex.ofReal_mul,
      Complex.im_mul_ofReal, Complex.exp_ofReal_mul_I_im]
  have hbound : ‖I‖ ≤ C * S * ‖z‖ ^ (2 * (k : ℝ) + 2 - d - n) := by
    refine hfar.trans ?_
    have he : (k : ℝ) + 1 - ((d + n : ℕ) : ℝ) / 2 ≤ 0 := by
      have : (2 * (k + 1) : ℝ) < ((d + n : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have h5 : (z ⬝ᵥ z) ^ ((k : ℝ) + 1 - ((d + n : ℕ) : ℝ) / 2) ≤
        ‖z‖ ^ (2 * (k : ℝ) + 2 - d - n) := by
      have h6 : (‖z‖ ^ 2) ^ ((k : ℝ) + 1 - ((d + n : ℕ) : ℝ) / 2) =
          ‖z‖ ^ (2 * (k : ℝ) + 2 - d - n) := by
        rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1
        push_cast
        ring
      rw [← h6]
      refine Real.rpow_le_rpow_of_nonpos (pow_pos hz0 2) ?_ he
      rw [hzz]
      exact pow_le_pow_left₀ (norm_nonneg _) hzv 2
    rw [mul_right_comm C S]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h5 hC0) (hNS a b l c) (hN0 a b l c)
      (mul_nonneg hC0 (Real.rpow_nonneg (norm_nonneg _) _))
  exact ⟨hre ▸ (Complex.abs_re_le_norm I).trans hbound,
    him ▸ (Complex.abs_im_le_norm I).trans hbound⟩

/-- The bounds from the near field and the far field. -/
private theorem soloc_near_far {x A B R q : ℝ} {r : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hR : 1 ≤ R) (hnear : r ≤ R → |x| ≤ A) (hfar : R < r → |x| ≤ B * r ^ (-q)) :
    |x| ≤ (A * (1 + R) ^ q + B * 2 ^ q) * (1 + r) ^ (-q) := by
  have h1r : 0 < 1 + r := by linarith
  have hP : 0 ≤ (1 + r) ^ (-q) := Real.rpow_nonneg h1r.le _
  rw [add_mul]
  rcases le_or_gt r R with h | h
  · refine (hnear h).trans (le_add_of_le_of_nonneg ?_
      (mul_nonneg (mul_nonneg hB (Real.rpow_nonneg (by norm_num) _)) hP))
    have h2 : 1 ≤ (1 + R) ^ q * (1 + r) ^ (-q) := by
      rw [Real.rpow_neg h1r.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos h1r _)]
      exact Real.rpow_le_rpow h1r.le (by linarith) hq
    rw [mul_assoc]
    exact le_mul_of_one_le_right hA h2
  · refine (hfar h).trans (le_add_of_nonneg_of_le
      (mul_nonneg (mul_nonneg hA (Real.rpow_nonneg (by linarith) _)) hP) ?_)
    have hr1 : 1 ≤ r := hR.trans h.le
    have h2 : r ^ (-q) ≤ 2 ^ q * (1 + r) ^ (-q) := by
      have h3 : (2 * r) ^ (-q) ≤ (1 + r) ^ (-q) :=
        Real.rpow_le_rpow_of_nonpos h1r (by linarith) (by linarith)
      rw [Real.mul_rpow zero_le_two hr, Real.rpow_neg zero_le_two,
        inv_mul_le_iff₀ (Real.rpow_pos_of_pos two_pos _)] at h3
      exact h3
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 hB

/-- The decay at `s = 1`. -/
private theorem soloc_decay_one (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀)
    (hs : PointRangeDependence M) (hR : IsRotationInvariant M) (hd : 2 ≤ d) (k e : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) (a b : Fin d),
      |soloc_Jinf μ₀ hd k e 1 z a b| ≤ C * (1 + ‖z‖) ^ (-(d : ℝ)) ∧
      |soloc_Winf μ₀ hd k e 1 z a b| ≤ C * (1 + ‖z‖) ^ (-(d : ℝ)) ∧
      |soloc_Uinf μ₀ hd k e 1 z b| ≤ C * (1 + ‖z‖) ^ (1 - (d : ℝ)) := by
  have hFJ := fun l : Fin d ↦ soloc_far_K hlaw hs hR hd ![k, l] 0 (by omega) (by omega) (by omega)
  choose CJ hCJ0 hCJ using hFJ
  have hFU := fun l' l : Fin d ↦
    soloc_far_K hlaw hs hR hd ![k, l', l] 1 (by omega) (by omega) (by omega)
  choose CU hCU0 hCU using hFU
  have hFW := fun a l' l : Fin d ↦
    soloc_far_K hlaw hs hR hd ![k, a, l', l] 1 (by omega) (by omega) (by omega)
  choose CW hCW0 hCW using hFW
  set c : ℝ := ((2 * π) ^ d)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  set A : ℝ := c * ∫ p : Vec d, 2 * soloc_f μ₀ hd 1 p with hA
  set A' : ℝ := c * ∫ p : Vec d, 2 * (soloc_f μ₀ hd 1 p / Book.Ch02.vecNorm p) with hA'
  have hf0 := fun p : Vec d ↦ soloc_f_nonneg hlaw hs hd zero_le_one p
  have hA0 : 0 ≤ A := mul_nonneg hc0 (integral_nonneg fun p ↦ by
    have := hf0 p; simp only [Pi.zero_apply]; positivity)
  have hA'0 : 0 ≤ A' := mul_nonneg hc0 (integral_nonneg fun p ↦ by
    have h1 := hf0 p
    have h2 : 0 ≤ Book.Ch02.vecNorm p := (norm_nonneg _).trans (sospec_norm_le_vecNorm p)
    simp only [Pi.zero_apply]; positivity)
  set BJ : ℝ := c * ∑ l, CJ l with hBJ
  set BU : ℝ := c * ∑ l', ∑ l, CU l' l with hBU
  set BW : ℝ := c * ∑ a, ∑ l', ∑ l, CW a l' l with hBW
  have hBJ0 : 0 ≤ BJ := mul_nonneg hc0 (Finset.sum_nonneg fun l _ ↦ hCJ0 l)
  have hBU0 : 0 ≤ BU := mul_nonneg hc0 (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    hCU0 _ _)
  have hBW0 : 0 ≤ BW := mul_nonneg hc0 (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ hCW0 _ _ _)
  set R : ℝ := 2 * √d with hRd
  have hR1 : 1 ≤ R := by
    have : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ d))
    linarith
  -- the three bounds
  set CJf : ℝ := A * (1 + R) ^ (d : ℝ) + BJ * 2 ^ (d : ℝ) with hCJf
  set CWf : ℝ := A * (1 + R) ^ (d : ℝ) + BW * 2 ^ (d : ℝ) with hCWf
  set CUf : ℝ := A' * (1 + R) ^ ((d : ℝ) - 1) + BU * 2 ^ ((d : ℝ) - 1) with hCUf
  have hR0 : 0 ≤ 1 + R := by linarith
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    linarith
  have hCJf0 : 0 ≤ CJf := add_nonneg (mul_nonneg hA0 (Real.rpow_nonneg hR0 _))
    (mul_nonneg hBJ0 (Real.rpow_nonneg zero_le_two _))
  have hCWf0 : 0 ≤ CWf := add_nonneg (mul_nonneg hA0 (Real.rpow_nonneg hR0 _))
    (mul_nonneg hBW0 (Real.rpow_nonneg zero_le_two _))
  have hCUf0 : 0 ≤ CUf := add_nonneg (mul_nonneg hA'0 (Real.rpow_nonneg hR0 _))
    (mul_nonneg hBU0 (Real.rpow_nonneg zero_le_two _))
  refine ⟨CJf + CWf + CUf, by positivity, fun z a b ↦ ?_⟩
  have hz1 : 0 ≤ 1 + ‖z‖ := by positivity
  have habs : ∀ (g G : Vec d → ℝ), Integrable G → (∀ p, |g p| ≤ G p) →
      |c * ∫ p, g p| ≤ c * ∫ p, G p := by
    intro g G hG h
    rw [abs_mul, abs_of_nonneg hc0, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hG
      (Filter.Eventually.of_forall fun p ↦ h p)) hc0
  have htrig : ∀ (t y B : ℝ), |t| ≤ 1 → |y| ≤ B → |t * y| ≤ B := by
    intro t y B ht hy
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans hy
  have hfi := (soloc_f_integrable hlaw hs hR hd one_pos).const_mul 2
  have hfd := (soloc_f_div_integrable hlaw hs hR hd one_pos).const_mul 2
  have hdot : ∀ p : Vec d, p ⬝ᵥ p = Book.Ch02.vecNorm p ^ 2 := fun p ↦ (soloc_vecNorm_sq p).symm
  have hstr : ∀ (p : Vec d), p ≠ 0 → ∀ a b : Fin d,
      ∑ l, soloc_n p l * sospecKhat μ₀ a b l e p = soloc_f μ₀ hd 1 p *
        (soloc_n p a * (if b = e then 1 else 0) - soloc_n p b * (if a = e then 1 else 0)) := by
    intro p hp a b
    have h := soloc_structure hlaw hs hR hd one_pos hp a b e
    simpa [soloc_f] using h
  have hstrp : ∀ (p : Vec d), p ≠ 0 → ∀ b : Fin d,
      ∑ l', ∑ l, soloc_n p l' * soloc_n p l * sospecKhat μ₀ l' b l e p =
        soloc_f μ₀ hd 1 p * soloc_perp e p b := by
    intro p hp b
    have h := soloc_structure_perp hlaw hs hR hd one_pos hp b e
    simpa [soloc_f] using h
  have eJ : ∀ p : Vec d, soloc_Jhat μ₀ hd k e 1 p a b =
      -∑ l, ((∏ r, p (![k, l] r)) / (p ⬝ᵥ p) ^ (0 + 1)) * sospecKhat μ₀ a b l e p := by
    intro p
    rcases eq_or_ne p 0 with rfl | hp
    · simp [soloc_Jhat, soloc_n]
    have e1 : ∀ l, ((∏ r, p (![k, l] r)) / (p ⬝ᵥ p) ^ (0 + 1)) * sospecKhat μ₀ a b l e p =
        soloc_n p k * (soloc_n p l * sospecKhat μ₀ a b l e p) := by
      intro l
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        hdot, soloc_n]
      ring
    simp only [e1, ← Finset.mul_sum, hstr p hp, soloc_Jhat]
    ring
  have eU : ∀ p : Vec d, soloc_Uhat μ₀ hd k e 1 p b =
      ∑ l', ∑ l, ((∏ r, p (![k, l', l] r)) / (p ⬝ᵥ p) ^ (1 + 1)) *
        sospecKhat μ₀ l' b l e p := by
    intro p
    rcases eq_or_ne p 0 with rfl | hp
    · simp [soloc_Uhat]
    have e1 : ∀ l' l, ((∏ r, p (![k, l', l] r)) / (p ⬝ᵥ p) ^ (1 + 1)) *
        sospecKhat μ₀ l' b l e p = p k / Book.Ch02.vecNorm p ^ 2 *
          (soloc_n p l' * soloc_n p l * sospecKhat μ₀ l' b l e p) := by
      intro l' l
      simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hdot, soloc_n]
      ring
    simp only [e1, ← Finset.mul_sum, hstrp p hp, soloc_Uhat]
    ring
  have eW : ∀ p : Vec d, soloc_What μ₀ hd k e 1 p a b =
      ∑ l', ∑ l, ((∏ r, p (![k, a, l', l] r)) / (p ⬝ᵥ p) ^ (1 + 1)) *
        sospecKhat μ₀ l' b l e p := by
    intro p
    rcases eq_or_ne p 0 with rfl | hp
    · simp [soloc_What, soloc_n]
    have e1 : ∀ l' l, ((∏ r, p (![k, a, l', l] r)) / (p ⬝ᵥ p) ^ (1 + 1)) *
        sospecKhat μ₀ l' b l e p = soloc_n p k * soloc_n p a *
          (soloc_n p l' * soloc_n p l * sospecKhat μ₀ l' b l e p) := by
      intro l' l
      simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, hdot,
        soloc_n]
      ring
    simp only [e1, ← Finset.mul_sum, hstrp p hp, soloc_What]
    ring
  have hJ : |soloc_Jinf μ₀ hd k e 1 z a b| ≤ CJf * (1 + ‖z‖) ^ (-(d : ℝ)) := by
    refine soloc_near_far (norm_nonneg z) (Nat.cast_nonneg d) hA0 hBJ0 hR1 (fun _ ↦ ?_)
      (fun hz ↦ ?_)
    · exact habs _ _ hfi fun p ↦ htrig _ _ _ (abs_cos_le_one _)
        (soloc_Jhat_abs_le hlaw hs hd k e zero_le_one p a b)
    · have e2 : ∫ p : Vec d, cos (p ⬝ᵥ z) * soloc_Jhat μ₀ hd k e 1 p a b =
          -∑ l, ∫ p : Vec d, cos (p ⬝ᵥ z) *
            (((∏ r, p (![k, l] r)) / (p ⬝ᵥ p) ^ (0 + 1)) * sospecKhat μ₀ a b l e p) := by
        rw [← integral_finsetSum _ fun l _ ↦ (hCJ l a b l e).1 z, ← integral_neg]
        refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
        simp only [eJ, mul_neg, Finset.mul_sum]
      change |c * ∫ p : Vec d, cos (p ⬝ᵥ z) * soloc_Jhat μ₀ hd k e 1 p a b| ≤ _
      rw [e2, abs_mul, abs_neg, abs_of_nonneg hc0, hBJ, mul_assoc, Finset.sum_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun l _ ↦ ?_)) hc0
      refine (((hCJ l a b l e).2.2 z hz).1).trans_eq ?_
      congr 2
      push_cast
      ring
  have hU : |soloc_Uinf μ₀ hd k e 1 z b| ≤ CUf * (1 + ‖z‖) ^ (1 - (d : ℝ)) := by
    rw [show (1 : ℝ) - d = -((d : ℝ) - 1) by ring]
    refine soloc_near_far (norm_nonneg z) hd1 hA'0 hBU0 hR1 (fun _ ↦ ?_) (fun hz ↦ ?_)
    · exact habs _ _ hfd fun p ↦ htrig _ _ _ (abs_sin_le_one _)
        (soloc_Uhat_abs_le hlaw hs hd k e zero_le_one p b)
    · have e2 : ∫ p : Vec d, sin (p ⬝ᵥ z) * soloc_Uhat μ₀ hd k e 1 p b =
          ∑ l', ∑ l, ∫ p : Vec d, sin (p ⬝ᵥ z) *
            (((∏ r, p (![k, l', l] r)) / (p ⬝ᵥ p) ^ (1 + 1)) * sospecKhat μ₀ l' b l e p) := by
        have hi := fun l' l : Fin d ↦ (hCU l' l l' b l e).2.1 z
        simp only [← integral_finsetSum _ fun l _ ↦ hi _ l]
        rw [← integral_finsetSum _ fun l' _ ↦ integrable_finsetSum _ fun l _ ↦ hi l' l]
        refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
        simp only [eU, Finset.mul_sum]
      change |c * ∫ p : Vec d, sin (p ⬝ᵥ z) * soloc_Uhat μ₀ hd k e 1 p b| ≤ _
      rw [e2, abs_mul, abs_of_nonneg hc0, hBU, mul_assoc, Finset.sum_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun l' _ ↦ ?_)) hc0
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      refine (((hCU l' l l' b l e).2.2 z hz).2).trans_eq ?_
      congr 2
      push_cast
      ring
  have hW : |soloc_Winf μ₀ hd k e 1 z a b| ≤ CWf * (1 + ‖z‖) ^ (-(d : ℝ)) := by
    refine soloc_near_far (norm_nonneg z) (Nat.cast_nonneg d) hA0 hBW0 hR1 (fun _ ↦ ?_)
      (fun hz ↦ ?_)
    · exact habs _ _ hfi fun p ↦ htrig _ _ _ (abs_cos_le_one _)
        (soloc_What_abs_le hlaw hs hd k e zero_le_one p a b)
    · have e2 : ∫ p : Vec d, cos (p ⬝ᵥ z) * soloc_What μ₀ hd k e 1 p a b =
          ∑ l', ∑ l, ∫ p : Vec d, cos (p ⬝ᵥ z) *
            (((∏ r, p (![k, a, l', l] r)) / (p ⬝ᵥ p) ^ (1 + 1)) * sospecKhat μ₀ l' b l e p) := by
        have hi := fun l' l : Fin d ↦ (hCW a l' l l' b l e).1 z
        simp only [← integral_finsetSum _ fun l _ ↦ hi _ l]
        rw [← integral_finsetSum _ fun l' _ ↦ integrable_finsetSum _ fun l _ ↦ hi l' l]
        refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
        simp only [eW, Finset.mul_sum]
      change |c * ∫ p : Vec d, cos (p ⬝ᵥ z) * soloc_What μ₀ hd k e 1 p a b| ≤ _
      rw [e2, abs_mul, abs_of_nonneg hc0, hBW, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc0
      have hP : 0 ≤ ‖z‖ ^ (-(d : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
      have h1 : ∑ l', ∑ l, CW a l' l ≤ ∑ a, ∑ l', ∑ l, CW a l' l :=
        Finset.single_le_sum (f := fun a ↦ ∑ l', ∑ l, CW a l' l)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hCW0 _ _ _)
          (Finset.mem_univ a)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 hP)
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l' _ ↦ ?_)
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      refine (((hCW a l' l l' b l e).2.2 z hz).1).trans_eq ?_
      congr 2
      push_cast
      ring
  have hP1 : 0 ≤ (1 + ‖z‖) ^ (-(d : ℝ)) := Real.rpow_nonneg hz1 _
  have hP2 : 0 ≤ (1 + ‖z‖) ^ (1 - (d : ℝ)) := Real.rpow_nonneg hz1 _
  exact ⟨hJ.trans (mul_le_mul_of_nonneg_right (by linarith) hP1),
    hW.trans (mul_le_mul_of_nonneg_right (by linarith) hP1),
    hU.trans (mul_le_mul_of_nonneg_right (by linarith) hP2)⟩

/-- **Lemma 13.3, (e.second.decay).** The constant depends only on `d`, `k`, `e` and the law `μ₀`. -/
theorem soloc_decay (μ₀ : Measure (ShellField d)) (hd : 2 ≤ d) (k e : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ABKModel d, M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀ →
      PointRangeDependence M → IsRotationInvariant M → ∀ s : ℝ, 0 < s → ∀ (z : Vec d) (a b : Fin d),
        |soloc_Jinf μ₀ hd k e s z a b| ≤ C * (1 + ‖z‖ / s) ^ (-(d : ℝ)) ∧
        |soloc_Winf μ₀ hd k e s z a b| ≤ C * (1 + ‖z‖ / s) ^ (-(d : ℝ)) ∧
        |soloc_Uinf μ₀ hd k e s z b| ≤ C * s * (1 + ‖z‖ / s) ^ (1 - (d : ℝ)) := by
  by_cases h : ∃ M : ABKModel d, M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀ ∧
      PointRangeDependence M ∧ IsRotationInvariant M
  swap
  · exact ⟨0, le_rfl, fun M h1 h2 h3 ↦ (h ⟨M, h1, h2, h3⟩).elim⟩
  obtain ⟨M, hlaw, hs, hR⟩ := h
  obtain ⟨C, hC0, hC⟩ := soloc_decay_one hlaw hs hR hd k e
  refine ⟨C, hC0, fun _ _ _ _ s hs0 z a b ↦ ?_⟩
  obtain ⟨hJ, hW, hU⟩ := soloc_inf_scale (μ₀ := μ₀) hd k e hs0 z
  have hn : ‖s⁻¹ • z‖ = ‖z‖ / s := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, inv_mul_eq_div]
  obtain ⟨h1, h2, h3⟩ := hC (s⁻¹ • z) a b
  rw [hn] at h1 h2 h3
  refine ⟨by rw [hJ]; exact h1, by rw [hW]; exact h2, ?_⟩
  rw [hU, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs0, mul_comm C s, mul_assoc]
  exact mul_le_mul_of_nonneg_left h3 hs0.le

end IntermittentField
