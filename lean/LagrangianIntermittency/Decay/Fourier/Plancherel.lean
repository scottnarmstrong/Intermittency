module

public import LagrangianIntermittency.Decay.Fourier.Helmholtz
public import LagrangianIntermittency.Decay.Fourier.Weights
import SpontaneousStochasticity.Viscous.Exist.Representative
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Plancherel bounds for the time transform (Proposition 4.8, Step 1)

`sections/12-decay.tex:20-27`: `e.decay.plancherel` and `e.decay.reduce`. The time cutoff is
`χ(t) = χ₀(t / T)` with `T = t_*`. Norms are not normalized by the volume.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity DivergenceFormProcess.Form
open scoped ENNReal NNReal Topology

namespace LagrangianIntermittency.Decay

open LagrangianIntermittency.Process

variable {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)

section Plancherel

variable (ν : {v : ℝ // 0 < v}) (m : ℤ) (ω : ℤ → ShellField d) {U V : Set (Vec d)}
  {ρ χ₀ : ℝ → ℝ} {g : Vec d → ℝ} {C T : ℝ}

/-- `|u[ρ](t, x)| ≤ sup|g|` for a probability density `ρ`. -/
theorem lldec1b_abs_avg_le (hρ0 : ∀ s, 0 ≤ ρ s) (hρ1 : ∫ s, ρ s = 1)
    (hC : ∀ y, ‖g y‖ ≤ C) (t : ℝ) (x : Vec d) :
    |lldec1a_avg hd hγ ν m ω U ρ g t x| ≤ C := by
  have hρi : Integrable ρ := by
    by_contra hn
    rw [integral_undef hn] at hρ1
    exact zero_ne_one hρ1
  refine (lldec1a_norm_avg_le hd hγ ν m ω hρi hC t x).trans_eq ?_
  rw [integral_congr_ae (ae_of_all _ fun s ↦ Real.norm_of_nonneg (hρ0 s)), hρ1, mul_one]

/-- Plancherel for `χ u`, integrated over a set of finite volume, as an equality. -/
private theorem lldec1b_plancherel_eq (hU : IsOpen U) (hg : Measurable g) (hC : ∀ y, ‖g y‖ ≤ C)
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρc : HasCompactSupport ρ) (hρ0 : ∀ s, 0 ≤ ρ s)
    (hρ1 : ∫ s, ρ s = 1) (hs : ContDiff ℝ (⊤ : ℕ∞) χ₀)
    (h0 : tsupport χ₀ ⊆ Set.Icc (1 / 8) (7 / 8)) (h1 : ∀ t, |χ₀ t| ≤ 1) (hT : 0 < T)
    (hV : volume V ≠ ⊤) :
    let w := lldec1b_wHat hd hγ ν m ω U ρ g (fun t ↦ χ₀ (t / T))
    Integrable (fun μ ↦ ∫ x in V, ‖w μ x‖ ^ 2) ∧
      ∫ μ, ∫ x in V, ‖w μ x‖ ^ 2 = 2 * Real.pi *
        ∫ x in V, (∫ t, (χ₀ (t / T) * lldec1a_avg hd hγ ν m ω U ρ g t x) ^ 2) ∧
      ∫ μ, ∫ x in V, ‖w μ x‖ ^ 2 ≤ 2 * Real.pi * (C ^ 2 * T * volume.real V) := by
  intro w
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hV
  obtain ⟨hχ, hχc, hχ0⟩ := lldec1b_cutoff hs h0 hT
  have hB (x : Vec d) : ∫ t, (χ₀ (t / T) * lldec1a_avg hd hγ ν m ω U ρ g t x) ^ 2 ≤ C ^ 2 * T := by
    refine lldec1b_integral_sq_le hT (fun t ht ↦ ?_) fun t ↦ ?_
    · have : χ₀ (t / T) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun t ↦ χ₀ (t / T)) fun h ↦ ht (hχ0 h)
      rw [this, zero_mul]
    · rw [abs_mul, ← one_mul C]
      exact mul_le_mul (h1 _) (lldec1b_abs_avg_le hd hγ ν m ω hρ0 hρ1 hC t x) (abs_nonneg _)
        zero_le_one
  obtain ⟨hi, he⟩ := lldec1b_plancherel_prod (volume.restrict V)
    (h := fun t x ↦ χ₀ (t / T) * lldec1a_avg hd hγ ν m ω U ρ g t x)
    ((hχ.continuous.measurable.comp measurable_fst).mul
      (lldec1a_measurable_avg hd hγ ν m ω hρ.continuous.measurable hU hg))
    (fun x ↦ hχ.mul (lldec1a_contDiff_avg hd hγ ν m ω hρ hρc hU hg hC x))
    (fun x ↦ hχc.mul_right) hB
  refine ⟨hi.integral_prod_left, he, he.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  refine (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
    (norm_setIntegral_le_of_norm_le_const (C := C ^ 2 * T) hV.lt_top fun x _ ↦ ?_))
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact hB x

/-- **`e.decay.plancherel`, first bound** (12:22): `∫_ℝ ‖ŵ(μ)‖²_V dμ ≤ 2π sup|g|² t_* |V|`
(`8π t_* |V|` for `|g| ≤ 2`). -/
theorem lldec1b_plancherel (hU : IsOpen U) (hg : Measurable g) (hC : ∀ y, ‖g y‖ ≤ C)
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρc : HasCompactSupport ρ) (hρ0 : ∀ s, 0 ≤ ρ s)
    (hρ1 : ∫ s, ρ s = 1) (hs : ContDiff ℝ (⊤ : ℕ∞) χ₀)
    (h0 : tsupport χ₀ ⊆ Set.Icc (1 / 8) (7 / 8)) (h1 : ∀ t, |χ₀ t| ≤ 1) (hT : 0 < T)
    (hV : volume V ≠ ⊤) :
    let w := lldec1b_wHat hd hγ ν m ω U ρ g (fun t ↦ χ₀ (t / T))
    Integrable (fun μ ↦ ∫ x in V, ‖w μ x‖ ^ 2) ∧
      ∫ μ, ∫ x in V, ‖w μ x‖ ^ 2 ≤ 2 * Real.pi * (C ^ 2 * T * volume.real V) :=
  have h := lldec1b_plancherel_eq hd hγ ν m ω hU hg hC hρ hρc hρ0 hρ1 hs h0 h1 hT hV
  ⟨h.1, h.2.2⟩

/-- **`e.decay.plancherel`, third bound** (12:22): `∫_ℝ ‖f_μ‖²_V dμ ≤ 2π sup|g|² |V| ‖χ₀'‖² / t_*`. -/
theorem lldec1b_plancherel_deriv (hU : IsOpen U) (hg : Measurable g) (hC : ∀ y, ‖g y‖ ≤ C)
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρc : HasCompactSupport ρ) (hρ0 : ∀ s, 0 ≤ ρ s)
    (hρ1 : ∫ s, ρ s = 1) (hs : ContDiff ℝ (⊤ : ℕ∞) χ₀)
    (h0 : tsupport χ₀ ⊆ Set.Icc (1 / 8) (7 / 8)) (hT : 0 < T) (hV : volume V ≠ ⊤) :
    let f := lldec1b_wHat hd hγ ν m ω U ρ g (deriv fun t ↦ χ₀ (t / T))
    Integrable (fun μ ↦ ∫ x in V, ‖f μ x‖ ^ 2) ∧
      ∫ μ, ∫ x in V, ‖f μ x‖ ^ 2 ≤
        2 * Real.pi * (C ^ 2 * volume.real V * (∫ s, deriv χ₀ s ^ 2) / T) := by
  intro f
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hV
  obtain ⟨hχ, hχc, -⟩ := lldec1b_cutoff hs h0 hT
  have hχ' : ContDiff ℝ (⊤ : ℕ∞) (deriv fun t ↦ χ₀ (t / T)) := (contDiff_infty_iff_deriv.1 hχ).2
  have hD : ∫ t, deriv (fun t ↦ χ₀ (t / T)) t ^ 2 = (∫ s, deriv χ₀ s ^ 2) / T := by
    have e (t : ℝ) : deriv (fun t ↦ χ₀ (t / T)) t = T⁻¹ * deriv χ₀ (t / T) := by
      simp only [div_eq_inv_mul]
      exact deriv_comp_mul_left T⁻¹ χ₀ t
    simp only [e, mul_pow]
    rw [integral_const_mul, Measure.integral_comp_div (fun s ↦ deriv χ₀ s ^ 2) T,
      abs_of_pos hT, smul_eq_mul]
    field_simp
  have hB (x : Vec d) : ∫ t, (deriv (fun t ↦ χ₀ (t / T)) t *
      lldec1a_avg hd hγ ν m ω U ρ g t x) ^ 2 ≤ C ^ 2 * ((∫ s, deriv χ₀ s ^ 2) / T) := by
    have hi : Integrable fun t ↦ deriv (fun t ↦ χ₀ (t / T)) t ^ 2 := by
      simp only [pow_two]
      exact (hχ'.continuous.mul hχ'.continuous).integrable_of_hasCompactSupport
        hχc.deriv.mul_right
    rw [← hD, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (hi.const_mul _)
      (ae_of_all _ fun t ↦ ?_)
    beta_reduce
    rw [mul_pow, mul_comm (C ^ 2), ← sq_abs (lldec1a_avg _ _ _ _ _ _ _ _ _ _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
      (lldec1b_abs_avg_le hd hγ ν m ω hρ0 hρ1 hC t x) 2) (sq_nonneg _)
  obtain ⟨hi, he⟩ := lldec1b_plancherel_prod (volume.restrict V)
    (h := fun t x ↦ deriv (fun t ↦ χ₀ (t / T)) t * lldec1a_avg hd hγ ν m ω U ρ g t x)
    ((hχ'.continuous.measurable.comp measurable_fst).mul
      (lldec1a_measurable_avg hd hγ ν m ω hρ.continuous.measurable hU hg))
    (fun x ↦ hχ'.mul (lldec1a_contDiff_avg hd hγ ν m ω hρ hρc hU hg hC x))
    (fun x ↦ hχc.deriv.mul_right) hB
  refine ⟨hi.integral_prod_left, he.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  refine (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
    ((norm_setIntegral_le_of_norm_le_const (C := C ^ 2 * ((∫ s, deriv χ₀ s ^ 2) / T)) hV.lt_top
      fun x _ ↦ ?_).trans_eq (by ring)))
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact hB x

/-- **`e.decay.plancherel`, second bound** (12:22): `∫_ℝ ν‖∇ŵ(μ)‖² dμ ≤ π sup|g|² |U|`
(`4π |U|` for `|g| ≤ 2`). The integrand is `Re ⟨f_μ, ŵ(μ)⟩`, which is `ν‖∇ŵ(μ)‖²` by the energy
identity of `lldec1b_helmholtz`. -/
theorem lldec1b_plancherel_grad (M : ABKModel d) (z : Vec d) {r : ℝ} (hω : ω ∈ OmegaReg d γ)
    (hr : 0 < r) (hg : Measurable g) (hC : ∀ y, ‖g y‖ ≤ C) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hρc : HasCompactSupport ρ) (hρs : tsupport ρ ⊆ Set.Ioi 0) (hρ0 : ∀ s, 0 ≤ ρ s)
    (hρ1 : ∫ s, ρ s = 1) (hs : ContDiff ℝ (⊤ : ℕ∞) χ₀)
    (h0 : tsupport χ₀ ⊆ Set.Icc (1 / 8) (7 / 8)) (h1 : ∀ t, |χ₀ t| ≤ 1) (hT : 0 < T) :
    let w := lldec1b_wHat hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) ρ g (fun t ↦ χ₀ (t / T))
    let f := lldec1b_wHat hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) ρ g
      (deriv fun t ↦ χ₀ (t / T))
    Integrable (fun μ ↦ ∫ x in openCube z r,
        ((f μ x).re * (w μ x).re + (f μ x).im * (w μ x).im)) ∧
      ∫ μ, ∫ x in openCube z r, ((f μ x).re * (w μ x).re + (f μ x).im * (w μ x).im) ≤
        Real.pi * (C ^ 2 * volume.real (openCube z r)) := by
  intro w f
  set ν : {v : ℝ // 0 < v} := ⟨M.nu, M.nu_pos⟩
  have hQd := Viscous.viscousCube_domain z r
  have hQ : IsOpen (openCube z r) := hQd.isOpen
  have : IsFiniteMeasure (volume.restrict (openCube z r)) := hQd.isFiniteMeasure_restrict_volume
  have hfin : volume (openCube z r) ≠ ⊤ := hQd.isBoundedDomain.isBounded.measure_lt_top.ne
  obtain ⟨hχ, hχc, hχ0⟩ := lldec1b_cutoff hs h0 hT
  set χ : ℝ → ℝ := fun t ↦ χ₀ (t / T) with hχdef
  have hχ' : ContDiff ℝ (⊤ : ℕ∞) (deriv χ) := (contDiff_infty_iff_deriv.1 hχ).2
  have hρ' : ContDiff ℝ (⊤ : ℕ∞) (deriv ρ) := (contDiff_infty_iff_deriv.1 hρ).2
  set u : ℝ → Vec d → ℝ := fun t x ↦ lldec1a_avg hd hγ ν m ω (openCube z r) ρ g t x with hu
  have hum : Measurable fun p : ℝ × Vec d ↦ u p.1 p.2 :=
    lldec1a_measurable_avg hd hγ ν m ω hρ.continuous.measurable hQ hg
  have hus (x : Vec d) : ContDiff ℝ (⊤ : ℕ∞) fun t ↦ u t x :=
    lldec1a_contDiff_avg hd hγ ν m ω hρ hρc hQ hg hC x
  have hub (t : ℝ) (x : Vec d) : |u t x| ≤ C := lldec1b_abs_avg_le hd hγ ν m ω hρ0 hρ1 hC t x
  -- Plancherel for `h₁ = χu`, `h₂ = χ'u` and `h₁ + h₂`
  have key {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h) :
      Integrable (fun p : ℝ × Vec d ↦ ‖lldec1b_hat (fun t ↦ h t * u t p.2) p.1‖ ^ 2)
          (volume.prod (volume.restrict (openCube z r))) ∧
        ∫ p : ℝ × Vec d, ‖lldec1b_hat (fun t ↦ h t * u t p.2) p.1‖ ^ 2
            ∂volume.prod (volume.restrict (openCube z r)) =
          2 * Real.pi * ∫ x in openCube z r, (∫ t, (h t * u t x) ^ 2) ∧
        Integrable (fun x ↦ ∫ t, (h t * u t x) ^ 2) (volume.restrict (openCube z r)) := by
    have hm : Measurable fun p : ℝ × Vec d ↦ h p.1 * u p.1 p.2 :=
      (hh.continuous.measurable.comp measurable_fst).mul hum
    have hi2 : Integrable fun t ↦ h t ^ 2 := by
      simp only [pow_two]
      exact (hh.continuous.mul hh.continuous).integrable_of_hasCompactSupport hhc.mul_right
    have hB (x : Vec d) : ∫ t, (h t * u t x) ^ 2 ≤ C ^ 2 * ∫ t, h t ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (hi2.const_mul _)
        (ae_of_all _ fun t ↦ ?_)
      beta_reduce
      rw [mul_pow, mul_comm (C ^ 2), ← sq_abs (u t x)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hub t x) 2) (sq_nonneg _)
    obtain ⟨hi, he⟩ := lldec1b_plancherel_prod (volume.restrict (openCube z r))
      (h := fun t x ↦ h t * u t x) hm (fun x ↦ hh.mul (hus x)) (fun x ↦ hhc.mul_right) hB
    refine ⟨hi, (integral_prod _ hi).trans he, Integrable.of_bound
      ((hm.pow_const 2).stronglyMeasurable.integral_prod_left').aestronglyMeasurable
      (C ^ 2 * ∫ t, h t ^ 2) (ae_of_all _ fun x ↦ ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact hB x
  have hc3 : ContDiff ℝ (⊤ : ℕ∞) fun t ↦ χ t + deriv χ t := hχ.add hχ'
  obtain ⟨i1, e1, j1⟩ := key hχ hχc
  obtain ⟨i2, e2, j2⟩ := key hχ' hχc.deriv
  obtain ⟨i3, e3, j3⟩ := key hc3 (hχc.add hχc.deriv)
  have hint {h : ℝ → ℝ} (hh : Continuous h) (hhc : HasCompactSupport h) (x : Vec d) :
      Integrable fun t ↦ h t * u t x :=
    (hh.mul (hus x).continuous).integrable_of_hasCompactSupport hhc.mul_right
  set G : ℝ × Vec d → ℝ := fun p ↦ (f p.1 p.2).re * (w p.1 p.2).re +
    (f p.1 p.2).im * (w p.1 p.2).im with hG
  have hGe : G = fun p ↦ (‖lldec1b_hat (fun t ↦ (χ t + deriv χ t) * u t p.2) p.1‖ ^ 2 -
      ‖lldec1b_hat (fun t ↦ χ t * u t p.2) p.1‖ ^ 2 -
      ‖lldec1b_hat (fun t ↦ deriv χ t * u t p.2) p.1‖ ^ 2) / 2 := by
    funext p
    have h : lldec1b_hat (fun t ↦ (χ t + deriv χ t) * u t p.2) p.1 = w p.1 p.2 + f p.1 p.2 := by
      simp only [add_mul]
      exact lldec1b_hat_add (hint hχ.continuous hχc p.2) (hint hχ'.continuous hχc.deriv p.2) p.1
    change _ = (_ - ‖w p.1 p.2‖ ^ 2 - ‖f p.1 p.2‖ ^ 2) / 2
    rw [h]
    simp only [hG, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  have hGi : Integrable G (volume.prod (volume.restrict (openCube z r))) := by
    rw [hGe]
    exact ((i3.sub i1).sub i2).div_const 2
  -- the integral over `(μ, x)` is `2π ∫∫ χχ' u²`
  have hprod : Integrable (fun p : ℝ × Vec d ↦ χ p.1 * deriv χ p.1 * u p.1 p.2 ^ 2)
      (volume.prod (volume.restrict (openCube z r))) := by
    refine (((hχ.continuous.mul hχ'.continuous).integrable_of_hasCompactSupport
      (hχc.mul_right (f' := deriv χ))).comp_fst _).mul_bdd (c := C ^ 2)
      (hum.pow_const 2).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hub _ _) 2
  have hGv : ∫ μ, ∫ x in openCube z r, G (μ, x) =
      2 * Real.pi * ∫ t, ∫ x in openCube z r, χ t * deriv χ t * u t x ^ 2 := by
    have i31 : Integrable (fun p : ℝ × Vec d ↦
        ‖lldec1b_hat (fun t ↦ (χ t + deriv χ t) * u t p.2) p.1‖ ^ 2 -
        ‖lldec1b_hat (fun t ↦ χ t * u t p.2) p.1‖ ^ 2)
        (volume.prod (volume.restrict (openCube z r))) := i3.sub i1
    rw [← integral_prod _ hGi, hGe, integral_div, integral_sub i31 i2, integral_sub i3 i1, e1, e2, e3, ← mul_sub, ← mul_sub, ← integral_sub j3 j1]
    have j31 : Integrable (fun x ↦ (∫ t, ((χ t + deriv χ t) * u t x) ^ 2) -
        ∫ t, (χ t * u t x) ^ 2) (volume.restrict (openCube z r)) := j3.sub j1
    rw [← integral_sub j31 j2, integral_integral_swap hprod, mul_div_assoc, ← integral_div]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hsq {h : ℝ → ℝ} (hh : Continuous h) (hhc : HasCompactSupport h) :
        Integrable fun t ↦ (h t * u t x) ^ 2 := by
      simp only [pow_two]
      exact ((hh.mul (hus x).continuous).mul (hh.mul (hus x).continuous))
        |>.integrable_of_hasCompactSupport (hhc.mul_right.mul_right)
    have a := hsq hc3.continuous (hχc.add hχc.deriv)
    have b := hsq hχ.continuous hχc
    have c := hsq hχ'.continuous hχc.deriv
    have ab : Integrable fun t ↦ ((χ t + deriv χ t) * u t x) ^ 2 - (χ t * u t x) ^ 2 := a.sub b
    change (_ - _ - _) / 2 = _
    rw [← integral_sub a b, ← integral_sub ab c, ← integral_div]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by ring)
  -- integration by parts in `t`, with `∂_t ‖u‖² = −2D`
  set E : ℝ → ℝ := fun t ↦ ∫ x in openCube z r, u t x ^ 2 with hE
  set D : ℝ → ℝ := fun t ↦ ∫ x in openCube z r,
    lldec1a_avg hd hγ ν m ω (openCube z r) (deriv ρ) g t x * u t x with hD
  have hEd (t : ℝ) : HasDerivAt E (-(2 * D t)) t :=
    lldec1a_hasDerivAt_sq hd hγ m ν hQ hfin (hρ.of_le (by exact_mod_cast le_top)) hρc hg hC t
  have hEc : Continuous E := continuous_iff_continuousAt.2 fun t ↦ (hEd t).continuousAt
  have hDm : Measurable D :=
    ((lldec1a_measurable_avg hd hγ ν m ω hρ'.continuous.measurable hQ hg).mul
      hum).stronglyMeasurable.integral_prod_right'.measurable
  have hDb (t : ℝ) : ‖D t‖ ≤ (C * ∫ s, ‖deriv ρ s‖) * C * volume.real (openCube z r) := by
    refine norm_setIntegral_le_of_norm_le_const hfin.lt_top fun x _ ↦ ?_
    have h := lldec1a_norm_avg_le hd hγ ν m ω (U := openCube z r)
      (hρ'.continuous.integrable_of_hasCompactSupport hρc.deriv) hC t x
    rw [norm_mul]
    exact mul_le_mul h (hub t x) (norm_nonneg _) ((norm_nonneg _).trans h)
  have hχ2 : HasCompactSupport fun t ↦ χ t ^ 2 := by
    simp only [pow_two]
    exact hχc.mul_right
  have iD : Integrable fun t ↦ χ t ^ 2 * D t :=
    ((hχ.continuous.pow 2).integrable_of_hasCompactSupport hχ2).mul_bdd
      hDm.aestronglyMeasurable (ae_of_all _ hDb)
  have iE : Integrable fun t ↦ χ t * deriv χ t * E t :=
    ((hχ.continuous.mul hχ'.continuous).mul hEc).integrable_of_hasCompactSupport
      (hχc.mul_right (f' := deriv χ)).mul_right
  have hparts : ∫ t, χ t * deriv χ t * E t = ∫ t, χ t ^ 2 * D t := by
    have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun t ↦ χ t ^ 2)
      (u' := fun t ↦ 2 * (χ t * deriv χ t)) (v := E) (v' := fun t ↦ -(2 * D t))
      (fun t _ ↦ show HasDerivAt (fun t ↦ χ t ^ 2) (2 * (χ t * deriv χ t)) t from
        (((hχ.differentiable (by simp)) t).hasDerivAt.pow 2).congr_deriv
          (by push_cast; ring))
      (fun t _ ↦ hEd t) ((iD.const_mul (-2)).congr (ae_of_all _ fun t ↦ by simp only [Pi.mul_apply]; ring))
      ((iE.const_mul 2).congr (ae_of_all _ fun t ↦ by simp only [Pi.mul_apply]; ring))
      (((hχ.continuous.pow 2).mul hEc).integrable_of_hasCompactSupport hχ2.mul_right)
    have a : ∫ t, χ t ^ 2 * -(2 * D t) = -2 * ∫ t, χ t ^ 2 * D t := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun t ↦ by ring)
    have b : ∫ t, 2 * (χ t * deriv χ t) * E t = 2 * ∫ t, χ t * deriv χ t * E t := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun t ↦ by ring)
    rw [a, b] at h
    linarith
  obtain ⟨hD0, hDi, hDv⟩ := lldec1a_integral_dissipation hd hγ m M z hω hr
    (hρ.of_le (by exact_mod_cast le_top)) hρc hρs hg hC
  have hle : ∫ t, χ t ^ 2 * D t ≤ E 0 / 2 := by
    have hz : ∀ t ∉ Set.Ioi (0 : ℝ), χ t ^ 2 * D t = 0 := fun t ht ↦ by
      have : χ t = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
        ht (show (0 : ℝ) < t from (by positivity : (0 : ℝ) < T / 8).trans_le (hχ0 h).1)
      rw [this, zero_pow two_ne_zero, zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    refine (setIntegral_mono_on iD.integrableOn hDi measurableSet_Ioi fun t ht ↦ ?_).trans_eq hDv
    refine mul_le_of_le_one_left (hD0 t (le_of_lt ht)) ?_
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (h1 _)
  have hE0 : E 0 ≤ C ^ 2 * volume.real (openCube z r) := by
    refine (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
      (norm_setIntegral_le_of_norm_le_const hfin.lt_top fun x _ ↦ ?_))
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hub 0 x) 2
  refine ⟨hGi.integral_prod_left, hGv.trans_le ?_⟩
  have e : ∫ t, ∫ x in openCube z r, χ t * deriv χ t * u t x ^ 2 = ∫ t, χ t ^ 2 * D t := by
    simp only [integral_const_mul]
    exact hparts
  rw [e]
  refine (mul_le_mul_of_nonneg_left (hle.trans (div_le_div_of_nonneg_right hE0 zero_le_two))
    (by positivity)).trans_eq (by ring)

/-- **`e.decay.reduce`** (12:24-27): for `χ₀ = 1` on `[1/4, 3/4]`,
`‖P_{t_*} g‖² ≤ 2‖g − g_ρ‖² + (2 / (π t_*)) ∫_ℝ ‖ŵ(μ)‖² dμ`, with `g_ρ = u(0)`. -/
theorem lldec1b_reduce (M : ABKModel d) (z : Vec d) {r : ℝ} (hω : ω ∈ OmegaReg d γ)
    (hr : 0 < r) (hg : Measurable g) (hC : ∀ y, ‖g y‖ ≤ C) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hρc : HasCompactSupport ρ) (hρs : tsupport ρ ⊆ Set.Ioi 0) (hρ0 : ∀ s, 0 ≤ ρ s)
    (hρ1 : ∫ s, ρ s = 1) (hs : ContDiff ℝ (⊤ : ℕ∞) χ₀)
    (h0 : tsupport χ₀ ⊆ Set.Icc (1 / 8) (7 / 8)) (h1 : ∀ t, |χ₀ t| ≤ 1)
    (hmid : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), χ₀ t = 1) (hT : 0 < T) :
    let ν : {v : ℝ // 0 < v} := ⟨M.nu, M.nu_pos⟩
    ∫ x in openCube z r, killedIntegral hd hγ ν m ω (openCube z r) T.toNNReal g x ^ 2 ≤
      2 * (∫ x in openCube z r,
          (g x - lldec1a_avg hd hγ ν m ω (openCube z r) ρ g 0 x) ^ 2) +
        2 / (Real.pi * T) * ∫ μ, ∫ x in openCube z r,
          ‖lldec1b_wHat hd hγ ν m ω (openCube z r) ρ g (fun t ↦ χ₀ (t / T)) μ x‖ ^ 2 := by
  intro ν
  have hQd := Viscous.viscousCube_domain z r
  have hQ : IsOpen (openCube z r) := hQd.isOpen
  have : IsFiniteMeasure (volume.restrict (openCube z r)) := hQd.isFiniteMeasure_restrict_volume
  have hfin : volume (openCube z r) ≠ ⊤ := hQd.isBoundedDomain.isBounded.measure_lt_top.ne
  have hρi : Integrable ρ := hρ.continuous.integrable_of_hasCompactSupport hρc
  obtain ⟨hχ, hχc, -⟩ := lldec1b_cutoff hs h0 hT
  set u : ℝ → Vec d → ℝ := fun t x ↦ lldec1a_avg hd hγ ν m ω (openCube z r) ρ g t x with hu
  set E : ℝ → ℝ := fun t ↦ ∫ x in openCube z r, u t x ^ 2 with hE
  have hum : Measurable fun p : ℝ × Vec d ↦ u p.1 p.2 :=
    lldec1a_measurable_avg hd hγ ν m ω hρ.continuous.measurable hQ hg
  have hub (t : ℝ) (x : Vec d) : ‖u t x‖ ≤ C := lldec1b_abs_avg_le hd hγ ν m ω hρ0 hρ1 hC t x
  have hχ2 : HasCompactSupport fun t ↦ χ₀ (t / T) ^ 2 := by
    simp only [pow_two]
    exact hχc.mul_right
  have iχ : Integrable fun t ↦ χ₀ (t / T) ^ 2 :=
    (hχ.continuous.pow 2).integrable_of_hasCompactSupport hχ2
  have hprod : Integrable (fun p : ℝ × Vec d ↦ χ₀ (p.1 / T) ^ 2 * u p.1 p.2 ^ 2)
      (volume.prod (volume.restrict (openCube z r))) := by
    refine (iχ.comp_fst _).mul_bdd (c := C ^ 2) (hum.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hub _ _) 2
  -- `∫ ‖ŵ‖² = 2π ∫ χ² ‖u‖²`
  have hP : ∫ μ, ∫ x in openCube z r,
      ‖lldec1b_wHat hd hγ ν m ω (openCube z r) ρ g (fun t ↦ χ₀ (t / T)) μ x‖ ^ 2 =
      2 * Real.pi * ∫ t, χ₀ (t / T) ^ 2 * E t := by
    rw [(lldec1b_plancherel_eq hd hγ ν m ω hQ hg hC hρ hρc hρ0 hρ1 hs h0 h1 hT hfin).2.1]
    congr 1
    simp only [mul_pow, hE, ← integral_const_mul]
    exact (integral_integral_swap hprod).symm
  -- `‖u(t_*)‖² ≤ (2/t_*) ∫ χ² ‖u‖²`
  have hmono : AntitoneOn E (Set.Ici 0) :=
    lldec1a_antitoneOn_sq hd hγ m M z hω hr hρi hρ.continuous.measurable hρs hg hC
  have iE : Integrable fun t ↦ χ₀ (t / T) ^ 2 * E t := by
    simpa only [hE, ← integral_const_mul] using hprod.integral_prod_left
  have hET : T / 2 * E T ≤ ∫ t, χ₀ (t / T) ^ 2 * E t := by
    have h : ∫ _ in Set.Icc (T / 4) (3 * T / 4), E T = T / 2 * E T := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
      ring
    rw [← h]
    refine (setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne) iE.integrableOn
      measurableSet_Icc fun t ht ↦ ?_).trans (setIntegral_le_integral iE
      (ae_of_all _ fun t ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)))
    have h1' : χ₀ (t / T) = 1 := hmid _ <| by
      rw [Set.mem_Icc, le_div_iff₀ hT, div_le_iff₀ hT]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [h1', one_pow, one_mul]
    exact hmono (show (0 : ℝ) ≤ t by linarith [ht.1]) hT.le (by linarith [ht.2])
  -- `‖P g‖² ≤ 2‖P g − u(t_*)‖² + 2‖u(t_*)‖²`
  set Pg : Vec d → ℝ := fun x ↦ killedIntegral hd hγ ν m ω (openCube z r) T.toNNReal g x with hPg
  have hPm : Measurable Pg :=
    ((lldec1a_measurable_killed hd hγ ν m ω hQ hg).comp (measurable_prodMk_left (x := T)) :)
  have hLp {h : Vec d → ℝ} (hh : Measurable h) {K : ℝ} (hK : ∀ x, ‖h x‖ ≤ K) :
      MemLp h 2 (volume.restrict (openCube z r)) :=
    (memLp_top_of_bound hh.aestronglyMeasurable K (ae_of_all _ hK)).mono_exponent le_top
  have hPL : MemLp Pg 2 (volume.restrict (openCube z r)) :=
    hLp hPm fun x ↦ llmarkov_killedIntegral_norm_le hd hγ ν m ω hC _ _
  have huL : MemLp (u T) 2 (volume.restrict (openCube z r)) :=
    hLp (hum.comp measurable_prodMk_left) (hub T)
  have hsplit : ∫ x in openCube z r, Pg x ^ 2 ≤
      2 * (∫ x in openCube z r, (Pg x - u T x) ^ 2) + 2 * E T := by
    have i1 : Integrable (fun x ↦ (Pg x - u T x) ^ 2) (volume.restrict (openCube z r)) :=
      (hPL.sub huL).integrable_sq
    rw [hE, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul 2) (huL.integrable_sq.const_mul 2)]
    refine integral_mono hPL.integrable_sq ((i1.const_mul 2).add (huL.integrable_sq.const_mul 2))
      fun x ↦ ?_
    nlinarith [sq_nonneg (Pg x - 2 * u T x)]
  have hsub : ∫ x in openCube z r, (Pg x - u T x) ^ 2 ≤
      ∫ x in openCube z r, (g x - u 0 x) ^ 2 := by
    have h := lldec1a_sq_killed_sub_le hd hγ m M z hω hr hρi hρ.continuous.measurable hρs hg hC
      T.toNNReal
    rwa [Real.coe_toNNReal T hT.le] at h
  have hlast : 2 * E T ≤ 2 / (Real.pi * T) * ∫ μ, ∫ x in openCube z r,
      ‖lldec1b_wHat hd hγ ν m ω (openCube z r) ρ g (fun t ↦ χ₀ (t / T)) μ x‖ ^ 2 := by
    have e : 2 / (Real.pi * T) * (2 * Real.pi * ∫ t, χ₀ (t / T) ^ 2 * E t) =
        4 / T * ∫ t, χ₀ (t / T) ^ 2 * E t := by
      field_simp
      ring
    rw [hP, e]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hET (by positivity))
    field_simp
    ring
  change ∫ x in openCube z r, Pg x ^ 2 ≤ _
  linarith

end Plancherel

end LagrangianIntermittency.Decay
