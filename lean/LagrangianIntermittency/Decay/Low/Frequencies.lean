module

public import LagrangianIntermittency.Decay.Fourier.Plancherel
import SpontaneousStochasticity.Viscous.Exist.Representative

/-!
# The low frequencies (Proposition 4.8, Step 5, `e.decay.low`)

`sections/12-decay.tex:64-68`. With `χ_ϑ(r) = e^{−iϑr} χ₀(r)` and `I_ϑ = ∫ χ_ϑ(r) P_{rT} g dr`
(`lldec3_I`), one has `ŵ(ϑ/T) = T I_ϑ + ∫ e^{−iϑt/T} χ(t) P_t (g_ρ − g) dt`, hence
`T⁻¹ ∫_{|μ| ≤ R₁/T} ‖ŵ(μ)‖² dμ ≤ 2 ∫_{-R₁}^{R₁} ‖I_ϑ‖² dϑ + 4 R₁ ‖g_ρ − g‖²` (`lldec3_low`).
Norms are not normalized by the volume. Here `T = t_*` and `g_ρ = u(0)`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Decay

open LagrangianIntermittency.Process

variable {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (ν : {v : ℝ // 0 < v}) (m : ℤ)
  (ω : ℤ → ShellField d) {U : Set (Vec d)} {χ₀ ρ : ℝ → ℝ} {g : Vec d → ℝ} {C T : ℝ}

/-- `I_ϑ(x) = ∫ e^{−iϑr} χ₀(r) P_{rT} g(x) dr` (12:64), for the killed semigroup `P` of the cutoff
diffusion in `U`. -/
@[expose] noncomputable def lldec3_I (U : Set (Vec d)) (χ₀ : ℝ → ℝ) (T : ℝ) (g : Vec d → ℝ)
    (ϑ : ℝ) (x : Vec d) : ℂ :=
  lldec1b_hat (fun r ↦ χ₀ r * killedIntegral hd hγ ν m ω U (r * T).toNNReal g x) ϑ

/-- `(r, x) ↦ χ₀(r) P_{rT} g(x)` is jointly measurable. -/
private theorem lldec3_measurable_weighted (hU : IsOpen U) (hg : Measurable g)
    (hχ : Measurable χ₀) :
    Measurable fun p : ℝ × Vec d ↦
      χ₀ p.1 * killedIntegral hd hγ ν m ω U (p.1 * T).toNNReal g p.2 :=
  (hχ.comp measurable_fst).mul ((lldec1a_measurable_killed hd hγ ν m ω hU hg).comp
    ((measurable_fst.mul_const T).prodMk measurable_snd))

/-- `(ϑ, x) ↦ I_ϑ(x)` is jointly measurable. -/
theorem lldec3_measurable_I (hU : IsOpen U) (hg : Measurable g) (hχ : Measurable χ₀) :
    Measurable fun p : ℝ × Vec d ↦ lldec3_I hd hγ ν m ω U χ₀ T g p.1 p.2 :=
  lldec1b_measurable_hat (h := fun r x ↦ χ₀ r * killedIntegral hd hγ ν m ω U (r * T).toNNReal g x)
    (lldec3_measurable_weighted hd hγ ν m ω hU hg hχ)

/-- `(ω, ϑ, x) ↦ I_ϑ(x)` is jointly measurable, for `g` depending measurably on the sample. -/
theorem lldec3_measurable_I_joint (M : ABKModel d) {cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hU : IsOpen U) (hχ : Measurable χ₀)
    {g : (ℤ → ShellField d) → Vec d → ℝ} (hg : Measurable (Function.uncurry g))
    (hC : ∀ ω y, ‖g ω y‖ ≤ C) :
    Measurable fun p : ((ℤ → ShellField d) × ℝ) × Vec d ↦
      lldec3_I hd hγ ν m p.1.1 U χ₀ T (g p.1.1) p.1.2 p.2 := by
  have h := (lldec1a_measurable_killed_joint hd hγ ν m M hM hc hU hg hC).comp
    (f := fun q : ℝ × (((ℤ → ShellField d) × ℝ) × Vec d) ↦ ((q.2.1.1, q.1 * T), q.2.2))
    (by fun_prop)
  exact (lldec1b_measurable_hat
    (h := fun r (p : ((ℤ → ShellField d) × ℝ) × Vec d) ↦
      χ₀ r * killedIntegral hd hγ ν m p.1.1 U (r * T).toNNReal (g p.1.1) p.2)
    ((hχ.comp measurable_fst).mul h)).comp
    (f := fun p : ((ℤ → ShellField d) × ℝ) × Vec d ↦ (p.1.2, p)) (by fun_prop)

/-- A bounded measurable function times the weight `χ₀` is integrable, and
`|∫ e^{−iϑr} χ₀ a|² ≤ ∫_{[1/8, 7/8]} a²`. -/
theorem lldec3_norm_hat_sq_le (hχm : Measurable χ₀)
    (h0 : tsupport χ₀ ⊆ Set.Icc (1 / 8) (7 / 8)) (h1 : ∀ t, |χ₀ t| ≤ 1)
    {a : ℝ → ℝ} (ha : Measurable a) {B : ℝ} (hB : ∀ r, |a r| ≤ B) (ϑ : ℝ) :
    Integrable (fun r ↦ χ₀ r * a r) ∧
      ‖lldec1b_hat (fun r ↦ χ₀ r * a r) ϑ‖ ^ 2 ≤ ∫ r in Set.Icc (1 / 8 : ℝ) (7 / 8), a r ^ 2 ∧
      ‖lldec1b_hat (fun r ↦ χ₀ r * a r) ϑ‖ ≤ B := by
  set I := Set.Icc (1 / 8 : ℝ) (7 / 8) with hI
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hvol : volume.real I = 3 / 4 := by
    rw [hI, Real.volume_real_Icc_of_le (by norm_num)]; norm_num
  have : IsFiniteMeasure (volume.restrict I) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  have hzero (r : ℝ) (hr : r ∉ I) : χ₀ r * a r = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hr (h0 h)), zero_mul]
  have hle (r : ℝ) : |χ₀ r * a r| ≤ |a r| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (h1 r)
  have haI : IntegrableOn (fun r ↦ |a r|) I :=
    Integrable.of_bound ha.norm.aestronglyMeasurable B (ae_of_all _ fun r ↦ by simpa using hB r)
  have ha2 : IntegrableOn (fun r ↦ a r ^ 2) I :=
    Integrable.of_bound (ha.pow_const 2).aestronglyMeasurable (B ^ 2) (ae_of_all _ fun r ↦ by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hB r) 2)
  have hi : Integrable (fun r ↦ χ₀ r * a r) := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := I) ?_ hzero
    exact Integrable.mono' haI (hχm.mul ha).aestronglyMeasurable
      (ae_of_all _ fun r ↦ hle r)
  have hnorm : ‖lldec1b_hat (fun r ↦ χ₀ r * a r) ϑ‖ ≤ ∫ r in I, |a r| := by
    have e : ∫ r, ‖χ₀ r * a r‖ = ∫ r in I, ‖χ₀ r * a r‖ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ by
        rw [hzero r hr, norm_zero]).symm
    refine (norm_integral_le_integral_norm _).trans ?_
    have e' (r : ℝ) : ‖Complex.exp (-(ϑ * r : ℝ) * Complex.I) * ((χ₀ r * a r : ℝ) : ℂ)‖ =
        ‖χ₀ r * a r‖ := by
      rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real]
    simp only [e', e]
    exact integral_mono hi.norm.integrableOn haI fun r ↦ hle r
  have hJ0 : 0 ≤ ∫ r in I, |a r| := integral_nonneg fun _ ↦ abs_nonneg _
  have hJB : ∫ r in I, |a r| ≤ B := by
    refine (integral_mono haI (integrable_const B) hB).trans ?_
    rw [integral_const, measureReal_restrict_apply_univ, hvol, smul_eq_mul]
    exact mul_le_of_le_one_left hB0 (by norm_num)
  refine ⟨hi, (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_, hnorm.trans hJB⟩
  set J := ∫ r in I, |a r| with hJ
  have h := integral_nonneg (μ := volume.restrict I) (f := fun r ↦ (|a r| - J) ^ 2)
    fun _ ↦ sq_nonneg _
  have e : (fun r ↦ (|a r| - J) ^ 2) = fun r ↦ a r ^ 2 - 2 * J * |a r| + J ^ 2 := by
    funext r
    rw [← sq_abs (a r)]
    ring
  have h3 : IntegrableOn (fun r ↦ a r ^ 2 - 2 * J * |a r|) I := ha2.sub (haI.const_mul _)
  rw [e, integral_add h3 (integrable_const _), integral_sub ha2 (haI.const_mul _),
    integral_const_mul, ← hJ, integral_const, measureReal_restrict_apply_univ, hvol,
    smul_eq_mul] at h
  nlinarith [sq_nonneg J]

/-- `‖I_ϑ‖ ≤ sup |g|`. -/
theorem lldec3_norm_I_le (hU : IsOpen U) (hg : Measurable g) (hC : ∀ y, ‖g y‖ ≤ C)
    (hχm : Measurable χ₀) (h0 : tsupport χ₀ ⊆ Set.Icc (1 / 8) (7 / 8)) (h1 : ∀ t, |χ₀ t| ≤ 1)
    (ϑ : ℝ) (x : Vec d) : ‖lldec3_I hd hγ ν m ω U χ₀ T g ϑ x‖ ≤ C :=
  (lldec3_norm_hat_sq_le hχm h0 h1
    (a := fun r ↦ killedIntegral hd hγ ν m ω U (r * T).toNNReal g x)
    ((lldec1a_measurable_killed hd hγ ν m ω hU hg).comp
      ((measurable_id.mul_const T).prodMk (measurable_const (a := x))) :)
    (fun _ ↦ llmarkov_killedIntegral_norm_le hd hγ ν m ω hC _ _) ϑ).2.2

/-- `ŵ(ϑ/T) = T (I_ϑ + E_ϑ)`, where `E_ϑ` is `I_ϑ` for `g_ρ − g` in place of `g`. -/
private theorem lldec3_wHat_eq (hU : IsOpen U) (hg : Measurable g) (hC : ∀ y, ‖g y‖ ≤ C)
    (hρi : Integrable ρ) (hρm : Measurable ρ) (hρs : tsupport ρ ⊆ Set.Ioi 0)
    (hχm : Measurable χ₀) (h0 : tsupport χ₀ ⊆ Set.Icc (1 / 8) (7 / 8)) (h1 : ∀ t, |χ₀ t| ≤ 1)
    (hT : 0 < T) (ϑ : ℝ) (x : Vec d) :
    lldec1b_wHat hd hγ ν m ω U ρ g (fun t ↦ χ₀ (t / T)) (ϑ / T) x =
      (T : ℂ) * (lldec3_I hd hγ ν m ω U χ₀ T g ϑ x +
        lldec3_I hd hγ ν m ω U χ₀ T
          (fun y ↦ lldec1a_avg hd hγ ν m ω U ρ g 0 y - g y) ϑ x) := by
  set u0 : Vec d → ℝ := fun y ↦ lldec1a_avg hd hγ ν m ω U ρ g 0 y with hu0
  have hu0m : Measurable u0 :=
    (lldec1a_measurable_avg hd hγ ν m ω hρm hU hg).comp measurable_prodMk_left
  have hu0b (y : Vec d) : ‖u0 y‖ ≤ C * ∫ r, ‖ρ r‖ := lldec1a_norm_avg_le hd hγ ν m ω hρi hC 0 y
  have hhm : Measurable fun y ↦ u0 y - g y := hu0m.sub hg
  have hhb (y : Vec d) : ‖u0 y - g y‖ ≤ C * (∫ r, ‖ρ r‖) + C :=
    (norm_sub_le _ _).trans (add_le_add (hu0b y) (hC y))
  have hint {h : Vec d → ℝ} (hh : Measurable h) {D : ℝ} (hD : ∀ y, ‖h y‖ ≤ D) :
      Integrable (fun r ↦ χ₀ r * killedIntegral hd hγ ν m ω U (r * T).toNNReal h x) :=
    (lldec3_norm_hat_sq_le hχm h0 h1
      (a := fun r ↦ killedIntegral hd hγ ν m ω U (r * T).toNNReal h x)
      ((lldec1a_measurable_killed hd hγ ν m ω hU hh).comp
        ((measurable_id.mul_const T).prodMk (measurable_const (a := x))) :)
      (fun _ ↦ llmarkov_killedIntegral_norm_le hd hγ ν m ω hD _ _) ϑ).1
  unfold lldec3_I
  rw [← lldec1b_hat_add (hint hg hC) (hint hhm hhb)]
  have hsum : (fun r ↦ χ₀ r * killedIntegral hd hγ ν m ω U (r * T).toNNReal g x +
      χ₀ r * killedIntegral hd hγ ν m ω U (r * T).toNNReal (fun y ↦ u0 y - g y) x) =
      fun r ↦ χ₀ r * lldec1a_avg hd hγ ν m ω U ρ g (r * T) x := by
    funext r
    rw [← mul_add]
    by_cases hr : r ∈ tsupport χ₀
    · have hr0 : 0 ≤ r * T := mul_nonneg (le_trans (by norm_num) (h0 hr).1) hT.le
      congr 1
      have := (cutoffDiffusion hd hγ ν m ω x).2
      have hi {h : Vec d → ℝ} (hh : Measurable h) {D : ℝ} (hD : ∀ y, ‖h y‖ ≤ D) (t : ℝ≥0) :
          Integrable (fun w : ContinuousPath (Vec d) ↦ {w : ContinuousPath (Vec d) |
            (t : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator (fun w ↦ h (w t)) w)
            (cutoffDiffusion hd hγ ν m ω x).toMeasure :=
        Integrable.of_bound (llmarkov_measurable_killedObs hU t hh).aestronglyMeasurable D
          (ae_of_all _ fun w ↦ (norm_indicator_le_norm_self _ _).trans (hD _))
      have hs := lldec1a_killed_avg hd hγ ν m ω hρi hρs hU hg hC (le_refl (0 : ℝ))
        (r * T).toNNReal x
      rw [zero_add, Real.coe_toNNReal _ hr0] at hs
      rw [← hs, show killedIntegral hd hγ ν m ω U (r * T).toNNReal (fun y ↦ u0 y - g y) x =
          killedIntegral hd hγ ν m ω U (r * T).toNNReal u0 x -
            killedIntegral hd hγ ν m ω U (r * T).toNNReal g x from ?_]
      · ring
      unfold killedIntegral
      rw [← integral_sub (hi hu0m hu0b _) (hi hg hC _)]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      simp only [Set.indicator]
      split_ifs <;> ring
    · rw [image_eq_zero_of_notMem_tsupport hr, zero_mul, zero_mul]
  rw [hsum]
  unfold lldec1b_wHat lldec1b_hat
  have h := Measure.integral_comp_mul_right (fun t ↦ Complex.exp (-(ϑ / T * t : ℝ) * Complex.I) *
    ((χ₀ (t / T) * lldec1a_avg hd hγ ν m ω U ρ g t x : ℝ) : ℂ)) T
  have e (r : ℝ) : ϑ / T * (r * T) = ϑ * r := by field_simp
  simp only [e, mul_div_cancel_right₀ _ hT.ne'] at h
  rw [h, abs_inv, abs_of_pos hT, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hT.ne'), one_mul]

/-- `‖I_ϑ‖²` is integrable over a set of finite volume, and so is its integral over `ϑ` on an
interval. -/
theorem lldec3_integrable_sq (hU : IsOpen U) (hfin : volume U ≠ ⊤) (hg : Measurable g)
    (hC : ∀ y, ‖g y‖ ≤ C) (hχm : Measurable χ₀) (h0 : tsupport χ₀ ⊆ Set.Icc (1 / 8) (7 / 8))
    (h1 : ∀ t, |χ₀ t| ≤ 1) :
    (∀ ϑ, IntegrableOn (fun x ↦ ‖lldec3_I hd hγ ν m ω U χ₀ T g ϑ x‖ ^ 2) U) ∧
      ∀ a b : ℝ, IntegrableOn
        (fun ϑ ↦ ∫ x in U, ‖lldec3_I hd hγ ν m ω U χ₀ T g ϑ x‖ ^ 2) (Set.Icc a b) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hfin
  have hm : Measurable fun p : ℝ × Vec d ↦ ‖lldec3_I hd hγ ν m ω U χ₀ T g p.1 p.2‖ ^ 2 :=
    (lldec3_measurable_I hd hγ ν m ω hU hg hχm).norm.pow_const 2
  have hb (ϑ : ℝ) (x : Vec d) : ‖‖lldec3_I hd hγ ν m ω U χ₀ T g ϑ x‖ ^ 2‖ ≤ C ^ 2 := by
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (lldec3_norm_I_le hd hγ ν m ω hU hg hC hχm h0 h1 ϑ x) 2
  refine ⟨fun ϑ ↦ Integrable.of_bound (hm.comp measurable_prodMk_left).aestronglyMeasurable
    (C ^ 2) (ae_of_all _ fun x ↦ hb ϑ x), fun a b ↦ ?_⟩
  have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  have hs : StronglyMeasurable fun ϑ ↦ ∫ x in U, ‖lldec3_I hd hγ ν m ω U χ₀ T g ϑ x‖ ^ 2 :=
    hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict U)
  exact Integrable.of_bound hs.aestronglyMeasurable (C ^ 2 * volume.real U)
    (ae_of_all _ fun ϑ ↦ norm_setIntegral_le_of_norm_le_const hfin.lt_top fun x _ ↦ hb ϑ x)

/-- `∫_U ‖I_ϑ‖² ≤ ∫_U h²` on an axis cube, by the `L²` contraction of the killed semigroup. -/
private theorem lldec3_integral_sq_le (M : ABKModel d) (z : Vec d) {r : ℝ} (hω : ω ∈ OmegaReg d γ)
    (hr : 0 < r) {h : Vec d → ℝ} (hhm : Measurable h) {D : ℝ} (hhb : ∀ y, ‖h y‖ ≤ D)
    (hχm : Measurable χ₀) (h0 : tsupport χ₀ ⊆ Set.Icc (1 / 8) (7 / 8)) (h1 : ∀ t, |χ₀ t| ≤ 1)
    (ϑ : ℝ) :
    ∫ x in openCube z r, ‖lldec3_I hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) χ₀ T h ϑ x‖ ^ 2 ≤
      ∫ x in openCube z r, h x ^ 2 := by
  have hQd := Viscous.viscousCube_domain z r
  have hQ : IsOpen (openCube z r) := hQd.isOpen
  have : IsFiniteMeasure (volume.restrict (openCube z r)) := hQd.isFiniteMeasure_restrict_volume
  have hfin : volume (openCube z r) ≠ ⊤ := hQd.isBoundedDomain.isBounded.measure_lt_top.ne
  generalize hν : (⟨M.nu, M.nu_pos⟩ : {v : ℝ // 0 < v}) = ν
  have : IsFiniteMeasure (volume.restrict (Set.Icc (1 / 8 : ℝ) (7 / 8))) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  have h3 (t : ℝ≥0) : ∫ x in openCube z r,
      killedIntegral hd hγ ν m ω (openCube z r) t h x ^ 2 ≤ ∫ x in openCube z r, h x ^ 2 := by
    rw [← hν]
    exact llmarkov_killedIntegral_sq_subinvariance hd hγ m ω M z hr hω t hhm hhb
  obtain ⟨P, hP⟩ : ∃ P : ℝ → Vec d → ℝ,
      ∀ s x, P s x = killedIntegral hd hγ ν m ω (openCube z r) (s * T).toNNReal h x :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hPm : Measurable fun p : ℝ × Vec d ↦ P p.1 p.2 := by
    simp only [hP]
    exact (lldec1a_measurable_killed hd hγ ν m ω hQ hhm).comp
      ((measurable_fst.mul_const T).prodMk measurable_snd)
  have hPb (s : ℝ) (x : Vec d) : |P s x| ≤ D := by
    rw [hP, ← Real.norm_eq_abs]
    exact llmarkov_killedIntegral_norm_le hd hγ ν m ω hhb _ _
  have hPi : Integrable (fun p : Vec d × ℝ ↦ P p.2 p.1 ^ 2)
      ((volume.restrict (openCube z r)).prod (volume.restrict (Set.Icc (1 / 8 : ℝ) (7 / 8)))) := by
    have hm : Measurable fun p : Vec d × ℝ ↦ P p.2 p.1 ^ 2 :=
      (hPm.comp measurable_swap).pow_const 2
    refine Integrable.of_bound hm.aestronglyMeasurable (D ^ 2) (ae_of_all _ fun p ↦ ?_)
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hPb _ _) 2
  have h2 (x : Vec d) : ‖lldec3_I hd hγ ν m ω (openCube z r) χ₀ T h ϑ x‖ ^ 2 ≤
      ∫ s in Set.Icc (1 / 8 : ℝ) (7 / 8), P s x ^ 2 := by
    have hI : lldec3_I hd hγ ν m ω (openCube z r) χ₀ T h ϑ x =
        lldec1b_hat (fun s ↦ χ₀ s * P s x) ϑ := by
      simp only [lldec3_I, hP]
    rw [hI]
    exact (lldec3_norm_hat_sq_le hχm h0 h1 (a := fun s ↦ P s x) (hPm.comp measurable_prodMk_right)
      (fun s ↦ hPb s x) ϑ).2.1
  refine (integral_mono ((lldec3_integrable_sq hd hγ ν m ω hQ hfin hhm hhb hχm h0 h1).1 ϑ)
    hPi.integral_prod_left h2).trans ?_
  rw [integral_integral_swap hPi]
  have h4 (s : ℝ) : ∫ x in openCube z r, P s x ^ 2 ≤ ∫ x in openCube z r, h x ^ 2 := by
    simp only [hP]
    exact h3 _
  refine (integral_mono hPi.integral_prod_right (integrable_const _) h4).trans ?_
  rw [integral_const, measureReal_restrict_apply_univ,
    Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]
  exact mul_le_of_le_one_left (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num)

/-- The change of variables `μ = ϑ / T` and the resulting bound, from a pointwise bound of
`F(ϑ / T)`. -/
private theorem lldec3_change {F G : ℝ → ℝ} (hF : Integrable F) {R₁ T H : ℝ} (hR : 0 ≤ R₁)
    (hT : 0 < T) (hG : IntegrableOn G (Set.Icc (-R₁) R₁))
    (h : ∀ ϑ, F (ϑ / T) ≤ 2 * T ^ 2 * G ϑ + 2 * T ^ 2 * H) :
    T⁻¹ * (∫ μ in Set.Icc (-(R₁ / T)) (R₁ / T), F μ) ≤
      2 * (∫ ϑ in Set.Icc (-R₁) R₁, G ϑ) + 4 * R₁ * H := by
  have hRT : 0 ≤ R₁ / T := div_nonneg hR hT.le
  have hcv : ∫ ϑ in Set.Icc (-R₁) R₁, F (ϑ / T) =
      T * ∫ μ in Set.Icc (-(R₁ / T)) (R₁ / T), F μ := by
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_div F hT.ne',
      neg_div, smul_eq_mul]
  have hFT : IntegrableOn (fun ϑ ↦ F (ϑ / T)) (Set.Icc (-R₁) R₁) :=
    (hF.comp_div hT.ne').integrableOn
  have : IsFiniteMeasure (volume.restrict (Set.Icc (-R₁) R₁)) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  have hsum : IntegrableOn (fun ϑ ↦ 2 * T ^ 2 * G ϑ + 2 * T ^ 2 * H) (Set.Icc (-R₁) R₁) :=
    (hG.const_mul _).add (integrable_const _)
  have hmain := integral_mono hFT hsum h
  rw [hcv, integral_add (hG.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul] at hmain
  refine le_of_mul_le_mul_left ?_ (pow_pos hT 2)
  have e : T ^ 2 * (T⁻¹ * ∫ μ in Set.Icc (-(R₁ / T)) (R₁ / T), F μ) =
      T * ∫ μ in Set.Icc (-(R₁ / T)) (R₁ / T), F μ := by field_simp
  rw [e]
  exact hmain.trans_eq (by ring)

/-- **`e.decay.low`** (12:64-68): for `T = t_*`, `R₁ ≥ 0`, a probability density `ρ` supported in
`(0, ∞)` and `g_ρ = u(0)`,
`T⁻¹ ∫_{|μ| ≤ R₁/T} ‖ŵ(μ)‖² dμ ≤ 2 ∫_{-R₁}^{R₁} ‖I_ϑ‖² dϑ + 4 R₁ ‖g_ρ − g‖²`. -/
theorem lldec3_low (M : ABKModel d) (z : Vec d) {r : ℝ} (hω : ω ∈ OmegaReg d γ) (hr : 0 < r)
    (hg : Measurable g) (hC : ∀ y, ‖g y‖ ≤ C) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hρc : HasCompactSupport ρ) (hρs : tsupport ρ ⊆ Set.Ioi 0) (hρ0 : ∀ s, 0 ≤ ρ s)
    (hρ1 : ∫ s, ρ s = 1) (hs : ContDiff ℝ (⊤ : ℕ∞) χ₀)
    (h0 : tsupport χ₀ ⊆ Set.Icc (1 / 8) (7 / 8)) (h1 : ∀ t, |χ₀ t| ≤ 1) (hT : 0 < T) {R₁ : ℝ}
    (hR : 0 ≤ R₁) :
    IntegrableOn (fun ϑ ↦ ∫ x in openCube z r,
        ‖lldec3_I hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) χ₀ T g ϑ x‖ ^ 2) (Set.Icc (-R₁) R₁) ∧
      T⁻¹ * (∫ μ in Set.Icc (-(R₁ / T)) (R₁ / T), ∫ x in openCube z r,
          ‖lldec1b_wHat hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) ρ g (fun t ↦ χ₀ (t / T))
            μ x‖ ^ 2) ≤
        2 * (∫ ϑ in Set.Icc (-R₁) R₁, ∫ x in openCube z r,
            ‖lldec3_I hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) χ₀ T g ϑ x‖ ^ 2) +
          4 * R₁ * ∫ x in openCube z r,
            (g x - lldec1a_avg hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) ρ g 0 x) ^ 2 := by
  have hQd := Viscous.viscousCube_domain z r
  have hQ : IsOpen (openCube z r) := hQd.isOpen
  have : IsFiniteMeasure (volume.restrict (openCube z r)) := hQd.isFiniteMeasure_restrict_volume
  have hfin : volume (openCube z r) ≠ ⊤ := hQd.isBoundedDomain.isBounded.measure_lt_top.ne
  have hρi : Integrable ρ := hρ.continuous.integrable_of_hasCompactSupport hρc
  have hχm : Measurable χ₀ := hs.continuous.measurable
  set ν : {v : ℝ // 0 < v} := ⟨M.nu, M.nu_pos⟩ with hν
  set u0 : Vec d → ℝ := fun y ↦ lldec1a_avg hd hγ ν m ω (openCube z r) ρ g 0 y with hu0
  have hu0m : Measurable u0 :=
    (lldec1a_measurable_avg hd hγ ν m ω hρ.continuous.measurable hQ hg).comp measurable_prodMk_left
  set h : Vec d → ℝ := fun y ↦ u0 y - g y with hh
  have hhm : Measurable h := hu0m.sub hg
  have hhb (y : Vec d) : ‖h y‖ ≤ C * (∫ r, ‖ρ r‖) + C :=
    (norm_sub_le _ _).trans (add_le_add (lldec1a_norm_avg_le hd hγ ν m ω hρi hC 0 y) (hC y))
  have eH : ∫ x in openCube z r, (g x - u0 x) ^ 2 = ∫ x in openCube z r, h x ^ 2 :=
    integral_congr_ae (ae_of_all _ fun x ↦ by simp only [hh]; ring)
  have hG := (lldec3_integrable_sq hd hγ ν m ω (T := T) hQ hfin hg hC hχm h0 h1).2 (-R₁) R₁
  refine ⟨hG, ?_⟩
  change _ ≤ 2 * _ + 4 * R₁ * ∫ x in openCube z r, (g x - u0 x) ^ 2
  rw [eH]
  have hFi := (lldec1b_plancherel hd hγ ν m ω hQ hg hC hρ hρc hρ0 hρ1 hs h0 h1 hT hfin).1
  refine lldec3_change hFi hR hT hG fun ϑ ↦ ?_
  have hHsq := (lldec3_integrable_sq hd hγ ν m ω (T := T) hQ hfin hhm hhb hχm h0 h1).1 ϑ
  have hIsq := (lldec3_integrable_sq hd hγ ν m ω (T := T) hQ hfin hg hC hχm h0 h1).1 ϑ
  have hE := lldec3_integral_sq_le hd hγ m ω (T := T) M z hω hr hhm hhb hχm h0 h1 ϑ
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hE (by positivity)))
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hIsq.const_mul _) (hHsq.const_mul _)]
  have hsum := (hIsq.const_mul (2 * T ^ 2)).add (hHsq.const_mul (2 * T ^ 2))
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hsum (ae_of_all _ fun x ↦ ?_)
  beta_reduce
  rw [lldec3_wHat_eq hd hγ ν m ω hQ hg hC hρi hρ.continuous.measurable hρs hχm h0 h1 hT,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hT.le, mul_pow]
  set a := lldec3_I hd hγ ν m ω (openCube z r) χ₀ T g ϑ x
  set b := lldec3_I hd hγ ν m ω (openCube z r) χ₀ T h ϑ x
  have h2 : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans add_sq_le
  exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg T)).trans_eq (by ring)

end LagrangianIntermittency.Decay
