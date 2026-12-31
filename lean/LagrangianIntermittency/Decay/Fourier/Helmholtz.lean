module

public import LagrangianIntermittency.Decay.Semigroup.Energy
public import LagrangianIntermittency.Decay.Fourier.Transform
import SpontaneousStochasticity.Viscous.Exist.Representative
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# The Helmholtz equation for the time transform (Proposition 4.8, Step 1)

`sections/12-decay.tex:16-19`. With `u(t) = P_t g_ρ` (`lldec1a_avg`) and a time cutoff `χ`, the
transform `ŵ(μ, x) = ∫ e^{−iμt} χ(t) u(t, x) dt` (`lldec1b_wHat`) is in `H¹₀(U)` and
`(iμ − ∇·a_m∇) ŵ(μ) = f_μ`, where `f_μ` is `lldec1b_wHat` with the cutoff `χ'`. It is stated as
the real system for `(Re ŵ, Im ŵ)`.

No integral in `H¹₀(U)` is needed: for a smooth weight `f`, the time average `∫ f(t) u(t) dt` is
again of the form `u[ρ̃](0)`, with `ρ̃ = f ⋆ ρ`, to which `lldec1a_weak` applies.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity DivergenceFormProcess.Form
open scoped ENNReal NNReal Topology Convolution Pointwise

namespace LagrangianIntermittency.Decay

open LagrangianIntermittency.Process

variable {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)

section Transform

variable (ν : {v : ℝ // 0 < v}) (m : ℤ) (ω : ℤ → ShellField d) {U : Set (Vec d)}
  {ρ χ : ℝ → ℝ} {g : Vec d → ℝ} {C : ℝ}

/-- `ŵ(μ, x) = ∫ e^{−iμt} χ(t) u(t, x) dt` (12:16); `f_μ` is the same with `χ'` in place of `χ`. -/
@[expose] noncomputable def lldec1b_wHat (U : Set (Vec d)) (ρ : ℝ → ℝ) (g : Vec d → ℝ)
    (χ : ℝ → ℝ) (μ : ℝ) (x : Vec d) : ℂ :=
  lldec1b_hat (fun t ↦ χ t * lldec1a_avg hd hγ ν m ω U ρ g t x) μ

/-- `(μ, x) ↦ ŵ(μ, x)` is jointly measurable. -/
theorem lldec1b_measurable_wHat (hU : IsOpen U) (hρ : Measurable ρ) (hg : Measurable g)
    (hχ : Measurable χ) :
    Measurable fun p : ℝ × Vec d ↦ lldec1b_wHat hd hγ ν m ω U ρ g χ p.1 p.2 :=
  lldec1b_measurable_hat (h := fun t x ↦ χ t * lldec1a_avg hd hγ ν m ω U ρ g t x)
    ((hχ.comp measurable_fst).mul (lldec1a_measurable_avg hd hγ ν m ω hρ hU hg))


/-- `‖ŵ(μ, x)‖ ≤ sup|g| ‖ρ‖_{L¹} ‖χ‖_{L¹}`. -/
theorem lldec1b_norm_wHat_le (hρ : Integrable ρ) (hC : ∀ y, ‖g y‖ ≤ C) (hχ : Integrable χ)
    (μ : ℝ) (x : Vec d) :
    ‖lldec1b_wHat hd hγ ν m ω U ρ g χ μ x‖ ≤ (C * ∫ r, ‖ρ r‖) * ∫ t, ‖χ t‖ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hχ.norm.const_mul _) (ae_of_all _ fun t ↦ ?_)
  rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    norm_mul, mul_comm (C * _)]
  exact mul_le_mul_of_nonneg_left (lldec1a_norm_avg_le hd hγ ν m ω hρ hC t x) (norm_nonneg _)

/-- `∫ f(t) u[ρ](t, x) dt = u[f ⋆ ρ](0, x)`. -/
private theorem lldec1b_average_eq (hU : IsOpen U) {f : ℝ → ℝ} (hf : Integrable f)
    (hρ : Integrable ρ) (hg : Measurable g) (hC : ∀ y, ‖g y‖ ≤ C) (x : Vec d) :
    ∫ t, f t * lldec1a_avg hd hγ ν m ω U ρ g t x =
      lldec1a_avg hd hγ ν m ω U (f ⋆[ContinuousLinearMap.mul ℝ ℝ] ρ) g 0 x := by
  have hPm : Measurable fun r : ℝ ↦ killedIntegral hd hγ ν m ω U r.toNNReal g x :=
    ((lldec1a_measurable_killed hd hγ ν m ω hU hg).comp (measurable_prodMk_right (y := x)) :)
  set P : ℝ → ℝ := fun r ↦ killedIntegral hd hγ ν m ω U r.toNNReal g x with hP
  have hF : Integrable (Function.uncurry fun r t ↦ f t * ρ (r - t) * P r)
      ((volume.restrict (Set.Ioi 0)).prod volume) := by
    have h := hf.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hρ
    have h' := h.mono_measure
      (Measure.prod_mono (Measure.restrict_le_self (s := Set.Ioi (0 : ℝ))) le_rfl)
    exact h'.mul_bdd (c := C) (hPm.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun p ↦ llmarkov_killedIntegral_norm_le hd hγ ν m ω hC _ _)
  have e (r : ℝ) : (f ⋆[ContinuousLinearMap.mul ℝ ℝ] ρ) (r - 0) * P r =
      ∫ t, f t * ρ (r - t) * P r := by
    rw [sub_zero, convolution_def, ← integral_mul_const]
    rfl
  change _ = ∫ r in Set.Ioi (0 : ℝ), (f ⋆[ContinuousLinearMap.mul ℝ ℝ] ρ) (r - 0) * P r
  simp only [e]
  rw [integral_integral_swap hF]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [lldec1a_avg, ← integral_const_mul, mul_assoc, hP]

end Transform

variable (m : ℤ) (M : ABKModel d) {ω : ℤ → ShellField d} (z : Vec d) {r : ℝ} {ρ χ : ℝ → ℝ}
  {g : Vec d → ℝ} {C : ℝ}

/-- **The equation of a time average**: for a weight `f ∈ C¹_c((0, ∞))`,
`∫ f(t) u(t) dt ∈ H¹₀(U)` solves `−∇·a_m∇w = ∫ f'(t) u(t) dt`. -/
private theorem lldec1b_weak_average (hω : ω ∈ OmegaReg d γ) (hr : 0 < r) (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) (hρ0 : tsupport ρ ⊆ Set.Ioi 0) (hg : Measurable g)
    (hC : ∀ y, ‖g y‖ ≤ C) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hf0 : tsupport f ⊆ Set.Ioi 0) :
    ∃ w : H10Function (openCube z r),
      (w.toH1Function.toFun =ᵐ[volume.restrict (openCube z r)] fun x ↦ ∫ t, f t *
        lldec1a_avg hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) ρ g t x) ∧
      IsScalarForcedWeakSolution (coeffField M.nu m ω).toFun (openCube z r)
        (fun x ↦ ∫ t, deriv f t *
          lldec1a_avg hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) ρ g t x)
        w.toH1Function := by
  have hQ : IsOpen (openCube z r) := (Viscous.viscousCube_domain z r).isOpen
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfc
  have hρi : Integrable ρ := hρ.integrable_of_hasCompactSupport hρc
  have hfd : Integrable (deriv f) :=
    (hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport hfc.deriv
  set η : ℝ → ℝ := f ⋆[ContinuousLinearMap.mul ℝ ℝ] ρ with hη
  have hη1 : ContDiff ℝ 1 η :=
    hfc.contDiff_convolution_left _ hf hρ.locallyIntegrable
  have hηd : deriv η = deriv f ⋆[ContinuousLinearMap.mul ℝ ℝ] ρ :=
    funext fun t ↦ (hfc.hasDerivAt_convolution_left _ hf hρ.locallyIntegrable t).deriv
  have hηc : HasCompactSupport η := HasCompactSupport.convolution _ hfc hρc
  have hη0 : tsupport η ⊆ Set.Ioi 0 := by
    have h : tsupport η ⊆ tsupport f + tsupport ρ :=
      closure_minimal ((support_convolution_subset _).trans
        (Set.add_subset_add (subset_tsupport f) (subset_tsupport ρ)))
        (IsCompact.add hfc hρc).isClosed
    refine h.trans fun t ht ↦ ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.1 ht
    exact add_pos (α := ℝ) (hf0 ha) (hρ0 hb)
  obtain ⟨w, hw, hweak⟩ := lldec1a_weak hd hγ m M z hω hr hη1 hηc hη0 hg hC le_rfl
  refine ⟨w, ?_, ?_⟩
  · simpa only [hη, lldec1b_average_eq hd hγ _ m ω hQ hfi hρi hg hC] using hw
  · simpa only [hηd, lldec1b_average_eq hd hγ _ m ω hQ hfd hρi hg hC] using hweak

/-- **The Helmholtz equation** (`e.decay.helmholtz`, 12:16-19) as the real system for
`(Re ŵ(μ), Im ŵ(μ)) ∈ H¹₀(U)²`, with its energy identity `ν‖∇ŵ(μ)‖² = Re ⟨f_μ, ŵ(μ)⟩`. -/
theorem lldec1b_helmholtz (hω : ω ∈ OmegaReg d γ) (hr : 0 < r) (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) (hρ0 : tsupport ρ ⊆ Set.Ioi 0) (hg : Measurable g)
    (hC : ∀ y, ‖g y‖ ≤ C) (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (hχ0 : tsupport χ ⊆ Set.Ioi 0) (μ : ℝ) :
    let w := lldec1b_wHat hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) ρ g χ μ
    let f := lldec1b_wHat hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) ρ g (deriv χ) μ
    ∃ wr wi : H10Function (openCube z r),
      (wr.toH1Function.toFun =ᵐ[volume.restrict (openCube z r)] fun x ↦ (w x).re) ∧
      (wi.toH1Function.toFun =ᵐ[volume.restrict (openCube z r)] fun x ↦ (w x).im) ∧
      IsScalarForcedWeakSolution (coeffField M.nu m ω).toFun (openCube z r)
        (fun x ↦ (f x).re + μ * (w x).im) wr.toH1Function ∧
      IsScalarForcedWeakSolution (coeffField M.nu m ω).toFun (openCube z r)
        (fun x ↦ (f x).im - μ * (w x).re) wi.toH1Function ∧
      M.nu * ((∫ x in openCube z r, vecNormSq (wr.toH1Function.grad x)) +
          ∫ x in openCube z r, vecNormSq (wi.toH1Function.grad x)) =
        ∫ x in openCube z r, ((f x).re * (w x).re + (f x).im * (w x).im) := by
  intro w f
  set ν : {v : ℝ // 0 < v} := ⟨M.nu, M.nu_pos⟩
  have hQd := Viscous.viscousCube_domain z r
  have hQ : IsOpen (openCube z r) := hQd.isOpen
  have : IsFiniteMeasure (volume.restrict (openCube z r)) := hQd.isFiniteMeasure_restrict_volume
  have hρi : Integrable ρ := hρ.integrable_of_hasCompactSupport hρc
  set u : ℝ → Vec d → ℝ := fun t x ↦ lldec1a_avg hd hγ ν m ω (openCube z r) ρ g t x with hu
  have huc (x : Vec d) : Continuous fun t ↦ u t x :=
    (lldec1a_contDiff_avg hd hγ ν m ω (n := 0) (contDiff_zero.2 hρ) hρc hQ hg hC x).continuous
  have hχd : Continuous (deriv χ) := hχ.continuous_deriv le_rfl
  have hint {h : ℝ → ℝ} (hh : Continuous h) (hhc : HasCompactSupport h) (x : Vec d) :
      Integrable fun t ↦ h t * u t x :=
    (hh.mul (huc x)).integrable_of_hasCompactSupport hhc.mul_right
  -- the weights `χ cos` and `−χ sin`
  have hc1 : ContDiff ℝ 1 fun t ↦ χ t * Real.cos (μ * t) := by fun_prop
  have hs1 : ContDiff ℝ 1 fun t ↦ -(χ t * Real.sin (μ * t)) := by fun_prop
  obtain ⟨wr, hwr, her⟩ := lldec1b_weak_average hd hγ m M z hω hr hρ hρc hρ0 hg hC hc1
    hχc.mul_right ((tsupport_mul_subset_left).trans hχ0)
  obtain ⟨wi, hwi, hei⟩ := lldec1b_weak_average hd hγ m M z hω hr hρ hρc hρ0 hg hC hs1
    (hχc.mul_right (f' := fun t ↦ Real.sin (μ * t))).neg
    (by rw [show (fun t ↦ -(χ t * Real.sin (μ * t))) =
          -fun t ↦ χ t * Real.sin (μ * t) from rfl, tsupport_neg]
        exact (tsupport_mul_subset_left).trans hχ0)
  have hwre (x : Vec d) : (w x).re = ∫ t, χ t * Real.cos (μ * t) * u t x := by
    refine (lldec1b_hat_re_im (hint hχ.continuous hχc x) μ).1.trans
      (integral_congr_ae (ae_of_all _ fun t ↦ ?_))
    simp only [hu]; ring
  have hwim (x : Vec d) : (w x).im = ∫ t, -(χ t * Real.sin (μ * t)) * u t x := by
    refine (lldec1b_hat_re_im (hint hχ.continuous hχc x) μ).2.trans
      (integral_congr_ae (ae_of_all _ fun t ↦ ?_))
    simp only [hu]; ring
  have hfre (x : Vec d) : (f x).re = ∫ t, deriv χ t * Real.cos (μ * t) * u t x := by
    refine (lldec1b_hat_re_im (hint hχd hχc.deriv x) μ).1.trans
      (integral_congr_ae (ae_of_all _ fun t ↦ ?_))
    simp only [hu]; ring
  have hfim (x : Vec d) : (f x).im = ∫ t, -(deriv χ t * Real.sin (μ * t)) * u t x := by
    refine (lldec1b_hat_re_im (hint hχd hχc.deriv x) μ).2.trans
      (integral_congr_ae (ae_of_all _ fun t ↦ ?_))
    simp only [hu]; ring
  have hder (t : ℝ) : HasDerivAt χ (deriv χ t) t := (hχ.differentiable one_ne_zero t).hasDerivAt
  have hcos (t : ℝ) : HasDerivAt (fun t ↦ Real.cos (μ * t)) (-Real.sin (μ * t) * μ) t := by
    simpa using ((hasDerivAt_id t).const_mul μ).cos
  have hsin (t : ℝ) : HasDerivAt (fun t ↦ Real.sin (μ * t)) (Real.cos (μ * t) * μ) t := by
    simpa using ((hasDerivAt_id t).const_mul μ).sin
  have hFr : (fun x ↦ ∫ t, deriv (fun t ↦ χ t * Real.cos (μ * t)) t * u t x) =
      fun x ↦ (f x).re + μ * (w x).im := by
    funext x
    have i1 : Integrable fun t ↦ deriv χ t * Real.cos (μ * t) * u t x :=
      hint (by fun_prop) (hχc.deriv.mul_right (f' := fun t ↦ Real.cos (μ * t))) x
    have i2 : Integrable fun t ↦ -(χ t * Real.sin (μ * t)) * u t x :=
      hint (by fun_prop) (hχc.mul_right (f' := fun t ↦ Real.sin (μ * t))).neg x
    rw [hfre, hwim, ← integral_const_mul, ← integral_add i1 (i2.const_mul μ)]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    change deriv (fun t ↦ χ t * Real.cos (μ * t)) t * u t x = _
    rw [((hder t).fun_mul (hcos t)).deriv]
    ring
  have hFi : (fun x ↦ ∫ t, deriv (fun t ↦ -(χ t * Real.sin (μ * t))) t * u t x) =
      fun x ↦ (f x).im - μ * (w x).re := by
    funext x
    have i1 : Integrable fun t ↦ -(deriv χ t * Real.sin (μ * t)) * u t x :=
      hint (by fun_prop) (hχc.deriv.mul_right (f' := fun t ↦ Real.sin (μ * t))).neg x
    have i2 : Integrable fun t ↦ χ t * Real.cos (μ * t) * u t x :=
      hint (by fun_prop) (hχc.mul_right (f' := fun t ↦ Real.cos (μ * t))) x
    rw [hfim, hwre, ← integral_const_mul, ← integral_sub i1 (i2.const_mul μ)]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    change deriv (fun t ↦ -(χ t * Real.sin (μ * t))) t * u t x = _
    rw [((hder t).fun_mul (hsin t)).fun_neg.deriv]
    ring
  replace her := hFr ▸ her
  replace hei := hFi ▸ hei
  have hwr' : wr.toH1Function.toFun =ᵐ[volume.restrict (openCube z r)] fun x ↦ (w x).re := by
    simpa only [hwre] using hwr
  have hwi' : wi.toH1Function.toFun =ᵐ[volume.restrict (openCube z r)] fun x ↦ (w x).im := by
    simpa only [hwim] using hwi
  refine ⟨wr, wi, hwr', hwi', her, hei, ?_⟩
  -- the energy identity
  have hbdd {h : ℝ → ℝ} (hh : Continuous h) (hhc : HasCompactSupport h) :
      MemLp (lldec1b_wHat hd hγ ν m ω (openCube z r) ρ g h μ) ∞
        (volume.restrict (openCube z r)) :=
    memLp_top_of_bound ((lldec1b_measurable_wHat hd hγ ν m ω hQ hρ.measurable hg
      hh.measurable).comp measurable_prodMk_left).aestronglyMeasurable _
      (ae_of_all _ fun x ↦ lldec1b_norm_wHat_le hd hγ ν m ω hρi hC
        (hh.integrable_of_hasCompactSupport hhc) μ x)
  have hmw : MemLp w 2 (volume.restrict (openCube z r)) :=
    (hbdd hχ.continuous hχc).mono_exponent le_top
  have hmf : MemLp f 2 (volume.restrict (openCube z r)) :=
    (hbdd hχd hχc.deriv).mono_exponent le_top
  have i1 : Integrable (fun x ↦ ((f x).re + μ * (w x).im) * (w x).re)
      (volume.restrict (openCube z r)) :=
    (hmf.re.add (hmw.im.const_mul μ)).integrable_mul hmw.re
  have i2 : Integrable (fun x ↦ ((f x).im - μ * (w x).re) * (w x).im)
      (volume.restrict (openCube z r)) :=
    (hmf.im.sub (hmw.re.const_mul μ)).integrable_mul hmw.im
  have e1 : ∫ x in openCube z r, ((f x).re + μ * (w x).im) * wr.toH1Function.toFun x =
      ∫ x in openCube z r, ((f x).re + μ * (w x).im) * (w x).re :=
    integral_congr_ae (hwr'.mono fun x hx ↦ by simp only [hx])
  have e2 : ∫ x in openCube z r, ((f x).im - μ * (w x).re) * wi.toH1Function.toFun x =
      ∫ x in openCube z r, ((f x).im - μ * (w x).re) * (w x).im :=
    integral_congr_ae (hwi'.mono fun x hx ↦ by simp only [hx])
  rw [mul_add, lldec1a_energy_identity m M her, lldec1a_energy_identity m M hei, e1, e2,
    ← integral_add i1 i2]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)

end LagrangianIntermittency.Decay
