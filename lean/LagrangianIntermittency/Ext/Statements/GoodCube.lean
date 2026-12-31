module

public import LagrangianIntermittency.Exit.GoodCube.Exit
import LagrangianIntermittency.Process.Markov.Restart
import LagrangianIntermittency.Process.Markov.Killed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import SpontaneousStochasticity.Gridholder.ABK
import SpontaneousStochasticity.Goodexit.GoodCubeTorsion
import SpontaneousStochasticity.Resolvent.Killed.Representative
import SpontaneousStochasticity.Viscous.Stopped.RestartIntegral

/-!
# Exit from a good cube with the printed bound (Lemma 10.3)

`l.diff.cube` (`sections/07-diffusion.tex:88-103`), with the bound `1 - 1/(48 d)` of (e.diff.cube).
`Exit.ljgood_exit_from_good_cube` gives the two mean bounds `τ_l/(36 d) ≤ 𝔼^x[T]` on `z + □̄_{l-1}` and
`𝔼^x[T] ≤ τ_l/4` on `z + □_l`. Here the Markov property at a time `s`, integrated over `s`, gives
`𝔼^x[T²] ≤ 2 (sup_U 𝔼[T]) 𝔼^x[T]` (`exitTime_sq_le_of_mean_le`), and `e^{-r} ≤ 1 - r + r²/2` gives the bound.
-/

public section

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open Algsuperdiff.Process.ContinuousPath (discountedStoppingWeight)
open Homogenization MeasureTheory MarkovProcess AnomalousScaling SpontaneousStochasticity Set
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Statements

variable {d : ℕ}

/-- `∫_0^∞ 1_{s<T} ds = T`. -/
private theorem lintegral_alive {T : ℝ≥0∞} (hT : T ≠ ⊤) :
    ∫⁻ s in Ioi (0 : ℝ), {s : ℝ | ENNReal.ofReal s < T}.indicator (fun _ ↦ (1 : ℝ≥0∞)) s = T := by
  have hS : MeasurableSet {s : ℝ | ENNReal.ofReal s < T} :=
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  have hI : Ioi (0 : ℝ) ∩ {s : ℝ | ENNReal.ofReal s < T} = Ioo 0 T.toReal := by
    ext s
    exact and_congr_right fun hs ↦ ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt hs) hT
  rw [setLIntegral_indicator hS, setLIntegral_const, one_mul, inter_comm, hI, Real.volume_Ioo,
    sub_zero, ENNReal.ofReal_toReal hT]

/-- `∫_0^∞ (T - s) 1_{s<T} ds = T²/2`. -/
private theorem lintegral_remaining {T : ℝ≥0∞} (hT : T ≠ ⊤) :
    ∫⁻ s in Ioi (0 : ℝ), {s : ℝ | ENNReal.ofReal s < T}.indicator (fun s ↦ T - ENNReal.ofReal s) s =
      ENNReal.ofReal (T.toReal ^ 2 / 2) := by
  have hS : MeasurableSet {s : ℝ | ENNReal.ofReal s < T} :=
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  have hI : {s : ℝ | ENNReal.ofReal s < T} ∩ Ioi (0 : ℝ) = Ioo 0 T.toReal := by
    ext s
    exact and_comm.trans (and_congr_right fun hs ↦ ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt hs) hT)
  have hr : 0 ≤ T.toReal := ENNReal.toReal_nonneg
  have he : ∀ s ∈ Ioo 0 T.toReal, T - ENNReal.ofReal s = ENNReal.ofReal (T.toReal - s) := fun s hs ↦ by
    rw [ENNReal.ofReal_sub _ hs.1.le, ENNReal.ofReal_toReal hT]
  have hint : IntegrableOn (fun s ↦ T.toReal - s) (Ioo 0 T.toReal) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  rw [setLIntegral_indicator hS, hI, setLIntegral_congr_fun measurableSet_Ioo he,
    ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun s hs ↦ sub_nonneg.2 hs.2.le)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr]
  congr 1
  rw [intervalIntegral.integral_sub (by simp) (by simp), intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  ring

/-- Khasminskii's bound for the second moment of the exit time (`sections/07-diffusion.tex:99-100`): if
`𝔼^y_ω[T(U)] ≤ C` for every `y ∈ U`, then `𝔼^x_ω[T(U)²/2] ≤ C 𝔼^x_ω[T(U)]` for `x ∈ U`. -/
theorem exitTime_sq_le_of_mean_le (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (ω : ℤ → ShellField d) {U : Set (Vec d)} (hU : IsOpen U)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hmean : ∀ y ∈ U, ∫⁻ p, ContinuousPath.exitTime U p
      ∂(cutoffDiffusion hd hγ ν m ω y).toMeasure ≤ C) {x : Vec d} (hx : x ∈ U) :
    ∫⁻ p, ENNReal.ofReal ((ContinuousPath.exitTime U p).toReal ^ 2 / 2)
        ∂(cutoffDiffusion hd hγ ν m ω x).toMeasure ≤
      C * ∫⁻ p, ContinuousPath.exitTime U p ∂(cutoffDiffusion hd hγ ν m ω x).toMeasure := by
  set μ := (cutoffDiffusion hd hγ ν m ω x).toMeasure
  have hT := ContinuousPath.measurable_exitTime U hU
  have hfin : ∀ᵐ p ∂μ, ContinuousPath.exitTime U p ≠ ⊤ :=
    (ae_lt_top hT ((hmean x hx).trans_lt hC.lt_top).ne).mono fun _ h ↦ h.ne
  have hA : MeasurableSet {q : ContinuousPath (Vec d) × ℝ |
      ENNReal.ofReal q.2 < ContinuousPath.exitTime U q.1} :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hT.comp measurable_fst)
  have h1 : Measurable fun q : ContinuousPath (Vec d) × ℝ ↦
      {s : ℝ | ENNReal.ofReal s < ContinuousPath.exitTime U q.1}.indicator
        (fun s ↦ ContinuousPath.exitTime U q.1 - ENNReal.ofReal s) q.2 :=
    Measurable.indicator (f := fun q : ContinuousPath (Vec d) × ℝ ↦
      ContinuousPath.exitTime U q.1 - ENNReal.ofReal q.2)
      ((hT.comp measurable_fst).sub (ENNReal.measurable_ofReal.comp measurable_snd)) hA
  have h2 : Measurable fun q : ContinuousPath (Vec d) × ℝ ↦
      {s : ℝ | ENNReal.ofReal s < ContinuousPath.exitTime U q.1}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) q.2 :=
    Measurable.indicator (f := fun _ : ContinuousPath (Vec d) × ℝ ↦ (1 : ℝ≥0∞)) measurable_const hA
  -- the Markov property at the time `s`
  have hs (s : ℝ) : ∫⁻ p, {s : ℝ | ENNReal.ofReal s < ContinuousPath.exitTime U p}.indicator
        (fun s ↦ ContinuousPath.exitTime U p - ENNReal.ofReal s) s ∂μ ≤
      C * ∫⁻ p, {s : ℝ | ENNReal.ofReal s < ContinuousPath.exitTime U p}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) s ∂μ := by
    have hr := Process.llmarkov_restart hd hγ ν m ω hU x s.toNNReal
      (G := fun _ ↦ 1) measurable_const hT
    simp only [one_mul] at hr
    have hl : ∀ p : ContinuousPath (Vec d),
        {s : ℝ | ENNReal.ofReal s < ContinuousPath.exitTime U p}.indicator
          (fun s ↦ ContinuousPath.exitTime U p - ENNReal.ofReal s) s =
        {p | (s.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U p}.indicator
          (fun p ↦ ContinuousPath.exitTime U (ContinuousPath.shift s.toNNReal p)) p := fun p ↦ by
      by_cases h : ENNReal.ofReal s < ContinuousPath.exitTime U p
      · have h' : p ∈ {p | (s.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U p} := h
        rw [indicator_of_mem (show s ∈ {s : ℝ | ENNReal.ofReal s < ContinuousPath.exitTime U p} from h),
          indicator_of_mem h', ← ContinuousPath.exitTime_shift_add U p _ h]
        exact ENNReal.add_sub_cancel_right ENNReal.coe_ne_top
      · have h' : p ∉ {p | (s.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U p} := h
        rw [indicator_of_notMem
          (show s ∉ {s : ℝ | ENNReal.ofReal s < ContinuousPath.exitTime U p} from h), indicator_of_notMem h']
    rw [lintegral_congr hl, hr, ← lintegral_const_mul' _ _ hC]
    refine lintegral_mono fun p ↦ ?_
    by_cases h : ENNReal.ofReal s < ContinuousPath.exitTime U p
    · have h' : p ∈ {p | (s.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U p} := h
      rw [indicator_of_mem (show s ∈ {s : ℝ | ENNReal.ofReal s < ContinuousPath.exitTime U p} from h),
        indicator_of_mem h', mul_one]
      exact hmean _ (ContinuousPath.mem_of_lt_exitTime U p _ h)
    · have h' : p ∉ {p | (s.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime U p} := h
      rw [indicator_of_notMem h']
      exact zero_le
  calc ∫⁻ p, ENNReal.ofReal ((ContinuousPath.exitTime U p).toReal ^ 2 / 2) ∂μ
      = ∫⁻ p, (∫⁻ s in Ioi (0 : ℝ), {s : ℝ | ENNReal.ofReal s < ContinuousPath.exitTime U p}.indicator
          (fun s ↦ ContinuousPath.exitTime U p - ENNReal.ofReal s) s) ∂μ :=
        lintegral_congr_ae (hfin.mono fun p hp ↦ (lintegral_remaining hp).symm)
    _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ p, {s : ℝ | ENNReal.ofReal s < ContinuousPath.exitTime U p}.indicator
          (fun s ↦ ContinuousPath.exitTime U p - ENNReal.ofReal s) s ∂μ :=
        lintegral_lintegral_swap h1.aemeasurable
    _ ≤ ∫⁻ s in Ioi (0 : ℝ), C * (∫⁻ p, {s : ℝ | ENNReal.ofReal s < ContinuousPath.exitTime U p}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) s ∂μ) := lintegral_mono hs
    _ = C * ∫⁻ p, (∫⁻ s in Ioi (0 : ℝ), {s : ℝ | ENNReal.ofReal s < ContinuousPath.exitTime U p}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) s) ∂μ := by
        rw [lintegral_const_mul' _ _ hC]
        exact congrArg (C * ·) (lintegral_lintegral_swap h2.aemeasurable).symm
    _ = C * ∫⁻ p, ContinuousPath.exitTime U p ∂μ := by
        rw [lintegral_congr_ae (hfin.mono fun p hp ↦ lintegral_alive hp)]

/-- `e^{-r} ≤ 1 - r + r²/2` for `r ≥ 0`. -/
private theorem exp_neg_add_le {r : ℝ} (hr : 0 ≤ r) : Real.exp (-r) + r ≤ 1 + r ^ 2 / 2 := by
  have h : ∀ x ∈ Icc 0 r, 1 - x ≤ Real.exp (-x) := fun x _ ↦ by linarith [Real.add_one_le_exp (-x)]
  have hi := intervalIntegral.integral_mono_on (μ := volume) (f := fun x : ℝ ↦ 1 - x)
    (g := fun x ↦ Real.exp (-x)) hr (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) h
  rw [intervalIntegral.integral_sub (by simp) (by simp), intervalIntegral.integral_const, integral_id,
    intervalIntegral.integral_comp_neg (fun x ↦ Real.exp x), integral_exp] at hi
  simp only [smul_eq_mul, neg_zero, Real.exp_zero] at hi
  linarith

/-- The Laplace transform of the exit time from its mean: if `𝔼^y_ω[T(U)] ≤ τ/4` on `U` and
`𝔼^x_ω[T(U)] ≥ τ/(36 d)`, then `𝔼^x_ω[e^{-T(U)/τ}] ≤ 1 - 1/(48 d)`. -/
private theorem laplace_le_of_mean (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (ω : ℤ → ShellField d) {U : Set (Vec d)} (hU : IsOpen U)
    {τ : ℝ} (hτ : 0 < τ)
    (hmean : ∀ y ∈ U, ∫⁻ p, ContinuousPath.exitTime U p
      ∂(cutoffDiffusion hd hγ ν m ω y).toMeasure ≤ ENNReal.ofReal (τ / 4)) {x : Vec d} (hx : x ∈ U)
    (hlow : ENNReal.ofReal (τ / (36 * d)) ≤
      ∫⁻ p, ContinuousPath.exitTime U p ∂(cutoffDiffusion hd hγ ν m ω x).toMeasure) :
    ∫⁻ p, discountedStoppingWeight τ⁻¹ (ContinuousPath.exitTime U) p
        ∂(cutoffDiffusion hd hγ ν m ω x).toMeasure ≤ ENNReal.ofReal (1 - 1 / (48 * d)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set μ := (cutoffDiffusion hd hγ ν m ω x).toMeasure
  have : IsProbabilityMeasure μ := (cutoffDiffusion hd hγ ν m ω x).2
  have hT := ContinuousPath.measurable_exitTime U hU
  have hsq := exitTime_sq_le_of_mean_le hd hγ ν m ω hU ENNReal.ofReal_ne_top hmean hx
  set E := ∫⁻ p, ContinuousPath.exitTime U p ∂μ with hE
  have hEtop : E ≠ ⊤ := ((hmean x hx).trans_lt ENNReal.ofReal_lt_top).ne
  have hfin : ∀ᵐ p ∂μ, ContinuousPath.exitTime U p < ⊤ := ae_lt_top hT hEtop
  set W := ∫⁻ p, discountedStoppingWeight τ⁻¹ (ContinuousPath.exitTime U) p ∂μ
  have hτi : 0 ≤ τ⁻¹ := (inv_pos.2 hτ).le
  -- the integrated Taylor bound
  have hkey : W + ENNReal.ofReal τ⁻¹ * E ≤
      1 + ENNReal.ofReal (τ⁻¹ ^ 2) * (ENNReal.ofReal (τ / 4) * E) := by
    calc W + ENNReal.ofReal τ⁻¹ * E
        = ∫⁻ p, (discountedStoppingWeight τ⁻¹ (ContinuousPath.exitTime U) p +
            ENNReal.ofReal τ⁻¹ * ContinuousPath.exitTime U p) ∂μ := by
          rw [lintegral_add_right _ (hT.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ p, (1 + ENNReal.ofReal (τ⁻¹ ^ 2) *
            ENNReal.ofReal ((ContinuousPath.exitTime U p).toReal ^ 2 / 2)) ∂μ := by
          refine lintegral_mono_ae (hfin.mono fun p hp ↦ ?_)
          have hw : discountedStoppingWeight τ⁻¹ (ContinuousPath.exitTime U) p =
              ENNReal.ofReal (Real.exp (-τ⁻¹ * (ContinuousPath.exitTime U p).toReal)) :=
            indicator_of_mem (s := {p | ContinuousPath.exitTime U p < ⊤}) hp _
          have hr : 0 ≤ τ⁻¹ * (ContinuousPath.exitTime U p).toReal :=
            mul_nonneg hτi ENNReal.toReal_nonneg
          rw [hw]
          conv_lhs => rw [← ENNReal.ofReal_toReal hp.ne]
          rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul hτi,
            ← ENNReal.ofReal_add (Real.exp_pos _).le hr, ← ENNReal.ofReal_mul (sq_nonneg _),
            ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [neg_mul]
          refine (exp_neg_add_le hr).trans_eq (by ring)
      _ = 1 + ENNReal.ofReal (τ⁻¹ ^ 2) *
            ∫⁻ p, ENNReal.ofReal ((ContinuousPath.exitTime U p).toReal ^ 2 / 2) ∂μ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := by gcongr
  -- pass to real numbers
  have hWtop : W ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (le_self_add.trans hkey)
  have hreal := ENNReal.toReal_mono (by finiteness) hkey
  rw [ENNReal.toReal_add hWtop (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)] at hreal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_one, ENNReal.toReal_ofReal hτi,
    ENNReal.toReal_ofReal (sq_nonneg τ⁻¹), ENNReal.toReal_ofReal (by positivity : 0 ≤ τ / 4)] at hreal
  have hl := ENNReal.toReal_mono hEtop hlow
  rw [ENNReal.toReal_ofReal (by positivity)] at hl
  have h1 : τ⁻¹ ^ 2 * (τ / 4 * E.toReal) = τ⁻¹ * E.toReal / 4 := by field_simp
  have h2 : 1 / (36 * d) ≤ τ⁻¹ * E.toReal := by
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hl hτi)
    field_simp
  have h3 : (1 : ℝ) / (48 * d) = 3 / 4 * (1 / (36 * d)) := by ring
  refine (ENNReal.le_ofReal_iff_toReal_le hWtop ?_).2 ?_
  · rw [sub_nonneg, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    linarith
  · rw [h1] at hreal
    linarith

/-- **Lemma 10.3 of *Lagrangian intermittency*** (`l.diff.cube`, `sections/07-diffusion.tex:88-93`) with the printed
bound. For all constants `Creg, CA` of the event `Q` of ABK26 (5.17) there are `ε₀ ∈ (0, 1/4]` and `γ₁` depending only
on `d, c*, Creg, CA` such that, if `γ ≤ γ₁`, `ω ∈ Ω_♮` lies in `Q(z + □_l, ε₀)` and `l ≤ m`, then for every
`x ∈ z + □̄_{l-1}`: `𝔼^x_ω[exp(-T(z + □_l)/τ_l)] ≤ 1 - 1/(48 d)` (e.diff.cube). The weight
`discountedStoppingWeight λ T` is `e^{-λT}`, with the value `0` where `T = ∞`. -/
theorem exit_from_good_cube_explicit (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar)
    (Creg CA : ℝ) (hCreg : 0 < Creg) (hCA : 0 < CA) :
    ∃ ε₀ γ₁ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 4 ∧ 0 < γ₁ ∧ γ₁ ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₁ →
    ∀ M : ABKModel d, M.gamma = γ → Disorder.cstar M = cstar →
    ∀ ω : Cutoff.CutoffSample d, ω.1 ∈ OmegaReg d γ →
    ∀ (m l : ℤ), l ≤ m → ∀ z : Vec d, ω ∈ qEvent M Creg CA l z ε₀ →
      ∀ x ∈ closure (cube z (l - 1)),
        ∫⁻ p, discountedStoppingWeight (diffusiveTime M l)⁻¹
            (ContinuousPath.exitTime (cube z l)) p
            ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω.1 x).toMeasure ≤
          ENNReal.ofReal (1 - 1 / (48 * d)) := by
  obtain ⟨q, -, h⟩ := Exit.ljgood_exit_from_good_cube d hd
  obtain ⟨ε₀, γ₁, hε, hε', hγ₁, hγ₁', H⟩ := h cstar hcstar Creg CA hCreg hCA
  refine ⟨ε₀, γ₁, hε, hε', hγ₁, hγ₁', fun γ hγ hγγ M hMγ hcs ω hω m l hlm z hQ x hx ↦ ?_⟩
  obtain ⟨hlow, hup, -⟩ := H γ hγ hγγ M hMγ hcs ω hω m l hlm z hQ
  have hτ : 0 < diffusiveTime M l := div_pos (zpow_pos (by norm_num) _)
    (Algsuperdiff.Section3.Provider.Orlicz.sigmaBar_pos M l)
  have hcube : cube z l = openCube z ((3 : ℝ) ^ l) :=
    SpontaneousStochasticity.Gridholder.gridholder_cubeSetAt_eq_openCube z l
  have hcube' : cube z (l - 1) = openCube z ((3 : ℝ) ^ (l - 1)) :=
    SpontaneousStochasticity.Gridholder.gridholder_cubeSetAt_eq_openCube z (l - 1)
  have hsub : closure (cube z (l - 1)) ⊆ cube z l := by
    rw [hcube, hcube']
    exact SpontaneousStochasticity.Goodexit.exit_closed_middle_subset z l
  exact laplace_le_of_mean hd hγ _ m ω.1
    (hcube ▸ (Resolvent.killed_openCube_domain z _).isOpen) hτ hup (hsub hx) (hlow x hx)

end LagrangianIntermittency.Statements
