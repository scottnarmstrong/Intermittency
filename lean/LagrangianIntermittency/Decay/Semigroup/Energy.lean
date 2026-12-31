module

public import LagrangianIntermittency.Decay.Semigroup.Weak
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import SpontaneousStochasticity.Viscous.Exist.Representative
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Energy identities for the killed semigroup (Proposition 4.8, Step 1)

`sections/12-decay.tex:16`. Since `a_m − ν I` is antisymmetric, `ν‖∇u(t)‖² = −∫ u ∂_t u =
−½ ∂_t‖u(t)‖²`. So `‖u(t)‖` is nonincreasing, `ν ∫_0^∞ ‖∇u(t)‖² dt = ½‖g_ρ‖²`, and
`t ↦ u(t) ∈ H¹₀(U)` is Lipschitz. The norms here are not normalized by `|U|`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity DivergenceFormProcess.Form
open scoped ENNReal NNReal Topology

namespace LagrangianIntermittency.Decay

open LagrangianIntermittency.Process

variable {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m : ℤ) (M : ABKModel d)
  {ω : ℤ → ShellField d} (z : Vec d) {r : ℝ} {ρ : ℝ → ℝ} {g : Vec d → ℝ} {C : ℝ}

/-- `ξ · a_m ξ = ν|ξ|²`. -/
private theorem lldec1a_quad (x ξ : Vec d) :
    vecDot (matVecMul (coeffField M.nu m ω x) ξ) ξ = M.nu * vecNormSq ξ := by
  rw [vecDot_comm, ← vecDot_matVecMul_symmPart, FirstOrder.osa_symmPart_coeffField,
    smul_matVecMul, vecDot_smul_right]
  congr 1
  rw [vecNormSq]
  congr 1
  funext i
  simp [matVecMul, Matrix.one_apply]

/-- **Energy identity**: `ν‖∇w‖² = ∫ F w` for a solution `w ∈ H¹₀(U)` of `−∇·a_m∇w = F`. -/
theorem lldec1a_energy_identity {U : Set (Vec d)} {F : Vec d → ℝ} {w : H10Function U}
    (hw : IsScalarForcedWeakSolution (coeffField M.nu m ω).toFun U F w.toH1Function) :
    M.nu * ∫ x in U, vecNormSq (w.toH1Function.grad x) =
      ∫ x in U, F x * w.toH1Function.toFun x := by
  rw [← hw.2 w, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x ↦ (lldec1a_quad m M x _).symm)


/-- `d/dt ‖u(t)‖² = −2 ∫_U (−∂_t u) u`. -/
theorem lldec1a_hasDerivAt_sq (ν : {v : ℝ // 0 < v}) {U : Set (Vec d)} (hU : IsOpen U)
    (hUfin : volume U ≠ ⊤) (hρ : ContDiff ℝ 1 ρ) (hρc : HasCompactSupport ρ) (hg : Measurable g)
    (hC : ∀ y, ‖g y‖ ≤ C) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ x in U, lldec1a_avg hd hγ ν m ω U ρ g s x ^ 2)
      (-(2 * ∫ x in U, lldec1a_avg hd hγ ν m ω U (deriv ρ) g t x *
        lldec1a_avg hd hγ ν m ω U ρ g t x)) t := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUfin
  have hdc : Continuous (deriv ρ) := hρ.continuous_deriv le_rfl
  have hdi : Integrable (deriv ρ) := hdc.integrable_of_hasCompactSupport hρc.deriv
  have hi : Integrable ρ := hρ.continuous.integrable_of_hasCompactSupport hρc
  have hum {η : ℝ → ℝ} (hη : Measurable η) (s : ℝ) :
      Measurable fun x ↦ lldec1a_avg hd hγ ν m ω U η g s x :=
    (lldec1a_measurable_avg hd hγ ν m ω hη hU hg).comp measurable_prodMk_left
  have hb {η : ℝ → ℝ} (hη : Integrable η) (s : ℝ) (x : Vec d) :=
    lldec1a_norm_avg_le hd hγ ν m ω (U := U) hη hC s x
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict U)
    (F := fun s x ↦ lldec1a_avg hd hγ ν m ω U ρ g s x ^ 2)
    (F' := fun s x ↦ -(2 * (lldec1a_avg hd hγ ν m ω U (deriv ρ) g s x *
      lldec1a_avg hd hγ ν m ω U ρ g s x))) (x₀ := t) (s := Set.univ)
    (bound := fun _ ↦ 2 * ((C * ∫ r, ‖deriv ρ r‖) * (C * ∫ r, ‖ρ r‖))) univ_mem
    (Eventually.of_forall fun s ↦ ((hum hρ.continuous.measurable s).pow_const 2
      ).aestronglyMeasurable)
    (Integrable.of_bound ((hum hρ.continuous.measurable t).pow_const 2).aestronglyMeasurable
      ((C * ∫ r, ‖ρ r‖) ^ 2) (ae_of_all _ fun x ↦ by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb hi t x) 2))
    (((hum hdc.measurable t).mul (hum hρ.continuous.measurable t)).const_mul 2
      ).neg.aestronglyMeasurable
    (ae_of_all _ fun x s _ ↦ by
      rw [norm_neg, norm_mul, norm_mul, Real.norm_two]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hb hdi s x) (hb hi s x) (norm_nonneg _)
        ((norm_nonneg _).trans (hb hdi s x))) zero_le_two)
    (integrable_const _)
    (ae_of_all _ fun x s _ ↦ by
      refine ((lldec1a_hasDerivAt_avg hd hγ ν m ω hρ hρc hU hg hC s x).pow 2).congr_deriv ?_
      push_cast
      ring)).2
  refine h.congr_deriv ?_
  rw [integral_neg, integral_const_mul]

/-- `u(t, x) → 0` as `t → ∞` (`|u(t, x)| ≤ sup|g_ρ| P^x[t < T(U)]`). -/
theorem lldec1a_tendsto_avg (ν : {v : ℝ // 0 < v}) (hω : ω ∈ OmegaReg d γ) (hr : 0 < r)
    (hρ : Integrable ρ) (hρ0 : tsupport ρ ⊆ Set.Ioi 0) (hρm : Measurable ρ) (hg : Measurable g)
    (hC : ∀ y, ‖g y‖ ≤ C) {x : Vec d} (hx : x ∈ openCube z r) :
    Tendsto (fun t ↦ lldec1a_avg hd hγ ν m ω (openCube z r) ρ g t x) atTop (𝓝 0) := by
  have hQ : IsOpen (openCube z r) := (Viscous.viscousCube_domain z r).isOpen
  have := (cutoffDiffusion hd hγ ν m ω x).2
  set f : Vec d → ℝ := fun y ↦ lldec1a_avg hd hγ ν m ω (openCube z r) ρ g 0 y with hf
  have hfm : Measurable f :=
    (lldec1a_measurable_avg hd hγ ν m ω hρm hQ hg).comp measurable_prodMk_left
  have hfb (y : Vec d) : ‖f y‖ ≤ C * ∫ r, ‖ρ r‖ := lldec1a_norm_avg_le hd hγ ν m ω hρ hC 0 y
  have hlim : Tendsto (fun t : ℝ ↦ killedIntegral hd hγ ν m ω (openCube z r) t.toNNReal f x)
      atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (μ := (cutoffDiffusion hd hγ ν m ω x).toMeasure) (l := (atTop : Filter ℝ))
      (F := fun (t : ℝ) (w : ContinuousPath (Vec d)) ↦
        {w : ContinuousPath (Vec d) |
          (t.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime (openCube z r) w}.indicator
          (fun w ↦ f (w t.toNNReal)) w)
      (f := fun _ ↦ 0) (fun _ ↦ C * ∫ r, ‖ρ r‖)
      (Eventually.of_forall fun t ↦
        (llmarkov_measurable_killedObs hQ _ hfm).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ae_of_all _ fun w ↦
        (norm_indicator_le_norm_self _ _).trans (hfb _))
      (integrable_const _) ?_
    · simpa only [integral_zero, killedIntegral] using h
    · filter_upwards [ae_lt_top (ContinuousPath.measurable_exitTime _ hQ)
        (lldec1a_mean_exit hd hγ m z ν hω hr hx).ne] with w hw
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (ContinuousPath.exitTime (openCube z r) w).toReal]
        with t ht
      refine (Set.indicator_of_notMem (fun h ↦ ?_) _).symm
      exact absurd ((ENNReal.ofReal_lt_iff_lt_toReal
        (ENNReal.toReal_nonneg.trans ht) hw.ne).1 h) (not_lt.2 ht)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [hf, lldec1a_killed_avg hd hγ ν m ω hρ hρ0 hQ hg hC le_rfl, zero_add,
    Real.coe_toNNReal t ht]

/-- `‖u(t)‖` is nonincreasing on `[0, ∞)` (`L²` contraction). -/
theorem lldec1a_antitoneOn_sq (hω : ω ∈ OmegaReg d γ) (hr : 0 < r) (hρ : Integrable ρ)
    (hρm : Measurable ρ) (hρ0 : tsupport ρ ⊆ Set.Ioi 0) (hg : Measurable g)
    (hC : ∀ y, ‖g y‖ ≤ C) :
    AntitoneOn (fun t ↦ ∫ x in openCube z r,
      lldec1a_avg hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) ρ g t x ^ 2) (Set.Ici 0) := by
  intro s hs t _ hst
  have hQ : IsOpen (openCube z r) := (Viscous.viscousCube_domain z r).isOpen
  have e (x : Vec d) :
      lldec1a_avg hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) ρ g t x =
        killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) (t - s).toNNReal
          (lldec1a_avg hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) ρ g s) x := by
    rw [lldec1a_killed_avg hd hγ _ m ω hρ hρ0 hQ hg hC hs,
      Real.coe_toNNReal _ (sub_nonneg.2 hst), add_sub_cancel]
  simp only [e]
  exact llmarkov_killedIntegral_sq_subinvariance hd hγ m ω M z hr hω _
    ((lldec1a_measurable_avg hd hγ _ m ω hρm hQ hg).comp measurable_prodMk_left)
    (lldec1a_norm_avg_le hd hγ _ m ω hρ hC s)

/-- `‖P_t g − u(t)‖ ≤ ‖g − g_ρ‖` (12:26). -/
theorem lldec1a_sq_killed_sub_le (hω : ω ∈ OmegaReg d γ) (hr : 0 < r) (hρ : Integrable ρ)
    (hρm : Measurable ρ) (hρ0 : tsupport ρ ⊆ Set.Ioi 0) (hg : Measurable g)
    (hC : ∀ y, ‖g y‖ ≤ C) (t : ℝ≥0) :
    ∫ x in openCube z r,
        (killedIntegral hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) t g x -
          lldec1a_avg hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) ρ g t x) ^ 2 ≤
      ∫ x in openCube z r,
        (g x - lldec1a_avg hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) ρ g 0 x) ^ 2 := by
  have hQ : IsOpen (openCube z r) := (Viscous.viscousCube_domain z r).isOpen
  set ν : {v : ℝ // 0 < v} := ⟨M.nu, M.nu_pos⟩
  set f : Vec d → ℝ := fun y ↦ lldec1a_avg hd hγ ν m ω (openCube z r) ρ g 0 y with hf
  have hfm : Measurable f :=
    (lldec1a_measurable_avg hd hγ ν m ω hρm hQ hg).comp measurable_prodMk_left
  have hfb (y : Vec d) : ‖f y‖ ≤ C * ∫ r, ‖ρ r‖ := lldec1a_norm_avg_le hd hγ ν m ω hρ hC 0 y
  have e (x : Vec d) : killedIntegral hd hγ ν m ω (openCube z r) t g x -
      lldec1a_avg hd hγ ν m ω (openCube z r) ρ g t x =
        killedIntegral hd hγ ν m ω (openCube z r) t (fun y ↦ g y - f y) x := by
    have := (cutoffDiffusion hd hγ ν m ω x).2
    have hint {h : Vec d → ℝ} (hh : Measurable h) {D : ℝ} (hD : ∀ y, ‖h y‖ ≤ D) :
        Integrable (fun w : ContinuousPath (Vec d) ↦ {w : ContinuousPath (Vec d) |
          (t : ℝ≥0∞) < ContinuousPath.exitTime (openCube z r) w}.indicator (fun w ↦ h (w t)) w)
          (cutoffDiffusion hd hγ ν m ω x).toMeasure :=
      Integrable.of_bound (llmarkov_measurable_killedObs hQ t hh).aestronglyMeasurable D
        (ae_of_all _ fun w ↦ (norm_indicator_le_norm_self _ _).trans (hD _))
    have hs := lldec1a_killed_avg hd hγ ν m ω hρ hρ0 hQ hg hC (le_refl (0 : ℝ)) t x
    rw [zero_add] at hs
    have hs' : killedIntegral hd hγ ν m ω (openCube z r) t f x =
        lldec1a_avg hd hγ ν m ω (openCube z r) ρ g t x := hs
    rw [← hs']
    unfold killedIntegral
    rw [← integral_sub (hint hg hC) (hint hfm hfb)]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    exact (congrFun (Set.indicator_sub' _ (fun w ↦ g (w t)) (fun w ↦ f (w t))) w).symm
  simp only [e]
  exact llmarkov_killedIntegral_sq_subinvariance hd hγ m ω M z hr hω t (hg.sub hfm)
    (fun y ↦ (norm_sub_le _ _).trans (add_le_add (hC y) (hfb y)))

/-- **Total dissipation**: with `D(t) = ∫_U (−∂_t u) u`, which is `ν‖∇u(t)‖²` by
`lldec1a_energy_identity`, `∫_0^∞ D = ½‖g_ρ‖²`. -/
theorem lldec1a_integral_dissipation (hω : ω ∈ OmegaReg d γ) (hr : 0 < r) (hρ : ContDiff ℝ 1 ρ)
    (hρc : HasCompactSupport ρ) (hρ0 : tsupport ρ ⊆ Set.Ioi 0) (hg : Measurable g)
    (hC : ∀ y, ‖g y‖ ≤ C) :
    let u := fun η t x ↦ lldec1a_avg hd hγ ⟨M.nu, M.nu_pos⟩ m ω (openCube z r) η g t x
    let D := fun t ↦ ∫ x in openCube z r, u (deriv ρ) t x * u ρ t x
    (∀ t, 0 ≤ t → 0 ≤ D t) ∧ IntegrableOn D (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), D t = (∫ x in openCube z r, u ρ 0 x ^ 2) / 2 := by
  intro u D
  have hQd := Viscous.viscousCube_domain z r
  have hQ : IsOpen (openCube z r) := hQd.isOpen
  have : IsFiniteMeasure (volume.restrict (openCube z r)) := hQd.isFiniteMeasure_restrict_volume
  have hfin : volume (openCube z r) ≠ ⊤ := hQd.isBoundedDomain.isBounded.measure_lt_top.ne
  have hi : Integrable ρ := hρ.continuous.integrable_of_hasCompactSupport hρc
  have hD0 : ∀ t, 0 ≤ t → 0 ≤ D t := by
    intro t ht
    obtain ⟨w, hw, hweak⟩ := lldec1a_weak hd hγ m M z hω hr hρ hρc hρ0 hg hC ht
    have h := lldec1a_energy_identity m M hweak
    have e : D t = ∫ x in openCube z r, u (deriv ρ) t x * w.toH1Function.toFun x := by
      refine integral_congr_ae ?_
      filter_upwards [hw] with x hx
      rw [hx]
    rw [e, ← h]
    exact mul_nonneg M.nu_pos.le (integral_nonneg fun x ↦ vecNormSq_nonneg _)
  have hder (t : ℝ) : HasDerivAt (fun s ↦ -(∫ x in openCube z r, u ρ s x ^ 2) / 2) (D t) t := by
    refine ((lldec1a_hasDerivAt_sq hd hγ m ⟨M.nu, M.nu_pos⟩ hQ hfin hρ hρc hg hC t).neg.div_const
      2).congr_deriv ?_
    rw [neg_neg, mul_div_cancel_left₀ _ two_ne_zero]
  have hlim : Tendsto (fun s ↦ -(∫ x in openCube z r, u ρ s x ^ 2) / 2) atTop (𝓝 0) := by
    have h : Tendsto (fun s ↦ ∫ x in openCube z r, u ρ s x ^ 2) atTop
        (𝓝 (∫ _ in openCube z r, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (C * ∫ r, ‖ρ r‖) ^ 2)
        (Eventually.of_forall fun s ↦ (((lldec1a_measurable_avg hd hγ _ m ω
          hρ.continuous.measurable hQ hg).comp measurable_prodMk_left).pow_const 2
          ).aestronglyMeasurable)
        (Eventually.of_forall fun s ↦ ae_of_all _ fun x ↦ ?_) (integrable_const _) ?_
      · rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (lldec1a_norm_avg_le hd hγ _ m ω hi hC s x) 2
      · filter_upwards [ae_restrict_mem hQ.measurableSet] with x hx
        have := (lldec1a_tendsto_avg hd hγ m z ⟨M.nu, M.nu_pos⟩ hω hr hi hρ0
          hρ.continuous.measurable hg hC hx).pow 2
        rwa [zero_pow two_ne_zero] at this
    rw [integral_zero] at h
    simpa only [neg_zero, zero_div] using h.neg.div_const 2
  have hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ D t := fun t ht ↦ hD0 t (le_of_lt ht)
  refine ⟨hD0, integrableOn_Ioi_deriv_of_nonneg' (fun t _ ↦ hder t) hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ ↦ hder t) hpos hlim]
  ring


end LagrangianIntermittency.Decay
