module

public import AnomalousScaling.Weighted.BaseEvent.Locality
public import AnomalousScaling.Weighted.BaseEvent.MinScale
public import AnomalousScaling.Weighted.Defs.ShellSums
public import AnomalousScaling.Frozen.Defs.PointRangeDependence
public import Mathlib.Probability.ConditionalExpectation
import AnomalousScaling.Weighted.Sigma.Independence
import AnomalousScaling.Weighted.Shells.Measurability
import AnomalousScaling.Weighted.Shells.Tails

/-!
# The local minimal scale of a window and the conditional moment

AZ `sections/08-weighted.tex:353-354, 377-378` (proof of Lemma `l.wt.base`, Steps 1 and 5):
`Z^loc_w` is the local minimal scale read in the coordinates of the window and is
`ℐ_w`-measurable; `𝗁_w`, the least `𝗁 ≥ 0` with `3^{(1-γ)𝗁} ≥ 4x_w/t_b`, is `𝒰_w`-measurable and
at most `C + C log(1 + x_w/θ_1)`. Hence the moment `2p` of `M = C₀ exp(C₀(𝗁_w + Z^loc_w))`,
conditioned on `𝒰_w`, is at most `C^p (1 + x_w/θ_1)^{Cp}`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

open Classical in
/-- The shells in the coordinates of the window, `ω^{R,x}`, as a point of ABK26's sample space.
The other branch is taken on a null set only. -/
@[expose] noncomputable def windowSample (M : ABKModel d) (w : Window d)
    (ω : ℤ → ShellField d) : Cutoff.CutoffSample d :=
  if h : Cutoff.LowerTailGood (envPull (w.rot : Mat d) w.centre ω) then ⟨_, h⟩
  else Classical.choice (nonempty_of_isProbabilityMeasure (Cutoff.cutoffSampleLaw M).toMeasure)

theorem measurable_windowSample (M : ABKModel d) (w : Window d) :
    Measurable (windowSample M w) := by
  classical
  have hf : Measurable fun ω : {ω | Cutoff.LowerTailGood (envPull (w.rot : Mat d) w.centre ω)} ↦
      (⟨envPull (w.rot : Mat d) w.centre ω.1, ω.2⟩ : Cutoff.CutoffSample d) :=
    Measurable.subtype_mk ((measurable_envPull _ _).comp measurable_subtype_coe)
  exact hf.dite measurable_const (measurable_envPull _ _ (Cutoff.measurableSet_lowerTailGoodSet d))

theorem windowSample_ae (M : ABKModel d) (w : Window d) :
    ∀ᵐ ω ∂M.P.toMeasure, (windowSample M w ω).1 = envPull (w.rot : Mat d) w.centre ω := by
  filter_upwards [Cutoff.ae_lowerTailGood M] with ω hω
  rw [windowSample, dite_eq_left ((lowerTailGood_envPull_iff w.rot.2 w.centre ω).2 hω)]

/-- The pulled-back shells have the law of the shells. -/
theorem measurePreserving_windowSample (M : ABKModel d) (hrot : IsRotationInvariant M)
    (w : Window d) : MeasurePreserving (windowSample M w) M.P.toMeasure
      (Cutoff.cutoffSampleLaw M).toMeasure := by
  refine ⟨measurable_windowSample M w, ?_⟩
  have hv : MeasurableEmbedding (Subtype.val : Cutoff.CutoffSample d → ℤ → ShellField d) :=
    MeasurableEmbedding.subtype_coe (Cutoff.measurableSet_lowerTailGoodSet d)
  have h : (M.P.toMeasure.map (windowSample M w)).map Subtype.val =
      (Cutoff.cutoffSampleLaw M).toMeasure.map Subtype.val := by
    rw [Cutoff.map_cutoffSampleLaw_val, Measure.map_map hv.measurable (measurable_windowSample M w),
      Measure.map_congr (show Subtype.val ∘ windowSample M w =ᵐ[M.P.toMeasure]
        envPull (w.rot : Mat d) w.centre from windowSample_ae M w),
      map_envPull M hrot w.rot.2]
  have := congrArg (Measure.comap (Subtype.val : Cutoff.CutoffSample d → ℤ → ShellField d)) h
  rwa [hv.comap_map, hv.comap_map] at this

/-- `Z^loc_w`. -/
@[expose] noncomputable def windowMinScale (M : ABKModel d) (w : Window d) (δ : ℝ)
    (ω : ℤ → ShellField d) : ℕ :=
  baseMinScale M w.scale δ (windowSample M w ω)

/-- `Z^loc_w` is `ℐ_w`-measurable (`08:353`), hence independent of `𝒰_w`. -/
theorem measurable_windowMinScale (M : ABKModel d) (hrot : IsRotationInvariant M)
    (w : Window d) (δ : ℝ) : Measurable[insideSigma M w] (windowMinScale M w δ) := by
  set G : Set (Set (Cutoff.CutoffSample d)) :=
    {A | ∃ i ≤ w.scale, ∃ z ∈ openCubeSet (originCube d w.scale),
      A = baseLocalGood M w.scale δ i z}
  have hZ : Measurable[MeasurableSpace.generateFrom G] (baseMinScale M w.scale δ) :=
    measurable_baseMinScale M _ δ _ fun i hi z hz ↦
      MeasurableSpace.measurableSet_generateFrom ⟨i, hi, z, hz, rfl⟩
  have hS : Measurable[insideSigma M w, MeasurableSpace.generateFrom G] (windowSample M w) := by
    refine @measurable_generateFrom _ _ (insideSigma M w) _ _ fun A hA ↦ ?_
    obtain ⟨i, hi, z, hz, rfl⟩ := hA
    refine measurableSet_sigmaLE_of_ae_eq M
      (measurableSet_baseLocalGood_insideSigma M hrot w δ hi hz) ?_
    filter_upwards [windowSample_ae M w, Cutoff.ae_lowerTailGood M] with ω hω hg
    have h := (lowerTailGood_envPull_iff w.rot.2 w.centre ω).2 hg
    have e : windowSample M w ω = ⟨_, h⟩ := Subtype.ext hω
    refine propext ?_
    change windowSample M w ω ∈ baseLocalGood M w.scale δ i z ↔
      ∃ h' : Cutoff.LowerTailGood (envPull (w.rot : Mat d) w.centre ω),
        (⟨_, h'⟩ : Cutoff.CutoffSample d) ∈ baseLocalGood M w.scale δ i z
    rw [e]
    exact ⟨fun hm ↦ ⟨h, hm⟩, fun ⟨_, hm⟩ ↦ hm⟩
  exact hZ.comp hS

/-- Almost surely `Z^loc_w` is admissible, in the range of `baseMinScale_tail`. -/
theorem windowMinScale_ae (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) (csep : ℝ)
    (h0 : 0 < csep) (h1 : csep ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ M : ABKModel d, Disorder.cstar M = cstar → IsRotationInvariant M →
      ∀ h : ℕ, 2 ≤ h → M.gamma * (h : ℝ) ^ 3 ≤ c → ∀ w : Window d,
        ∀ᵐ ω ∂M.P.toMeasure, BaseScalesGood M w.scale (csep / h) (windowSample M w ω)
          (windowMinScale M w (csep / h) ω) := by
  obtain ⟨c, _, hc, _, htail⟩ := baseMinScale_tail d cstar hcstar csep h0 h1
  exact ⟨c, hc, fun M hM hrot h hh hX w ↦
    (measurePreserving_windowSample M hrot w).quasiMeasurePreserving.ae
      (htail M hM h hh hX w.scale).1⟩

/-- `𝗁_w` as a function of `t = t_b` and `x = x_w`. -/
@[expose] noncomputable def windowDepth (γ t x : ℝ) : ℕ :=
  ⌈Real.logb 3 (4 * x / t) / (1 - γ)⌉₊

theorem measurable_windowDepth (γ t : ℝ) : Measurable (windowDepth γ t) := by
  unfold windowDepth Real.logb
  fun_prop

/-- `3^{(1-γ)𝗁_w} ≥ 4x_w/t_b`. -/
theorem le_rpow_windowDepth {γ t x : ℝ} (hγ : γ < 1) (ht : 0 < t) (hx : 0 ≤ x) :
    4 * x / t ≤ (3 : ℝ) ^ ((1 - γ) * windowDepth γ t x) := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [mul_zero, zero_div]
    positivity
  have h : Real.logb 3 (4 * x / t) ≤ (1 - γ) * windowDepth γ t x := by
    have := (div_le_iff₀ (sub_pos.2 hγ)).1 (Nat.le_ceil (Real.logb 3 (4 * x / t) / (1 - γ)))
    exact this.trans_eq (mul_comm _ _)
  exact (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).1 h

theorem windowDepth_le {γ t x : ℝ} (hγ : γ ≤ 1 / 4) (ht : 0 < t) (hx : 0 ≤ x) :
    (windowDepth γ t x : ℝ) ≤ 1 + 2 * Real.log (1 + 4 * x / t) := by
  set y := 4 * x / t with hy
  have hy0 : 0 ≤ y := by positivity
  have hlog : 0 ≤ Real.log (1 + y) := Real.log_nonneg (by linarith only [hy0])
  have h3 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  have hlogy : Real.log y ≤ Real.log (1 + y) := by
    rcases hy0.eq_or_lt with h | h
    · rw [← h]
      simp
    · exact Real.log_le_log h (by linarith only)
  have hq : Real.logb 3 y / (1 - γ) ≤ 2 * Real.log (1 + y) := by
    rw [div_le_iff₀ (by linarith only [hγ]), Real.logb, div_le_iff₀ (by linarith only [h3])]
    refine hlogy.trans ?_
    have h4 : 1 ≤ 2 * (1 - γ) * Real.log 3 :=
      one_le_mul_of_one_le_of_one_le (by linarith only [hγ]) h3
    exact (le_mul_of_one_le_right hlog h4).trans_eq (by ring)
  unfold windowDepth
  rw [← hy]
  rcases le_or_gt 0 (Real.logb 3 y / (1 - γ)) with h | h
  · linarith only [Nat.ceil_lt_add_one h, hq]
  · rw [Nat.ceil_eq_zero.2 h.le, Nat.cast_zero]
    linarith only [hlog]

private theorem integrable_baseShellPower (M : ABKModel d) (w : Window d) (top : ℤ) {θ a : ℝ}
    (hθ : 0 < θ) (ha : 0 ≤ a) :
    Integrable (fun ω ↦ (1 + windowShellSum M.gamma top w ω / θ) ^ a) M.P.toMeasure := by
  obtain ⟨c, hc, _, hg⟩ := windowShellSum_gaussian d
  have hm : Measurable fun ω : ℤ → ShellField d ↦ windowShellSum M.gamma top w ω :=
    measurable_windowShellSum M.gamma fun k _ ↦
      (measurable_windowShellSize _ _ _).comp (measurable_pi_apply k)
  have hexp : Integrable (fun ω ↦ Real.exp (c * windowShellSum M.gamma top w ω ^ 2))
      M.P.toMeasure :=
    (lintegral_ofReal_ne_top_iff_integrable
      (Real.measurable_exp.comp ((hm.pow_const 2).const_mul c)).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).1
      (ne_top_of_le_ne_top (by simp) ((hg M w).2 top).1)
  refine (hexp.const_mul (Real.exp ((a / θ) ^ 2 / (4 * c)))).mono'
    (((hm.div_const θ).const_add 1).pow_const a).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  set x := windowShellSum M.gamma top w ω with hx
  have hx0 : 0 ≤ x := windowShellSum_nonneg _ _ _ _
  have hb : 0 < 1 + x / θ := by positivity
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hb.le _), Real.rpow_def_of_pos hb, ← Real.exp_add]
  refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right
    ((Real.log_le_sub_one_of_pos hb).trans_eq (add_sub_cancel_left _ _)) ha).trans ?_)
  have e : (a / θ) ^ 2 / (4 * c) + c * x ^ 2 - x / θ * a = (a / θ - 2 * c * x) ^ 2 / (4 * c) := by
    field_simp
    ring
  have : 0 ≤ (a / θ - 2 * c * x) ^ 2 / (4 * c) := by positivity
  linarith only [e, this]

/-- **Steps 1 and 5 of `l.wt.base`**. Let `M = C₀ exp(C₀(𝗁_w + Z^loc_w))`, with
`δ = c_sep h^{-1}` and `t_b = (1/32) δ c_*^{1/2} γ^{-1/2}`. If `p ≤ c γ^{-1} h^{-3}`, then
`E[M^{2p} | 𝒰_w] ≤ C^p (1 + x_w/θ_1)^{Cp}`, where `x_w` has the top `l̄`. -/
theorem windowBase_condExp_le (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) (csep : ℝ)
    (h0 : 0 < csep) (h1 : csep ≤ 1) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ M : ABKModel d, Disorder.cstar M = cstar →
      IsRotationInvariant M → PointRangeDependence M → ∀ h : ℕ, 2 ≤ h → ∀ cT : ℝ, 0 < cT →
      cT ≤ 1 → ∀ p : ℝ, 1 ≤ p → p ≤ c / (M.gamma * (h : ℝ) ^ 3) → ∀ (w : Window d) (top : ℤ),
      let F : (ℤ → ShellField d) → ℝ := fun ω ↦
        (C₀ * Real.exp (C₀ *
          (windowDepth M.gamma (baseThreshold cstar M.gamma (csep / h))
              (windowShellSum M.gamma top w ω) +
            windowMinScale M w (csep / h) ω))) ^ (2 * p)
      Integrable F (completedLaw M) ∧
        (completedLaw M)[F | outsideSigma M w] ≤ᵐ[completedLaw M] fun ω ↦
          C ^ p * (1 + windowShellSum M.gamma top w ω / thetaOne cT cstar M.gamma h) ^ (C * p) := by
  obtain ⟨c, Ct, hc, hCt, htail⟩ := baseMinScale_tail d cstar hcstar csep h0 h1
  set K : ℝ := 128 / csep with hK
  have hK1 : 1 ≤ K := by
    rw [hK, le_div_iff₀ h0]
    linarith only [h1]
  set B : ℝ := max Ct 1 * C₀ ^ 2 * Real.exp (4 * C₀ * (1 + Real.log K)) with hB
  have hC00 : 0 < C₀ := zero_lt_one.trans_le hC₀
  refine ⟨c / (2 * C₀), max (4 * C₀) (max B 1), by positivity,
    (le_max_right _ _).trans (le_max_right _ _), ?_⟩
  intro M hM hrot hrange h hh cT hcT hcT1 p hp hpX w top F
  have hγ := M.shellPrefix.gamma_pos
  have hh0 : (0 : ℝ) < h := Nat.cast_pos.2 (by lia)
  set X := M.gamma * (h : ℝ) ^ 3 with hXdef
  have hX0 : 0 < X := mul_pos hγ (pow_pos hh0 3)
  set a := 2 * p * C₀ with ha
  have ha0 : 0 ≤ a := by positivity
  have haX : a ≤ c / X := by
    rw [le_div_iff₀ hX0]
    rw [le_div_iff₀ hX0, le_div_iff₀ (by positivity)] at hpX
    rw [ha]
    linarith only [hpX]
  have hXc : X ≤ c := by
    refine le_trans ?_ ((le_div_iff₀ hX0).1 haX)
    have : 1 ≤ a := one_le_mul_of_one_le_of_one_le (by linarith only [hp]) hC₀
    exact le_mul_of_one_le_left hX0.le this
  set δ : ℝ := csep / h with hδ
  set t : ℝ := baseThreshold cstar M.gamma δ with ht
  set θ : ℝ := thetaOne cT cstar M.gamma h with hθ
  have hθ0 : 0 < θ := by
    rw [hθ]
    unfold thetaOne
    positivity
  have ht0 : 0 < t := by
    rw [ht, hδ]
    unfold baseThreshold
    positivity
  have htθ : t = csep / (32 * cT) * θ := by
    rw [ht, hθ, hδ]
    unfold baseThreshold thetaOne
    field_simp
  set x : (ℤ → ShellField d) → ℝ := fun ω ↦ windowShellSum M.gamma top w ω with hx
  have hx0 (ω) : 0 ≤ x ω := windowShellSum_nonneg _ _ _ _
  set U : (ℤ → ShellField d) → ℝ := fun ω ↦
    C₀ ^ (2 * p) * Real.exp (a * windowDepth M.gamma t (x ω)) with hU
  set G : (ℤ → ShellField d) → ℝ := fun ω ↦ Real.exp (a * windowMinScale M w δ ω) with hG
  have hFUG : F = U * G := by
    funext ω
    change (C₀ * Real.exp (C₀ * ((windowDepth M.gamma t (x ω) : ℝ) +
      windowMinScale M w δ ω))) ^ (2 * p) = U ω * G ω
    rw [Real.mul_rpow hC00.le (Real.exp_pos _).le, ← Real.exp_mul, hU, hG]
    dsimp only
    rw [mul_assoc (C₀ ^ (2 * p)), ← Real.exp_add, ha]
    ring_nf
  -- `U` is bounded by a power of `1 + x_w/θ_1`
  set V : (ℤ → ShellField d) → ℝ := fun ω ↦
    C₀ ^ (2 * p) * Real.exp (a * (1 + 2 * Real.log K)) * (1 + x ω / θ) ^ (2 * a) with hV
  have hUV (ω) : U ω ≤ V ω := by
    have hb : 0 < 1 + x ω / θ := by
      have := hx0 ω
      positivity
    have hy : 4 * x ω / t ≤ K * (x ω / θ) := by
      have e : 4 * x ω / t = 128 * cT / csep * (x ω / θ) := by
        rw [htθ]
        field_simp
        ring
      rw [e, hK]
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ h0.le)
        (div_nonneg (hx0 ω) hθ0.le)
      linarith only [hcT1]
    have hlog : Real.log (1 + 4 * x ω / t) ≤ Real.log K + Real.log (1 + x ω / θ) := by
      rw [← Real.log_mul (by positivity) hb.ne']
      have h4 : 0 ≤ 4 * x ω / t := div_nonneg (by linarith only [hx0 ω]) ht0.le
      refine Real.log_le_log (by linarith only [h4]) ?_
      rw [mul_add, mul_one]
      exact add_le_add hK1 hy
    have hdepth := (windowDepth_le M.shellPrefix.gamma_le_quarter ht0 (hx0 ω)).trans
      (show _ ≤ (1 + 2 * Real.log K) + 2 * Real.log (1 + x ω / θ) by linarith only [hlog])
    change C₀ ^ (2 * p) * Real.exp (a * windowDepth M.gamma t (x ω)) ≤
      C₀ ^ (2 * p) * Real.exp (a * (1 + 2 * Real.log K)) * (1 + x ω / θ) ^ (2 * a)
    rw [Real.rpow_def_of_pos hb, mul_assoc (C₀ ^ (2 * p)), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hC00.le _)
    exact (mul_le_mul_of_nonneg_left hdepth ha0).trans_eq (by ring)
  -- measurability, independence and integrability
  have hUm : StronglyMeasurable[outsideSigma M w] U := by
    have h := measurable_windowShellSum_outsideSigma M M.gamma top w
    exact (((Real.measurable_exp.comp ((measurable_from_nat.comp
      ((measurable_windowDepth M.gamma t).comp h) :
        Measurable[outsideSigma M w] fun ω ↦ (windowDepth M.gamma t (x ω) : ℝ)).const_mul a))
      ).const_mul _).stronglyMeasurable
  have hGm : Measurable[insideSigma M w] G :=
    Real.measurable_exp.comp ((measurable_from_nat.comp
      (measurable_windowMinScale M hrot w δ) :
        Measurable[insideSigma M w] fun ω ↦ (windowMinScale M w δ ω : ℝ)).const_mul a)
  have hZpi : Measurable (windowMinScale M w δ) :=
    (measurable_baseMinScale M _ δ _ fun i _ z _ ↦ measurableSet_baseLocalGood M _ δ i z).comp
      (measurable_windowSample M w)
  have hGpi : Measurable G :=
    Real.measurable_exp.comp ((measurable_from_nat.comp hZpi :
      Measurable fun ω ↦ (windowMinScale M w δ ω : ℝ)).const_mul a)
  have hUpi : Measurable U := by
    have h : Measurable x := measurable_windowShellSum M.gamma fun k _ ↦
      (measurable_windowShellSize _ _ _).comp (measurable_pi_apply k)
    exact (Real.measurable_exp.comp ((measurable_from_nat.comp
      ((measurable_windowDepth M.gamma t).comp h) :
        Measurable fun ω ↦ (windowDepth M.gamma t (x ω) : ℝ)).const_mul a)).const_mul _
  have hGlint : ∫⁻ ω, ENNReal.ofReal (G ω) ∂M.P.toMeasure ≤ ENNReal.ofReal (Ct * Real.exp a) := by
    refine le_of_eq_of_le ?_ ((htail M hM h hh hXc w.scale).2.2 a ha0 haX)
    exact (measurePreserving_windowSample M hrot w).lintegral_comp
      (f := fun η ↦ ENNReal.ofReal (Real.exp (a * baseMinScale M w.scale δ η)))
      (Real.measurable_exp.comp ((measurable_from_nat.comp
        (measurable_baseMinScale M _ δ _ fun i _ z _ ↦ measurableSet_baseLocalGood M _ δ i z) :
          Measurable fun η ↦ (baseMinScale M w.scale δ η : ℝ)).const_mul a)).ennreal_ofReal
  have hGint : Integrable G M.P.toMeasure :=
    (lintegral_ofReal_ne_top_iff_integrable hGpi.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hGlint)
  have hGmean : ∫ ω, G ω ∂M.P.toMeasure ≤ Ct * Real.exp a := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      hGpi.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCt.le (Real.exp_pos _).le) hGlint
  have hUint : Integrable U M.P.toMeasure := by
    refine ((integrable_baseShellPower M w top hθ0 (a := 2 * a) (by positivity)).const_mul
      (C₀ ^ (2 * p) * Real.exp (a * (1 + 2 * Real.log K)))).mono' hUpi.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hC00.le _) (Real.exp_pos _).le)]
    exact hUV ω
  have hind : IndepFun U G M.P.toMeasure :=
    (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left (indep_of_indep_of_le_right
      (indep_insideSigma_outsideSigma M hrange w) hUm.measurable.comap_le) hGm.comap_le).symm
  have hFint : Integrable F M.P.toMeasure := hFUG ▸ hind.integrable_mul hUint hGint
  -- pass to the completed law
  have hlaw : (completedLaw M).trim (pi_le_completedSigma M) = M.P.toMeasure := by
    refine @Measure.ext _ MeasurableSpace.pi _ _ fun s hs ↦ ?_
    rw [trim_measurableSet_eq _ hs]
    rfl
  have hcomp {f : (ℤ → ShellField d) → ℝ} (hf : Integrable f M.P.toMeasure) :
      Integrable f (completedLaw M) :=
    integrable_of_integrable_trim (pi_le_completedSigma M) (hlaw.symm ▸ hf)
  refine ⟨hcomp hFint, ?_⟩
  have hGc : (∫ ω, G ω ∂completedLaw M) = ∫ ω, G ω ∂M.P.toMeasure := by
    rw [integral_trim (pi_le_completedSigma M) hGpi.stronglyMeasurable, hlaw]
  have hmI : insideSigma M w ≤ completedSigma M := sigmaLE_le_completedSigma M _ _
  have hmO := outsideSigma_le_completedSigma M w
  have hind' : Indep (insideSigma M w) (outsideSigma M w) (completedLaw M) :=
    (Indep_iff _ _ _).2 ((Indep_iff _ _ _).1 (indep_insideSigma_outsideSigma M hrange w))
  have hGs : StronglyMeasurable[insideSigma M w] G := hGm.stronglyMeasurable
  have hcond : (completedLaw M)[G | outsideSigma M w] =ᵐ[completedLaw M]
      fun _ ↦ ∫ ω, G ω ∂completedLaw M := by
    let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
    exact condExp_indep_eq (μ := completedLaw M) hmI hmO hGs hind'
  have hpull : (completedLaw M)[F | outsideSigma M w] =ᵐ[completedLaw M]
      U * (completedLaw M)[G | outsideSigma M w] := by
    rw [hFUG]
    let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
    exact condExp_mul_of_stronglyMeasurable_left (μ := completedLaw M) hUm
      (hFUG ▸ hcomp hFint) (hcomp hGint)
  filter_upwards [hpull, hcond] with ω h1' h2'
  rw [h1', Pi.mul_apply, h2', hGc]
  have hb : 1 ≤ 1 + x ω / θ := le_add_of_nonneg_right (div_nonneg (hx0 ω) hθ0.le)
  have hV0 : 0 ≤ V ω := mul_nonneg (mul_nonneg (Real.rpow_nonneg hC00.le _) (Real.exp_pos _).le)
    (Real.rpow_nonneg (zero_le_one.trans hb) _)
  refine (mul_le_mul (hUV ω) hGmean (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hV0).trans ?_
  have hBp : C₀ ^ (2 * p) * Real.exp (a * (1 + 2 * Real.log K)) * (Ct * Real.exp a) ≤ B ^ p := by
    have hmax : 0 < max Ct 1 := zero_lt_one.trans_le (le_max_right _ _)
    have hCtp : Ct ≤ max Ct 1 ^ p :=
      (le_max_left _ _).trans (Real.self_le_rpow_of_one_le (le_max_right _ _) hp)
    have e : B ^ p = max Ct 1 ^ p * C₀ ^ (2 * p) * Real.exp (a * (2 + 2 * Real.log K)) := by
      rw [hB, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
        Real.mul_rpow hmax.le (by positivity), ← Real.exp_mul, Real.rpow_mul hC00.le,
        Real.rpow_two, ha]
      ring_nf
    have e' : Real.exp (a * (1 + 2 * Real.log K)) * Real.exp a =
        Real.exp (a * (2 + 2 * Real.log K)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [e, ← e']
    have : 0 ≤ C₀ ^ (2 * p) := Real.rpow_nonneg hC00.le _
    calc C₀ ^ (2 * p) * Real.exp (a * (1 + 2 * Real.log K)) * (Ct * Real.exp a)
        = Ct * (C₀ ^ (2 * p) * (Real.exp (a * (1 + 2 * Real.log K)) * Real.exp a)) := by ring
      _ ≤ max Ct 1 ^ p * (C₀ ^ (2 * p) *
            (Real.exp (a * (1 + 2 * Real.log K)) * Real.exp a)) :=
          mul_le_mul_of_nonneg_right hCtp (by positivity)
      _ = _ := by ring
  set C := max (4 * C₀) (max B 1) with hC
  have hBC : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hpow : (1 + x ω / θ) ^ (2 * a) ≤ (1 + x ω / θ) ^ (C * p) := by
    refine Real.rpow_le_rpow_of_exponent_le hb ?_
    have e : 2 * a = 4 * C₀ * p := by
      rw [ha]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hp)
  have hB0 : 0 ≤ B := by positivity
  calc V ω * (Ct * Real.exp a)
      = (C₀ ^ (2 * p) * Real.exp (a * (1 + 2 * Real.log K)) * (Ct * Real.exp a)) *
          (1 + x ω / θ) ^ (2 * a) := by
        rw [hV]
        ring
    _ ≤ C ^ p * (1 + x ω / θ) ^ (C * p) :=
        mul_le_mul (hBp.trans (Real.rpow_le_rpow hB0 hBC (zero_le_one.trans hp))) hpow
          (Real.rpow_nonneg (zero_le_one.trans hb) _)
          (Real.rpow_nonneg (hB0.trans hBC) _)

end AnomalousScaling.Weighted
