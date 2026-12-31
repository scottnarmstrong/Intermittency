module

public import LagrangianIntermittency.PathLaw.SimilarityBind.Limit
public import Mathlib.Probability.Distributions.Gaussian.Real
import LagrangianIntermittency.Laws.Joint.Weak
import LagrangianIntermittency.PathLaw.Mixture.Beta
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# The continuous mapping step of Corollary 3.20 (`11-law.tex:85`)

If `X_N = (c_N, M̃, Ã)` converges in law to `(e^{−λ}, √2 ρ β, (2sρ²)_s)`, then `ℙ[Ã_ε = 0] → 0`, the
pair `(M̃/√Ã, c_N Ã_s/(2s))` converges in `C([ε,t₀])²`, and its value at `s = 1` converges.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace LagrangianIntermittency.PathLaw

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)

/-- The law of the limit `(e^{−λ}, √2 ρ β, (2sρ²)_s)` on `[0, t₁]`. -/
@[expose] noncomputable def llsim_law (ρ : Ω₀ → ℝ) (lam t₁ : ℝ) :
    Measure (ℝ × C(Set.Icc (0 : ℝ) t₁, ℝ) × C(Set.Icc (0 : ℝ) t₁, ℝ)) :=
  (P₀.prod (brownianMotion 0)).map fun q ↦
    (Real.exp (-lam), llsim_limM t₁ (ρ q.1) q.2, llsim_limA t₁ (ρ q.1))

variable [IsProbabilityMeasure P₀] {ρ : Ω₀ → ℝ} (hρm : Measurable ρ) (lam : ℝ)

include hρm in
private theorem llsim_measurable_law (t₁ : ℝ) :
    Measurable fun q : Ω₀ × ContinuousPath ℝ ↦
      (Real.exp (-lam), llsim_limM t₁ (ρ q.1) q.2, llsim_limA t₁ (ρ q.1)) :=
  measurable_const.prodMk (llsim_measurable_lim hρm t₁)

include hρm in
theorem llsim_isProbabilityMeasure_law (t₁ : ℝ) :
    IsProbabilityMeasure (llsim_law P₀ ρ lam t₁) :=
  (Measure.isProbabilityMeasure_map_iff
    (llsim_measurable_law hρm lam t₁).aemeasurable).2 inferInstance

omit [IsProbabilityMeasure P₀] in
include hρm in
/-- The integral against the limit law as an iterated integral. -/
theorem llsim_lintegral_law (t₁ : ℝ)
    {h : ℝ × C(Set.Icc (0 : ℝ) t₁, ℝ) × C(Set.Icc (0 : ℝ) t₁, ℝ) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, h x ∂(llsim_law P₀ ρ lam t₁) =
      ∫⁻ ω₀, ∫⁻ b, h (Real.exp (-lam), llsim_limM t₁ (ρ ω₀) b, llsim_limA t₁ (ρ ω₀))
        ∂brownianMotion 0 ∂P₀ := by
  have hY := llsim_measurable_law (ρ := ρ) hρm lam t₁
  rw [llsim_law, lintegral_map hh hY]
  exact lintegral_prod (fun q : Ω₀ × ContinuousPath ℝ ↦
    h (Real.exp (-lam), llsim_limM t₁ (ρ q.1) q.2, llsim_limA t₁ (ρ q.1)))
    (hh.comp hY).aemeasurable

variable {Ω : Type*} [MeasurableSpace Ω] {μ : ℕ → Measure Ω} [∀ N, IsProbabilityMeasure (μ N)]
  (hρ0 : ∀ᵐ ω₀ ∂P₀, 0 < ρ ω₀)

include hρm hρ0 in
/-- `ℙ[Ã_s = 0] → 0` at a time `s > 0`. -/
theorem llsim_tendsto_zero {t₁ : ℝ} (s : Set.Icc (0 : ℝ) t₁) (hs : 0 < (s : ℝ))
    {X : ℕ → Ω → ℝ × C(Set.Icc (0 : ℝ) t₁, ℝ) × C(Set.Icc (0 : ℝ) t₁, ℝ)}
    (hX : ∀ N, AEMeasurable (X N) (μ N))
    (hlim : ∀ h : (ℝ × C(Set.Icc (0 : ℝ) t₁, ℝ) × C(Set.Icc (0 : ℝ) t₁, ℝ)) →ᵇ ℝ≥0,
      Tendsto (fun N ↦ ∫⁻ p, h (X N p) ∂μ N) atTop (𝓝 (∫⁻ x, h x ∂(llsim_law P₀ ρ lam t₁)))) :
    Tendsto (fun N ↦ ∫⁻ p, {x | x.2.2 s = 0}.indicator 1 (X N p) ∂μ N) atTop (𝓝 0) := by
  have := llsim_isProbabilityMeasure_law P₀ hρm lam t₁
  set C : Set (ℝ × C(Set.Icc (0 : ℝ) t₁, ℝ) × C(Set.Icc (0 : ℝ) t₁, ℝ)) := {x | x.2.2 s = 0}
    with hC
  have hCc : IsClosed C := isClosed_eq
    ((ContinuousEvalConst.continuous_eval_const s).comp continuous_snd.snd) continuous_const
  have hm : Measurable (C.indicator
      (1 : ℝ × C(Set.Icc (0 : ℝ) t₁, ℝ) × C(Set.Icc (0 : ℝ) t₁, ℝ) → ℝ≥0∞)) :=
    measurable_one.indicator hCc.measurableSet
  have h0 : llsim_law P₀ ρ lam t₁ C = 0 := by
    rw [← lintegral_indicator_one hCc.measurableSet, llsim_lintegral_law P₀ hρm lam t₁ hm]
    refine lintegral_eq_zero_of_ae_eq_zero (hρ0.mono fun ω₀ h ↦ ?_)
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun b ↦ ?_)
    refine Set.indicator_of_notMem (M := ℝ≥0∞) (fun hmem ↦ ?_) _
    change llsim_limA t₁ (ρ ω₀) s = 0 at hmem
    rw [llsim_limA_apply] at hmem
    exact (mul_pos (mul_pos two_pos hs) (pow_pos h 2)).ne' hmem
  have e (N : ℕ) : ∫⁻ p, (C.indicator 1 (X N p) : ℝ≥0∞) ∂μ N = (μ N).map (X N) C := by
    rw [← lintegral_indicator_one hCc.measurableSet, lintegral_map' hm.aemeasurable (hX N)]
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    ((Laws.lljoint_tendsto_iff hX).1 hlim) hCc
  change limsup (fun N ↦ (μ N).map (X N) C) atTop ≤ llsim_law P₀ ρ lam t₁ C at h
  rw [h0] at h
  simp only [e]
  exact tendsto_of_le_liminf_of_limsup_le zero_le h

/-- The map `(c, f, a) ↦ (f/√a, c a(s)/(2s))` from the windows on `[0, t₀]` to those on
`[ε, t₀]`. -/
@[expose] noncomputable def llsim_map {ε t₀ : ℝ} (hε : 0 < ε)
    (x : ℝ × C(Set.Icc (0 : ℝ) t₀, ℝ) × C(Set.Icc (0 : ℝ) t₀, ℝ)) :
    C(Set.Icc ε t₀, ℝ) × C(Set.Icc ε t₀, ℝ) :=
  (llsim_ratio (x.2.1.comp (llsim_incl hε.le), x.2.2.comp (llsim_incl hε.le)),
    x.1 • (x.2.2.comp (llsim_incl hε.le) * llsim_weight hε))

private theorem llsim_continuous_pair {ε t₀ : ℝ} (hε : 0 ≤ ε) :
    Continuous fun x : ℝ × C(Set.Icc (0 : ℝ) t₀, ℝ) × C(Set.Icc (0 : ℝ) t₀, ℝ) ↦
      (x.2.1.comp (llsim_incl hε), x.2.2.comp (llsim_incl hε)) :=
  ((ContinuousMap.continuous_precomp _).comp continuous_snd.fst).prodMk
    ((ContinuousMap.continuous_precomp _).comp continuous_snd.snd)

private theorem llsim_continuous_snd {ε t₀ : ℝ} (hε : 0 < ε) :
    Continuous fun x : ℝ × C(Set.Icc (0 : ℝ) t₀, ℝ) × C(Set.Icc (0 : ℝ) t₀, ℝ) ↦
      x.1 • (x.2.2.comp (llsim_incl hε.le) * llsim_weight hε) :=
  continuous_fst.smul (((ContinuousMap.continuous_precomp _).comp continuous_snd.snd).mul
    continuous_const)

theorem llsim_measurable_map {ε t₀ : ℝ} (hε : 0 < ε) :
    Measurable (llsim_map (t₀ := t₀) hε) :=
  (llsim_measurable_ratio.comp (llsim_continuous_pair hε.le).measurable).prodMk
    (llsim_continuous_snd hε).measurable

include hρm hρ0 in
/-- The law of `(M̃/√Ã, c Ã_s/(2s))` on `[ε, t₀]` (`e.L.similarity`). -/
theorem llsim_tendsto_window {ε t₀ : ℝ} (hε : 0 < ε)
    {X : ℕ → Ω → ℝ × C(Set.Icc (0 : ℝ) t₀, ℝ) × C(Set.Icc (0 : ℝ) t₀, ℝ)}
    (hX : ∀ N, AEMeasurable (X N) (μ N))
    (hlim : ∀ h : (ℝ × C(Set.Icc (0 : ℝ) t₀, ℝ) × C(Set.Icc (0 : ℝ) t₀, ℝ)) →ᵇ ℝ≥0,
      Tendsto (fun N ↦ ∫⁻ p, h (X N p) ∂μ N) atTop (𝓝 (∫⁻ x, h x ∂(llsim_law P₀ ρ lam t₀))))
    (f : (C(Set.Icc ε t₀, ℝ) × C(Set.Icc ε t₀, ℝ)) →ᵇ ℝ≥0) :
    Tendsto (fun N ↦ ∫⁻ p, f (llsim_map hε (X N p)) ∂μ N) atTop
      (𝓝 (∫⁻ ω₀, ∫⁻ b, f (windowOf ε t₀ 1 (fun t ↦ b t / Real.sqrt t),
          windowOf ε t₀ 1 (fun _ ↦ Real.exp (-lam) * ρ ω₀ ^ 2)) ∂brownianMotion 0 ∂P₀)) := by
  have := llsim_isProbabilityMeasure_law P₀ hρm lam t₀
  have hGc : ∀ᵐ x ∂(llsim_law P₀ ρ lam t₀), ContinuousAt (llsim_map hε) x := by
    set O : Set (ℝ × C(Set.Icc (0 : ℝ) t₀, ℝ) × C(Set.Icc (0 : ℝ) t₀, ℝ)) :=
      {x | Set.MapsTo (x.2.2.comp (llsim_incl hε.le)) Set.univ (Set.Ioi 0)} with hO
    have hOo : IsOpen O := (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_Ioi).preimage
      ((ContinuousMap.continuous_precomp _).comp continuous_snd.snd)
    have hOae : ∀ᵐ x ∂(llsim_law P₀ ρ lam t₀), x ∈ O := by
      refine (ae_map_iff (llsim_measurable_law hρm lam t₀).aemeasurable hOo.measurableSet).2 ?_
      refine (Measure.quasiMeasurePreserving_fst.ae hρ0).mono fun q hq s _ ↦ ?_
      change 0 < llsim_limA t₀ (ρ q.1) (llsim_incl hε.le s)
      rw [llsim_limA_apply]
      exact mul_pos (mul_pos two_pos (hε.trans_le s.2.1)) (pow_pos hq 2)
    refine hOae.mono fun x hx ↦ ContinuousAt.prodMk ?_ (llsim_continuous_snd hε).continuousAt
    exact ContinuousAt.comp (f := fun x : ℝ × C(Set.Icc (0 : ℝ) t₀, ℝ) ×
        C(Set.Icc (0 : ℝ) t₀, ℝ) ↦ (x.2.1.comp (llsim_incl hε.le), x.2.2.comp (llsim_incl hε.le)))
      (x := x) (llsim_continuousAt_ratio fun s ↦ hx (Set.mem_univ s))
      (llsim_continuous_pair hε.le).continuousAt
  have hfm : Measurable fun y ↦ (f y : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp f.continuous.measurable
  have H := Laws.lljoint_tendsto_comp hX hlim (llsim_measurable_map hε) hGc f
  rw [llsim_lintegral_law P₀ hρm lam t₀ (h := fun x ↦ (f (llsim_map hε x) : ℝ≥0∞))
    (hfm.comp (llsim_measurable_map hε))] at H
  have e : ∫⁻ ω₀, ∫⁻ b, f (llsim_map hε
        (Real.exp (-lam), llsim_limM t₀ (ρ ω₀) b, llsim_limA t₀ (ρ ω₀))) ∂brownianMotion 0 ∂P₀ =
      ∫⁻ ω₀, ∫⁻ b, f (windowOf ε t₀ 1 (fun t ↦ b t / Real.sqrt t),
          windowOf ε t₀ 1 (fun _ ↦ Real.exp (-lam) * ρ ω₀ ^ 2)) ∂brownianMotion 0 ∂P₀ :=
    lintegral_congr_ae (hρ0.mono fun ω₀ h ↦ lintegral_congr fun b ↦
      congrArg (fun y ↦ (f y : ℝ≥0∞)) (llsim_map_lim hε h (Real.exp (-lam)) b))
  rwa [e] at H

include hρm hρ0 in
/-- The law of `(M̃_1/√Ã_1, c Ã_1/2)` is that of `(Z, e^{−λ}ρ²)`. -/
theorem llsim_tendsto_one
    {X : ℕ → Ω → ℝ × C(Set.Icc (0 : ℝ) 1, ℝ) × C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hX : ∀ N, AEMeasurable (X N) (μ N))
    (hlim : ∀ h : (ℝ × C(Set.Icc (0 : ℝ) 1, ℝ) × C(Set.Icc (0 : ℝ) 1, ℝ)) →ᵇ ℝ≥0,
      Tendsto (fun N ↦ ∫⁻ p, h (X N p) ∂μ N) atTop (𝓝 (∫⁻ x, h x ∂(llsim_law P₀ ρ lam 1))))
    (s : Set.Icc (0 : ℝ) 1) (hs : (s : ℝ) = 1) (f : (ℝ × ℝ) →ᵇ ℝ≥0) :
    Tendsto (fun N ↦ ∫⁻ p, f ((X N p).2.1 s / Real.sqrt ((X N p).2.2 s),
        (X N p).1 * (X N p).2.2 s / 2) ∂μ N) atTop
      (𝓝 (∫⁻ ω₀, ∫⁻ z, f (z, Real.exp (-lam) * ρ ω₀ ^ 2) ∂gaussianReal 0 1 ∂P₀)) := by
  have := llsim_isProbabilityMeasure_law P₀ hρm lam 1
  set G : ℝ × C(Set.Icc (0 : ℝ) 1, ℝ) × C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ × ℝ := fun x ↦
    (x.2.1 s / Real.sqrt (x.2.2 s), x.1 * x.2.2 s / 2) with hG
  have h1 : Continuous fun x : ℝ × C(Set.Icc (0 : ℝ) 1, ℝ) × C(Set.Icc (0 : ℝ) 1, ℝ) ↦
      x.2.1 s := (ContinuousEvalConst.continuous_eval_const s).comp continuous_snd.fst
  have h2 : Continuous fun x : ℝ × C(Set.Icc (0 : ℝ) 1, ℝ) × C(Set.Icc (0 : ℝ) 1, ℝ) ↦
      x.2.2 s := (ContinuousEvalConst.continuous_eval_const s).comp continuous_snd.snd
  have hGm : Measurable G := (h1.measurable.div h2.measurable.sqrt).prodMk
    ((measurable_fst.mul h2.measurable).div_const 2)
  have hGc : ∀ᵐ x ∂(llsim_law P₀ ρ lam 1), ContinuousAt G x := by
    have hOae : ∀ᵐ x ∂(llsim_law P₀ ρ lam 1), 0 < x.2.2 s := by
      refine (ae_map_iff (llsim_measurable_law hρm lam 1).aemeasurable
        (isOpen_lt continuous_const h2).measurableSet).2 ?_
      refine (Measure.quasiMeasurePreserving_fst.ae hρ0).mono fun q hq ↦ ?_
      change 0 < llsim_limA 1 (ρ q.1) s
      rw [llsim_limA_apply, hs]
      exact mul_pos (mul_pos two_pos one_pos) (pow_pos hq 2)
    refine hOae.mono fun x hx ↦ ContinuousAt.prodMk ?_ ?_
    · exact h1.continuousAt.div h2.continuousAt.sqrt (Real.sqrt_pos.2 hx).ne'
    · exact ((continuous_fst.mul h2).div_const 2).continuousAt
  have hfm : Measurable fun y ↦ (f y : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp f.continuous.measurable
  have H := Laws.lljoint_tendsto_comp hX hlim hGm hGc f
  rw [llsim_lintegral_law P₀ hρm lam 1 (h := fun x ↦ (f (G x) : ℝ≥0∞)) (hfm.comp hGm)] at H
  have e : ∫⁻ ω₀, ∫⁻ b, f (G (Real.exp (-lam), llsim_limM 1 (ρ ω₀) b, llsim_limA 1 (ρ ω₀)))
        ∂brownianMotion 0 ∂P₀ =
      ∫⁻ ω₀, ∫⁻ z, f (z, Real.exp (-lam) * ρ ω₀ ^ 2) ∂gaussianReal 0 1 ∂P₀ := by
    refine lintegral_congr_ae (hρ0.mono fun ω₀ h ↦ ?_)
    dsimp only
    rw [← llmix_lintegral_eval_one (g := fun z ↦ f (z, Real.exp (-lam) * ρ ω₀ ^ 2))
      (hfm.comp (measurable_id.prodMk measurable_const))]
    refine lintegral_congr fun b ↦ congrArg (fun y ↦ (f y : ℝ≥0∞)) ?_
    have hM1 : llsim_limM 1 (ρ ω₀) b s = Real.sqrt 2 * ρ ω₀ * b 1 := by
      rw [llsim_limM_apply, hs, Real.toNNReal_one]
    have hA1 : llsim_limA 1 (ρ ω₀) s = 2 * ρ ω₀ ^ 2 := by
      rw [llsim_limA_apply, hs, mul_one]
    have h2' : Real.sqrt 2 ≠ 0 := by positivity
    have := h.ne'
    refine Prod.ext ?_ ?_
    · change llsim_limM 1 (ρ ω₀) b s / Real.sqrt (llsim_limA 1 (ρ ω₀) s) = b 1
      rw [hM1, hA1, Real.sqrt_mul zero_le_two, Real.sqrt_sq h.le]
      field_simp
    · change Real.exp (-lam) * llsim_limA 1 (ρ ω₀) s / 2 = Real.exp (-lam) * ρ ω₀ ^ 2
      rw [hA1]
      ring
  rwa [e] at H

end LagrangianIntermittency.PathLaw
