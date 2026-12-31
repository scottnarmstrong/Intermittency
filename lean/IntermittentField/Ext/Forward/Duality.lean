module

public import IntermittentField.Ext.Forward.Operator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import IntermittentField.Ext.Forward.Mollify
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Duality for a forward equation

A weakly continuous family `(μ_s)` of probability measures satisfies the forward equation of a second
order operator with linear coefficients, tested with smooth compactly supported functions. The
equation extends to `C²` functions with weighted bounds. If `u_σ` has these bounds uniformly
and solves the backward equation up to an error `K δ^{3/2}` over a time `δ`, then `s ↦ ∫ u_{t-s} dμ_s`
is constant (proof of *Matrix multiplicative chaos*, Proposition 2.9, `06-pf-brownian.tex:38`).
-/

public section

open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace IntermittentField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] {ι : Type*} [Fintype ι]

/-- The forward equation on `[0, T]` tested with `f`. -/
@[expose] def FwdEq (c : ι → ℝ) (b b' : ι → E →L[ℝ] E) (μ : ℝ → Measure E) (T : ℝ)
    (f : E → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∫ x, f x ∂μ t = ∫ x, f x ∂μ 0 + ∫ s in (0 : ℝ)..t, ∫ x, fwdOp c b b' f x ∂μ s

/-- Weak continuity on `[0, T]`, tested with bounded continuous functions. -/
@[expose] def FwdWeak (μ : ℝ → Measure E) (T : ℝ) : Prop :=
  ∀ g : E → ℝ, Continuous g → (∃ C, ∀ x, |g x| ≤ C) → ContinuousOn (fun s ↦ ∫ x, g x ∂μ s) (Icc 0 T)

variable {c : ι → ℝ} {b b' : ι → E →L[ℝ] E} {μ : ℝ → Measure E} {T : ℝ}

omit [NormedSpace ℝ E] in
private theorem fwd_integrable [BorelSpace E] {ν : Measure E} [IsProbabilityMeasure ν] {g : E → ℝ}
    (hg : Continuous g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) : Integrable g ν :=
  Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)

private theorem fwd_abs_integral_le {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {g : X → ℝ} {C : ℝ} (hC : ∀ x, |g x| ≤ C) : |∫ x, g x ∂ν| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := ν) (f := g) (ae_of_all _ hC)
  simpa using h

/-- A pointwise bound for `f - g - δ h` holds for the integrals. -/
private theorem fwd_step_integral {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {f g h : X → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) (hh : Integrable h ν) {δ C : ℝ}
    (hC : ∀ x, |f x - g x - δ * h x| ≤ C) :
    |∫ x, f x ∂ν - ∫ x, g x ∂ν - δ * ∫ x, h x ∂ν| ≤ C := by
  have e : ∫ x, f x - g x - δ * h x ∂ν = ∫ x, f x ∂ν - ∫ x, g x ∂ν - δ * ∫ x, h x ∂ν := by
    have hfg : Integrable (fun x ↦ f x - g x) ν := hf.sub hg
    rw [integral_sub hfg (hh.const_mul δ), integral_sub hf hg, integral_const_mul]
  rw [← e]
  exact fwd_abs_integral_le hC

private theorem FwdEq.of_tendsto [BorelSpace E] (hμ : ∀ s ∈ Icc 0 T, IsProbabilityMeasure (μ s))
    (hw : FwdWeak μ T) {g : ℕ → E → ℝ} {f : E → ℝ} {C : ℝ} (hg : ∀ n, ContDiff ℝ 2 (g n))
    (he : ∀ n, FwdEq c b b' μ T (g n)) (h1 : ∀ n x, |g n x| ≤ C)
    (h2 : ∀ n x, |fwdOp c b b' (g n) x| ≤ C)
    (h3 : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)))
    (h4 : ∀ x, Tendsto (fun n ↦ fwdOp c b b' (g n) x) atTop (𝓝 (fwdOp c b b' f x))) :
    FwdEq c b b' μ T f := by
  intro t ht
  have hL (F : ℕ → E → ℝ) (F' : E → ℝ) (hF : ∀ n, Continuous (F n)) (hFC : ∀ n x, |F n x| ≤ C)
      (hFt : ∀ x, Tendsto (fun n ↦ F n x) atTop (𝓝 (F' x))) (s : ℝ) (hs : s ∈ Icc 0 T) :
      Tendsto (fun n ↦ ∫ x, F n x ∂μ s) atTop (𝓝 (∫ x, F' x ∂μ s)) := by
    have := hμ s hs
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun n ↦ (hF n).aestronglyMeasurable) (integrable_const C)
      (fun n ↦ ae_of_all _ (hFC n)) (ae_of_all _ hFt)
  have hsub : uIoc 0 t ⊆ Icc 0 T := by
    rw [uIoc_of_le ht.1]
    exact fun s hs ↦ ⟨hs.1.le, hs.2.trans ht.2⟩
  have hc (n : ℕ) := continuous_fwdOp c b b' (hg n)
  refine tendsto_nhds_unique (hL g f (fun n ↦ (hg n).continuous) h1 h3 t ht) ?_
  simp_rw [fun n ↦ he n t ht]
  refine (hL g f (fun n ↦ (hg n).continuous) h1 h3 0 ⟨le_rfl, ht.1.trans ht.2⟩).add ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
    (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ae_of_all _ fun s hs ↦ ?_)
    intervalIntegrable_const
    (ae_of_all _ fun s hs ↦ hL _ _ hc h2 h4 s (hsub hs))
  · exact ((hw _ (hc n) ⟨C, h2 n⟩).mono hsub).aestronglyMeasurable measurableSet_uIoc
  · have := hμ s (hsub hs)
    exact fwd_abs_integral_le (h2 n)

/-- The forward equation extends from smooth compactly supported functions to `C²` functions
with weighted bounds. -/
theorem FwdBound.fwdEq [FiniteDimensional ℝ E] [BorelSpace E]
    (hμ : ∀ s ∈ Icc 0 T, IsProbabilityMeasure (μ s)) (hw : FwdWeak μ T)
    (he : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → FwdEq c b b' μ T f)
    {B : ℝ} {f : E → ℝ} (hf : FwdBound B f) : FwdEq c b b' μ T f := by
  obtain ⟨C, g, hg, hgc, hgf⟩ := hf.exists_cutoff
  have hge (n : ℕ) : FwdEq c b b' μ T (g n) := by
    obtain ⟨C', k, hk, hkc, h1, h2, h3, h4⟩ := exists_fwd_mollify c b b' (hg n).1 (hgc n)
    exact FwdEq.of_tendsto hμ hw (fun m ↦ (hk m).of_le (by simp))
      (fun m ↦ he _ (hk m) (hkc m)) h1 h2 h3 h4
  let S := ∑ i, |c i| * (‖b i‖ * ‖b' i‖)
  refine FwdEq.of_tendsto hμ hw (C := max C (S * C)) (fun n ↦ (hg n).1) hge
    (fun n x ↦ ((hg n).abs_le x).trans (le_max_left _ _))
    (fun n x ↦ ((hg n).abs_fwdOp_le c b b' x).trans (le_max_right _ _))
    (fun x ↦ tendsto_const_nhds.congr' ?_) (fun x ↦ tendsto_const_nhds.congr' ?_)
  · filter_upwards [hgf x] with n hn using hn.eq_of_nhds.symm
  · filter_upwards [hgf x] with n hn
    simp only [fwdOp, hn.fderiv.fderiv.eq_of_nhds]

private theorem FwdEq.sub_eq (hw : FwdWeak μ T) {B : ℝ} {f : E → ℝ} (hf : FwdBound B f)
    (he : FwdEq c b b' μ T f) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ∫ x, f x ∂μ t - ∫ x, f x ∂μ s = ∫ r in s..t, ∫ x, fwdOp c b b' f x ∂μ r := by
  have hc : ContinuousOn (fun r ↦ ∫ x, fwdOp c b b' f x ∂μ r) (Icc 0 T) :=
    hw _ (continuous_fwdOp c b b' hf.1) ⟨_, hf.abs_fwdOp_le c b b'⟩
  have hi {a : ℝ} (h0 : 0 ≤ a) (ha : a ≤ T) :
      IntervalIntegrable (fun r ↦ ∫ x, fwdOp c b b' f x ∂μ r) volume 0 a :=
    (hc.mono (Icc_subset_Icc_right ha)).intervalIntegrable_of_Icc h0
  rw [he t ⟨hs.trans hst, ht⟩, he s ⟨hs, hst.trans ht⟩, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (hi (hs.trans hst) ht) (hi hs (hst.trans ht))]

private theorem FwdEq.abs_sub_le (hμ : ∀ s ∈ Icc 0 T, IsProbabilityMeasure (μ s))
    (hw : FwdWeak μ T) {B D : ℝ} {f : E → ℝ} (hf : FwdBound B f)
    (hD : ∀ x, |fwdOp c b b' f x| ≤ D)
    (he : FwdEq c b b' μ T f) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    |∫ x, f x ∂μ t - ∫ x, f x ∂μ s| ≤ D * (t - s) := by
  rw [he.sub_eq hw hf hs hst ht, ← abs_of_nonneg (sub_nonneg.2 hst)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun r ↦ ∫ x, fwdOp c b b' f x ∂μ r) fun r hr ↦ ?_
  rw [uIoc_of_le hst] at hr
  have := hμ r ⟨hs.trans hr.1.le, hr.2.trans ht⟩
  exact fwd_abs_integral_le hD

/-- The time modulus in the duality argument. -/
private noncomputable def fwdMod (K D δ : ℝ) : ℝ := 2 * K * √√δ + 2 * D * √δ + K * √δ

private theorem fwdMod_tendsto (K D : ℝ) : Tendsto (fwdMod K D) (𝓝 0) (𝓝 0) := by
  have h : Continuous (fwdMod K D) := by unfold fwdMod; fun_prop
  simpa [fwdMod] using h.tendsto 0

section Main

variable [FiniteDimensional ℝ E] [BorelSpace E] {u : ℝ → E → ℝ} {B K : ℝ}

/-- The integral of the operator applied to `u_σ` moves by at most `2 K √ε + 2 D δ / ε`. -/
private theorem fwd_op_diff (hμ : ∀ s ∈ Icc 0 T, IsProbabilityMeasure (μ s)) (hw : FwdWeak μ T)
    (he : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → FwdEq c b b' μ T f)
    (hu : ∀ σ ∈ Icc 0 (T + 1), FwdBound B (u σ)) {D : ℝ}
    (hD : ∀ σ ∈ Icc 0 (T + 1), ∀ x, |fwdOp c b b' (u σ) x| ≤ D)
    (hstep : ∀ σ δ, 0 ≤ σ → 0 ≤ δ → σ + δ ≤ T + 1 → ∀ x,
      |u (σ + δ) x - u σ x - δ * fwdOp c b b' (u σ) x| ≤ K * (δ * √δ))
    {σ s t ε : ℝ} (hσ : σ ∈ Icc 0 T) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    |∫ x, fwdOp c b b' (u σ) x ∂μ t - ∫ x, fwdOp c b b' (u σ) x ∂μ s| ≤
      2 * K * √ε + 2 * D * (t - s) / ε := by
  have h1 : σ ∈ Icc 0 (T + 1) := ⟨hσ.1, by linarith [hσ.2]⟩
  have h2 : σ + ε ∈ Icc 0 (T + 1) := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have key (r : ℝ) (hr : r ∈ Icc 0 T) :
      |∫ x, u (σ + ε) x ∂μ r - ∫ x, u σ x ∂μ r - ε * ∫ x, fwdOp c b b' (u σ) x ∂μ r| ≤
        K * (ε * √ε) := by
    have := hμ r hr
    have i1 := fwd_integrable (ν := μ r) (hu _ h2).1.continuous (hu _ h2).abs_le
    have i2 := fwd_integrable (ν := μ r) (hu _ h1).1.continuous (hu _ h1).abs_le
    have i3 := fwd_integrable (ν := μ r) (continuous_fwdOp c b b' (hu _ h1).1) (hD _ h1)
    exact fwd_step_integral i1 i2 i3 (hstep σ ε hσ.1 hε.le h2.2)
  have k1 := key t ⟨hs.trans hst, ht⟩
  have k2 := key s ⟨hs, hst.trans ht⟩
  have d1 := FwdEq.abs_sub_le hμ hw (hu _ h1) (hD _ h1) ((hu _ h1).fwdEq hμ hw he) hs hst ht
  have d2 := FwdEq.abs_sub_le hμ hw (hu _ h2) (hD _ h2) ((hu _ h2).fwdEq hμ hw he) hs hst ht
  have hfin : ε * |∫ x, fwdOp c b b' (u σ) x ∂μ t - ∫ x, fwdOp c b b' (u σ) x ∂μ s| ≤
      ε * (2 * K * √ε) + 2 * D * (t - s) := by
    rw [← abs_of_pos hε, ← abs_mul, abs_of_pos hε, abs_le]
    rw [abs_le] at k1 k2 d1 d2
    constructor <;> linarith only [k1.1, k1.2, k2.1, k2.2, d1.1, d1.2, d2.1, d2.2]
  have : ε * (2 * K * √ε + 2 * D * (t - s) / ε) = ε * (2 * K * √ε) + 2 * D * (t - s) := by
    field_simp
  exact le_of_mul_le_mul_left (hfin.trans this.ge) hε

private theorem fwd_increment (hμ : ∀ s ∈ Icc 0 T, IsProbabilityMeasure (μ s)) (hw : FwdWeak μ T)
    (he : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → FwdEq c b b' μ T f)
    (hu : ∀ σ ∈ Icc 0 (T + 1), FwdBound B (u σ)) {D : ℝ}
    (hD : ∀ σ ∈ Icc 0 (T + 1), ∀ x, |fwdOp c b b' (u σ) x| ≤ D)
    (hstep : ∀ σ δ, 0 ≤ σ → 0 ≤ δ → σ + δ ≤ T + 1 → ∀ x,
      |u (σ + δ) x - u σ x - δ * fwdOp c b b' (u σ) x| ≤ K * (δ * √δ))
    {s s' t : ℝ} (hs : 0 ≤ s) (hss : s < s') (hs' : s' ≤ t) (ht : t ≤ T) (h1 : s' - s ≤ 1) :
    |∫ x, u (t - s') x ∂μ s' - ∫ x, u (t - s) x ∂μ s| ≤ (s' - s) * fwdMod K D (s' - s) := by
  let σ := t - s'
  let δ := s' - s
  have hδ : 0 < δ := sub_pos.2 hss
  have hσ : σ ∈ Icc 0 T := ⟨sub_nonneg.2 hs', by dsimp only [σ]; linarith⟩
  have hσ1 : σ ∈ Icc 0 (T + 1) := ⟨hσ.1, by linarith [hσ.2]⟩
  have hσδ : σ + δ ∈ Icc 0 (T + 1) := ⟨by linarith [hσ.1], by dsimp only [σ, δ]; linarith⟩
  have hts : t - s = σ + δ := by dsimp only [σ, δ]; ring
  have hsT : s ∈ Icc 0 T := ⟨hs, by linarith⟩
  have := hμ s hsT
  have hE := (hu _ hσ1).fwdEq hμ hw he
  let F (r : ℝ) := ∫ x, fwdOp c b b' (u σ) x ∂μ r
  have hFc : ContinuousOn F (Icc 0 T) :=
    hw _ (continuous_fwdOp c b b' (hu _ hσ1).1) ⟨D, hD _ hσ1⟩
  have hFi : IntervalIntegrable F volume s s' :=
    (hFc.mono (Icc_subset_Icc hs (hs'.trans ht))).intervalIntegrable_of_Icc hss.le
  have i1 := fwd_integrable (ν := μ s) (hu _ hσδ).1.continuous (hu _ hσδ).abs_le
  have i2 := fwd_integrable (ν := μ s) (hu _ hσ1).1.continuous (hu _ hσ1).abs_le
  have i3 := fwd_integrable (ν := μ s) (continuous_fwdOp c b b' (hu _ hσ1).1) (hD _ hσ1)
  have e1 : |∫ x, u (σ + δ) x ∂μ s - ∫ x, u σ x ∂μ s - δ * F s| ≤ K * (δ * √δ) :=
    fwd_step_integral i1 i2 i3 (hstep σ δ hσ.1 hδ.le hσδ.2)
  have e2 : |∫ x, u σ x ∂μ s' - ∫ x, u σ x ∂μ s - δ * F s| ≤
      (2 * K * √√δ + 2 * D * √δ) * δ := by
    have hc : δ * F s = ∫ _ in s..s', F s := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hE.sub_eq hw (hu _ hσ1) hs hss.le (hs'.trans ht), hc,
      ← intervalIntegral.integral_sub hFi intervalIntegrable_const,
      show (δ : ℝ) = |s' - s| from (abs_of_pos hδ).symm]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (f := fun r ↦ F r - F s)
      fun r hr ↦ ?_
    rw [uIoc_of_le hss.le] at hr
    have h := fwd_op_diff hμ hw he hu hD hstep hσ hs hr.1.le (hr.2.trans (hs'.trans ht))
      (Real.sqrt_pos.2 hδ) (Real.sqrt_le_one.2 h1)
    refine h.trans ?_
    rw [abs_of_pos (sub_pos.2 hss)]
    have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD _ hσ1 0)
    have h3 : 2 * D * (r - s) / √δ ≤ 2 * D * √δ := by
      rw [div_le_iff₀ (Real.sqrt_pos.2 hδ), mul_assoc (2 * D), Real.mul_self_sqrt hδ.le]
      exact mul_le_mul_of_nonneg_left (by dsimp only [δ]; linarith [hr.2]) (by positivity)
    exact add_le_add_right h3 _
  rw [hts]
  rw [abs_le] at e1 e2 ⊢
  change -(δ * fwdMod K D δ) ≤ _ ∧ _ ≤ δ * fwdMod K D δ
  unfold fwdMod
  constructor <;> linarith only [e1.1, e1.2, e2.1, e2.2]

/-- Duality: if `u` has uniform weighted bounds and `u_{σ+δ} = u_σ + δ L u_σ + O(δ^{3/2})`, then
`∫ u_0 dμ_t = ∫ u_t dμ_0` for every solution `μ` of the forward equation of `L`. -/
theorem fwd_duality (hμ : ∀ s ∈ Icc 0 T, IsProbabilityMeasure (μ s)) (hw : FwdWeak μ T)
    (he : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → FwdEq c b b' μ T f)
    (hu : ∀ σ ∈ Icc 0 (T + 1), FwdBound B (u σ))
    (hstep : ∀ σ δ, 0 ≤ σ → 0 ≤ δ → σ + δ ≤ T + 1 → ∀ x,
      |u (σ + δ) x - u σ x - δ * fwdOp c b b' (u σ) x| ≤ K * (δ * √δ))
    {t : ℝ} (ht : t ∈ Icc 0 T) : ∫ x, u 0 x ∂μ t = ∫ x, u t x ∂μ 0 := by
  let D := (∑ i, |c i| * (‖b i‖ * ‖b' i‖)) * B
  have hD (σ) (hσ : σ ∈ Icc 0 (T + 1)) (x : E) : |fwdOp c b b' (u σ) x| ≤ D :=
    (hu σ hσ).abs_fwdOp_le c b b' x
  let h (s : ℝ) := ∫ x, u (t - s) x ∂μ s
  have hinc {s s' : ℝ} (hs : 0 ≤ s) (hss : s < s') (hs' : s' ≤ t) (h1 : s' - s ≤ 1) :
      |h s' - h s| ≤ (s' - s) * fwdMod K D (s' - s) :=
    fwd_increment hμ hw he hu hD hstep hs hss hs' ht.2 h1
  have hdiff (s : ℝ) : Tendsto (fun r ↦ |r - s|) (𝓝 s) (𝓝 0) := by
    have : Continuous fun r ↦ |r - s| := by fun_prop
    simpa using this.tendsto s
  have hmod (s : ℝ) : Tendsto (fun r ↦ fwdMod K D |r - s|) (𝓝 s) (𝓝 0) :=
    (fwdMod_tendsto K D).comp (hdiff s)
  have hcont : ContinuousOn h (Icc 0 t) := by
    intro s hs
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) ?_ ((mul_zero (0 : ℝ) ▸ (hdiff s).mul (hmod s)).mono_left nhdsWithin_le_nhds))
    have hnear : ∀ᶠ r in 𝓝[Icc 0 t] s, |r - s| < 1 :=
      nhdsWithin_le_nhds ((hdiff s).eventually_lt_const one_pos)
    filter_upwards [hnear, self_mem_nhdsWithin] with r hr hrt
    rcases lt_trichotomy r s with hlt | rfl | hlt
    · rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt)] at hr ⊢
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact hinc hrt.1 hlt hs.2 hr.le
    · simp
    · rw [abs_of_pos (sub_pos.2 hlt)] at hr ⊢
      exact hinc hs.1 hlt hrt.2 hr.le
  have hderiv (s : ℝ) (hs : s ∈ Ico 0 t) : HasDerivWithinAt h 0 (Ici s) s := by
    rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (by simp)]
    refine squeeze_zero_norm' ?_ ((hmod s).mono_left nhdsWithin_le_nhds)
    have hnear : ∀ᶠ r in 𝓝[>] s, |r - s| < 1 :=
      nhdsWithin_le_nhds ((hdiff s).eventually_lt_const one_pos)
    filter_upwards [hnear, Ioo_mem_nhdsGT hs.2] with r hr hrt
    have h0 : 0 < r - s := sub_pos.2 hrt.1
    rw [abs_of_pos h0] at hr ⊢
    rw [slope_def_field, norm_div, Real.norm_of_nonneg h0.le, div_le_iff₀ h0, mul_comm]
    exact hinc hs.1 hrt.1 hrt.2.le hr.le
  have := constant_of_has_deriv_right_zero hcont hderiv t ⟨ht.1, le_rfl⟩
  simpa only [h, sub_self, sub_zero] using this

end Main

end IntermittentField
