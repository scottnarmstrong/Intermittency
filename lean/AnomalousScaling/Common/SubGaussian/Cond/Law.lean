module

public import AnomalousScaling.Common.SubGaussian.Cond.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import AnomalousScaling.Common.SubGaussian.Moments
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The conditional law of a function of an independent variable

If `W` is independent of the σ-algebra `m`, the conditional law of `Φ(ω, W)` given `m` is the law
of `Φ(ω₀, W)` with `ω₀` frozen (AZ uses this in Sections 9, 12 and 13). Here `Φ` is measurable
with respect to the product of `m` and the σ-algebra of the values of `W`. In particular the
conditional `ψ₂` bound of `AnomalousScaling.SubGaussian.CondPsi2Le` is a bound on the `ψ₂` norm of
`Φ(ω₀, W)` for almost every `ω₀`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace AnomalousScaling.SubGaussian

variable {Ω β E : Type*} {m mΩ : MeasurableSpace Ω} {mβ : MeasurableSpace β} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {W : Ω → β}

section Pair

variable {α : Type*} {mα : MeasurableSpace α} {X : Ω → α}

private theorem measurable_lintegral_pair (hW : Measurable W) {f : α × β → ℝ≥0∞}
    (hf : Measurable f) : Measurable fun x => ∫⁻ ω, f (x, W ω) ∂μ := by
  have e : (fun x => ∫⁻ ω, f (x, W ω) ∂μ) = fun x => ∫⁻ w, f (x, w) ∂μ.map W :=
    funext fun x => (lintegral_map (hf.comp measurable_prodMk_left) hW).symm
  rw [e]
  exact hf.lintegral_prod_right'

private theorem lintegral_pair (hX : Measurable X) (hW : Measurable W) (hind : X ⟂ᵢ[μ] W)
    {f : α × β → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (X ω, W ω) ∂μ = ∫⁻ ω₀, ∫⁻ ω, f (X ω₀, W ω) ∂μ ∂μ := by
  rw [← lintegral_map hf (hX.prodMk hW), (indepFun_iff_map_prod_eq_prod_map_map
      hX.aemeasurable hW.aemeasurable).1 hind, lintegral_prod _ hf.aemeasurable,
    ← lintegral_map (measurable_lintegral_pair hW hf) hX]
  exact lintegral_congr fun x => lintegral_map (hf.comp measurable_prodMk_left) hW

private theorem integral_pair [NormedAddCommGroup E] [NormedSpace ℝ E] (hX : Measurable X)
    (hW : Measurable W) (hind : X ⟂ᵢ[μ] W) {f : α × β → E} (hf : StronglyMeasurable f)
    (hi : Integrable (fun ω => f (X ω, W ω)) μ) :
    Integrable (fun ω₀ => ∫ ω, f (X ω₀, W ω) ∂μ) μ ∧
      ∫ ω, f (X ω, W ω) ∂μ = ∫ ω₀, ∫ ω, f (X ω₀, W ω) ∂μ ∂μ := by
  have hlaw := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hW.aemeasurable).1 hind
  have hg : (fun x => ∫ w, f (x, w) ∂μ.map W) = fun x => ∫ ω, f (x, W ω) ∂μ :=
    funext fun x => integral_map hW.aemeasurable
      (hf.comp_measurable measurable_prodMk_left).aestronglyMeasurable
  have hgm : StronglyMeasurable fun x => ∫ ω, f (x, W ω) ∂μ := hg ▸ hf.integral_prod_right'
  have hfi : Integrable f ((μ.map X).prod (μ.map W)) := by
    rw [← hlaw, integrable_map_measure hf.aestronglyMeasurable (hX.prodMk hW).aemeasurable]
    exact hi
  have hgi := hfi.integral_prod_left
  rw [hg] at hgi
  refine ⟨(integrable_map_measure hgm.aestronglyMeasurable hX.aemeasurable).1 hgi, ?_⟩
  rw [← integral_map (hX.prodMk hW).aemeasurable hf.aestronglyMeasurable, hlaw,
    integral_prod f hfi, hg, integral_map hX.aemeasurable hgm.aestronglyMeasurable]

end Pair

omit [IsProbabilityMeasure μ] in
private theorem indepFun_id_of_indep (hind : Indep m (mβ.comap W) μ) :
    @IndepFun Ω Ω β mΩ m mβ id W μ :=
  (@IndepFun_iff_Indep Ω Ω β mΩ m mβ id W μ).2 (by rwa [MeasurableSpace.comap_id])

/-- Freezing the `m`-variable: the conditional expectation given `m` of a function of `ω` and of
a variable `W` independent of `m` is the integral over `W`. -/
theorem condLExp_comp_of_indep (hm : m ≤ mΩ) (hW : Measurable W)
    (hind : Indep m (mβ.comap W) μ) {f : Ω × β → ℝ≥0∞} (hf : Measurable[m.prod mβ] f) :
    μ⁻[fun ω => f (ω, W ω) | m] =ᵐ[μ] fun ω₀ => ∫⁻ ω, f (ω₀, W ω) ∂μ := by
  have hg : Measurable[m] fun ω₀ => ∫⁻ ω, f (ω₀, W ω) ∂μ :=
    measurable_lintegral_pair (mα := m) hW hf
  refine (ae_eq_condLExp hm μ _ hg fun s hs => ?_).symm
  have h := lintegral_pair (mα := m) (X := id) (measurable_id'' hm) hW
    (indepFun_id_of_indep hind) (hf.indicator (measurable_fst hs))
  have e (ω₀ : Ω) : ∫⁻ ω, (Prod.fst ⁻¹' s).indicator f (ω₀, W ω) ∂μ
      = s.indicator (fun ω₀ => ∫⁻ ω, f (ω₀, W ω) ∂μ) ω₀ := by
    by_cases hs : ω₀ ∈ s <;> simp [hs]
  simp only [id_eq, e] at h
  rw [← lintegral_indicator (hm s hs), ← lintegral_indicator (hm s hs), ← h]
  rfl

/-- Fubini's theorem for the same situation, on an `m`-measurable set. -/
theorem setIntegral_comp_of_indep [NormedAddCommGroup E] [NormedSpace ℝ E] (hm : m ≤ mΩ)
    (hW : Measurable W) (hind : Indep m (mβ.comap W) μ) {Φ : Ω × β → E}
    (hΦ : StronglyMeasurable[m.prod mβ] Φ) {s : Set Ω} (hs : MeasurableSet[m] s)
    (hi : IntegrableOn (fun ω => Φ (ω, W ω)) s μ) :
    IntegrableOn (fun ω₀ => ∫ ω, Φ (ω₀, W ω) ∂μ) s μ ∧
      ∫ ω in s, Φ (ω, W ω) ∂μ = ∫ ω₀ in s, ∫ ω, Φ (ω₀, W ω) ∂μ ∂μ := by
  have h := integral_pair (mα := m) (X := id) (measurable_id'' hm) hW
    (indepFun_id_of_indep hind) (hΦ.indicator (measurable_fst hs))
    ((integrable_indicator_iff (hm s hs)).2 hi)
  have e (ω₀ : Ω) : ∫ ω, (Prod.fst ⁻¹' s).indicator Φ (ω₀, W ω) ∂μ
      = s.indicator (fun ω₀ => ∫ ω, Φ (ω₀, W ω) ∂μ) ω₀ := by
    by_cases hs : ω₀ ∈ s <;> simp [hs]
  have e' : (fun ω => (Prod.fst ⁻¹' s).indicator Φ (ω, W ω))
      = s.indicator fun ω => Φ (ω, W ω) := rfl
  simp only [id_eq, e] at h
  rw [e', integral_indicator (hm s hs), integral_indicator (hm s hs),
    integrable_indicator_iff (hm s hs)] at h
  exact h

/-- The conditional `ψ₂` bound for `Φ(ω, W)` with `W` independent of `m` is the bound for the
`ψ₂` norm under the conditional law, which is the law of `Φ(ω₀, W)`. -/
theorem condPsi2Le_comp_iff [NormedAddCommGroup E] (hm : m ≤ mΩ) (hW : Measurable W)
    (hind : Indep m (mβ.comap W) μ) {Φ : Ω × β → E} (hΦ : StronglyMeasurable[m.prod mβ] Φ)
    {a : Ω → ℝ} :
    CondPsi2Le (fun ω => Φ (ω, W ω)) a m μ ↔ Measurable[m] a ∧
      ∀ᵐ ω₀ ∂μ, 0 ≤ a ω₀ ∧ psi2Norm (fun ω => Φ (ω₀, W ω)) μ ≤ ENNReal.ofReal (a ω₀) := by
  refine and_congr_right fun ha => ?_
  have hn : Measurable[m.prod mβ] fun p => ‖Φ p‖ := hΦ.norm.measurable
  have haf : Measurable[m.prod mβ] fun p : Ω × β => a p.1 := ha.comp measurable_fst
  -- the exponential moment, frozen
  have hf : Measurable[m.prod mβ] fun p : Ω × β =>
      ENNReal.ofReal (Real.exp (‖Φ p‖ ^ 2 / a p.1 ^ 2)) :=
    ((hn.pow_const 2).div (haf.pow_const 2)).exp.ennreal_ofReal
  have hexp := condLExp_comp_of_indep hm hW hind hf
  -- the degeneracy on `a = 0`, frozen
  set z : Ω × β → ℝ≥0∞ := {p | a p.1 = 0}.indicator fun p => ENNReal.ofReal ‖Φ p‖ with hz
  have hzm : Measurable[m.prod mβ] z :=
    hn.ennreal_ofReal.indicator (haf (measurableSet_singleton 0))
  have haΩ : Measurable a := ha.mono hm le_rfl
  have hpair : @Measurable Ω (Ω × β) mΩ (m.prod mβ) fun ω => (ω, W ω) :=
    (measurable_id'' hm).prodMk hW
  have hzΩ : Measurable fun ω => z (ω, W ω) := hzm.comp hpair
  have hzg := condLExp_comp_of_indep hm hW hind hzm
  have hzero : (∀ᵐ ω ∂μ, z (ω, W ω) = 0) ↔ ∀ᵐ ω₀ ∂μ, ∫⁻ ω, z (ω₀, W ω) ∂μ = 0 := by
    have hgm : Measurable fun ω₀ => ∫⁻ ω, z (ω₀, W ω) ∂μ :=
      (measurable_lintegral_pair (mα := m) hW hzm).mono hm le_rfl
    refine (lintegral_eq_zero_iff hzΩ).symm.trans (Iff.trans ?_ (lintegral_eq_zero_iff hgm))
    rw [← lintegral_condLExp hm μ fun ω => z (ω, W ω), lintegral_congr_ae hzg]
  -- the two conditions at a frozen point
  have key (ω₀ : Ω) (h0 : 0 ≤ a ω₀) :
      (∫⁻ ω, z (ω₀, W ω) ∂μ = 0 ∧
        ∫⁻ ω, ENNReal.ofReal (Real.exp (‖Φ (ω₀, W ω)‖ ^ 2 / a ω₀ ^ 2)) ∂μ ≤ 2) ↔
      psi2Norm (fun ω => Φ (ω₀, W ω)) μ ≤ ENNReal.ofReal (a ω₀) := by
    have hsm : StronglyMeasurable fun ω => Φ (ω₀, W ω) :=
      (hΦ.comp_measurable measurable_prodMk_left).comp_measurable hW
    rcases h0.eq_or_lt with h | h
    · have e : (fun ω => z (ω₀, W ω)) = fun ω => ‖Φ (ω₀, W ω)‖ₑ :=
        funext fun ω => by simp [hz, ← h, ofReal_norm]
      rw [e, ← h, ENNReal.ofReal_zero, nonpos_iff_eq_zero,
        psi2Norm_eq_zero_iff hsm.aestronglyMeasurable, lintegral_eq_zero_iff hsm.enorm]
      simp only [Filter.EventuallyEq, Pi.zero_apply, enorm_eq_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, div_zero, Real.exp_zero, ENNReal.ofReal_one, lintegral_const,
        measure_univ, mul_one, Nat.one_le_ofNat, and_true]
    · have e : (fun ω => z (ω₀, W ω)) = fun _ => 0 := funext fun ω => by simp [hz, h.ne']
      rw [e, lintegral_zero]
      simp only [true_and]
      exact ⟨psi2Norm_le_of_lintegral_le h,
        lintegral_exp_sq_le_two_of_le hsm.aestronglyMeasurable h⟩
  have hz' : (∀ᵐ ω ∂μ, 0 ≤ a ω ∧ (a ω = 0 → ‖Φ (ω, W ω)‖ = 0)) ↔
      (∀ᵐ ω ∂μ, 0 ≤ a ω) ∧ ∀ᵐ ω ∂μ, z (ω, W ω) = 0 := by
    rw [Filter.eventually_and]
    refine and_congr_right' (Filter.eventually_congr (.of_forall fun ω => ?_))
    simp [hz, Set.indicator_apply_eq_zero]
  rw [hz', hzero]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    filter_upwards [h0, h1, h2, hexp] with ω₀ h0 h1 h2 h3
    exact ⟨h0, (key ω₀ h0).1 ⟨h1, h3 ▸ h2⟩⟩
  · intro h
    refine ⟨⟨h.mono fun _ h => h.1, h.mono fun ω₀ h => ((key ω₀ h.1).2 h.2).1⟩, ?_⟩
    filter_upwards [h, hexp] with ω₀ h h3
    rw [h3]
    exact ((key ω₀ h.1).2 h.2).2

end AnomalousScaling.SubGaussian
