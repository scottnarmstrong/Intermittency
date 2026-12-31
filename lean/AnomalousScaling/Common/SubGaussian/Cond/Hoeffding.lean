module

public import AnomalousScaling.Common.SubGaussian.Cond.Law
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import AnomalousScaling.Common.SubGaussian.Hoeffding
import AnomalousScaling.Common.SubGaussian.Moments
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Conditional Hoeffding inequality

AZ, Lemma `l.pre.shell`(b), last sentence, in the generality of its uses: variables `Yᵢ`, each
measurable with respect to `m` and its own piece `Wᵢ`, where the pieces are independent of each
other and jointly independent of `m`. If each `Yᵢ` is centred given `m` and has conditional `ψ₂`
norm at most `aᵢ`, then `∑ Yᵢ` is centred given `m` with conditional `ψ₂` norm at most
`(48 ∑ aᵢ²)^{1/2}`. Since the conclusion contains both hypotheses, it can be iterated (AZ,
Section 9: first over the cells of one shell, then over the shells).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace AnomalousScaling.SubGaussian

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `X` is centred given `m`: its integral vanishes on every `m`-measurable set on which it is
integrable. `X` need not be integrable on the whole space. -/
@[expose] def CondCentred (X : Ω → E) (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) : Prop :=
  ∀ s, MeasurableSet[m] s → IntegrableOn X s μ → ∫ ω in s, X ω ∂μ = 0

variable {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [NormedSpace ℝ E] in
/-- A variable with a conditional bound is integrable where the bound is bounded. -/
private theorem integrableOn_of_condPsi2Le (hm : m ≤ mΩ) {X : Ω → E} {a : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (ha : CondPsi2Le X a m μ) (n : ℕ) :
    IntegrableOn X {ω | a ω ≤ n} μ := by
  have hs : MeasurableSet[m] {ω | a ω ≤ n} := (ha.1 : Measurable[m] a) measurableSet_Iic
  refine ⟨hX.restrict, ?_⟩
  have h1 := ha.condLExp_enorm_rpow_le hm hX le_rfl
  simp only [ENNReal.rpow_one, Real.sqrt_one, mul_one] at h1
  rw [hasFiniteIntegral_iff_enorm, ← setLIntegral_condLExp hm μ _ hs]
  refine lt_of_le_of_lt (b := ∫⁻ _ in {ω | a ω ≤ n}, ENNReal.ofReal (2 * n) ∂μ)
    (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem (hm _ hs)] with ω h1 hn
    exact h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hn zero_le_two))
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

variable {β : Type*} {mβ : MeasurableSpace β} {W : Ω → β}

/-- `Φ(ω, W)`, with `W` independent of `m`, is centred given `m` if its conditional mean, the mean
of `Φ(ω₀, W)`, vanishes for almost every `ω₀`. -/
theorem condCentred_comp_of_indep (hm : m ≤ mΩ) (hW : Measurable W)
    (hind : Indep m (mβ.comap W) μ) {Φ : Ω × β → E} (hΦ : StronglyMeasurable[m.prod mβ] Φ)
    (h : ∀ᵐ ω₀ ∂μ, ∫ ω, Φ (ω₀, W ω) ∂μ = 0) :
    CondCentred (fun ω => Φ (ω, W ω)) m μ := fun s hs hi => by
  rw [(setIntegral_comp_of_indep hm hW hind hΦ hs hi).2,
    integral_congr_ae (ae_restrict_of_ae h), integral_zero]

private theorem stronglyMeasurable_integral_pair {α : Type*} {mα : MeasurableSpace α}
    (hW : Measurable W) {Φ : α × β → ℝ} (hΦ : StronglyMeasurable Φ) :
    StronglyMeasurable fun x => ∫ ω, Φ (x, W ω) ∂μ := by
  have e : (fun x => ∫ ω, Φ (x, W ω) ∂μ) = fun x => ∫ w, Φ (x, w) ∂μ.map W := funext fun x => by
    have hsm : StronglyMeasurable fun w => Φ (x, w) := hΦ.comp_measurable measurable_prodMk_left
    exact (integral_map hW.aemeasurable hsm.aestronglyMeasurable).symm
  rw [e]
  exact hΦ.integral_prod_right'

private theorem integral_frozen_eq_zero (hm : m ≤ mΩ) (hW : Measurable W)
    (hind : Indep m (mβ.comap W) μ) {Φ : Ω × β → ℝ} (hΦ : StronglyMeasurable[m.prod mβ] Φ)
    {a : Ω → ℝ} (ha : CondPsi2Le (fun ω => Φ (ω, W ω)) a m μ)
    (h0 : CondCentred (fun ω => Φ (ω, W ω)) m μ) : ∀ᵐ ω₀ ∂μ, ∫ ω, Φ (ω₀, W ω) ∂μ = 0 := by
  have hpair : @Measurable Ω (Ω × β) mΩ (m.prod mβ) fun ω => (ω, W ω) :=
    (measurable_id'' hm).prodMk hW
  have hY : StronglyMeasurable fun ω => Φ (ω, W ω) := hΦ.comp_measurable hpair
  have ham : Measurable[m] a := ha.1
  set g := fun ω₀ => ∫ ω, Φ (ω₀, W ω) ∂μ with hg
  have hgm : StronglyMeasurable[m] g :=
    stronglyMeasurable_integral_pair (mα := m) hW hΦ
  have hs (n : ℕ) : MeasurableSet[m] {ω | a ω ≤ n} := ham measurableSet_Iic
  have hi := integrableOn_of_condPsi2Le hm hY.aestronglyMeasurable ha
  have hn (n : ℕ) : ∀ᵐ ω ∂μ, {ω | a ω ≤ n}.indicator g ω = 0 := by
    have hgi := (setIntegral_comp_of_indep hm hW hind hΦ (hs n) (hi n)).1
    have hsm : StronglyMeasurable[m] ({ω | a ω ≤ n}.indicator g) := hgm.indicator (hs n)
    refine ae_eq_of_ae_eq_trim (hm := hm)
      (Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero
        (((integrable_indicator_iff (hm _ (hs n))).2 hgi).trim hm hsm) fun t ht _ => ?_)
    have hit := (hi n).mono_set (Set.inter_subset_right (s := t))
    rw [← setIntegral_trim hm hsm ht, setIntegral_indicator (hm _ (hs n)),
      ← (setIntegral_comp_of_indep hm hW hind hΦ (ht.inter (hs n)) hit).2]
    exact h0 _ (ht.inter (hs n)) hit
  filter_upwards [ae_all_iff.2 hn] with ω h
  obtain ⟨n, hn⟩ := exists_nat_ge (a ω)
  simpa [Set.indicator_of_mem (show ω ∈ {ω | a ω ≤ n} from hn)] using h n

/-- **Conditional Hoeffding inequality** (AZ, Lemma `l.pre.shell`(b), the conditional form of
Lemma 5.8(b)). -/
theorem condPsi2Le_sum_of_iIndepFun (hm : m ≤ mΩ) {ι : Type*} {β : ι → Type*}
    [mβ : ∀ i, MeasurableSpace (β i)] {W : ∀ i, Ω → β i} (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun W μ) (hmW : Indep m (⨆ i, (mβ i).comap (W i)) μ) (s : Finset ι)
    {Y a : ι → Ω → ℝ} (hY : ∀ i ∈ s, Measurable[m ⊔ (mβ i).comap (W i)] (Y i))
    (h0 : ∀ i ∈ s, CondCentred (Y i) m μ) (ha : ∀ i ∈ s, CondPsi2Le (Y i) (a i) m μ) :
    CondPsi2Le (fun ω => ∑ i ∈ s, Y i ω) (fun ω => √(48 * ∑ i ∈ s, a i ω ^ 2)) m μ ∧
      CondCentred (fun ω => ∑ i ∈ s, Y i ω) m μ := by
  -- each `Yᵢ` is a function of `ω`, seen through `m`, and of `Wᵢ`
  have hrep (i : ι) : ∃ Φ : Ω × β i → ℝ, Measurable[m.prod (mβ i)] Φ ∧
      (i ∈ s → Y i = fun ω => Φ (ω, W i ω)) := by
    by_cases hi : i ∈ s
    · have e : (m.prod (mβ i)).comap (fun ω => (ω, W i ω)) = m ⊔ (mβ i).comap (W i) := by
        rw [MeasurableSpace.prod, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp,
          MeasurableSpace.comap_comp]
        exact congrArg (· ⊔ (mβ i).comap (W i)) MeasurableSpace.comap_id
      obtain ⟨Φ, hΦ, h⟩ := Measurable.exists_eq_measurable_comp (mY := m.prod (mβ i))
        (f := fun ω => (ω, W i ω)) (e ▸ hY i hi)
      exact ⟨Φ, hΦ, fun _ => h⟩
    · exact ⟨fun _ => 0, measurable_const, fun h => absurd h hi⟩
  choose Φ hΦ hrep using hrep
  have hmWi (i : ι) : Indep m ((mβ i).comap (W i)) μ :=
    indep_of_indep_of_le_right hmW (le_iSup (fun i => (mβ i).comap (W i)) i)
  have h1 : ∀ᵐ ω₀ ∂μ, ∀ i ∈ s, (0 ≤ a i ω₀ ∧
      psi2Norm (fun ω => Φ i (ω₀, W i ω)) μ ≤ ENNReal.ofReal (a i ω₀)) ∧
      ∫ ω, Φ i (ω₀, W i ω) ∂μ = 0 := by
    refine (Filter.eventually_all_finset s).2 fun i hi => ?_
    have ha' := ha i hi
    have h0' := h0 i hi
    rw [hrep i hi] at ha' h0'
    exact ((condPsi2Le_comp_iff hm (hW i) (hmWi i) (hΦ i).stronglyMeasurable).1 ha').2.and
      (integral_frozen_eq_zero hm (hW i) (hmWi i) (hΦ i).stronglyMeasurable ha' h0')
  -- the sum is a function of `ω` and of the family of the pieces
  set V := fun ω i => W i ω with hV
  have hVm : Measurable V := Measurable.of_eval hW
  have hmV : Indep m (MeasurableSpace.pi.comap V) μ := by
    have e : MeasurableSpace.pi.comap V = ⨆ i, (mβ i).comap (W i) := by
      simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      rfl
    rwa [e]
  set Ψ : Ω × (∀ i, β i) → ℝ := fun p => ∑ i ∈ s, Φ i (p.1, p.2 i) with hΨ
  have hΨm : StronglyMeasurable[m.prod MeasurableSpace.pi] Ψ :=
    (Finset.measurable_sum s fun i _ => (hΦ i).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).stronglyMeasurable
  have esum : (fun ω => ∑ i ∈ s, Y i ω) = fun ω => Ψ (ω, V ω) :=
    funext fun ω => Finset.sum_congr rfl fun i hi => congrFun (hrep i hi) ω
  -- Hoeffding's inequality for the conditional law
  have h2 : ∀ᵐ ω₀ ∂μ, psi2Norm (fun ω => Ψ (ω₀, V ω)) μ
      ≤ ENNReal.ofReal √(48 * ∑ i ∈ s, a i ω₀ ^ 2) ∧ ∫ ω, Ψ (ω₀, V ω) ∂μ = 0 := by
    filter_upwards [h1] with ω₀ h
    have hZm (i : ι) : Measurable fun w => Φ i (ω₀, w) := (hΦ i).comp measurable_prodMk_left
    have hZ : iIndepFun (fun i ω => Φ i (ω₀, W i ω)) μ :=
      hind.comp (fun i w => Φ i (ω₀, w)) hZm
    have hZa (i : ι) : AEMeasurable (fun ω => Φ i (ω₀, W i ω)) μ :=
      ((hZm i).comp (hW i)).aemeasurable
    constructor
    · refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
      refine (psi2Norm_sum_sq_le_of_iIndepFun hZ s (fun i _ => hZa i)
        fun i hi => (h i hi).2).trans ?_
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
      refine mul_le_mul_right (Finset.sum_le_sum fun i hi => ?_) _
      rw [ENNReal.ofReal_pow (h i hi).1.1]
      exact pow_le_pow_left' (h i hi).1.2 2
    · have hZi : ∀ i ∈ s, Integrable (fun ω => Φ i (ω₀, W i ω)) μ := fun i hi => by
        refine ⟨(hZa i).aestronglyMeasurable, ?_⟩
        have := (eLpNorm'_le_psi2Norm (μ := μ) (X := fun ω => Φ i (ω₀, W i ω)) le_rfl).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            ((h i hi).1.2.trans_lt ENNReal.ofReal_lt_top))
        simpa [hasFiniteIntegral_iff_enorm, eLpNorm'_eq_lintegral_enorm] using this
      refine (integral_finsetSum s hZi).trans (Finset.sum_eq_zero fun i hi => (h i hi).2)
  rw [esum]
  refine ⟨(condPsi2Le_comp_iff hm hVm hmV hΨm).2 ⟨?_, h2.mono fun ω₀ h =>
    ⟨Real.sqrt_nonneg _, h.1⟩⟩, condCentred_comp_of_indep hm hVm hmV hΨm (h2.mono fun _ h => h.2)⟩
  exact ((Finset.measurable_sum s fun i hi =>
    ((ha i hi).1 : Measurable[m] (a i)).pow_const 2).const_mul 48).sqrt

end AnomalousScaling.SubGaussian
