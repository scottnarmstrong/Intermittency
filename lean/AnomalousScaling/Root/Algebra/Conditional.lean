module

public import AnomalousScaling.Root.Algebra.Expansion
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Conditional moments of root expansions

AZ Lemma 7.3(c), Section 07, lines 134 and 204–210. The conditional expectation
is the nonnegative Lebesgue conditional expectation, allowing infinite moments.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace AnomalousScaling.Root.Algebra.Expansion

noncomputable section

private theorem condLExp_comp_independent {Ω L U : Type*}
    [MeasurableSpace Ω] [MeasurableSpace L] [MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → L} {V : Ω → U}
    (hX : Measurable X) (hV : Measurable V) (hind : IndepFun X V μ)
    {f : L × U → ℝ≥0∞} (hf : Measurable f) :
    condLExp (MeasurableSpace.comap X inferInstance) μ (fun ω => f (X ω, V ω)) =ᵐ[μ]
      fun ω => ∫⁻ v, f (X ω, v) ∂μ.map V := by
  have hp := hind.map_prod_eq_prod_map_map hX.aemeasurable hV.aemeasurable
  have hm := hf.lintegral_prod_right' (ν := μ.map V)
  refine (ae_eq_condLExp hX.comap_le μ _ (hm.comp (comap_measurable X))
    fun s hs => ?_).symm
  obtain ⟨t, ht, rfl⟩ := hs
  change (∫⁻ ω in X ⁻¹' t, ∫⁻ v, f (X ω, v) ∂μ.map V ∂μ) = _
  rw [← setLIntegral_map (μ := μ) ht hm hX]
  have hset := setLIntegral_map (μ := μ) (ht.prod MeasurableSet.univ) hf (hX.prodMk hV)
  rw [hp, setLIntegral_prod _ hf.aemeasurable, Measure.restrict_univ] at hset
  have hpre : (fun ω => (X ω, V ω)) ⁻¹' (t ×ˢ Set.univ) = X ⁻¹' t := by
    ext ω
    simp
  simpa only [hpre] using hset

private theorem eLpNorm_eq_powerMean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ≥0∞} (hf : Measurable f) {r : ℝ} (hr : 0 < r) :
    eLpNorm f (ENNReal.ofReal r) μ = (∫⁻ ω, f ω ^ r ∂μ) ^ (1 / r) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hr]) ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le]
  simp only [enorm_eq_self]

private theorem eLpNorm_tsum_le {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} {r : ℝ} (hr : 1 ≤ r)
    {f : ι → Ω → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    eLpNorm (fun ω => ∑' i, f i ω) (ENNReal.ofReal r) μ ≤
      ∑' i, eLpNorm (f i) (ENNReal.ofReal r) μ := by
  classical
  have hr0 := zero_lt_one.trans_le hr
  let S (s : Finset ι) (ω : Ω) : ℝ≥0∞ := ∑ i ∈ s, f i ω
  have hS (s : Finset ι) : Measurable (S s) := s.measurable_fun_sum fun i _ => hf i
  have hm : Monotone fun s : Finset ι => fun ω => S s ω ^ r :=
    fun s t h ω => ENNReal.rpow_le_rpow (Finset.sum_mono_set_of_nonneg (fun _ => zero_le) h)
      hr0.le
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr
  rw [eLpNorm_eq_powerMean (Measurable.tsum hf) hr0]
  have hpow (ω : Ω) : (∑' i, f i ω) ^ r = ⨆ s, S s ω ^ r := by
    rw [ENNReal.tsum_eq_iSup_sum, ← ENNReal.orderIsoRpow_apply r hr0,
      (ENNReal.orderIsoRpow r hr0).map_iSup]
    simp only [ENNReal.orderIsoRpow_apply, S]
  simp_rw [hpow]
  rw [lintegral_iSup_directed_of_measurable (μ := μ) (fun s => (hS s).pow_const _) hm.directed_le]
  rw [← ENNReal.orderIsoRpow_apply (1 / r) (one_div_pos.mpr hr0),
    (ENNReal.orderIsoRpow (1 / r) (one_div_pos.mpr hr0)).map_iSup, ENNReal.tsum_eq_iSup_sum]
  simp only [ENNReal.orderIsoRpow_apply]
  refine iSup_le fun s => le_iSup_of_le s ?_
  rw [← eLpNorm_eq_powerMean (hS s) hr0]
  have hsum : S s = ∑ i ∈ s, f i := by
    funext ω
    simp only [S, Finset.sum_apply]
  rw [hsum]
  exact eLpNorm_sum_le h1

private theorem fiber_norm_le {Ω L U : Type*} [MeasurableSpace Ω] [MeasurableSpace L]
    [MeasurableSpace U] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → L} {V : Ω → U} (hX : Measurable X) (hV : Measurable V)
    (hind : IndepFun X V μ) {f : L × U → ℝ≥0∞} (hf : Measurable f)
    {r q : ℝ} (hr : 0 < r) :
    eLpNorm (fun ω => (∫⁻ v, f (X ω, v) ^ r ∂μ.map V) ^ (1 / r)) (ENNReal.ofReal q) μ ≤
      eLpNorm (fun ω => f (X ω, V ω)) (ENNReal.ofReal (max q r)) μ := by
  let s := max q r
  have hs : 0 < s := hr.trans_le (le_max_right ..)
  have hF : Measurable fun ω => f (X ω, V ω) := hf.comp (hX.prodMk hV)
  have hJ : Measurable fun ω => ∫⁻ v, f (X ω, v) ^ s ∂μ.map V :=
    ((hf.pow_const s).lintegral_prod_right').comp hX
  have hc := condLExp_comp_independent hX hV hind (hf := hf.pow_const s)
  have hJint : (∫⁻ ω, ∫⁻ v, f (X ω, v) ^ s ∂μ.map V ∂μ) =
      ∫⁻ ω, f (X ω, V ω) ^ s ∂μ :=
    (lintegral_congr_ae hc.symm).trans (lintegral_condLExp hX.comap_le μ _)
  calc
    _ ≤ eLpNorm (fun ω => (∫⁻ v, f (X ω, v) ^ r ∂μ.map V) ^ (1 / r)) (ENNReal.ofReal s) μ :=
      eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (le_max_left ..))
    _ ≤ eLpNorm (fun ω => (∫⁻ v, f (X ω, v) ^ s ∂μ.map V) ^ (1 / s)) (ENNReal.ofReal s) μ := by
      have hR : Measurable fun ω => (∫⁻ v, f (X ω, v) ^ r ∂μ.map V) ^ (1 / r) :=
        (((hf.pow_const r).lintegral_prod_right').comp hX).pow_const _
      apply eLpNorm_mono_enorm hR.aestronglyMeasurable
      intro ω
      simp only [enorm_eq_self]
      have h : Measurable (fun v => f (X ω, v)) :=
        hf.comp ((measurable_const (a := X ω)).prodMk measurable_id)
      rw [← eLpNorm_eq_powerMean (μ := μ.map V) h hr, ← eLpNorm_eq_powerMean (μ := μ.map V) h hs]
      exact eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (le_max_right ..))
    _ = _ := by
      rw [eLpNorm_eq_powerMean (hJ.pow_const _) hs, eLpNorm_eq_powerMean hF hs]
      simp_rw [one_div, ENNReal.rpow_inv_rpow hs.ne', hJint]

private theorem fiber_mul_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ≥0∞} (hf : Measurable f) (c : ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun ω => f ω * c) (ENNReal.ofReal r) μ = eLpNorm f (ENNReal.ofReal r) μ * c := by
  have hfc : Measurable (fun ω => f ω * c) := hf.mul measurable_const
  rw [eLpNorm_eq_powerMean hfc hr, eLpNorm_eq_powerMean hf hr]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le]
  rw [lintegral_mul_const _ (hf.pow_const r), ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  simp only [one_div, ENNReal.rpow_rpow_inv hr.ne']

/-- When the outside splits into a retained σ-algebra below the cutoff and an
independent σ-algebra above it, conditional moments preserve the indices and
have the norm bound in AZ 07:134. The outside may be completed in the law of
the joined σ-algebra. The independent part may include the upper
shell copies from 07:185. -/
theorem exists_conditional {Ω Atom ι : Type*} {m : MeasurableSpace Ω} [Countable ι]
    {μ : @Measure Ω m} [hμ : @IsProbabilityMeasure Ω m μ]
    {G retained upper outside output : MeasurableSpace Ω}
    (hG : G ≤ m) (hupper : upper ≤ m) (hret : retained ≤ G) (hout : retained ≤ output)
    (hsplit : outside ≤ eventuallyMeasurableSpace (retained ⊔ upper)
      (ae (μ.trim (sup_le (hret.trans hG) hupper)))) (hind : Indep G upper μ)
    {countExp : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞}
    {Y : Ω → ℝ≥0∞} (E : Expansion ι μ outside countExp error Y)
    (hpure : ∀ i, Measurable[G] ((E.index i).eval countExp error))
    {r : ℝ} (hr : 1 ≤ r) (CX : ℝ) (radiusProfile : ℕ → ℝ≥0∞) :
    ∃ E' : Expansion ι μ output countExp error (fun ω => condLExp G μ (fun x => Y x ^ r) ω ^ (1 / r)),
      E'.index = E.index ∧
        (∀ i, E'.coeff i =ᵐ[μ] fun ω => condLExp G μ (fun x => E.coeff i x ^ r) ω ^ (1 / r)) ∧
        ∀ q : ℝ, 1 ≤ q →
          E'.norm CX radiusProfile (ENNReal.ofReal q) ≤
            E.norm CX radiusProfile (ENNReal.ofReal (max q r)) := by
  have hr0 := zero_lt_one.trans_le hr
  have hX : @Measurable Ω Ω m G id := measurable_iff_comap_le.mpr (by simpa only [MeasurableSpace.comap_id])
  have hV : @Measurable Ω Ω m upper id :=
    measurable_iff_comap_le.mpr (by simpa only [MeasurableSpace.comap_id])
  have hind' : @IndepFun Ω Ω Ω m G upper id id μ := by
    simpa only [IndepFun, Kernel.IndepFun, MeasurableSpace.comap_id, Indep] using hind
  let ν := @Measure.map Ω Ω m upper id μ
  have hsplit' : retained ⊔ upper = (retained.prod upper).comap (fun ω : Ω => (ω, ω)) := by
    simp only [MeasurableSpace.comap_prodMk, show (fun ω : Ω => ω) = id from rfl,
      MeasurableSpace.comap_id]
  have hjoin : retained ⊔ upper ≤ m := sup_le (hret.trans hG) hupper
  have hex (i : ι) : ∃ f : Ω × Ω → ℝ≥0∞,
      @Measurable (Ω × Ω) ℝ≥0∞ (retained.prod upper) _ f ∧
        E.coeff i =ᵐ[μ] fun ω => f (ω, ω) := by
    let : MeasurableSpace (Ω × Ω) := retained.prod upper
    have hnull : @NullMeasurable Ω ℝ≥0∞ (retained ⊔ upper) _ (E.coeff i) (μ.trim hjoin) :=
      (E.measurable_coeff i).mono hsplit le_rfl
    obtain ⟨f, hf, he⟩ := hnull.aemeasurable
    rw [hsplit'] at hf
    obtain ⟨F, hF, rfl⟩ := hf.exists_eq_measurable_comp
    exact ⟨F, hF, ae_eq_of_ae_eq_trim he⟩
  choose F hF hE using hex
  have hFG (i : ι) : @Measurable (Ω × Ω) ℝ≥0∞ (G.prod upper) _ (F i) := by
    have hfst : @Measurable (Ω × Ω) Ω (G.prod upper) retained Prod.fst :=
      (@measurable_fst Ω Ω G upper).mono le_rfl hret
    exact (hF i).comp (hfst.prodMk (@measurable_snd Ω Ω G upper))
  let P (i : ι) := (E.index i).eval countExp error
  let C (i : ι) (ω : Ω) : ℝ≥0∞ := (∫⁻ v, F i (ω, v) ^ r ∂ν) ^ (1 / r)
  have hC (i : ι) : Measurable[retained] (C i) :=
    (@Measurable.lintegral_prod_right' Ω Ω retained upper ν _ _ ((hF i).pow_const r)).pow_const _
  have hCae (i : ι) :
      C i =ᵐ[μ] fun ω => condLExp G μ (fun x => E.coeff i x ^ r) ω ^ (1 / r) := by
    have h := @condLExp_comp_independent Ω Ω Ω m G upper μ hμ _ _ hX hV hind'
      _ ((hFG i).pow_const r)
    simp only [id_eq, MeasurableSpace.comap_id] at h
    have he := condLExp_congr_ae (mΩ := G) ((hE i).mono fun _ h => congrArg (· ^ r) h)
    filter_upwards [h, he] with ω hω heω
    exact congrArg (fun x : ℝ≥0∞ => x ^ (1 / r)) (heω.trans hω).symm
  let majorant (z : Ω × Ω) : ℝ≥0∞ := ∑' i, F i z * P i z.1
  have hmajor : @Measurable (Ω × Ω) ℝ≥0∞ (G.prod upper) _ majorant := by
    let : MeasurableSpace (Ω × Ω) := G.prod upper
    exact Measurable.tsum fun i => (hFG i).mul ((hpure i).comp (@measurable_fst Ω Ω G upper))
  have hdom : (fun ω => Y ω ^ r) ≤ᵐ[μ] fun ω => majorant (ω, ω) ^ r := by
    filter_upwards [E.dominates, ae_all_iff.2 hE] with ω hω hcoeff
    apply ENNReal.rpow_le_rpow _ hr0.le
    simpa only [majorant, P, hcoeff] using hω
  have hbig := @condLExp_comp_independent Ω Ω Ω m G upper μ hμ _ _ hX hV hind'
    _ (hmajor.pow_const r)
  have hnew : ∀ᵐ ω ∂μ, condLExp G μ (fun x => Y x ^ r) ω ^ (1 / r) ≤ ∑' i, C i ω * P i ω := by
    simp only [id_eq, MeasurableSpace.comap_id] at hbig
    filter_upwards [condLExp_mono (mΩ := G) hdom, hbig] with ω hω hω'
    have hterm (i : ι) : @Measurable Ω ℝ≥0∞ upper _ (fun v => F i (ω, v)) :=
      (hF i).comp (@measurable_prodMk_left Ω Ω retained upper ω)
    have hmajω : @Measurable Ω ℝ≥0∞ upper _ (fun v => majorant (ω, v)) := by
      let : MeasurableSpace Ω := upper
      exact Measurable.tsum fun i =>
        (hterm i).mul (@measurable_const ℝ≥0∞ Ω _ upper (P i ω))
    refine (ENNReal.rpow_le_rpow (hω.trans_eq hω') (by positivity : 0 ≤ 1 / r)).trans ?_
    change (∫⁻ v, majorant (ω, v) ^ r ∂ν) ^ (1 / r) ≤ _
    rw [← @eLpNorm_eq_powerMean Ω upper ν _ hmajω r hr0]
    refine (@eLpNorm_tsum_le Ω ι upper _ ν r hr
      (fun i v => F i (ω, v) * P i ω) (fun i => (hterm i).mul measurable_const)).trans_eq ?_
    refine tsum_congr fun i => ?_
    rw [@fiber_mul_const Ω upper ν _ (hterm i) _ r hr0,
      @eLpNorm_eq_powerMean Ω upper ν _ (hterm i) r hr0]
  refine ⟨⟨C, fun i => (hC i).mono hout le_rfl, E.index, hnew⟩, rfl, hCae, ?_⟩
  intro q _
  refine ENNReal.tsum_le_tsum fun i => ?_
  gcongr
  rw [eLpNorm_congr_ae (hE i)]
  exact @fiber_norm_le Ω Ω Ω m G upper μ hμ _ _ hX hV hind' _ (hFG i) _ _ hr0

end
end AnomalousScaling.Root.Algebra.Expansion
