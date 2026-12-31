module

public import MatrixChaos.Spectra.Tilt.RandomMeasure
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Identification of individual Borel test limits by approximation in (L^1). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal CompactlySupported

namespace MatrixChaos.Spectra

variable {V Ω : Type*} [MetricSpace V] [ProperSpace V] [SecondCountableTopology V]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Ω]

private theorem integrable_of_bounded_spatial_test {ν : Measure V} [IsLocallyFiniteMeasure ν]
    {f : V → ℝ} (hf : Measurable f) {b : ℝ} (hb : ∀ x, |f x| ≤ b)
    (hs : Bornology.IsBounded (Function.support f)) : Integrable f ν := by
  let A := Function.support f
  have ha : IntegrableOn f A ν :=
    ν.integrableOn_of_bounded (hs.measure_lt_top (μ := ν)).ne hf.aestronglyMeasurable
      (.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)
  have he : A.indicator f = f := Set.indicator_eq_self.mpr Subset.rfl
  rw [← he]
  exact ha.integrable_indicator (measurableSet_support hf)

private theorem exists_compact_test_lintegral_sub_le {ν : Measure V} [IsLocallyFiniteMeasure ν]
    {f : V → ℝ} (hf : Measurable f) {b : ℝ} (hb : ∀ x, |f x| ≤ b)
    (hs : Bornology.IsBounded (Function.support f)) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : C_c(V, ℝ), (∫⁻ x, ENNReal.ofReal |f x - g x| ∂ν) ≤ ε := by
  have hi := integrable_of_bounded_spatial_test (ν := ν) hf hb hs
  obtain ⟨g, hg, _⟩ := hi.exists_boundedContinuous_lintegral_sub_le hε
  obtain ⟨χ, hχ, hc, _, hr⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hs.closure) isOpen_univ
    (Set.subset_univ (tsupport f))
  let G : C_c(V, ℝ) :=
    ⟨χ * g.toContinuousMap, (show HasCompactSupport χ from hc).mul_right⟩
  have hle (x : V) : ENNReal.ofReal |f x - G x| ≤ ENNReal.ofReal |f x - g x| := by
    have hbase : χ x * f x = f x := by
      by_cases hx : x ∈ Function.support f
      · rw [hχ (subset_tsupport _ hx), Pi.one_apply, one_mul]
      · simp only [Function.notMem_support.1 hx, mul_zero]
    have hGx : f x - G x = χ x * (f x - g x) := by
      change f x - χ x * g x = _
      rw [mul_sub, hbase]
    rw [hGx, abs_mul, abs_of_nonneg (hr x).1]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (abs_nonneg _) (hr x).2)
  exact ⟨G, (lintegral_mono hle).trans (by simpa only [Real.enorm_eq_ofReal_abs] using hg)⟩

private theorem lintegral_abs_test_sub_le_of_mean {P : Measure Ω}
    {σ : Ω → Measure V} (hσm : AEMeasurable σ P) (hσf : ∀ ω, IsLocallyFiniteMeasure (σ ω))
    {ν : Measure V} (hmean : P.bind σ = ν)
    {f g : V → ℝ} (hf : Measurable f) (hg : Measurable g)
    {b c : ℝ} (hfb : ∀ x, |f x| ≤ b) (hgb : ∀ x, |g x| ≤ c)
    (hfs : Bornology.IsBounded (Function.support f)) (hgs : Bornology.IsBounded (Function.support g)) :
    (∫⁻ ω, ENNReal.ofReal |(∫ x, f x ∂σ ω) - (∫ x, g x ∂σ ω)| ∂P) ≤
      ∫⁻ x, ENNReal.ofReal |f x - g x| ∂ν := by
  calc
    _ ≤ ∫⁻ ω, ∫⁻ x, ENNReal.ofReal |f x - g x| ∂σ ω ∂P := by
      refine lintegral_mono fun ω => ?_
      let := hσf ω
      have hfi := integrable_of_bounded_spatial_test (ν := σ ω) hf hfb hfs
      have hgi := integrable_of_bounded_spatial_test (ν := σ ω) hg hgb hgs
      rw [← integral_sub hfi hgi]
      have hN := ofReal_integral_eq_lintegral_ofReal (hfi.sub hgi).abs (.of_forall fun _ => abs_nonneg _)
      simp only [Pi.sub_apply] at hN
      rw [← hN]
      have hn := norm_integral_le_integral_norm (μ := σ ω) (f - g)
      exact ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using hn)
    _ = _ := by
      have hm : Measurable (fun x => ENNReal.ofReal |f x - g x|) :=
        (ENNReal.continuous_ofReal.comp continuous_abs).measurable.comp (hf.sub hg)
      exact (Measure.lintegral_bind hσm hm.aemeasurable).symm.trans (by rw [hmean])

/-- If each density and its vague limit have the same finite-on-compacts mean, then an
almost-sure limit of an individual bounded Borel test is its integral against the vague limit. -/
theorem ae_eq_tilt_borel_limit {P : Measure Ω} {ν : Measure V} [IsLocallyFiniteMeasure ν]
    {σ : Ω → Measure V} (hσm : AEMeasurable σ P) (hσf : ∀ ω, IsLocallyFiniteMeasure (σ ω))
    (hmean : P.bind σ = ν) {w : ℕ → Ω → V → ℝ}
    (hwm : ∀ j, Measurable (Function.uncurry (w j)))
    (hw : ∀ j ω x, 0 ≤ w j ω x)
    (hi : ∀ j, ∀ᵐ ω ∂P, LocallyIntegrable (w j ω) ν)
    (hwmean : ∀ (j : ℕ) (g : V → ℝ), Measurable g → (∀ x, 0 ≤ g x) → (∃ c, ∀ x, g x ≤ c) →
      Bornology.IsBounded (Function.support g) →
      (∫⁻ ω, ENNReal.ofReal (∫ x, g x * w j ω x ∂ν) ∂P) = ∫⁻ x, ENNReal.ofReal (g x) ∂ν)
    [SFinite ν]
    (hvague : ∀ᵐ ω ∂P, ∀ g : C_c(V, ℝ),
      Tendsto (fun j => ∫ x, g x * w j ω x ∂ν) atTop (𝓝 (∫ x, g x ∂σ ω)))
    {f : V → ℝ} (hf : Measurable f) {b : ℝ} (hfb : ∀ x, |f x| ≤ b)
    (hfs : Bornology.IsBounded (Function.support f)) {L : Ω → ℝ} (hLm : AEMeasurable L P)
    (hL : ∀ᵐ ω ∂P, Tendsto (fun j => ∫ x, f x * w j ω x ∂ν) atTop (𝓝 (L ω))) :
    L =ᵐ[P] fun ω => ∫ x, f x ∂σ ω := by
  let Uf (g : V → ℝ) (j : ℕ) (ω : Ω) := ∫ x, g x * w j ω x ∂ν
  let Z (g : V → ℝ) (ω : Ω) := ∫ x, g x ∂σ ω
  let D (g : V → ℝ) (ω : Ω) := ENNReal.ofReal |L ω - Z g ω|
  have hUf (g : V → ℝ) (hg : Measurable g) (j : ℕ) : Measurable (Uf g j) :=
    ((hg.comp measurable_snd).mul (hwm j)).stronglyMeasurable.integral_prod_right'.measurable
  have hZ (g : V → ℝ) (hg : Measurable g) {c : ℝ} (hgb : ∀ x, |g x| ≤ c)
      (hgs : Bornology.IsBounded (Function.support g)) : AEMeasurable (Z g) P := by
    have H (ω : Ω) : Integrable g (σ ω) := by
      let := hσf ω
      exact integrable_of_bounded_spatial_test hg hgb hgs
    simp only [Z, integral_eq_lintegral_pos_part_sub_lintegral_neg_part (H _)]
    exact (((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hg))
      |>.comp_aemeasurable hσm).ennreal_toReal).sub
      (((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hg.neg))
        |>.comp_aemeasurable hσm).ennreal_toReal)
  have hm (g : V → ℝ) (hg : Measurable g) {c : ℝ} (hgb : ∀ x, |g x| ≤ c)
      (hgs : Bornology.IsBounded (Function.support g)) : AEMeasurable (D g) P :=
    (ENNReal.continuous_ofReal.comp continuous_abs).measurable.comp_aemeasurable (hLm.sub (hZ g hg hgb hgs))
  have hdiff (g : C_c(V, ℝ)) {c : ℝ} (hgb : ∀ x, |g x| ≤ c)
      (hgs : Bornology.IsBounded (Function.support (g : V → ℝ))) :
      (∫⁻ ω, D g ω ∂P) ≤ ∫⁻ x, ENNReal.ofReal |f x - g x| ∂ν := by
    let H (j : ℕ) (ω : Ω) := ENNReal.ofReal |Uf f j ω - Uf g j ω|
    have hHm (j : ℕ) : Measurable (H j) :=
      (ENNReal.continuous_ofReal.comp continuous_abs).measurable.comp ((hUf f hf j).sub (hUf g g.continuous.measurable j))
    have hlim : ∀ᵐ ω ∂P, D g ω = liminf (fun j => H j ω) atTop := by
      filter_upwards [hL, hvague] with ω hl hv
      have ht := ENNReal.continuous_ofReal.comp continuous_abs |>.continuousAt |>.tendsto.comp
        (hl.sub (hv g))
      exact ht.liminf_eq.symm
    rw [lintegral_congr_ae hlim]
    refine (lintegral_liminf_le hHm).trans (liminf_le_of_frequently_le' (.of_forall fun j => ?_))
    have hg := g.continuous.measurable
    have hfs' : Bornology.IsBounded (Function.support (fun x => |f x - g x|)) := by
      refine (hfs.union hgs).subset fun x hx => ?_
      by_contra hn
      have hf0 : f x = 0 := Function.notMem_support.1 fun h => hn (Or.inl h)
      have hg0 : g x = 0 := Function.notMem_support.1 fun h => hn (Or.inr h)
      exact hx (by simp [hf0, hg0])
    rw [← hwmean j (fun x => |f x - g x|) (continuous_abs.measurable.comp (hf.sub hg)) (fun _ => abs_nonneg _)
      ⟨b + c, fun x => (abs_sub _ _).trans (add_le_add (hfb x) (hgb x))⟩ hfs']
    refine lintegral_mono_ae ((hi j).mono fun ω hω => ?_)
    have hint (f' : V → ℝ) (hf' : Measurable f') {c' : ℝ} (hb' : ∀ x, |f' x| ≤ c')
        (hs' : Bornology.IsBounded (Function.support f')) :
        Integrable (fun x => f' x * w j ω x) ν := by
      let A := closure (Function.support f')
      have hc : IsCompact A := Metric.isCompact_of_isClosed_isBounded isClosed_closure hs'.closure
      have hA := (hω.integrableOn_isCompact hc).bdd_mul hf'.aestronglyMeasurable.restrict
        (.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb' x)
      have hsupp : A.indicator (fun x => f' x * w j ω x) = fun x => f' x * w j ω x := by
        refine Set.indicator_eq_self.mpr ?_
        intro x hx
        by_contra hn
        exact hx (show f' x * w j ω x = 0 by
          rw [Function.notMem_support.1 (fun h => hn (subset_closure h)), zero_mul])
      rw [← hsupp]
      exact IntegrableOn.integrable_indicator hA hc.measurableSet
    have hfi := hint f hf hfb hfs
    have hgi := hint g hg hgb hgs
    change ENNReal.ofReal |(∫ x, f x * w j ω x ∂ν) - ∫ x, g x * w j ω x ∂ν| ≤ _
    rw [← integral_sub hfi hgi]
    apply ENNReal.ofReal_le_ofReal
    have hn := norm_integral_le_integral_norm (μ := ν)
      (fun x => f x * w j ω x - g x * w j ω x)
    simpa only [Real.norm_eq_abs, Pi.sub_apply, ← sub_mul, abs_mul, abs_of_nonneg (hw j ω _)] using hn
  have hzero : (∫⁻ ω, D f ω ∂P) = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) (zero_le)
    rw [zero_add]
    have hε' : (0 : ℝ≥0∞) < ε := by exact_mod_cast hε
    obtain ⟨g, hg⟩ := exists_compact_test_lintegral_sub_le (ν := ν) hf hfb hfs
      (ENNReal.half_pos hε'.ne').ne'
    have hgb (x : V) : |g x| ≤ ‖g.toBoundedContinuousFunction‖ := by
      simpa only [Real.norm_eq_abs, CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply]
        using g.toBoundedContinuousFunction.norm_coe_le_norm x
    have hgs := g.hasCompactSupport.isCompact.isBounded.subset (subset_tsupport (g : V → ℝ))
    have he (ω : Ω) : D f ω ≤ D g ω + ENNReal.ofReal |Z f ω - Z g ω| := by
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      simpa only [sub_add_sub_cancel, abs_sub_comm (Z g ω)] using abs_add_le
        (L ω - Z g ω) (Z g ω - Z f ω)
    calc
      _ ≤ ∫⁻ ω, D g ω + ENNReal.ofReal |Z f ω - Z g ω| ∂P := lintegral_mono he
      _ ≤ ε / 2 + ε / 2 := by
        rw [lintegral_add_left' (hm g g.continuous.measurable hgb hgs)]
        exact add_le_add ((hdiff g hgb hgs).trans hg)
          ((lintegral_abs_test_sub_le_of_mean hσm hσf hmean hf g.continuous.measurable
            hfb hgb hfs hgs).trans hg)
      _ = ε := ENNReal.add_halves _
  filter_upwards [(lintegral_eq_zero_iff' (hm f hf hfb hfs)).mp hzero] with ω hω
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hω) (abs_nonneg _)))

end MatrixChaos.Spectra
