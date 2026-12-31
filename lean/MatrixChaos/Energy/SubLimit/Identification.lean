module

public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.symRadonApply
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.energyExponent
import MatrixChaos.Common.Radon.Approx
import MatrixChaos.Common.Radon.Measurable
import MatrixChaos.Energy.Sub.CompactLimit
import MatrixChaos.Energy.Sub.TestError
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Kernel.K2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.CompactlySupported

/-! Identification of the subcritical energy limit on bounded Borel sets. -/

public section

open MeasureTheory Matrix Filter Set Topology
open scoped NNReal ENNReal CompactlySupported

namespace MatrixChaos.Energy

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
  {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private theorem lintegral_radon_test_sub_le {A : Set (EuclideanSpace ℝ (Fin d))}
    (hν : IsEnergyLimit hX β ν dens)
    (hνm : Measurable (fun ω : NullMeasurableSpace Ω P => ν ω))
    (hA : MeasurableSet A) (hb : Bornology.IsBounded A)
    (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) (i j : Fin d) :
    (∫⁻ ω, ENNReal.ofReal |(matrixIntegral (ν ω) fun x => f x • dens ω x) i j -
      symRadonApply (ν ω) (dens ω) A i j| ∂P) ≤
      ∫⁻ x, ENNReal.ofReal |f x - A.indicator 1 x| ∂P.completion.bind (fun ω => ν ω) := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := A.indicator 1
  have hgm : Measurable g := measurable_const.indicator hA
  have hm : Measurable (fun x => ENNReal.ofReal |f x - g x|) :=
    (continuous_abs.measurable.comp (f.continuous.measurable.sub hgm)).ennreal_ofReal
  change _ ≤ ∫⁻ x, ENNReal.ofReal |f x - g x| ∂P.completion.bind (fun ω => ν ω)
  rw [Measure.lintegral_bind (m := P.completion) hνm.aemeasurable hm.aemeasurable]
  have hid : @Measurable (NullMeasurableSpace Ω P) Ω _ mΩ id :=
    fun B hs => show NullMeasurableSet B P from hs.nullMeasurableSet
  have hmap : @Measure.map (NullMeasurableSpace Ω P) Ω inferInstance mΩ id P.completion = P :=
    Measure.ext fun B hB => Measure.map_apply hid hB
  nth_rw 1 [← hmap]
  refine (lintegral_map_le _ hid.aemeasurable).trans ?_
  refine lintegral_mono fun ω => ?_
  let := (hν.1 ω).locallyFinite
  have hg : Integrable g (ν ω) :=
    (integrable_indicator_iff hA).2 (integrableOn_const hb.measure_lt_top.ne)
  have hf : Integrable (fun x => f x) (ν ω) := f.integrable
  have hfg : Integrable (fun x => |f x - g x|) (ν ω) := (hf.sub hg).abs
  simp only [id_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal hfg (.of_forall fun _ => abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [symRadonApply_eq_matrixIntegral_indicator hA]
  change |(∫ x, f x * dens ω x i j ∂ν ω) - (∫ x, g x * dens ω x i j ∂ν ω)| ≤ _
  rw [← integral_sub ((hν.1 ω).integrable_mul_apply hf i j)
    ((hν.1 ω).integrable_mul_apply hg i j), ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (hf.sub hg).abs (.of_forall fun x => by
    rw [← sub_mul, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((hν.1 ω).abs_apply_le_one x i j))

/-- The entrywise almost-sure limit of the subcritical tested energies on a bounded Borel set
agrees with the given vague limit. -/
theorem ae_eq_symRadonApply_of_tendsto_energyM_indicator
    (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
    (hν : IsEnergyLimit hX β ν dens) (hE : IsContJointVersion hX β E)
    {q : ℝ} (hq : 1 < q) (hq' : q ≤ 2) (hsub : energyExponent d σS2 β * q < 2 * d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hb : Bornology.IsBounded A)
    (i j : Fin d) {L : Ω → ℝ} (hL : AEMeasurable L P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => energyM σS2 σΩ2 β E n (A.indicator 1) ω i j)
      atTop (𝓝 (L ω))) :
    L =ᵐ[P] fun ω => symRadonApply (ν ω) (dens ω) A i j := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := A.indicator 1
  have hg : Measurable g := measurable_const.indicator hA
  have hg01 (x) : g x ∈ Icc (0 : ℝ) 1 := by by_cases hx : x ∈ A <;> simp [g, hx]
  have hgs : Function.support g ⊆ A := fun _ hx => support_indicator_subset hx
  have hae (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) (a b : Fin d) :
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => energyM σS2 σΩ2 β E n f ω a b) atTop
        (𝓝 ((matrixIntegral (ν ω) fun x => f x • dens ω x) a b)) := by
    filter_upwards [hν.2 E hE] with ω hω
    exact (tendsto_pi_nhds.1 (tendsto_pi_nhds.1
      (hω f f.continuous f.hasCompactSupport) a) b).comp tendsto_natCast_atTop_atTop
  have hm {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (n : ℕ) (a b : Fin d) :
      Measurable (fun ω => energyM σS2 σΩ2 β E n f ω a b) :=
    ((hf.comp measurable_snd).mul (measurable_energyDensity_apply hE.2.2 n a b)
      ).stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable
  have hcm (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) (a b : Fin d) :
      AEMeasurable (fun ω => (matrixIntegral (ν ω) fun x => f x • dens ω x) a b) P :=
    aemeasurable_of_tendsto_metrizable_ae' (fun n => (hm f.continuous.measurable n a b).aemeasurable)
      (hae f a b)
  have hνm : Measurable (fun ω : NullMeasurableSpace Ω P => ν ω) :=
    Measure.measurable_of_measurable_coe _ fun B hB =>
      (aemeasurable_traceMeasure_apply hν.1 hcm hB).nullMeasurable.measurable'
  obtain ⟨μ, hμ, hμeq⟩ := exists_locallyFinite_mean_energyTrace hd hS hΩ hk hβ hν hE hq hq' hsub
  have hbind : P.completion.bind (fun ω => ν ω) = μ := by
    refine Measure.ext fun B hB => ?_
    have hid : @Measurable (NullMeasurableSpace Ω P) Ω _ mΩ id :=
      fun B hs => show NullMeasurableSet B P from hs.nullMeasurableSet
    have hmap : @Measure.map (NullMeasurableSpace Ω P) Ω inferInstance mΩ id P.completion = P :=
      Measure.ext fun C hC => Measure.map_apply hid hC
    have hm : AEMeasurable (fun ω : Ω => ν ω B)
        (@Measure.map (NullMeasurableSpace Ω P) Ω inferInstance mΩ id P.completion) :=
      hmap.symm ▸ aemeasurable_traceMeasure_apply hν.1 hcm hB
    have he := lintegral_map' hm hid.aemeasurable
    rw [hmap] at he
    exact (Measure.bind_apply hB hνm.aemeasurable).trans (he.symm.trans (hμeq B hB).symm)
  let : IsFiniteMeasureOnCompacts (volume + μ) :=
    ⟨fun K hK => by
      rw [Measure.add_apply]
      exact ENNReal.add_lt_top.2 ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩
  obtain ⟨f, hf, hfconv⟩ := exists_compactlySupported_tendsto_indicator (volume + μ) hA hb
  let δ (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) := |f k x - g x|
  have hδ k : Integrable (δ k) (volume + μ) :=
    ((f k).integrable.sub ((integrable_indicator_iff hA).2
      (integrableOn_const (hb.measure_lt_top (μ := volume + μ)).ne))).abs
  have hδe k : ENNReal.ofReal (∫ x, δ k x ∂(volume + μ)) =
      (∫⁻ x, ENNReal.ofReal (δ k x)) + ∫⁻ x, ENNReal.ofReal (δ k x) ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal (hδ k) (.of_forall fun _ => abs_nonneg _),
      lintegral_add_measure]
  let S (ω : Ω) := symRadonApply (ν ω) (dens ω) A i j
  let F (k : ℕ) (ω : Ω) := (matrixIntegral (ν ω) fun x => f k x • dens ω x) i j
  have hfinite (k : ℕ) : (∫⁻ ω, ENNReal.ofReal |L ω - F k ω| ∂P) ≤
      (d : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (δ k x) := by
    let B := A ∪ tsupport (f k)
    have hB : MeasurableSet B := hA.union (isClosed_tsupport _).measurableSet
    have hBb : Bornology.IsBounded B := hb.union (f k).hasCompactSupport.isBounded
    have hn (n : ℕ) :
        (∫⁻ ω, ENNReal.ofReal |energyM σS2 σΩ2 β E n g ω i j -
          energyM σS2 σΩ2 β E n (f k) ω i j| ∂P) ≤
          (d : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (δ k x) := by
      obtain ⟨hint, hbound⟩ := integral_abs_energyM_test_sub_le hd hS.le hΩ
        (fun h => hS.ne' (congrArg Prod.fst h)) (SatisfiesK2.satisfiesK1 hd hk)
        (Kernel.k2_apply_zero hk) hE.2.2 hB hBb hg (f k).continuous.measurable
        (fun x => (abs_of_nonneg (hg01 x).1).trans_le (hg01 x).2)
        (fun x => (abs_of_nonneg (hf k x).1).trans_le (hf k x).2)
        (hgs.trans subset_union_left) (subset_closure.trans subset_union_right) n i j
      simp only [CompactlySupportedContinuousMap.coe_toContinuousMap] at hint hbound
      have hδeq : (fun x => |g x - f k x|) = δ k := funext fun x => abs_sub_comm _ _
      rw [hδeq] at hbound
      rw [← ofReal_integral_eq_lintegral_ofReal hint.abs (.of_forall fun _ => abs_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal ((integrable_add_measure.mp (hδ k)).1)
          (.of_forall fun _ => abs_nonneg _), ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
      exact ENNReal.ofReal_le_ofReal hbound
    have hcongr : (fun ω => ENNReal.ofReal |L ω - F k ω|) =ᵐ[P] fun ω =>
        liminf (fun n : ℕ => ENNReal.ofReal |energyM σS2 σΩ2 β E n g ω i j -
          energyM σS2 σΩ2 β E n (f k) ω i j|) atTop := by
      filter_upwards [hlim, hae (f k) i j] with ω h₁ h₂
      exact (ENNReal.tendsto_ofReal (h₁.sub h₂).abs).liminf_eq.symm
    rw [lintegral_congr_ae hcongr]
    have hmeas (n : ℕ) : Measurable (fun ω => ENNReal.ofReal
        |energyM σS2 σΩ2 β E n g ω i j - energyM σS2 σΩ2 β E n (f k) ω i j|) :=
      (continuous_abs.measurable.comp ((hm hg n i j).sub
        (hm (f k).continuous.measurable n i j))).ennreal_ofReal
    refine (lintegral_liminf_le' (fun n => (hmeas n).aemeasurable)).trans ?_
    simpa only [liminf_const] using liminf_le_liminf (f := atTop) (Eventually.of_forall hn)
  have hr (k : ℕ) : (∫⁻ ω, ENNReal.ofReal |F k ω - S ω| ∂P) ≤
      ∫⁻ x, ENNReal.ofReal (δ k x) ∂μ := by
    rw [← hbind]
    exact lintegral_radon_test_sub_le hν hνm hA hb (f k) i j
  have hz : (∫⁻ ω, ENNReal.ofReal |L ω - S ω| ∂P) = 0 := by
    have hsmall : Tendsto (fun k : ℕ =>
        (d + 1 : ℝ≥0∞) * ENNReal.ofReal (∫ x, δ k x ∂(volume + μ))) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero, mul_zero] using
        ENNReal.Tendsto.const_mul (a := (d + 1 : ℝ≥0∞)) (ENNReal.tendsto_ofReal hfconv)
          (Or.inr (by finiteness))
    refine le_antisymm (ge_of_tendsto hsmall (Eventually.of_forall fun k => ?_)) bot_le
    have hmF : AEMeasurable (fun ω => ENNReal.ofReal |L ω - F k ω|) P :=
      (continuous_abs.measurable.comp_aemeasurable (hL.sub (hcm (f k) i j))).ennreal_ofReal
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal |L ω - F k ω| + ENNReal.ofReal |F k ω - S ω| ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
      _ ≤ (d : ℝ≥0∞) * (∫⁻ x, ENNReal.ofReal (δ k x)) +
          ∫⁻ x, ENNReal.ofReal (δ k x) ∂μ := by
        rw [lintegral_add_left' hmF]
        exact add_le_add (hfinite k) (hr k)
      _ ≤ (d + 1 : ℝ≥0∞) * ENNReal.ofReal (∫ x, δ k x ∂(volume + μ)) := by
        rw [hδe, add_mul, one_mul]
        exact add_le_add (mul_le_mul_right le_self_add _) le_add_self
  have hSm := aemeasurable_symRadonApply hν.1 hcm hA hb i j
  filter_upwards [(lintegral_eq_zero_iff' (continuous_abs.measurable.comp_aemeasurable (hL.sub hSm)).ennreal_ofReal).1 hz] with ω hω
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hω) (abs_nonneg _)))

end MatrixChaos.Energy
