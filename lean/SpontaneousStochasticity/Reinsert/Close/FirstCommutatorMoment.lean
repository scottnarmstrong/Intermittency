module

public import SpontaneousStochasticity.Reinsert.Close.NormalizedCommutator
import SpontaneousStochasticity.Reinsert.Close.FirstCutoffFluxMoment
import SpontaneousStochasticity.Energy.KernelSupport
import SpontaneousStochasticity.Resolvent.Killed.Variational
public import SpontaneousStochasticity.Classical.CampanatoAverages
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The order-ten first-order commutator bound -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Radial MeasureTheory Algsuperdiff.Section4.Support Interfaces.Blocksetup
open scoped ENNReal Convolution Matrix.Norms.Elementwise

private theorem reinsertion_commutator_gauge_finite {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {H : Ω → ℝ≥0∞} {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞)
    (hH : MemLp H q μ) : ∀ᵐ ω ∂μ, H ω < ∞ := by
  have hn := hH.eLpNorm_ne_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq hH.aestronglyMeasurable] at hn
  simp only [enorm_eq_self] at hn
  have hp := ENNReal.toReal_pos hq0 hq
  have hi : (∫⁻ ω, (H ω) ^ q.toReal ∂μ) ≠ ∞ := by
    intro ht
    rw [ht, ENNReal.top_rpow_of_pos (by positivity)] at hn
    exact hn rfl
  filter_upwards [ae_lt_top' (hH.aemeasurable.pow_const q.toReal) hi] with ω hw
  by_contra! htop
  rw [top_unique htop, ENNReal.top_rpow_of_pos hp] at hw
  exact (lt_irrefl ∞) hw

/-- At the origin, the normalized commutator has its order-ten moment
by the order-160/11 shell derivative gauge and the order-32 oscillation.
The normalization is that of sections/05-contraction.tex:330. -/
theorem exists_reinsertion_first_commutator_moment {d : ℕ} (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      (m : ℤ) (σ : ℝ), 0 < σ →
      let Q := openCube (0 : Vec d) ((3 : ℝ) ^ m)
      ∀ (u : Ω → H1Function Q) (g : Ω → Vec d → Vec d) (H : Ω → CoeffField d),
        Measurable (Function.uncurry g) → Measurable (Function.uncurry H) →
        (∀ ω, ContDiff ℝ 2 (H ω)) →
        (∀ᵐ ω ∂μ, (u ω).grad =ᵐ[volume.restrict Q] g ω) →
        let O := fun ω => (3 : ℝ) ^ (-m) * Classical.normalizedCubeOscillation Q (u ω).toFun
        let J := fun ω => forcingHolderGauge m σ Q (H ω)
        MemLp O 32 μ → MemLp J (ENNReal.ofReal (160 / 11)) μ →
        let R := fun ω => σ⁻¹ • ∫ y in Q, radialMollifier ζ m (-y) •
          HilbertVec.ofVec (matVecMul (H ω y - H ω 0) (g ω y))
        MemLp R 10 μ ∧ eLpNorm R 10 μ ≤
          ENNReal.ofReal C * eLpNorm J (ENNReal.ofReal (160 / 11)) μ * eLpNorm O 32 μ := by
  obtain ⟨C, hC, HC⟩ := exists_reinsertion_normalized_radial_commutator ζ hζ hζc hζs
  refine ⟨C, hC, ?_⟩
  intro Ω _ μ m σ hσ Q u g H hg hH hHc hu O J hO hJ R
  let k := fun y => radialMollifier ζ m (-y)
  have ⟨hkc, _, _⟩ := Energy.block_mollifier_origin_support m hζ hζc hζs
  let A (ω : Ω) (y : Vec d) := H ω y - H ω 0
  have hA : Measurable (Function.uncurry A) := hH.sub
    ((hH.comp (measurable_id.prodMk measurable_const)).comp measurable_fst)
  have hI := reinsertion_flux_integral_measurable Q hA hg (show Measurable k from hkc.continuous.measurable)
  have hR : Measurable R := hI.const_smul σ⁻¹
  have hQ : MeasurableSet Q :=
    (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ m)).isOpen.measurableSet
  let q := ENNReal.ofReal (160 / 11)
  let W := fun ω => C * (J ω).toReal
  have hWm : AEMeasurable W μ := hJ.aemeasurable.ennreal_toReal.const_mul _
  have hWb : eLpNorm W q μ ≤ ENNReal.ofReal C * eLpNorm J q μ := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' q hWm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [show W ω = C * (J ω).toReal from rfl, Real.enorm_eq_ofReal (by positivity), ENNReal.ofReal_mul hC,
      enorm_eq_self]
    gcongr
    exact ENNReal.ofReal_toReal_le
  have hWp : MemLp W q μ := memLp_iff.mpr (hWb.trans_lt (ENNReal.mul_lt_top
    ENNReal.ofReal_lt_top hJ.eLpNorm_lt_top))
  have hfin := reinsertion_commutator_gauge_finite (by norm_num)
    ENNReal.ofReal_ne_top hJ
  have hbound : ∀ᵐ ω ∂μ, ‖R ω‖ₑ ≤ ‖(W • O) ω‖ₑ := by
    filter_upwards [hu, hfin] with ω hw hfinω
    let V := fun x => HilbertVec.ofVec (matVecMul (A ω x) ((u ω).grad x))
    have hconv : (radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Q.indicator V) 0 =
        ∫ y in Q, k y • V y := by
      rw [convolution_lsmul_swap, ← integral_indicator hQ]
      congr 1
      funext y
      by_cases hy : y ∈ Q
      · simp only [zero_sub, Set.indicator_of_mem hy, k]
      · simp only [Set.indicator_of_notMem hy, smul_zero]
    have he : R ω = σ⁻¹ •
        (radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Q.indicator V) 0 := by
      rw [hconv]
      apply congrArg (σ⁻¹ • ·)
      exact integral_congr_ae (hw.symm.mono fun y hy =>
        congrArg (fun v => k y • HilbertVec.ofVec (matVecMul (A ω y) v)) hy)
    have hO0 : 0 ≤ O ω :=
      mul_nonneg (by positivity) (normalizedL2On_nonneg Q _)
    have hmul : 0 ≤ W ω * O ω := mul_nonneg (mul_nonneg hC ENNReal.toReal_nonneg) hO0
    change ‖R ω‖ₑ ≤ ‖W ω * O ω‖ₑ
    rw [he, enorm_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr hσ.le), ENNReal.ofReal_inv_of_pos hσ,
      Real.enorm_eq_ofReal hmul, ENNReal.ofReal_mul
        (mul_nonneg hC ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hfinω.ne]
    have Hc := HC m 0 σ hσ (u ω) (H ω) (hHc ω)
    have heq : ((3 : ℝ) ^ m)⁻¹ = (3 : ℝ) ^ (-m) := by rw [zpow_neg]
    simpa only [O, J, V, A, heq, Classical.normalizedCubeOscillation] using Hc
  have hreal : (160 / 11 : ℝ).HolderTriple 32 10 := by norm_num [Real.holderTriple_iff]
  let : ENNReal.HolderTriple q 32 10 := by
    simpa only [q, ENNReal.ofReal_ofNat] using hreal.ennrealOfReal
  have hprod : MemLp (W • O) 10 μ := hWp.smul hO
  have hnorm := eLpNorm_mono_enorm_ae (p := 10) hR.aestronglyMeasurable hbound
  have hn : eLpNorm R 10 μ ≤ _ := hnorm.trans
    ((eLpNorm_smul_le_mul_eLpNorm (p := q) (q := 32) (r := 10) hWp.aestronglyMeasurable hO.aestronglyMeasurable).trans
      (mul_le_mul_left hWb _))
  exact ⟨memLp_iff.mpr (hnorm.trans_lt hprod.eLpNorm_lt_top), hn⟩

end SpontaneousStochasticity.Reinsert
