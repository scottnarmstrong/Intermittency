module

public import SpontaneousStochasticity.Riesz.PotentialRange
public import SpontaneousStochasticity.Riesz.EuclideanEndpoint
import SpontaneousStochasticity.Riesz.WindowLpPairing
import SpontaneousStochasticity.Riesz.BoundedLpDuality
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Whole-domain stationary Lᵖ transference -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory EuclideanProjection Homogenization Grad Filter
open scoped ENNReal Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem tendsto_Lp_riesz_normCut
    (F : Lp (HilbertVec d) 2 P.toMeasure) :
    ∃ (f : ℕ → ShellSequence d → HilbertVec d) (B : ℕ → ℝ)
      (h : ∀ n, MemLp (f n) 2 P.toMeasure),
      (∀ n, Measurable (f n)) ∧ (∀ n ω, ‖f n ω‖ ≤ B n) ∧
      (∀ n ω, ‖f n ω‖ ≤ ‖F ω‖) ∧
      Tendsto (fun n => (h n).toLp (f n)) atTop (𝓝 F) := by
  let S (n : ℕ) := {ω : ShellSequence d | ‖F ω‖ ≤ (n : ℝ)}
  have hm := (Lp.stronglyMeasurable F).measurable
  have hs (n : ℕ) : MeasurableSet (S n) := measurableSet_le hm.norm measurable_const
  let f (n : ℕ) := (S n).indicator (⇑F)
  have hf (n : ℕ) : Measurable (f n) := hm.indicator (hs n)
  have hnorm (n : ℕ) (ω : ShellSequence d) : ‖f n ω‖ ≤ ‖F ω‖ := by
    by_cases hw : ω ∈ S n
    · dsimp only [f]
      rw [Set.indicator_of_mem hw]
    · dsimp only [f]
      rw [Set.indicator_of_notMem hw, norm_zero]
      exact norm_nonneg _
  have hb (n : ℕ) (ω : ShellSequence d) : ‖f n ω‖ ≤ n := by
    by_cases hw : ω ∈ S n
    · dsimp only [f]
      rw [Set.indicator_of_mem hw]
      exact hw
    · dsimp only [f]
      rw [Set.indicator_of_notMem hw, norm_zero]
      exact Nat.cast_nonneg _
  have h (n : ℕ) : MemLp (f n) 2 P.toMeasure :=
    (Lp.memLp F).of_le (hf n).aestronglyMeasurable (ae_of_all _ (hnorm n))
  refine ⟨f, fun n => n, h, hf, hb, hnorm, ?_⟩
  have hcoe := Lp.toLp_coeFn F (Lp.memLp F)
  refine hcoe ▸ (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f h _ (Lp.memLp F)).mpr ?_
  have hdiff (n : ℕ) (ω : ShellSequence d) : ‖f n ω - F ω‖ ≤ ‖F ω‖ := by
    by_cases hw : ω ∈ S n
    · dsimp only [f]
      rw [Set.indicator_of_mem hw, sub_self, norm_zero]
      exact norm_nonneg _
    · dsimp only [f]
      rw [Set.indicator_of_notMem hw, zero_sub, norm_neg]
  have hfin : (∫⁻ ω, ‖F ω‖ₑ ^ (2 : ℝ) ∂P.toMeasure) ≠ ∞ := by
    simpa only [ENNReal.toReal_ofNat] using
      (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        ENNReal.ofNat_ne_top (Lp.eLpNorm_lt_top F)).ne
  have ht := tendsto_lintegral_of_dominated_convergence' (μ := P.toMeasure)
    (f := fun _ => 0) (fun ω => ‖F ω‖ₑ ^ (2 : ℝ))
    (fun n => (((hf n).sub hm).enorm.pow_const _).aemeasurable)
    (fun n => ae_of_all _ fun ω =>
      ENNReal.rpow_le_rpow (enorm_le_iff_norm_le.mpr (hdiff n ω)) (by norm_num))
    hfin (ae_of_all _ fun ω => by
      obtain ⟨n, hn⟩ := exists_nat_ge ‖F ω‖
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop n] with k hk
      have hw : ω ∈ S k := hn.trans (Nat.cast_le.mpr hk)
      change 0 = ‖f k ω - F ω‖ₑ ^ (2 : ℝ)
      dsimp only [f]
      rw [Set.indicator_of_mem hw, sub_self, enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)])
  rw [lintegral_zero] at ht
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    ((hf _).sub hm).aestronglyMeasurable, ENNReal.toReal_ofNat]
  simpa only [Function.comp_def, one_mul] using
    (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos (c := 1)
      ENNReal.one_ne_top (y := 1 / 2) (by norm_num)).comp ht

/-- Transference preserves the Euclidean bound for all stationary Lᵖ inputs
with p at least two, including the Lᵖ membership of the output. -/
theorem rieszStationaryMultiplier_memLp_eLpNorm_le_of_euclidean_bound
    (hd : 2 ≤ d) (hP : ShellLaw d gamma cstar P) {p : ℝ} (hp : 2 ≤ p)
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hEucl : ∀ F : SpatialVectorL2 d, MemLp (⇑F) (ENNReal.ofReal p) volume →
      MemLp (⇑(euclideanGradientProjection d F)) (ENNReal.ofReal p) volume ∧
        eLpNorm (⇑(euclideanGradientProjection d F)) (ENNReal.ofReal p) volume ≤
          C * eLpNorm (⇑F) (ENNReal.ofReal p) volume)
    (F : Lp (HilbertVec d) 2 P.toMeasure) (hF : MemLp (⇑F) (ENNReal.ofReal p) P.toMeasure) :
    MemLp (⇑(rieszStationaryMultiplier hP F)) (ENNReal.ofReal p) P.toMeasure ∧
      eLpNorm (⇑(rieszStationaryMultiplier hP F)) (ENNReal.ofReal p) P.toMeasure ≤
        C * eLpNorm (⇑F) (ENNReal.ofReal p) P.toMeasure := by
  let q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent (by linarith)
  let K := C.toReal * lpNorm (⇑F) (ENNReal.ofReal p) P.toMeasure
  have hK : 0 ≤ K := mul_nonneg ENNReal.toReal_nonneg lpNorm_nonneg
  have he : ENNReal.ofReal K = C * eLpNorm (⇑F) (ENNReal.ofReal p) P.toMeasure := by
    dsimp only [K]
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC, ofReal_lpNorm hF]
  rw [← he]
  apply memLp_eLpNorm_le_of_riesz_bounded_dual_tests (rieszStationaryMultiplier hP F) hp hpq hK
  intro g hgm hg G hG
  obtain ⟨B, hB⟩ := hg
  obtain ⟨f, A, h, hf, hA, hnorm, ht⟩ := tendsto_Lp_riesz_normCut F
  let Q := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule.starProjection
  have ht' : Tendsto (fun n => rieszStationaryMultiplier hP ((h n).toLp (f n))) atTop
      (𝓝 (rieszStationaryMultiplier hP F)) := by
    simp_rw [rieszStationaryMultiplier_eq_shellPotentialProjection]
    exact (Q.continuous.tendsto F).comp ht
  have hc : Continuous (fun x : Lp (HilbertVec d) 2 P.toMeasure => |inner ℝ G x|) :=
    (continuous_const.inner continuous_id).abs
  apply le_of_tendsto' ((hc.tendsto _).comp ht')
  intro n
  have hn := abs_inner_rieszStationaryMultiplier_le_of_euclidean_bound hd hP hpq C hC hEucl
    ((h n).toLp (f n)) G (hf n) hgm (h n).coeFn_toLp hG (hA n) hB
  refine hn.trans ?_
  have hle : lpNorm (f n) (ENNReal.ofReal p) P.toMeasure ≤
      lpNorm (⇑F) (ENNReal.ofReal p) P.toMeasure :=
    ENNReal.toReal_mono hF.eLpNorm_ne_top
      (eLpNorm_mono_ae (hf n).aestronglyMeasurable (ae_of_all _ (hnorm n)))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg) lpNorm_nonneg

/-- The stationary Riesz projection satisfies the exact Euclidean endpoint
bound on L⁶⁴. -/
theorem shellPotentialProjection_memLp_eLpNorm_le_norm64
    (hd : 2 ≤ d) (hP : ShellLaw d gamma cstar P)
    (F : Lp (HilbertVec d) 2 P.toMeasure) (hF : MemLp (⇑F) 64 P.toMeasure) :
    let Q := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule.starProjection
    MemLp (⇑(Q F)) 64 P.toMeasure ∧
      eLpNorm (⇑(Q F)) 64 P.toMeasure ≤
        ‖euclideanGradientProjection64 hd‖ₑ * eLpNorm (⇑F) 64 P.toMeasure := by
  dsimp only
  rw [← rieszStationaryMultiplier_eq_shellPotentialProjection hP]
  have h64 : ENNReal.ofReal 64 = 64 := by norm_num
  have hf : MemLp (⇑F) (ENNReal.ofReal 64) P.toMeasure := h64.symm ▸ hF
  have hEucl (f : SpatialVectorL2 d) (hf : MemLp (⇑f) (ENNReal.ofReal 64) volume) :
      MemLp (⇑(euclideanGradientProjection d f)) (ENNReal.ofReal 64) volume ∧
        eLpNorm (⇑(euclideanGradientProjection d f)) (ENNReal.ofReal 64) volume ≤
          ‖euclideanGradientProjection64 hd‖ₑ * eLpNorm (⇑f) (ENNReal.ofReal 64) volume := by
    rw [h64] at hf ⊢
    exact euclideanGradientProjection_eLpNorm_le_norm64 hd f hf
  have h := rieszStationaryMultiplier_memLp_eLpNorm_le_of_euclidean_bound hd hP
    (by norm_num : (2 : ℝ) ≤ 64) ‖euclideanGradientProjection64 hd‖ₑ enorm_ne_top hEucl F hf
  rwa [h64] at h

end SpontaneousStochasticity.Riesz
