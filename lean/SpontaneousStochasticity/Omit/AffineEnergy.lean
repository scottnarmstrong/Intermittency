module

public import SpontaneousStochasticity.Omit.AffineGradient
public import SpontaneousStochasticity.Omit.SignedOrientation
import SpontaneousStochasticity.Omit.BaseEnergyShift
import SpontaneousStochasticity.Omit.SlopeErrorMoment
import SpontaneousStochasticity.Omit.SpatialTriangle
import SpontaneousStochasticity.Omit.SpatialMoment
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The uniform patch energy of the signed affine expansion -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad Blocks Diffstat Interfaces.Energy
open Algsuperdiff.Section4.Support
open scoped ENNReal

private theorem omission_affine_realization_energy {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    {U : Set (Vec d)} (ν σ : ℝ) (p : ShellSequence d → Vec d) (F : Fin d → ShellGradientL2 P)
    (ω : ShellSequence d) (hf : ∀ i, MemLp (fun x =>
      HilbertVec.ofVec (blockGradientRealization (basisVec i) (F i) ω x)) 2 (volume.restrict U)) :
    blockNormalizedEnergy ν σ U (omissionAffineGradient p F ω) ≤
      ∑ i, |p ω i| * blockNormalizedEnergy ν σ U (blockGradientRealization (basisVec i) (F i) ω) := by
  have he (x : Vec d) : HilbertVec.ofVec (omissionAffineGradient p F ω x) =
      ∑ i, p ω i • HilbertVec.ofVec (blockGradientRealization (basisVec i) (F i) ω x) := by
    change (HilbertVec.continuousLinearEquivVec d).symm (∑ i, p ω i •
      blockGradientRealization (basisVec i) (F i) ω x) = _
    rw [map_sum]
    simp only [map_smul]
    rfl
  unfold Interfaces.Common.blockNormalizedEnergy
  simp_rw [he]
  have H := mul_le_mul_of_nonneg_left
    (omission_spatial_norm_sum_le Finset.univ (p ω)
      (fun i x => HilbertVec.ofVec (blockGradientRealization (basisVec i) (F i) ω x)) (fun i _ => hf i))
    (Real.sqrt_nonneg (ν / σ))
  rw [Finset.mul_sum] at H
  exact H.trans_eq (Finset.sum_congr rfl fun i _ => by ring)

/-- Cutoff energy and order-16 comparison slopes bound the complete
signed affine gradient on every pairing patch in order eight. -/
theorem exists_omission_affine_energy (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ K : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < K ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m j : ℤ), m ≤ j → ∀ (z : Vec d) (adjoint : Bool),
        let σ : ℝ := effectiveDiffusivity P hP m ν
        let F := fun i : Fin d => stationaryCorrection hP
          (omission_signed_stationary_skew (retainedShellSum_cutoff_isStationarySkewField hP m) adjoint)
          ν (basisVec i)
        let U := openCube z ((3 : ℝ) ^ j)
        ∀ (p : ShellSequence d → Vec d) (A : ℝ), 0 ≤ A →
          (∀ i, MemLp (fun ω => p ω i) 16 P.toMeasure ∧
            eLpNorm (fun ω => p ω i) 16 P.toMeasure ≤ ENNReal.ofReal A) →
          ∃ Y : ShellSequence d → ℝ, MemLp Y 8 P.toMeasure ∧
            eLpNorm Y 8 P.toMeasure ≤ ENNReal.ofReal ((d : ℝ) * (A * K)) ∧
            ∀ᵐ ω ∂P.toMeasure, blockNormalizedEnergy ν σ U (omissionAffineGradient p F ω) ≤ Y ω := by
  obtain ⟨γ₀, K, hg, hg32, hK, H⟩ := exists_omission_cutoff_energy_shift d cstar hcstar
  refine ⟨γ₀, K, hg, hg32, hK, ?_⟩
  intro γ hγ hsmall P hP ν m j hj z adjoint σ F U p A hA hp
  let E := fun i ω => blockNormalizedEnergy ν σ U (blockGradientRealization (basisVec i) (F i) ω)
  have he (i : Fin d) : MemLp (E i) 64 P.toMeasure ∧ eLpNorm (E i) 64 P.toMeasure ≤ ENNReal.ofReal K := by
    have H := H γ hγ hsmall P hP ν m j hj (basisVec i) z (vecNormSq_basisVec i)
    let hk := retainedShellSum_cutoff_isStationarySkewField hP m
    cases adjoint
    · have hF := stationaryCorrection_spec hP (omission_signed_stationary_skew hk false) ν (basisVec i)
      change IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) +
        (if false then -1 else 1 : ℝ) • retainedShellSum m ∅ ∅ ω 0) (basisVec i) (F i) at hF
      simp only [Bool.false_eq_true, ite_false, one_smul] at hF
      have heq := (existsUnique_stationaryCorrection hP hk ν (basisVec i)).unique hF
        (stationaryCorrection_spec hP hk ν (basisVec i))
      simpa only [E, heq] using H.1
    · have hF := stationaryCorrection_spec hP (omission_signed_stationary_skew hk true) ν (basisVec i)
      change IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) +
        (if true then -1 else 1 : ℝ) • retainedShellSum m ∅ ∅ ω 0) (basisVec i) (F i) at hF
      simp only [ite_true, neg_one_smul] at hF
      have heq := (existsUnique_stationaryCorrection hP (stationarySkewField_neg hk) ν (basisVec i)).unique hF
        (stationaryCorrection_spec hP (stationarySkewField_neg hk) ν (basisVec i))
      simpa only [E, heq] using H.2
  have hm (i : Fin d) : MemLp (E i) 16 P.toMeasure := (he i).1.mono_exponent (by norm_num)
  have hn (i : Fin d) : eLpNorm (E i) 16 P.toMeasure ≤ ENNReal.ofReal K :=
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (16 : ℝ≥0∞) ≤ 64)).trans (he i).2
  let : ENNReal.HolderTriple 16 16 8 := by
    have H : (16 : ℝ).HolderTriple 16 8 := by norm_num [Real.holderTriple_iff]
    simpa only [ENNReal.ofReal_ofNat] using H.ennrealOfReal
  obtain ⟨hY, hYn⟩ := omission_slope_error_moment (by norm_num : (1 : ℝ≥0∞) ≤ 8)
    (fun i ω => p ω i) E hA hK.le (fun i => (hp i).1) hm (fun i => (hp i).2) hn
  refine ⟨_, hY, by simpa only [Fintype.card_fin] using hYn, ?_⟩
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr
    ((Classical.volume_openCube_side _ (by positivity)).trans_ne ENNReal.ofReal_ne_top)
  have hf (i : Fin d) : ∀ᵐ ω ∂P.toMeasure, MemLp (fun x =>
      HilbertVec.ofVec (blockGradientRealization (basisVec i) (F i) ω x)) 2 (volume.restrict U) := by
    filter_upwards [ae_memLp_two_shellRealization hP (Lp.stronglyMeasurable (F i)).measurable (Lp.memLp (F i))
      (volume.restrict U)] with ω hω
    exact (memLp_const (HilbertVec.ofVec (basisVec i))).add hω
  filter_upwards [ae_all_iff.2 hf] with ω hω
  refine (omission_affine_realization_energy ν σ p F ω hω).trans (Finset.sum_le_sum fun i _ => ?_)
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)

end SpontaneousStochasticity.Omit
