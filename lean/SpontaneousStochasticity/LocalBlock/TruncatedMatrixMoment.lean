module

public import SpontaneousStochasticity.LocalBlock.IidCellMatrices
public import SpontaneousStochasticity.Interfaces.Common
import SpontaneousStochasticity.LocalBlock.GoodBasisFine
import SpontaneousStochasticity.LocalBlock.ChildPairing
import SpontaneousStochasticity.LocalBlock.FinePartition
import SpontaneousStochasticity.LocalBlock.NeighborCounts
import all SpontaneousStochasticity.LocalBlock.ScoreAverage
import SpontaneousStochasticity.Pairing.Moments
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # Fourth moments of the good-child matrix entries -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Interfaces.Dirmean Interfaces.Common Pairing PairingScaling
open scoped ENNReal

/-- On good children the fourth norm of each truncated matrix entry is at
most the bottom pairing fourth norm times a constant and (3^{dk}). -/
theorem localBlock_truncatedMatrixMoment (d : ℕ) (hd : 2 ≤ d) (cstar Creg : ℝ)
    (hcs : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    isCutoffPairingRegularityConstant d cstar Creg →
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < C ∧
    ∀ {γ : ℝ} (_hγ : 0 < γ), γ ≤ γ₀ →
    ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (ν : {v : ℝ // 0 < v}) (m k : ℤ) (hk : 2 ≤ k) (δ : ℝ), 0 ≤ δ →
      Creg * Real.sqrt γ ≤ 1 / 4 →
      ∀ (Cψ : ℝ) (ψ : Vec d → ℝ) (hψ : isDirichletCellBump (m + k) Cψ ψ) (i j : Fin d),
      let σ := effectiveDiffusivity P hP m ν
      let F := fun ω => (localBlock_childGood hP ν Creg δ 40 m k hk 0).indicator
        (localBlock_cellMatrix m k ν σ Cψ ψ hψ) ω i j
      MemLp F 4 P.toMeasure ∧
        eLpNorm F 4 P.toMeasure ≤
          ENNReal.ofReal (C * max Cψ 0 * (3 : ℝ) ^ ((d : ℝ) * (k : ℝ))) *
            localPairingFourthMoment hP Creg m ν := by
  let : NeZero d := ⟨by omega⟩
  intro hreg
  obtain ⟨γ₀, A, hγ₀, hγ₁, hA, HA⟩ := localBlock_goodBasisFine d hd cstar Creg hcs hreg
  obtain ⟨Cχ, hCχ, Hχ⟩ := localBlock_finePartition d hd
  refine ⟨γ₀, (7 : ℝ) ^ d * Cχ * A ^ 2, hγ₀, hγ₁, by positivity, ?_⟩
  intro γ hγ hsmall P hP ν m k hk δ hδ hβ₁ Cψ ψ hψ i j σ F
  have hCreg : 0 ≤ Creg := by
    obtain ⟨_, _, _, _, _, h, _⟩ := hreg
    exact zero_le_one.trans h
  have hβ : 0 ≤ Creg * Real.sqrt γ := mul_nonneg hCreg (Real.sqrt_nonneg _)
  have hβ' : Creg * Real.sqrt γ < 1 / 2 := hβ₁.trans_lt (by norm_num)
  let W := openCube (0 : Vec d) ((3 : ℝ) ^ (m + k + 2))
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ (m + k))
  let S := localBlock_fineNeighbors m k (0 : Vec d)
  let y (l : Fin d → ℤ) : Vec d := (3 : ℝ) ^ (m - 1) • fun a => (l a : ℝ)
  let f (l : Fin d → ℤ) (ω : ShellSequence d) := (localPairingRandomScore hP Creg m ν (y l) ω).toReal
  let G := localBlock_childGood hP ν Creg δ 40 m k hk 0
  let R := (volume (openCube (0 : Vec d) ((3 : ℝ) ^ m))).toReal / (volume Q).toReal
  let D := A * (3 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ))
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  obtain ⟨χ, hχ, _⟩ := Hχ m
  have hψs : pairingTestSize m ψ ≤ ENNReal.ofReal Cψ := by
    refine le_trans ?_ (show pairingTestSize (m + k) ψ ≤ _ from ?_)
    · unfold pairingTestSize
      exact add_le_add_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega : m ≤ m + k))) _) _
    · simpa only [pairingTestSize, euclideanNorm_eq_norm_ofVec] using hψ.2.2.2.2.2
  have hψr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hψs
  rw [ENNReal.toReal_ofReal'] at hψr
  have hfull : ∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d γ :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).2 (Model.omegaReg_measure_eq_one P hP)
  have hpoint : ∀ᵐ ω ∂P.toMeasure,
      ‖F ω‖ ≤ (R * Cχ * max Cψ 0 * D ^ 2) * ∑ l ∈ S, f l ω := by
    filter_upwards [hfull, ae_all_iff.2 (HA hγ hsmall hP ν m)] with ω hω hFine
    by_cases hw : ω ∈ G
    · let ω' : OmegaReg d γ := ⟨ω, hω⟩
      let κ := cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ω')
      let Ab (b : Bool) : CoeffField d := fun x => ν.1 • (1 : Mat d) +
        (if b then -1 else (1 : ℝ)) • κ x
      obtain ⟨u, v, hu, hv, hM⟩ := localBlock_cellMatrix_agree hγ m k ν σ Cψ ψ hψ ω'
      have hA₀ : (fun x => ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω x) = Ab false := by
        funext x
        simp only [Ab, Bool.false_eq_true, ite_false, one_smul, κ]
        rw [Blocks.retainedShellSum_eq_abk_cutoff hγ ω']
      have hA₁ : (fun x => (ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω x).transpose) =
          Ab true := by
        funext x
        rw [show ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω x = Ab false x from congrFun hA₀ x]
        simp only [Ab, ite_true, Bool.false_eq_true, ite_false, one_smul, neg_one_smul,
          Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, κ, cutoff_skew]
      have hunit (a : Fin d) : ‖HilbertVec.ofVec (basisVec a)‖ = 1 := by
        have hsq : ‖HilbertVec.ofVec (basisVec a)‖ ^ 2 = 1 := by
          rw [HilbertVec.norm_sq_eq_vecDot]
          exact vecNormSq_basisVec a
        nlinarith only [norm_nonneg (HilbertVec.ofVec (basisVec a)), hsq]
      have hh := localBlock_childPairing_le hP hγ ν ω' Creg m k hk 0 Cχ χ ψ hχ
        (hψ.1.of_le (by simp)) hψ.2.1
      have hSupp : tsupport ψ ⊆ Q := by
        dsimp only [Q]
        exact hψ.2.2.1.trans (by
          rw [Classical.openCube_eq_supBall _ (by positivity), Classical.openCube_eq_supBall _ (by positivity)]
          apply Metric.ball_subset_ball
          have hp : 0 < (3 : ℝ) ^ (m + k) := by positivity
          linarith only [hp])
      have hpair := hh hSupp hβ hβ' (u i) (v j) (fun _ => D) (fun _ => D) ?_
      · change ‖G.indicator (localBlock_cellMatrix m k ν σ Cψ ψ hψ) ω i j‖ ≤ _
        rw [Set.indicator_of_mem hw, hM i j, Real.norm_eq_abs]
        refine hpair.trans ?_
        rw [max_eq_left hCχ.le, ← Finset.mul_sum]
        change R * Cχ * (pairingTestSize m ψ).toReal * (D * D * ∑ l ∈ S, f l ω) ≤ _
        have he : R * Cχ * (pairingTestSize m ψ).toReal * (D * D * ∑ l ∈ S, f l ω) =
            (R * Cχ * (pairingTestSize m ψ).toReal * D ^ 2) * ∑ l ∈ S, f l ω := by ring
        rw [he]
        gcongr
      · intro l hl
        obtain ⟨u', hu', hCu, huW, huN⟩ := hFine l hω k hk 0 false δ hδ hl hw
          (basisVec i) (u i) (hunit i) (by change isDirichletCellPotential W (Ab false) (basisVec i) (u i); rw [← hA₀]; exact hu i)
        obtain ⟨v', hv', hCv, hvW, hvN⟩ := hFine l hω k hk 0 true δ hδ hl hw
          (basisVec j) (v j) (hunit j) (by change isDirichletCellPotential W (Ab true) (basisVec j) (v j); rw [← hA₁]; exact hv j)
        refine ⟨u', v', 0, 0, hu', hv', hCu, hCv, continuous_zero.continuousOn,
          continuous_zero.continuousOn, ?_, ?_, hD, hD, huN, hvN⟩
        · simpa only [Ab, Bool.false_eq_true, ite_false, one_smul] using huW
        · simpa only [Ab, ite_true, neg_one_smul] using hvW
    · change ‖G.indicator (localBlock_cellMatrix m k ν σ Cψ ψ hψ) ω i j‖ ≤ _
      rw [Set.indicator_of_notMem hw, Matrix.zero_apply, norm_zero]
      exact mul_nonneg (by dsimp only [R]; positivity)
        (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  have hM := localBlock_truncatedCellMatrix_measurable hP ν Creg δ 40 hCreg
    (hβ'.trans (by norm_num)) m k hk Cψ ψ hψ
  have hF : Measurable F := (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
    (hM.mono (Shell.restrictionSigma_le_ambient _ _) le_rfl))
  let ρ := localPairingFourthMoment hP Creg m ν
  have hρ : ρ < ⊤ := localPairingFourthMoment_lt_top hP Creg hβ hβ' m ν
  have hnorm : eLpNorm F 4 P.toMeasure ≤
      ENNReal.ofReal ((7 : ℝ) ^ d * Cχ * A ^ 2 * max Cψ 0 *
        (3 : ℝ) ^ ((d : ℝ) * (k : ℝ))) * ρ := by
    let J := R * Cχ * max Cψ 0 * D ^ 2
    have hJ : 0 ≤ J := by dsimp only [J, R]; positivity
    have hff : (fun ω => J * ∑ l ∈ S, f l ω) = J • (∑ l ∈ S, f l) := by
      funext ω
      rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    refine (eLpNorm_mono_ae_real hF.aestronglyMeasurable hpoint).trans ?_
    rw [hff, eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hJ]
    have hsum : eLpNorm (∑ l ∈ S, f l) 4 P.toMeasure ≤ (S.card : ℝ≥0∞) * ρ := by
      refine (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 4)).trans_eq ?_
      have he (l : Fin d → ℤ) : eLpNorm (f l) 4 P.toMeasure = ρ :=
        localBlock_score_eLpNorm hP Creg hβ hβ' m ν (y l)
      simp only [he, Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_right hsum _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hJ]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    have hcard := localBlock_volume_card_fineNeighbors (d := d) m k (by omega)
    have hDsq : D ^ 2 = A ^ 2 * (3 : ℝ) ^ ((d : ℝ) * (k : ℝ)) := by
      dsimp only [D]
      rw [mul_pow]
      congr 1
      rw [pow_two, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      congr 1
      ring
    rw [show J * (S.card : ℝ) = (R * (S.card : ℝ)) * (Cχ * max Cψ 0 * D ^ 2) by
      dsimp only [J]; ring, hDsq]
    convert mul_le_mul_of_nonneg_right hcard
      (show 0 ≤ Cχ * max Cψ 0 * (A ^ 2 * (3 : ℝ) ^ ((d : ℝ) * (k : ℝ))) by positivity) using 1
    ring
  exact ⟨hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hρ), hnorm⟩

end SpontaneousStochasticity.LocalBlock
