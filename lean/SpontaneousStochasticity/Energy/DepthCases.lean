module

public import SpontaneousStochasticity.Energy.CubeComparison
public import SpontaneousStochasticity.CutoffRegularity.LocalDepth
import SpontaneousStochasticity.Depth.Sublevel
import SpontaneousStochasticity.CoarseObservables.CutoffAgreement
import SpontaneousStochasticity.Blocks.RetainedSums
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Energy descent in the full block at a finite local depth -/

public section

namespace SpontaneousStochasticity.Energy

open Algsuperdiff.Section4.Support Homogenization MeasureTheory
open CutoffRegularity Interfaces.Energy
open scoped ENNReal

private theorem energy_depth_zero_load {d : ℕ} (Q : Set (Vec d)) :
    Holdercut.holdercutDataSeminorm Q (0 : Vec d → Vec d) = 0 := by
  simp [Holdercut.holdercutDataSeminorm, euclideanDist]

private theorem energy_norm_eq_sqrt_normSq {d : ℕ} (x : Vec d) :
    ‖HilbertVec.ofVec x‖ = Real.sqrt (vecNormSq x) := by
  change ‖HilbertVec.ofVec x‖ =
    Real.sqrt (vecDot (HilbertVec.ofVec x).toVec (HilbertVec.ofVec x).toVec)
  rw [← HilbertVec.norm_sq_eq_vecDot (HilbertVec.ofVec x), Real.sqrt_sq (norm_nonneg _)]

/-- On either signed full cutoff, the finite depth gives the regular
estimate through its admissible scales. On the other scales the volume
ratio is bounded by the same depth, as in sections/06-rate.tex:82–85. -/
theorem block_energy_le_top_depth {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (hγ : 0 < γ) (ν : {v : ℝ // 0 < v})
    {m j : ℤ} {CA Creg : ℝ} (hCreg : 1 ≤ Creg) (hCA : 0 ≤ CA)
    (hwidth : ((j : ℝ) - m) ≤ (Real.sqrt γ)⁻¹)
    (z : Vec d) (ω : OmegaReg d γ) (adjoint : Bool) :
    let α := 1 - CA * Real.sqrt γ
    let N := localCutoffDepth hP ν α Creg j j z ω.1
    let σ := (effectiveDiffusivity P hP m ν : ℝ)
    let Q := openCube z ((3 : ℝ) ^ j)
    N < ⊤ → ∀ u : H1Function Q,
      IsDivFormWeakSolutionOn (fun x =>
        ν.1 • (1 : Mat d) + (if adjoint then -Blocks.retainedShellSum j ∅ ∅ ω.1 x
          else Blocks.retainedShellSum j ∅ ∅ ω.1 x)) Q u 0 →
      ∀ n : ℤ, m ≤ n → n ≤ j →
        blockNormalizedEnergy ν.1 σ (openCube z ((3 : ℝ) ^ n)) u.grad ≤
          (Creg * (3 : ℝ) ^ CA) * (3 : ℝ) ^ ((d : ℝ) * (N.toNat : ℝ) / 2) *
            blockNormalizedEnergy ν.1 σ Q u.grad := by
  classical
  intro α N σ Q hN u hu n hmn hnj
  have hCreg₀ := zero_le_one.trans hCreg
  have hα : α ≤ 1 := sub_le_self _ (mul_nonneg hCA (Real.sqrt_nonneg _))
  have hN' : N ≤ (N.toNat : ℕ∞) :=
    (ENat.natCast_toNat_eq_self.mpr hN.ne).ge
  obtain ⟨_, _, htest⟩ :=
    (Depth.localCutoffDepth_le_coe_iff hP ν α Creg j j z ω.1 N.toNat hα hCreg₀).mp hN'
  let : CompactSpace (closure Q) :=
    isCompact_iff_compactSpace.1 (localDepth_isCompact_closure j z)
  have hzero := energy_depth_zero_load Q
  have hregconst : 1 ≤ Creg * (3 : ℝ) ^ CA := by
    exact one_le_mul_of_one_le_of_one_le hCreg (Real.one_le_rpow (by norm_num) hCA)
  have hdepthconst : 1 ≤ (3 : ℝ) ^ ((d : ℝ) * (N.toNat : ℝ) / 2) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hE : 0 ≤ blockNormalizedEnergy ν.1 σ Q u.grad :=
    mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)
  by_cases hn : n ≤ j - (N.toNat : ℤ)
  · have hloc (x : Vec d) (hx : x ∈ Q) :
        CoarseObservables.localCutoff Q j ω.1 ⟨x, subset_closure hx⟩ =
          Blocks.retainedShellSum j ∅ ∅ ω.1 x := by
      rw [CoarseObservables.localCutoff_eq_tsum_of_omegaReg Q hγ ω,
        Blocks.retainedShellSum_apply_of_omegaReg hγ ω]
      simp [Blocks.retainedShellWeight]
    have hload : Holdercut.holdercutDataSeminorm Q (0 : Vec d → Vec d) < ∞ := by
      rw [hzero]
      exact ENNReal.zero_lt_top
    have hu' : IsDivFormWeakSolutionOn (fun x => ν.1 • (1 : Mat d) +
        if hx : x ∈ Q then
          if !adjoint then CoarseObservables.localCutoff Q j ω.1 ⟨x, subset_closure hx⟩
            else -CoarseObservables.localCutoff Q j ω.1 ⟨x, subset_closure hx⟩
        else 0) Q u 0 := by
      intro φ
      rw [← hu φ]
      apply setIntegral_congr_fun
      · change MeasurableSet (openCube z ((3 : ℝ) ^ j))
        rw [Classical.openCube_eq_supBall z (by positivity)]
        exact Metric.isOpen_ball.measurableSet
      · intro x hx
        dsimp only
        rw [dite_eq_left hx, hloc x hx]
        cases adjoint <;> rfl
    have he := (htest (!adjoint) 0 hload u hu').2
    have hz : z ∈ openCube z ((3 : ℝ) ^ (j - 1)) := by
      rw [Classical.openCube_eq_supBall z (by positivity)]
      exact Metric.mem_ball_self (by positivity)
    have henergy := he z hz n hn
    simp only [energy_depth_zero_load, ENNReal.toReal_zero, mul_zero, add_zero,
      ← energy_norm_eq_sqrt_normSq] at henergy
    have hscale : Real.sqrt σ⁻¹ * Real.sqrt ν.1 = Real.sqrt (ν.1 / σ) := by
      rw [← Real.sqrt_mul (inv_nonneg.mpr (effectiveDiffusivity P hP m ν).2.le),
        mul_comm, ← div_eq_mul_inv]
    have hnorm := mul_le_mul_of_nonneg_left henergy (Real.sqrt_nonneg σ⁻¹)
    rw [← mul_assoc, hscale] at hnorm
    have hexp : (1 - α) * ((j : ℝ) - n) ≤ CA := by
      have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
      have hs : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
      change (1 - (1 - CA * Real.sqrt γ)) * ((j : ℝ) - n) ≤ CA
      rw [sub_sub_cancel]
      calc
        _ ≤ (CA * Real.sqrt γ) * (Real.sqrt γ)⁻¹ :=
          mul_le_mul_of_nonneg_left ((sub_le_sub_left hmn' _).trans hwidth) (mul_nonneg hCA hs.le)
        _ = CA := by rw [mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]
    change Real.sqrt (ν.1 / σ) * _ ≤ _
    refine hnorm.trans ?_
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hexp
    calc
      _ = (Creg * (3 : ℝ) ^ ((1 - α) * ((j : ℝ) - n))) *
          blockNormalizedEnergy ν.1 σ Q u.grad := by
        unfold Interfaces.Common.blockNormalizedEnergy
        rw [← hscale]
        dsimp only [Q]
        ring
      _ ≤ Creg * (3 : ℝ) ^ CA * blockNormalizedEnergy ν.1 σ Q u.grad :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCreg₀) hE
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hdepthconst) hE
  · have hjn : ((j : ℝ) - n) ≤ (N.toNat : ℝ) := by
      have : j - n ≤ (N.toNat : ℤ) := by omega
      exact_mod_cast this
    have hpow : (3 : ℝ) ^ (((j : ℝ) - n) * (d : ℝ) / 2) ≤
        (3 : ℝ) ^ ((d : ℝ) * (N.toNat : ℝ) / 2) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [mul_comm (d : ℝ)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hjn (Nat.cast_nonneg d))
        (by norm_num)
    have hg : IntegrableOn (fun x => ‖HilbertVec.ofVec (u.grad x)‖ ^ 2) Q := by
      have hg' := (HilbertVec.ofVecL d).toContinuousLinearMap.comp_memLp' u.grad_memVectorL2
      exact (memLp_two_iff_integrable_sq_norm hg'.aestronglyMeasurable).mp hg'
    have h := block_energy_le_of_scale_le z ν.1 σ u.grad
      (r := (n : ℝ)) (s := (j : ℝ)) (by exact_mod_cast hnj)
      (by rwa [Real.rpow_intCast])
    rw [Real.rpow_intCast, Real.rpow_intCast] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (hpow.trans (le_mul_of_one_le_left (by positivity) hregconst)) hE)

end SpontaneousStochasticity.Energy
