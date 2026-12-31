module

public import SpontaneousStochasticity.Interfaces.Iterate
public import SpontaneousStochasticity.PairingScaling.Normalize
public import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import SpontaneousStochasticity.Bilinear.CellExpectation
import SpontaneousStochasticity.Bilinear.InteriorRateFactor
import SpontaneousStochasticity.Bilinear.InteriorVolume
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # The sum of the interior cell pairings -/

public section

namespace SpontaneousStochasticity.Bilinear

open Algsuperdiff.Frozen.Assumptions Homogenization Interfaces MeasureTheory Resolvent Set
open DivergenceFormProcess.Form.ZeroTraceSobolev
open scoped ENNReal

/-- Sum the cell estimates with the interior exponent κ₁/2
from sections/06-rate.tex:396. The hypothesis supplies `e.rate.iterate`. -/
theorem bilinear_interior_majorant_cond (h_iterate : Iterate.rateIterateStmt)
    (d : ℕ) (cstar Creg : ℝ) (hd : 2 ≤ d) (hcs : 0 < cstar) :
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∃ κ₁ gamma0 : ℝ, 0 < κ₁ ∧ 0 < gamma0 ∧ ∃ hcap : gamma0 ≤ 1 / 32,
      ∀ (γ : ℝ) (hγ : 0 < γ) (hsmall : γ ≤ gamma0) (M : ℕ) (lam : Ioi (0 : ℝ)),
        ∃ C : ℝ, 0 < C ∧
          ∀ (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d γ cstar P →
            ∀ (ν : Ioi (0 : ℝ)), (ν : ℝ) ≤ 1 →
            let n := (M : ℤ) - ⌊(κ₁ / 4) * Real.logb 3 (ν : ℝ)⁻¹⌋
            let a := (3 : ℝ) ^ n
            let R := (3 : ℝ) ^ M
            let Q := openCube (0 : Vec d) R
            let S := fun (j : ShellSequence d) (f : ScalarL2 Q) =>
              killedResolventOnSamples ⟨hγ, hsmall.trans hcap⟩ j 0 R ν.property lam.property.le f
            let z (k : Fin d → ℤ) : Vec d := fun i => a / 3 * (k i : ℝ)
            6 ≤ (M : ℤ) - n →
            ∀ (f g : ScalarL2 Q), MemLp f ∞ (volume.restrict Q) →
              MemLp g ∞ (volume.restrict Q) →
              ∀ (Z : Finset (Fin d → ℤ)) (χ : (Fin d → ℤ) → Vec d → ℝ) (K : ℝ), 0 ≤ K →
                (∀ k ∈ Z, openCube (z k) (9 * a) ⊆ Q) →
                (∀ k ∈ Z, ContDiff ℝ 1 (χ k) ∧ HasCompactSupport (χ k) ∧
                  tsupport (χ k) ⊆ openCube (z k) a ∧
                  PairingScaling.pairingTestSize n (χ k) ≤ ENNReal.ofReal K) →
                ∃ Y : ShellSequence d → ℝ≥0∞, Measurable Y ∧
                  (∀ᵐ j ∂P.toMeasure, ENNReal.ofReal
                    |∑ k ∈ Z, ∫ x in openCube (z k) a, χ k x * ((ν : ℝ) * inner ℝ
                      (gradient (S j f) x) (gradient (S (ShellField.negateSequence j) g) x))|
                    ≤ Y j) ∧
                  (∫⁻ j, Y j ∂P.toMeasure) ≤
                    ENNReal.ofReal (C * K * (ν : ℝ) ^ (κ₁ / 2) *
                      lpNorm f ∞ (volume.restrict Q) * lpNorm g ∞ (volume.restrict Q)) := by
  intro hreg
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  obtain ⟨κ₁, gF, hκ₁, hgF, hgFcap, hF⟩ :=
    bilinear_interior_rate_factor_cond h_iterate d cstar Creg hcs hd hreg
  obtain ⟨gI, hgI, hgIcap, hI⟩ := bilinear_cell_majorant d hd cstar Creg hcs hreg
  let gamma0 := min gI gF
  refine ⟨κ₁, gamma0, hκ₁, lt_min hgI hgF, (min_le_left _ _).trans hgIcap, ?_⟩
  intro γ hγ hsmall M lam
  obtain ⟨CF, hCF, hfactor⟩ := hF γ hγ (hsmall.trans (min_le_right _ _)) M
  obtain ⟨CI, hCI, hcell⟩ := hI γ hγ (hsmall.trans (min_le_left _ _)) M lam
  let R := (3 : ℝ) ^ M
  let Q := openCube (0 : Vec d) R
  let V := (volume Q).toReal
  have hV : 0 < V := by
    have hR : 0 < R := pow_pos (by norm_num) _
    dsimp only [V, Q]
    rw [Classical.volume_openCube_side _ hR, ENNReal.toReal_ofReal (pow_nonneg hR.le _)]
    positivity
  let C := CI * CF * ((3 : ℝ) ^ d * V)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro P hP ν hν₁ n a _ _ S z hn f g hf hg' Z χ K hK hZ hχ
  let F := lpNorm f ∞ (volume.restrict Q)
  let G := lpNorm g ∞ (volume.restrict Q)
  let t := (ν : ℝ) ^ (κ₁ / 2)
  have ht : 0 ≤ t := Real.rpow_nonneg ν.property.le _
  have hF₀ : 0 ≤ F := lpNorm_nonneg
  have hG₀ : 0 ≤ G := lpNorm_nonneg
  let Qk (k : Fin d → ℤ) := openCube (z k) a
  have ha : 0 < a := zpow_pos (by norm_num) _
  have hparent (k) (hk : k ∈ Z) : openCube (z k) ((3 : ℝ) ^ (n + 2)) ⊆ Q := by
    have he : (3 : ℝ) ^ (n + 2) = 9 * a := by
      rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
      norm_num [a, mul_comm]
    rw [he]
    exact hZ k hk
  have hvol := bilinear_interior_volume_le ha Z hZ
  let p (j : ShellSequence d) (x : Vec d) :=
    (ν : ℝ) * inner ℝ (gradient (S j f) x) (gradient (S (ShellField.negateSequence j) g) x)
  let I (k : Fin d → ℤ) (j : ShellSequence d) :=
    ∫ x in Qk k, χ k x * p j x
  let E (k : Fin d → ℤ) := CI * K * (volume (Qk k)).toReal * CF * t * F * G
  have hE (k) : 0 ≤ E k := by dsimp only [E]; positivity
  have hfcell (k) (hk : k ∈ Z) : ∃ Y : ShellSequence d → ℝ≥0∞, Measurable Y ∧
      (∀ᵐ j ∂P.toMeasure, ENNReal.ofReal |I k j| ≤ Y j) ∧ (∫⁻ j, Y j ∂P.toMeasure) ≤
        ENNReal.ofReal (E k) := by
    obtain ⟨Y, hYm, hYae, hY⟩ := hcell P hP ν n (z k) (by omega) (hparent k hk) f g hf hg'
      (χ k) K hK (hχ k hk).1 (hχ k hk).2.1 (hχ k hk).2.2.1 (hχ k hk).2.2.2
    refine ⟨Y, hYm, hYae, hY.trans ?_⟩
    let L := CI * K * (volume (Qk k)).toReal * F * G
    have hL : 0 ≤ L := by dsimp only [L]; positivity
    have h := mul_le_mul_right (hfactor P hP ν hν₁) (ENNReal.ofReal L)
    rw [← mul_assoc, ← ENNReal.ofReal_mul hL, ← ENNReal.ofReal_mul hL] at h
    change ENNReal.ofReal (CI * K * (volume (Qk k)).toReal * a⁻¹ ^ 2 * F * G) *
      (ENNReal.ofReal (effectiveDiffusivity P hP n ν : ℝ) *
        Pairing.localPairingFourthMoment hP Creg n ν) ≤ ENNReal.ofReal (E k)
    rw [show CI * K * (volume (Qk k)).toReal * a⁻¹ ^ 2 * F * G = L * a⁻¹ ^ 2 by
      dsimp only [L]
      ring]
    exact h.trans_eq (congrArg ENNReal.ofReal (by dsimp only [E, L]; ring))
  choose Y hYm hYae hY using fun k : {k // k ∈ Z} => hfcell k k.property
  let YI (k : Fin d → ℤ) := if hk : k ∈ Z then Y ⟨k, hk⟩ else fun _ => 0
  have hYIm (k) (hk : k ∈ Z) : Measurable (YI k) := by
    simpa only [YI, dite_eq_left hk] using hYm ⟨k, hk⟩
  have hYI (k) (hk : k ∈ Z) : (∫⁻ j, YI k j ∂P.toMeasure) ≤ ENNReal.ofReal (E k) := by
    simpa only [YI, dite_eq_left hk] using hY ⟨k, hk⟩
  have hdom : ∀ᵐ j ∂P.toMeasure, ∀ k ∈ Z, ENNReal.ofReal |I k j| ≤ YI k j := by
    have h := ae_all_iff.mpr (fun k : {k // k ∈ Z} => hYae k)
    filter_upwards [h] with j hj k hk
    simpa only [YI, dite_eq_left hk] using hj ⟨k, hk⟩
  have hsumI : (∫⁻ j, ∑ k ∈ Z, YI k j ∂P.toMeasure) ≤
      ENNReal.ofReal (CI * K * CF * ((3 : ℝ) ^ d * V) * t * F * G) := by
    rw [lintegral_finsetSum Z hYIm]
    refine (Finset.sum_le_sum hYI).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hE k)]
    apply ENNReal.ofReal_le_ofReal
    have he (k) : E k = (CI * K * CF * t * F * G) * (volume (Qk k)).toReal := by
      dsimp only [E]
      ring
    simp_rw [he, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hvol (by positivity)).trans_eq (by ring)
  refine ⟨fun j => ∑ k ∈ Z, YI k j, Finset.measurable_sum Z hYIm, ?_, ?_⟩
  · filter_upwards [hdom] with j hj
    refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs (fun k => I k j) Z)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    exact Finset.sum_le_sum hj
  · exact hsumI.trans_eq (congrArg ENNReal.ofReal (by dsimp only [C]; ring))

end SpontaneousStochasticity.Bilinear
