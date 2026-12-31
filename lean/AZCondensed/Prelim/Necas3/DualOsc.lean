module

public import AZCondensed.Prelim.Necas3.BandEnergy
import Homogenization.Sobolev.MatchedPair.Core
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The Poisson solution's L² estimate from its spectral bands. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support (normalizedL2On)
open DivergenceFormProcess.Form
open scoped ENNReal Topology

namespace AZCondensed.Necas

open AZCondensed.Prelim

variable {d : ℕ}

private theorem poissonBesovBudget_self (z : Vec d) (k : ℤ) (F : Vec d → Vec d) :
    poissonBesovBudget z k k F =
      ENNReal.ofReal ((3 : ℝ) ^ (-(k : ℝ) / 4)) * besovNegNorm (1 / 4) z k F := by
  have hs : triadicCubeShift (originCube d k) = 0 := by
    funext i
    simp [triadicCubeShift, originCube]
  simp only [poissonBesovBudget, sub_self, Int.toNat_zero, descendantsENNAverage,
    descendantsAtDepth_zero, Finset.card_singleton, Nat.cast_one, inv_one,
    Finset.sum_singleton, hs, zero_add, one_mul]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- Geometric series on the integer bands, including the top band. -/
theorem hasSum_band_geometric (L : ℤ) (s : ℝ) (hs : 0 < s) :
    HasSum (fun j : {j : ℤ // j ≤ L} ↦ (3 : ℝ) ^ (-s * ((L : ℝ) - j.1)))
      (1 - (3 : ℝ) ^ (-s))⁻¹ := by
  let e : ℕ ≃ {j : ℤ // j ≤ L} :=
    { toFun := fun n ↦ ⟨L - (n : ℤ), by omega⟩
      invFun := fun j ↦ (L - j.1).toNat
      left_inv := fun n ↦ by simp
      right_inv := fun j ↦ Subtype.ext (by have := j.2; simp; omega) }
  apply e.hasSum_iff.mp
  convert hasSum_geometric_of_lt_one (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-s))
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hs)) using 1
  funext n
  change (3 : ℝ) ^ (-s * ((L : ℝ) - (↑(L - (n : ℤ)) : ℝ))) = _
  rw [← Real.rpow_mul_natCast (by norm_num)]
  push_cast
  ring_nf

/-- Cancel the gradient factor in a spectral energy bound. -/
theorem le_of_band_energy (A G : ℝ) (hA : 0 ≤ A) (hG : 0 ≤ G) (B : ℝ≥0∞)
    (hB : B ≠ ∞)
    (h : ENNReal.ofReal (G ^ 2) ≤ ENNReal.ofReal (A * G) * B) :
    G ≤ A * B.toReal := by
  rw [← ENNReal.ofReal_toReal hB, ← ENNReal.ofReal_mul (mul_nonneg hA hG),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  rcases hG.eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · exact le_of_mul_le_mul_right (by simpa only [pow_two, mul_right_comm A G B.toReal] using h) hpos

private theorem top_sine_frequency_gt [NeZero d] (k : ℤ) (m : Fin d → ℕ) :
    (3 : ℝ)^(-k) < Real.sqrt (sineLambda ((3 : ℝ)^k) m) := by
  let i : Fin d := ⟨0, NeZero.pos d⟩
  have hT : 0 < (3 : ℝ)^k := by positivity
  have h₁ : (3 : ℝ)^(-k) < sineFreq ((3 : ℝ)^k) m i := by
    rw [sineFreq, zpow_neg, ← one_div, div_lt_div_iff_of_pos_right hT]
    have hm : (1 : ℝ) ≤ (m i : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have := mul_le_mul_of_nonneg_right hm Real.pi_pos.le
    linarith only [this, Real.pi_gt_three]
  have h₂ : sineFreq ((3 : ℝ)^k) m i ≤ Real.sqrt (sineLambda ((3 : ℝ)^k) m) := by
    apply (Real.le_sqrt (by unfold sineFreq; positivity) (sineLambda_nonneg _ _)).2
    exact Finset.single_le_sum (f := fun i ↦ sineFreq ((3 : ℝ)^k) m i ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  exact h₁.trans_le h₂

/-- Equation (3.9). The normalized L² value of the zero-trace Poisson solution is bounded by the
full negative Besov norm of the divergence datum, with the cube-scale factors. -/
theorem exists_poisson_l2_le_besov (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (k : ℤ)
      (F : Vec d → Vec d) (v : H10Function (cube z k)),
        MemVectorL2 (cube z k) F →
        (∀ w : H10Function (cube z k),
          (∫ x in cube z k, vecDot (v.grad x) (w.grad x)) =
            ∫ x in cube z k, vecDot (F x) (w.grad x)) →
        ENNReal.ofReal ((3 : ℝ)^(-k) * normalizedL2On (cube z k) v.toFun) ≤
          ENNReal.ofReal C * ENNReal.ofReal ((3 : ℝ)^(-(k : ℝ) / 4)) *
            besovNegNorm (1 / 4) z k F := by
  obtain ⟨C, hC, hc⟩ := exists_poisson_sine_band_energy d
  let R := (1 - (3 : ℝ)^(-(3 / 4 : ℝ)))⁻¹
  have hR : 0 < R := inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num) (by norm_num)))
  refine ⟨3 * C * R, by positivity, ?_⟩
  intro z k F v hF hv
  rw [mul_assoc, ← poissonBesovBudget_self]
  let B := poissonBesovBudget z k k F
  change _ ≤ ENNReal.ofReal (3 * C * R) * B
  by_cases hB : B = ∞
  · rw [hB, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  rw [← ENNReal.ofReal_toReal hB, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)]
  obtain ⟨V, hV, hband⟩ := hc z k k le_rfl F v hF hv
  let a := Real.sqrt (volume (cube z k)).toReal⁻¹
  let c := (3 : ℝ)^(-k) * a
  have hc0 : 0 ≤ c := by positivity
  have hsum := hV.mapL (c • ZeroTraceSobolev.toL2)
  change HasSum (fun j ↦ c • (V j).toH1Function.toScalarL2) (c • v.toH1Function.toScalarL2) at hsum
  have hg := (hasSum_band_geometric k (3 / 4) (by norm_num)).mul_left (3 * C * B.toReal)
  have hbound : ∀ j : {j : ℤ // j ≤ k}, ‖c • (V j).toScalarL2‖ ≤
      3 * C * B.toReal * (3 : ℝ)^(-(3 / 4 : ℝ) * ((k : ℝ) - j.1)) := by
    intro j
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
    obtain ⟨⟨S, b, hfreq, hf⟩, hval, _, he⟩ := hband j
    by_cases hj : j.1 < k
    · have hG := le_of_band_energy (C * (3 : ℝ)^(((k : ℝ) - j.1) / 4))
        (normalizedL2On (cube z k) (fun x ↦ euclideanNorm ((V j).grad x))) (by positivity)
        (Real.sqrt_nonneg _) B hB he
      rw [normalizedL2_gradient_eq] at hG
      calc
        _ ≤ c * ((3 : ℝ)^(j.1 + 1) * ‖(V j).gradToHilbertVectorL2‖) :=
          mul_le_mul_of_nonneg_left (hval hj) hc0
        _ = ((3 : ℝ)^(-k) * (3 : ℝ)^(j.1 + 1)) * (a * ‖(V j).gradToHilbertVectorL2‖) := by
          dsimp [c]; ring
        _ ≤ ((3 : ℝ)^(-k) * (3 : ℝ)^(j.1 + 1)) *
            (C * (3 : ℝ)^(((k : ℝ) - j.1) / 4) * B.toReal) :=
          mul_le_mul_of_nonneg_left hG (by positivity)
        _ = _ := by
          have hpow : ((3 : ℝ)^(-k) * (3 : ℝ)^(j.1 + 1)) *
              (3 : ℝ)^(((k : ℝ) - j.1) / 4) =
                3 * (3 : ℝ)^(-(3 / 4 : ℝ) * ((k : ℝ) - j.1)) := by
            simp only [← Real.rpow_intCast, Int.cast_neg, Int.cast_add, Int.cast_one]
            rw [← Real.rpow_add three_pos, ← Real.rpow_add three_pos,
              show -(k : ℝ) + ((j.1 : ℝ) + 1) + ((k : ℝ) - j.1) / 4 =
                1 + -(3 / 4 : ℝ) * ((k : ℝ) - j.1) by ring,
              Real.rpow_add three_pos, Real.rpow_one]
          linear_combination C * B.toReal * hpow
    · have hjk : j.1 = k := le_antisymm j.2 (le_of_not_gt hj)
      have hS : S = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro m hm
        have h := (hfreq m hm).1
        rw [hjk] at h
        exact (not_lt_of_ge h) (top_sine_frequency_gt k m)
      rw [hS] at hf
      have hf0 : (V j).toH1Function.toFun = 0 := by
        funext x
        rw [show (V j).toH1Function.toFun = (V j).toFun from rfl, hf]
        simp
      have hzero : (V j).toH1Function.toScalarL2 = 0 := by
        rw [← H1Function.toScalarL2_zero]
        exact Homogenization.toScalarL2_congr hf0
      rw [hzero, norm_zero, mul_zero]
      positivity
  have H := hsum.norm_le_of_bounded hg hbound
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0] at H
  rw [normalizedL2_value_eq]
  change (3 : ℝ)^(-k) * (a * ‖v.toScalarL2‖) ≤ 3 * C * R * B.toReal
  dsimp only [c] at H
  linarith only [H]

end AZCondensed.Necas
