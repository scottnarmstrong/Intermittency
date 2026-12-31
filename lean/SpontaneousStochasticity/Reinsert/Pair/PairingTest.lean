module

public import SpontaneousStochasticity.PairingScaling.Normalize
public import SpontaneousStochasticity.Reinsert.PairingCutoff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.Bounded

/-! # A uniformly scaled test for the reinsertion pairing -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory PairingScaling
open scoped ENNReal

/-- The nonnegative cutoff of normalized mass one half has a test size
uniform in the observation scale, as in sections/05-contraction.tex:352. -/
theorem exists_reinsertion_pairing_test {d : ℕ} (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hζn : ∀ x, 0 ≤ ζ x) (hζs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)})
    (hζmass : ∫ x, ζ x = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℤ,
      let r := (3 : ℝ) ^ m
      let Q := openCube (0 : Vec d) r
      let χ := fun x => (1 / 2 : ℝ) * ζ (r⁻¹ • x)
      ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧ (∀ x, 0 ≤ χ x) ∧ tsupport χ ⊆ Q ∧
        volumeAverage Q χ = 1 / 2 ∧ pairingTestSize m χ ≤ ENNReal.ofReal C := by
  let D (x : Vec d) : Vec d := fun i => fderiv ℝ ζ x (basisVec i)
  have hc : Continuous D := continuous_pi fun i =>
    (hζ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd : HasCompactSupport D := by
    refine (hζc.fderiv (𝕜 := ℝ)).mono ?_
    intro x hx hz
    exact hx (show D x = 0 by funext i; simp [D, hz])
  have he : Continuous (fun x => euclideanNorm (D x)) := by
    simp only [euclideanNorm_eq_norm_ofVec]
    exact ((HilbertVec.ofVecL d).continuous.comp hc).norm
  have hes : HasCompactSupport (fun x => euclideanNorm (D x)) := hd.mono
    (fun x hx hz => hx (by simp [hz, euclideanNorm_eq_norm_ofVec]))
  obtain ⟨B, hB⟩ := hζ.continuous.bounded_above_of_compact_support hζc
  obtain ⟨J, hJ⟩ := he.bounded_above_of_compact_support hes
  let B₀ := max 1 B
  let J₀ := max 1 J
  let C := B₀ + J₀
  refine ⟨C, by dsimp only [C, B₀, J₀]; positivity, ?_⟩
  intro m r Q χ
  obtain ⟨hχ, hχc, hχn, hχs, hχm⟩ := reinsertion_pairing_cutoff ζ hζ hζc hζn hζs hζmass m
  refine ⟨hχ.of_le (by simp), hχc, hχn, hχs, hχm, ?_⟩
  have hr : 0 < r := by dsimp only [r]; positivity
  have hD (x : Vec d) :
      (fun i => fderiv ℝ χ x (basisVec i)) = ((1 / 2 : ℝ) * r⁻¹) • D (r⁻¹ • x) := by
    have H : DifferentiableAt ℝ (fun y : Vec d => ζ (r⁻¹ • y)) x :=
      (hζ.comp (contDiff_id.const_smul r⁻¹)).differentiable (by simp) x
    change (fun i => fderiv ℝ (fun y => (1 / 2 : ℝ) • ζ (r⁻¹ • y)) x (basisVec i)) = _
    rw [fderiv_fun_const_smul H, fderiv_comp_smul, smul_smul]
    rfl
  have hsup : (⨆ x, ENNReal.ofReal |χ x|) ≤ ENNReal.ofReal B₀ := by
    refine iSup_le fun x => ENNReal.ofReal_le_ofReal ?_
    rw [show χ x = (1 / 2 : ℝ) * ζ (r⁻¹ • x) from rfl, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans ((hB _).trans (le_max_right _ _))
  have hs : (⨆ x, ENNReal.ofReal (euclideanNorm (fun i => fderiv ℝ χ x (basisVec i)))) ≤
      ENNReal.ofReal (r⁻¹ * J₀) := by
    refine iSup_le fun x => ENNReal.ofReal_le_ofReal ?_
    rw [hD, euclideanNorm_smul, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (1 / 2 : ℝ) * (r⁻¹ * J₀) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((Real.le_norm_self _).trans ((hJ _).trans (le_max_right _ _))) (by positivity)
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (by norm_num)
  unfold pairingTestSize
  change _ + ENNReal.ofReal r * _ ≤ _
  refine (add_le_add hsup (mul_le_mul_right hs _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul hr.le, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul,
    ← ENNReal.ofReal_add (by dsimp only [B₀]; positivity) (by dsimp only [J₀]; positivity)]

end SpontaneousStochasticity.Reinsert
