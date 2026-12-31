module

public import SpontaneousStochasticity.Omit.HalfLoad
public import SpontaneousStochasticity.Interfaces.Energy
import SpontaneousStochasticity.FractionalForcing.Estimates

/-! # Energy and oscillation of the forced part of the expansion -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization MeasureTheory Pairing Interfaces.Energy Algsuperdiff.Section4.Support
open scoped ENNReal

/-- The order-half load estimate gives the two bounds for the zero-trace
part in sections/05-contraction.tex:262. Both are normalized by the base
cutoff diffusivity. The bounds apply to either sign of the physical skew. -/
theorem exists_omission_forced_remainder_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (z : Vec d) (j : ℤ) (a : CoeffField d) (F : Vec d → Vec d)
        (lam upper ν σ β B : ℝ), 0 < ν → 0 < σ → 0 < β → β ≤ 1 / 4 → 0 ≤ B →
        let Q := openCube z ((3 : ℝ) ^ j)
        ∀ w : H10Function Q,
          IsEllipticFieldOn lam upper Q a →
          (∀ x ∈ Q, symmPart (a x) = ν • (1 : Mat d)) →
          IsZeroTraceDirichletRhsWeakSolution a Q w (-F) →
          ContinuousOn F (closure Q) →
          ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (j : ℝ))) *
            pairingHolderSeminormOn Q (1 - β) (HilbertVec.ofVec ∘ F) ≤ ENNReal.ofReal B →
          let L := σ * (lambdaSq (originCube d j) (1 / 4) (.finite 2) (fun x => a (x + z)))⁻¹
          blockNormalizedEnergy ν σ Q w.toH1Function.grad ≤ C * Real.sqrt L * B ∧
            (3 : ℝ) ^ (-j) * normalizedL2On Q w.toH1Function.toFun ≤ C * L * B := by
  obtain ⟨C, hC, h⟩ := FractionalForcing.exists_normalized_half_zero_trace_openCube d
  obtain ⟨A, hA, ha⟩ := exists_omission_half_load_bound d
  refine ⟨C * A, mul_pos hC hA, ?_⟩
  intro z j a F lam upper ν σ β B hν hσ hβ hβ₁ hB Q w hell hsymm hw hF hload L
  let K := pairingHolderSeminormOn Q (1 - β) (HilbertVec.ofVec ∘ F)
  let r := (3 : ℝ) ^ ((1 - β) * (j : ℝ))
  have hr : 0 < r := by dsimp only [r]; positivity
  have hs : 0 < σ⁻¹ * r := mul_pos (inv_pos.mpr hσ) hr
  have hK : K < ∞ := by
    by_contra hn
    have hh : K = ∞ := top_unique (le_of_not_gt hn)
    change ENNReal.ofReal (σ⁻¹ * r) * K ≤ ENNReal.ofReal B at hload
    rw [hh, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hs).ne'] at hload
    exact ENNReal.ofReal_ne_top (top_unique hload)
  have hreal : σ⁻¹ * r * K.toReal ≤ B := by
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hload
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hs.le, ENNReal.toReal_ofReal hB] at h'
    exact h'
  obtain ⟨hm, he, hf⟩ := ha z j F β hβ hβ₁ hF hK
  obtain ⟨hgrad, hval⟩ := h z j a F w lam upper ν σ hell hw hν hσ hsymm hm he
  let M := (3 : ℝ) ^ ((j : ℝ) / 2) *
    ((∫⁻ p : Vec d × Vec d,
      ENNReal.ofReal (euclideanNorm (F (p.1 + z) - F (p.2 + z)) ^ 2 /
        euclideanDist p.1 p.2 ^ ((d : ℝ) + 1)) ∂Gagliardo.gagliardoCubeMeasure (originCube d j)) ^
      ((2 : ℝ)⁻¹)).toReal
  have hM : σ⁻¹ * M ≤ A * B := by
    calc
      _ ≤ σ⁻¹ * (A * r * K.toReal) := mul_le_mul_of_nonneg_left hf (inv_nonneg.mpr hσ.le)
      _ = A * (σ⁻¹ * r * K.toReal) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hreal hA.le
  have hL : 0 ≤ L := mul_nonneg hσ.le (inv_nonneg.mpr
    (multiscale_ellipticity_lambdaSq_finite_nonneg _ _ _ _ (by norm_num) (by norm_num)))
  change Real.sqrt (ν / σ) * normalizedL2On Q (fun x => euclideanNorm (w.toH1Function.grad x)) ≤
    C * Real.sqrt L * (σ⁻¹ * M) at hgrad
  rw [show (fun x => euclideanNorm (w.toH1Function.grad x)) =
    (fun x => ‖HilbertVec.ofVec (w.toH1Function.grad x)‖) from
    funext fun _ => euclideanNorm_eq_norm_ofVec _] at hgrad
  constructor
  · calc
      _ ≤ C * Real.sqrt L * (σ⁻¹ * M) := hgrad
      _ ≤ C * Real.sqrt L * (A * B) := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ C * L * (σ⁻¹ * M) := hval
      _ ≤ C * L * (A * B) := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = _ := by ring

end SpontaneousStochasticity.Omit
