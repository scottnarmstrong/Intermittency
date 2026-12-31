module

public import Algsuperdiff.Section4.Support.NormalizedL2
public import SpontaneousStochasticity.LocalBlock.ChildWindows
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The volume-cost estimate for a finite cover by energy patches -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support
open scoped ENNReal

private theorem localBlock_setIntegral_sq_le_sum {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (V : Set Ω) (U : ι → Set Ω) (f : Ω → ℝ)
    (hV : V ⊆ ⋃ i, U i)
    (hu : ∀ i, IntegrableOn (fun x => f x ^ 2) (U i) μ)
    (hv : IntegrableOn (fun x => f x ^ 2) V μ) :
    (∫ x in V, f x ^ 2 ∂μ) ≤ ∑ i, ∫ x in U i, f x ^ 2 ∂μ := by
  let G (x : Ω) : ℝ≥0∞ := ENNReal.ofReal (f x ^ 2)
  have he (S : Set Ω) (hS : IntegrableOn (fun x => f x ^ 2) S μ) :
      ENNReal.ofReal (∫ x in S, f x ^ 2 ∂μ) = ∫⁻ x in S, G x ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hS (Filter.Eventually.of_forall fun x => sq_nonneg (f x))
  have hnon (i : ι) : 0 ≤ ∫ x in U i, f x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg (f x)
  apply (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => hnon i)).1
  rw [he V hv, ENNReal.ofReal_sum_of_nonneg (fun i _ => hnon i)]
  simp_rw [he _ (hu _)]
  refine (lintegral_mono' (Measure.restrict_mono_set _ hV) le_rfl).trans ?_
  simpa only [tsum_fintype] using lintegral_iUnion_le U G

/-- The (L^2) readout on a fine window costs at most
(3^{dk/2}) relative to a uniform normalized (L^2) bound on the
patches of scale (m+k). -/
theorem localBlock_patchNorm_le {d : ℕ} (m k : ℤ) (_hk : 2 ≤ k)
    (y : Vec d) (a : (Fin d → Fin 3) → Vec d) (f : Vec d → ℝ) (K : ℝ) (hK : 0 ≤ K) :
    let V := openCube y ((3 : ℝ) ^ (m + 2))
    let U (i : Fin d → Fin 3) := openCube (a i) ((3 : ℝ) ^ (m + k))
    V ⊆ ⋃ i, U i →
    (∀ i, MemLp f 2 (volume.restrict (U i))) →
    MemLp f 2 (volume.restrict V) →
    (∀ i, normalizedL2On (U i) f ≤ K) →
    normalizedL2On V f ≤ (3 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ)) * K := by
  intro V U hcover hu hv hU
  let A := ((3 : ℝ) ^ (m + k)) ^ d
  let B := ((3 : ℝ) ^ (m + 2)) ^ d
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have huvol (i : Fin d → Fin 3) : (volume (U i)).toReal = A := by
    dsimp only [U, A]
    rw [Classical.volume_openCube_side _ (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have hvvol : (volume V).toReal = B := by
    dsimp only [V, B]
    rw [Classical.volume_openCube_side _ (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have hpatch (i : Fin d → Fin 3) : ∫ x in U i, f x ^ 2 ≤ A * K ^ 2 := by
    have hh := pow_le_pow_left₀ (normalizedL2On_nonneg (U i) f) (hU i) 2
    rw [normalizedL2On_sq, volumeAverage, huvol] at hh
    rw [← div_eq_inv_mul] at hh
    exact ((div_le_iff₀ hA).mp hh).trans_eq (mul_comm _ _)
  have hs : (∫ x in V, f x ^ 2) ≤ (3 : ℝ) ^ d * (A * K ^ 2) := by
    refine (localBlock_setIntegral_sq_le_sum V U f hcover (fun i => (hu i).integrable_sq)
      hv.integrable_sq).trans ?_
    have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpatch i
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, Nat.cast_pow, Nat.cast_ofNat] using hh
  have hratio : (3 : ℝ) ^ d * (A / B) ≤ ((3 : ℝ) ^ k) ^ d := by
    dsimp only [A, B]
    rw [← div_pow, ← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0),
      show m + k - (m + 2) = k - 2 by omega, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ = (3 : ℝ) ^ (k - 1) := by
        rw [show k - 1 = 1 + (k - 2) by omega,
          zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]
      _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hpow : (((3 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ)))) ^ 2 = ((3 : ℝ) ^ k) ^ d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_intCast (3 : ℝ) k, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    norm_num
    ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [normalizedL2On_sq, volumeAverage, hvvol, mul_pow, hpow]
  calc
    _ ≤ B⁻¹ * ((3 : ℝ) ^ d * (A * K ^ 2)) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = ((3 : ℝ) ^ d * (A / B)) * K ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio (sq_nonneg _)

end SpontaneousStochasticity.LocalBlock
