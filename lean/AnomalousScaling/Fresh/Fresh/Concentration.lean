module

public import AnomalousScaling.Fresh.Shell.Displays
import AnomalousScaling.Common.SubGaussian.Hoeffding
import AnomalousScaling.Fresh.Shell.Average
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Concentration of the sum of fresh shells

Hoeffding's inequality controls each entry of the normalized shell sum.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Fresh

open AnomalousScaling.SubGaussian

/-- The sub-Gaussian bound on a sum of fresh shells with common normalized
one-shell bound `b`. -/
theorem psi2Norm_freshMatrix_le_of_shells {d : ℕ} [NeZero d] (M : ABKModel d)
    {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (x : Vec d) (l : ℤ) (g : ℕ) (D : Set (Vec d))
    (hD : MeasurableSet D ∧ D ⊆ cube x l ∧ 0 < volume D) {b : ℝ} (hb : 0 ≤ b)
    (hψ : ∀ k ∈ Finset.Ioc (l - (g : ℤ)) l,
      psi2Norm (fun ω : ℤ → ShellField d ↦ matrixOperatorNorm
        (volumeAverageMat D (oneShellMatrix (cube_isDomain x l) (ω k)))) M.P.toMeasure ≤
        ENNReal.ofReal (sigmaBar M (l - g) * b)) :
    psi2Norm (fun ω ↦ matrixOperatorNorm (freshMatrix M x l g D hD ω)) M.P.toMeasure ≤
      ENNReal.ofReal ((d : ℝ) ^ 2 * (Real.sqrt (48 * g) * b)) := by
  let S := Finset.Ioc (l - (g : ℤ)) l
  let σ := sigmaBar M (l - g)
  have hσ : 0 < σ := (Annealed.sigmaBar M (l - g)).2
  let U := cube_isDomain x l
  let A (k : ℤ) (ω : ℤ → ShellField d) := volumeAverageMat D (oneShellMatrix U (ω k))
  let T (ω : ℤ → ShellField d) : Mat d := σ⁻¹ • ∑ k ∈ S, A k ω
  have hsplit : freshMatrix M x l g D hD =ᵐ[M.P.toMeasure] T :=
    (freshMatrix_eq_sum_oneShellMatrix M).mono fun ω hω ↦ hω x l g D hD
  have hA (k : ℤ) (i j : Fin d) : Measurable (fun ω ↦ A k ω i j) :=
    (measurable_average_oneShellMatrix U hD.1 hD.2.1 hD.2.2 i j).comp
      (measurable_pi_apply k)
  have hcard : S.card = g := by
    dsimp [S]
    rw [Int.card_Ioc, sub_sub_cancel, Int.toNat_natCast]
  have hnorm : (fun ω ↦ matrixOperatorNorm (freshMatrix M x l g D hD ω)) =ᵐ[M.P.toMeasure]
      (fun ω ↦ matrixOperatorNorm (T ω)) := hsplit.mono fun _ h ↦ congrArg matrixOperatorNorm h
  rw [psi2Norm_congr_ae hnorm]
  refine psi2Norm_matrixOperatorNorm_le (A := T) (fun i j ↦ ?_) fun i j ↦ ?_
  · simpa only [T, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] using
      (Finset.measurable_fun_sum S fun k _ ↦ hA k i j).const_mul σ⁻¹
  · let X (k : ℤ) (ω : ℤ → ShellField d) := A k ω i j
    let ev (B : Fin d → Fin d → ℝ) := B i j
    have hev : Measurable ev := (measurable_pi_apply j).comp (measurable_pi_apply i)
    have hind : iIndepFun X M.P.toMeasure := by
      change iIndepFun (fun k : ℤ ↦ ev ∘ fun ω a b ↦ A k ω a b) M.P.toMeasure
      exact (iIndepFun_average_oneShellMatrix M U hD.1 hD.2.1 hD.2.2).comp
        (fun _ ↦ ev) (fun _ ↦ hev)
    have hsq := psi2Norm_sum_sq_le_of_iIndepFun hind S
      (fun k _ ↦ (hA k i j).aemeasurable)
      (fun k _ ↦ (integral_average_oneShellMatrix_eq_zero M γ cstar hM U
        hD.1 hD.2.1 hD.2.2 k i j).2)
    have hentry (k : ℤ) (hk : k ∈ S) :
        psi2Norm (X k) M.P.toMeasure ≤ ENNReal.ofReal (σ * b) := by
      refine (psi2Norm_mono_ae (.of_forall fun ω ↦ ?_)).trans (hψ k hk)
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)]
      exact abs_entry_le_matrixOperatorNorm (A k ω) i j
    have hK : 0 ≤ σ * b := mul_nonneg hσ.le hb
    have hbound : psi2Norm (fun ω ↦ ∑ k ∈ S, X k ω) M.P.toMeasure ≤
        ENNReal.ofReal (Real.sqrt (48 * g) * (σ * b)) := by
      apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1
      rw [ENNReal.rpow_ofNat, ENNReal.rpow_ofNat]
      refine hsq.trans ((mul_le_mul_right (Finset.sum_le_sum fun k hk ↦
        pow_le_pow_left' (hentry k hk) 2) 48).trans_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, hcard, ← ENNReal.ofReal_pow hK,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg g),
        ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 48),
        ← ENNReal.ofReal_pow (by positivity)]
      congr 1
      rw [mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity)]
      ring
    change psi2Norm (fun ω ↦ T ω i j) M.P.toMeasure ≤ _
    have hT : (fun ω ↦ T ω i j) = fun ω ↦ σ⁻¹ • ∑ k ∈ S, X k ω := by
      funext ω
      simp only [T, X, Matrix.smul_apply, Matrix.sum_apply]
    rw [hT, psi2Norm_const_smul, abs_of_nonneg (inv_nonneg.mpr hσ.le)]
    refine (mul_le_mul_right hbound _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hσ.le)]
    congr 1
    rw [mul_left_comm, inv_mul_cancel_left₀ hσ.ne']

end AnomalousScaling.Fresh
