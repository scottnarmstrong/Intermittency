module

public import AnomalousScaling.Model.Core.Rotation
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.bK
import MatrixChaos.Frozen.hasLaw_log_wedge_brownianSL
import MatrixChaos.Frozen.Defs.aK
import MatrixChaos.Frozen.Defs.chatAExpK
import MatrixChaos.Lengths.Law.Brownian
import MatrixChaos.Angular.SmallTime.Expansion

/-! # Two facts on the limit `F_λ`: `E[e^{-2λ}|F_λ e|⁴] = e^{4bλ}` and `F_0 = I` -/

public section

open MeasureTheory ProbabilityTheory Homogenization MatrixChaos Matrix
open scoped NNReal

namespace IntermittentField

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

theorem dpair_dot_self_nonneg (v : Fin d → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

/-- `E[(e^{-λ}|F_λ e|²)²] = e^{4bλ}` for a unit vector `e`, `b = b_1`. -/
theorem dpair_integral_energy_sq (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {e : Vec d} (he : Book.Ch02.vecNorm e = 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, (Real.exp (-lam) * vecNormSq (matVecMul (brownianSL hG lam.toNNReal ω) e)) ^ 2 ∂P =
      Real.exp (4 * bK d 1 * lam) := by
  have hee : e ⬝ᵥ e = 1 := by
    have := Book.Ch02.vecNorm_sq_eq_vecNormSq e
    rw [he] at this
    simpa [vecNormSq, vecDot, dotProduct] using this.symm
  have h := (hasLaw_log_wedge_brownianSL hd hG (k := 1) le_rfl (by omega) (e := fun _ ↦ e)
    (fun a b ↦ by simp [Subsingleton.elim a b, hee]) lam.toNNReal).2 4
  simp only [Lengths.wedgeNorm_fin_one_eq_euclidNorm] at h
  have hpt : ∀ ω, (Real.exp (-lam) * vecNormSq (matVecMul (brownianSL hG lam.toNNReal ω) e)) ^ 2 =
      Real.exp (-lam) ^ 2 * euclidNorm (brownianSL hG lam.toNNReal ω *ᵥ e) ^ (4 : ℝ) := by
    intro ω
    have h1 : vecNormSq (matVecMul (brownianSL hG lam.toNNReal ω) e) =
        (brownianSL hG lam.toNNReal ω *ᵥ e) ⬝ᵥ (brownianSL hG lam.toNNReal ω *ᵥ e) := rfl
    have h2 : euclidNorm (brownianSL hG lam.toNNReal ω *ᵥ e) ^ (4 : ℝ) =
        ((brownianSL hG lam.toNNReal ω *ᵥ e) ⬝ᵥ (brownianSL hG lam.toNNReal ω *ᵥ e)) ^ 2 := by
      rw [show (4 : ℝ) = ((2 * 2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_mul, euclidNorm,
        Real.sq_sqrt (dpair_dot_self_nonneg _)]
    rw [h1, h2, mul_pow]
  simp_rw [hpt]
  rw [integral_const_mul, h.2, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  rw [Real.coe_toNNReal _ hlam]
  unfold chatAExpK aK bK
  field_simp
  ring

/-- `F_0 = I` almost surely. -/
theorem dpair_brownianSL_zero_ae (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2)) :
    ∀ᵐ ω ∂P, brownianSL hG 0 ω = 1 := by
  obtain ⟨K, -, hK⟩ := integral_euclidNorm_mulVec_brownianSL_sub_rpow_le hd hG 2 le_rfl
  have hcol : ∀ k : Fin d, ∀ᵐ ω ∂P, (brownianSL hG 0 ω - 1) *ᵥ Pi.single k 1 = 0 := by
    intro k
    obtain ⟨hi, hle⟩ := hK 0 zero_le_one (Pi.single k 1)
    have h0 : ∫ ω, euclidNorm ((brownianSL hG 0 ω - 1) *ᵥ Pi.single k 1) ^ (2 : ℝ) ∂P = 0 :=
      le_antisymm (by simpa using hle)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    filter_upwards [(integral_eq_zero_iff_of_nonneg
      (fun _ ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) _) hi).1 h0] with ω hω
    by_contra hne
    have hpos : 0 < euclidNorm ((brownianSL hG 0 ω - 1) *ᵥ Pi.single k 1) := by
      refine Real.sqrt_pos.2 ?_
      exact lt_of_le_of_ne (dpair_dot_self_nonneg _)
        (fun h ↦ hne (dotProduct_self_eq_zero.1 h.symm))
    simp only [Pi.zero_apply] at hω
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hω
    exact (pow_pos hpos 2).ne' hω
  filter_upwards [ae_all_iff.2 hcol] with ω hω
  ext i j
  have := congrFun (hω j) i
  simp only [Matrix.mulVec_single_one, Pi.zero_apply] at this
  simpa [sub_eq_zero] using this

end IntermittentField
