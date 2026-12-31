module

public import SpontaneousStochasticity.CoarseObservables.Multiscale
public import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.CoeffField
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Finite.ChangeExponentDiscount
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Finite.DiscountBounds

/-! # The whole-block ellipticity gauge controls both readout factors -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization Homogenization.Book CoarseObservables

/-- Change from the gradient and flux readout at `(1/4,2)` to the
relative ellipticity gauge `Z_{1/32}` of sections/06-rate.tex:228–233.
The dimension factor accounts for the two matrix norm conventions. -/
theorem block_readout_ellipticity (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : TriadicCube d) (a : Ch03.CoeffFamily d) (σ : {s : ℝ // 0 < s}),
      let A := Ch03.publicCoeffField Q a
      let Z := relativeCoarseEllipticity Q a (1 / 32) σ
      Real.sqrt (σ.1 * (lambdaSq Q (1 / 4) (.finite 2) A)⁻¹) ≤ C * Real.sqrt Z ∧
        Real.sqrt (σ.1⁻¹ * LambdaSq Q (1 / 4) (.finite 2) A) ≤ C * Real.sqrt Z := by
  let t : ℝ := 1 / 32
  let s : ℝ := 1 / 4
  let K := Real.rpow (Ch02.geometricDiscount t 2) 1 *
    Real.rpow (Ch02.geometricDiscount t 1) (-2)
  have ht : 0 < t := by norm_num [t]
  have hs : 0 < s := by norm_num [s]
  have hts : t < s := by norm_num [t, s]
  have hK : 0 < K := mul_pos
    (Real.rpow_pos_of_pos (Ch02.book_geometricDiscount_pos (by dsimp only [t]; norm_num)) _)
    (Real.rpow_pos_of_pos (Ch02.book_geometricDiscount_pos (by simpa only [mul_one] using ht)) _)
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  refine ⟨(d : ℝ) * Real.sqrt K, mul_pos hd (Real.sqrt_pos.2 hK), ?_⟩
  intro Q a σ A Z
  let l := Ch02.lambdaSq Q s (.finite 2) a
  let U := Ch02.LambdaSq Q s (.finite 2) a
  have hl : 0 ≤ l := (Ch02.lambdaSq_finite_pos Q a hs (by norm_num)).le
  have hgl := Ch03.sqrt_lambdaSq_publicCoeffField_finite_two_inv_le_dim_mul_poincareLowerEllipticityFactor
    Q a hs
  have hgU := Ch03.sqrt_LambdaSq_publicCoeffField_finite_two_le_dim_mul_poincareUpperEllipticityFactor
    Q a hs
  change _ ≤ (d : ℝ) * Real.rpow l (-(1 / 2 : ℝ)) at hgl
  change _ ≤ (d : ℝ) * Real.rpow U (1 / 2 : ℝ) at hgU
  have hle : Real.rpow l (-(1 / 2 : ℝ)) = Real.sqrt l⁻¹ := by
    change l ^ (-(1 / 2 : ℝ)) = _
    rw [Real.sqrt_eq_rpow, Real.inv_rpow hl, Real.rpow_neg hl]
  rw [hle] at hgl
  rw [show Real.rpow U (1 / 2 : ℝ) = Real.sqrt U from (Real.sqrt_eq_rpow U).symm] at hgU
  have hlpos : 0 < Ch02.lambdaSq Q t (.finite 2) a :=
    Ch02.lambdaSq_finite_pos Q a ht (by norm_num)
  have hLower := inv_anti₀ hlpos (Ch02.lambdaSq_mono Q a ht hts (q := .finite 2) (by norm_num))
  have hUpper := Ch02.LambdaSq_antitone Q a ht hts (q := .finite 2) (by norm_num)
  have hb₁ := Ch02.lambdaSqFinite_inv_le_change_exponent_geometricDiscount Q a ht
    (le_refl (1 : ℝ)) (by norm_num : (1 : ℝ) ≤ 2)
  have hb₂ := Ch02.LambdaSqFinite_le_change_exponent_geometricDiscount Q a ht
    (le_refl (1 : ℝ)) (by norm_num : (1 : ℝ) ≤ 2)
  rw [show (2 / 2 : ℝ) = 1 by norm_num, show (-2 / 1 : ℝ) = -2 by norm_num] at hb₁ hb₂
  have hz₁ : σ.1 * (Ch02.lambdaSq Q t (.finite 1) a)⁻¹ ≤ Z := by
    unfold Z relativeCoarseEllipticity
    exact le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr σ.2.le)
      (Ch02.LambdaSq_nonneg Q a ht (by norm_num)))
  have hz₂ : σ.1⁻¹ * Ch02.LambdaSq Q t (.finite 1) a ≤ Z := by
    unfold Z relativeCoarseEllipticity
    exact le_add_of_nonneg_right (mul_nonneg σ.2.le (inv_nonneg.mpr
      (Ch02.lambdaSq_finite_pos Q a ht (by norm_num)).le))
  have hLowerZ : σ.1 * l⁻¹ ≤ K * Z := calc
    _ ≤ σ.1 * (K * (Ch02.lambdaSq Q t (.finite 1) a)⁻¹) :=
      mul_le_mul_of_nonneg_left (hLower.trans hb₁) σ.2.le
    _ = K * (σ.1 * (Ch02.lambdaSq Q t (.finite 1) a)⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hz₁ hK.le
  have hUpperZ : σ.1⁻¹ * U ≤ K * Z := calc
    _ ≤ σ.1⁻¹ * (K * Ch02.LambdaSq Q t (.finite 1) a) :=
      mul_le_mul_of_nonneg_left (hUpper.trans hb₂) (inv_nonneg.mpr σ.2.le)
    _ = K * (σ.1⁻¹ * Ch02.LambdaSq Q t (.finite 1) a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hz₂ hK.le
  constructor
  · rw [Real.sqrt_mul σ.2.le]
    refine (mul_le_mul_of_nonneg_left hgl (Real.sqrt_nonneg _)).trans ?_
    rw [mul_left_comm, ← Real.sqrt_mul σ.2.le, mul_assoc, ← Real.sqrt_mul hK.le]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hLowerZ) hd.le
  · rw [Real.sqrt_mul (inv_nonneg.mpr σ.2.le)]
    refine (mul_le_mul_of_nonneg_left hgU (Real.sqrt_nonneg _)).trans ?_
    rw [mul_left_comm, ← Real.sqrt_mul (inv_nonneg.mpr σ.2.le), mul_assoc, ← Real.sqrt_mul hK.le]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hUpperZ) hd.le

end SpontaneousStochasticity.Energy
