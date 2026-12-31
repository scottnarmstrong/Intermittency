module

public import SpontaneousStochasticity.Cellprob.Factors
import SpontaneousStochasticity.Cellprob.MatrixNorm
import SpontaneousStochasticity.Cellpair.CoarseComparison
import SpontaneousStochasticity.Viscous.Data.Series

/-! # Uniform cell comparison across one dyadic viscosity interval -/

public section

namespace SpontaneousStochasticity.Cellprob

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open scoped ENNReal

private theorem anchoredCellCoeff_compare {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (U : Domain d) (nu nu' : {v : ℝ // 0 < v}) (reverse : Bool)
    (hl : nu'.1 / 2 ≤ nu.1) (hu : nu.1 ≤ nu'.1) :
    let a := Cellpair.anchoredCellCoeff hg j U nu reverse
    let b := Cellpair.anchoredCellCoeff hg j U nu' reverse
    (‖HilbertBlockVec.applyBlockMat (Book.Ch02.coarseBlockMatrix U a)‖ ≤
      2 * ‖HilbertBlockVec.applyBlockMat (Book.Ch02.coarseBlockMatrix U b)‖) ∧
    (matrixNorm (Book.Ch02.sigmaStarInvCoarse U a) ≤
      2 * matrixNorm (Book.Ch02.sigmaStarInvCoarse U b)) := by
  intro a b
  let k : CoeffField d := fun x => if reverse then -anchoredStream hg j x else anchoredStream hg j x
  have hk (x : Vec d) : matTranspose (k x) = -k x := by
    cases reverse
    · exact Viscous.anchoredStream_skew hg j x
    · change Matrix.transpose (-anchoredStream hg j x) = -(-anchoredStream hg j x)
      rw [Matrix.transpose_neg]
      exact congrArg Neg.neg (Viscous.anchoredStream_skew hg j x)
  obtain ⟨hquad, hcost, _⟩ := Cellpair.cellpair_coarse_cost_compare_viscosity
    (a := a) (b := b) nu'.2 hl hu
    (Filter.Eventually.of_forall hk)
    (Filter.Eventually.of_forall (Cellpair.anchoredCellCoeff_apply hg j U nu reverse))
    (Filter.Eventually.of_forall (Cellpair.anchoredCellCoeff_apply hg j U nu' reverse))
  refine ⟨cellCoarse_opNorm_le_of_quadratic_le U a (by positivity) (fun P => ?_), hcost⟩
  exact ((hquad P).1.trans (mul_le_mul_of_nonneg_left
    (cellCoarse_quadratic_le_opNorm U b P) (by norm_num))).trans_eq (mul_assoc _ _ _).symm

private theorem real_le_dyadicFactor {k : ℝ} (hk : 0 ≤ k) {F : ℝ≥0∞}
    (hF : F ≠ ⊤) (hle : ENNReal.ofReal k ≤ F) : k ≤ F.toReal := by
  simpa only [ENNReal.toReal_ofReal hk] using ENNReal.toReal_mono hF hle

private theorem unweight_cellBound {r s b K : ℝ} (hr : 0 < r)
    (h : r ^ s * b ≤ K) : b ≤ K * r ^ (-s) := by
  rw [Real.rpow_neg hr.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hr _)).2 ((mul_comm _ _).trans_le h)

/-- The factor in the source bounds the matrix and cost at every viscosity
in the dyadic interval whenever its extended value is finite. -/
theorem cellBounds_of_finite_dyadicFactor {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (Q : Homogenization.TriadicCube d) (i : ℕ)
    (hfin : cellDyadicFactor hg j Q i ≠ ⊤)
    (nu : {v : ℝ // 0 < v}) (hl : (cellDyadicViscosity i).1 / 2 ≤ nu.1)
    (hu : nu.1 ≤ (cellDyadicViscosity i).1)
    (D : CellIndex Q) (reverse : Bool) :
    let U := cubeDomain D.2.1
    let r := cubeScaleFactor D.2.1
    let a := Cellpair.anchoredCellCoeff hg j U nu reverse
    let K := (cellDyadicFactor hg j Q i).toReal
    (d : ℝ) ^ 2 * ‖HilbertBlockVec.applyBlockMat (Book.Ch02.coarseBlockMatrix U a)‖ ≤
      K * r ^ (-1 / 2 : ℝ) ∧
    matrixNorm (Book.Ch02.sigmaStarInvCoarse U a) ≤ K * r ^ (-(5 * gamma / 4)) := by
  intro U r a K
  let nu' := cellDyadicViscosity i
  let b := Cellpair.anchoredCellCoeff hg j U nu' reverse
  let matSize (a : CoeffOn U) := ‖HilbertBlockVec.applyBlockMat (Book.Ch02.coarseBlockMatrix U a)‖
  let cost (a : CoeffOn U) := matrixNorm (Book.Ch02.sigmaStarInvCoarse U a)
  have hr : 0 < r := by dsimp [r, cubeScaleFactor]; positivity
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  let c : ℝ := 2 * (d : ℝ) ^ 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc2 : 2 ≤ c := by
    change 2 ≤ 2 * (d : ℝ) ^ 2
    simpa only [one_pow, mul_one] using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hd 2)
      (by norm_num : (0 : ℝ) ≤ 2)
  have hcast : ENNReal.ofReal c = 2 * (d : ℝ≥0∞) ^ 2 := by
    dsimp only [c]
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  have hM : ENNReal.ofReal (r ^ (1 / 2 : ℝ) * matSize b) ≤ cellMatrixFactor hg j Q nu' :=
    (le_iSup (fun X : CellIndex Q => ENNReal.ofReal
      (cubeScaleFactor X.2.1 ^ (1 / 2 : ℝ) * ‖HilbertBlockVec.applyBlockMat
        (Book.Ch02.coarseBlockMatrix (cubeDomain X.2.1)
          (Cellpair.anchoredCellCoeff hg j (cubeDomain X.2.1) nu' reverse))‖)) D).trans
      (le_iSup (fun sign : Bool => ⨆ X : CellIndex Q, ENNReal.ofReal
        (cubeScaleFactor X.2.1 ^ (1 / 2 : ℝ) * ‖HilbertBlockVec.applyBlockMat
          (Book.Ch02.coarseBlockMatrix (cubeDomain X.2.1)
            (Cellpair.anchoredCellCoeff hg j (cubeDomain X.2.1) nu' sign))‖)) reverse)
  have hC : ENNReal.ofReal (r ^ (gamma + gamma / 4) * cost b) ≤
      cellCostFactor hg j Q nu' (gamma / 4) := by
    apply le_sup_of_le_right
    calc
      _ ≤ ⨆ sign : Bool, ENNReal.ofReal (r ^ (gamma + gamma / 4) *
          cost (Cellpair.anchoredCellCoeff hg j U nu' sign)) := le_iSup _ reverse
      _ ≤ _ := le_iSup (fun X : CellIndex Q => ⨆ sign : Bool,
        ENNReal.ofReal (cubeScaleFactor X.2.1 ^ (gamma + gamma / 4) *
          matrixNorm (Book.Ch02.sigmaStarInvCoarse (cubeDomain X.2.1)
            (Cellpair.anchoredCellCoeff hg j (cubeDomain X.2.1) nu' sign)))) D
  have hM' : c * (r ^ (1 / 2 : ℝ) * matSize b) ≤ K := by
    apply real_le_dyadicFactor (by positivity) hfin
    rw [ENNReal.ofReal_mul hc, hcast, cellDyadicFactor]
    exact mul_le_mul_right (hM.trans (le_add_self.trans le_self_add)) _
  have hC' : c * (r ^ (gamma + gamma / 4) * cost b) ≤ K := by
    refine real_le_dyadicFactor
      (mul_nonneg hc (mul_nonneg (Real.rpow_nonneg hr.le _) (norm_nonneg _))) hfin ?_
    rw [ENNReal.ofReal_mul hc, hcast, cellDyadicFactor]
    exact mul_le_mul_right (hC.trans le_add_self) _
  obtain ⟨hm, hcost⟩ := anchoredCellCoeff_compare hg j U nu nu' reverse hl hu
  constructor
  · rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring]
    apply unweight_cellBound hr
    calc
      r ^ (1 / 2 : ℝ) * ((d : ℝ) ^ 2 * matSize a) ≤
          r ^ (1 / 2 : ℝ) * ((d : ℝ) ^ 2 * (2 * matSize b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
          (Real.rpow_nonneg hr.le _)
      _ = c * (r ^ (1 / 2 : ℝ) * matSize b) := by dsimp [c]; ring
      _ ≤ K := hM'
  · rw [show 5 * gamma / 4 = gamma + gamma / 4 by ring]
    apply unweight_cellBound hr
    calc
      r ^ (gamma + gamma / 4) * cost a ≤ r ^ (gamma + gamma / 4) * (2 * cost b) :=
        mul_le_mul_of_nonneg_left hcost (Real.rpow_nonneg hr.le _)
      _ = 2 * (r ^ (gamma + gamma / 4) * cost b) := by ring
      _ ≤ c * (r ^ (gamma + gamma / 4) * cost b) :=
        mul_le_mul_of_nonneg_right hc2
          (mul_nonneg (Real.rpow_nonneg hr.le _) (norm_nonneg _))
      _ ≤ K := hC'

end SpontaneousStochasticity.Cellprob
