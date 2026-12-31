module

public import SpontaneousStochasticity.Cellpair.CellInequality
import SpontaneousStochasticity.Cellprob.MatrixNorm

/-! # The pair of current means on a single cell -/

public section

namespace SpontaneousStochasticity.Cellprob

open Homogenization Homogenization.Book.Ch02 MeasureTheory TopologicalSpace

/-- The average gradient and average current are bounded with powers
`-1/4` on energy and `1/2` on the divergence load. The hypothesis gives
the full matrix bounds on this cell and all its descendants. -/
theorem cellAverage_pair_le {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (k : OmegaReg d gamma)
    (Q : Homogenization.TriadicCube d) (nu : {v : ℝ // 0 < v}) (reverse : Bool)
    {K : ℝ} (hK : 1 ≤ K)
    (hmat : ∀ n : ℕ, ∀ D ∈ descendantsAtDepth Q n,
      ‖HilbertBlockVec.applyBlockMat (Book.Ch02.coarseBlockMatrix (cubeDomain D)
        (Cellpair.anchoredCellCoeff hg k (cubeDomain D) nu reverse))‖ ≤
        K * cubeScaleFactor D ^ (-1 / 2 : ℝ))
    (v : H1Function (openCubeSet Q))
    (j : CurrentWithDivergence (⟨openCubeSet Q, isOpen_openCubeSet Q⟩ : Opens (Vec d))) :
    let U := cubeDomain Q
    let a := Cellpair.anchoredCellCoeff hg k U nu reverse
    let p := averageVec U v.grad
    let q := averageVec U (fun x i => j.1.1 x i)
    let Z : DoubledField d := ⟨v.grad, fun x i => j.1.1 x i⟩
    let r := cubeScaleFactor Q
    ‖HilbertBlockVec.ofBlockVec (p, q)‖ ≤
      Real.sqrt K * r ^ (-1 / 4 : ℝ) *
        Real.sqrt (Book.Ch02.average U (doubledBlockPairingIntegrand U a Z Z)) +
      Real.sqrt (d : ℝ) * K * r ^ (1 / 2 : ℝ) *
        Real.sqrt (Book.Ch02.average U (fun x => (j.1.2 x) ^ 2)) := by
  intro U a p q Z r
  let P : BlockVec d := (q, p)
  let N := ‖HilbertBlockVec.ofBlockVec (p, q)‖
  let E := Real.sqrt (Book.Ch02.average U (doubledBlockPairingIntegrand U a Z Z))
  let G := Real.sqrt (Book.Ch02.average U (fun x => (j.1.2 x) ^ 2))
  have hr : 0 < r := by dsimp [r, cubeScaleFactor]; positivity
  have hK0 := zero_le_one.trans hK
  have hquad := cellCoarse_quadratic_le_opNorm U a P
  have hP : blockVecDot P P = N ^ 2 := by
    rw [HilbertBlockVec.norm_sq_ofBlockVec, blockVecDot, blockVecDot]
    exact add_comm _ _
  have htop : ‖HilbertBlockVec.applyBlockMat (Book.Ch02.coarseBlockMatrix U a)‖ ≤
      K * r ^ (-1 / 2 : ℝ) := hmat 0 Q (by simp)
  have hroot :
      Real.sqrt (blockVecDot P (blockMatVecMul (Book.Ch02.coarseBlockMatrix U a) P)) ≤
        Real.sqrt K * r ^ (-1 / 4 : ℝ) * N := by
    have H := hquad.trans (mul_le_mul_of_nonneg_right htop (hP ▸ sq_nonneg N))
    rw [hP] at H
    have hh := Real.sqrt_le_sqrt H
    have hp : Real.sqrt (r ^ (-1 / 2 : ℝ)) = r ^ (-1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]
      norm_num
    rwa [Real.sqrt_mul (mul_nonneg hK0 (Real.rpow_nonneg hr.le _)),
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hK0, hp] at hh
  have hpair := Cellpair.abs_cellpair_mean_pairing_le hg k Q nu reverse hK
    (a := 1 / 2) (by norm_num) le_rfl
    (fun n _ D hD => by
      rw [show -(1 / 2 : ℝ) = -1 / 2 by ring]
      exact (cellCost_le_coarseOpNorm _ _).trans (hmat n D hD)) v j P
  change |vecDot p p + vecDot q q| ≤ _ at hpair
  have habs : |vecDot p p + vecDot q q| = N ^ 2 := by
    have he : vecDot p p + vecDot q q = N ^ 2 :=
      (HilbertBlockVec.norm_sq_ofBlockVec (p, q)).symm
    rw [he, abs_of_nonneg (sq_nonneg _)]
  rw [habs] at hpair
  let B := E + Real.sqrt (d : ℝ) * Real.sqrt K * r ^ (1 - (1 / 2 : ℝ) / 2) * G
  have hB : 0 ≤ B := by dsimp [B, E, G]; positivity
  change N ^ 2 ≤ _ * B at hpair
  have H := hpair.trans (mul_le_mul_of_nonneg_right hroot hB)
  have hN : N ≤ (Real.sqrt K * r ^ (-1 / 4 : ℝ)) * B := by
    by_cases hz : N = 0
    · rw [hz]
      exact mul_nonneg (by positivity) hB
    · have hpos : 0 < N := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      apply le_of_mul_le_mul_right _ hpos
      calc
        N * N = N ^ 2 := (pow_two _).symm
        _ ≤ _ := H
        _ = _ := by ring
  change N ≤ Real.sqrt K * r ^ (-1 / 4 : ℝ) * E +
    Real.sqrt (d : ℝ) * K * r ^ (1 / 2 : ℝ) * G
  refine hN.trans_eq ?_
  have hps : r ^ (-1 / 4 : ℝ) * r ^ (1 - (1 / 2 : ℝ) / 2) = r ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hr]
    norm_num
  have hs : Real.sqrt K * Real.sqrt K = K := by rw [← pow_two, Real.sq_sqrt hK0]
  dsimp only [B]
  rw [mul_add]
  congr 1
  calc
    _ = (Real.sqrt (d : ℝ) * (Real.sqrt K * Real.sqrt K)) *
          (r ^ (-1 / 4 : ℝ) * r ^ (1 - (1 / 2 : ℝ) / 2)) * G := by ring
    _ = _ := by rw [hs, hps]

end SpontaneousStochasticity.Cellprob
