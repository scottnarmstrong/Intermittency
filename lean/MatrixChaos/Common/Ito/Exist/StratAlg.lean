module

public import MatrixChaos.Common.Ito.Exist.Blocks
import MatrixChaos.Common.Ito.Exist.Finite

/-! # The exact discrete Stratonovich identity for the Euler partial products

`sections/01-statements.tex:95`, `sections/06-pf-brownian.tex:21` (Step 3 and the Stratonovich
equation of `𝐇`). With `a_j = e^{c s_j}`, `c = hh/2`, the trapezoid sum of `a_j Π_j` minus
`a_N Π_N - 1` telescopes into `∑ W_j Π_j`, where `W_j = U_j + V_j`,
`U_j = ½(a_j - a_{j+1}) Δ_j + ½ a_{j+1}(Δ_j² - hh·δ) - a_{j+1} R_j` is centred and
`V_j = ½ a_{j+1} Δ_j R_j + e_j` has the small mean `e_j = ½ a_{j+1} hh δ - (a_{j+1} - a_j)`.
-/

public section

open MeasureTheory Matrix Finset
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)

/-- The deterministic weights `a_j = e^{c s_j}` with `c = hh / 2`. -/
@[expose] noncomputable def itoA (hh : ℝ) (t : ℝ≥0) (N j : ℕ) : ℝ :=
  Real.exp (hh / 2 * itoTime t N j)

/-- The trapezoid sum of `a_j Π_j` over the grid, minus `a_N Π_N - 1`. -/
@[expose] noncomputable def itoStrat (hh : ℝ) (t : ℝ≥0) (N K : ℕ) (ω : Ω) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ j ∈ range N, itoInc B t N j ω * ((1 / 2 : ℝ) • (itoA hh t N j • itoProd B t N K j ω +
      itoA hh t N (j + 1) • itoProd B t N K (j + 1) ω)) -
    (itoA hh t N N • itoProd B t N K N ω - 1)

/-- The centred part `U_j` of the step. -/
@[expose] noncomputable def itoU (hh : ℝ) (t : ℝ≥0) (N K j : ℕ) (ω : Ω) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((1 / 2 : ℝ) * (itoA hh t N j - itoA hh t N (j + 1))) • itoInc B t N j ω +
    ((1 / 2 : ℝ) * itoA hh t N (j + 1)) • (itoInc B t N j ω * itoInc B t N j ω -
      (((t / N : ℝ≥0) : ℝ) * hh) • (1 : Matrix (Fin d) (Fin d) ℝ)) -
    itoA hh t N (j + 1) • (itoBlock B t N K j ω - 1 - itoInc B t N j ω)

/-- The scalar part of the mean of the step. -/
@[expose] noncomputable def itoE (hh : ℝ) (t : ℝ≥0) (N j : ℕ) : ℝ :=
  (1 / 2 : ℝ) * itoA hh t N (j + 1) * (((t / N : ℝ≥0) : ℝ) * hh) -
    (itoA hh t N (j + 1) - itoA hh t N j)

theorem itoA_zero (hh : ℝ) (t : ℝ≥0) (N : ℕ) : itoA hh t N 0 = 1 := by
  simp [itoA, itoTime]

theorem itoA_succ (hh : ℝ) (t : ℝ≥0) (N j : ℕ) :
    itoA hh t N (j + 1) = itoA hh t N j * Real.exp (hh / 2 * ((t / N : ℝ≥0) : ℝ)) := by
  simp only [itoA, itoTime_succ, NNReal.coe_add, mul_add, Real.exp_add]

private theorem itoStrat_step (D Q P : Matrix (Fin d) (Fin d) ℝ) (a a' m : ℝ) :
    D * ((1 / 2 : ℝ) • (a • P + a' • (Q * P))) - (a' • (Q * P) - a • P) =
      (((1 / 2 : ℝ) * (a - a')) • D + ((1 / 2 : ℝ) * a') • (D * D - m • (1 : Matrix (Fin d) (Fin d) ℝ))
        - a' • (Q - 1 - D) + (((1 / 2 : ℝ) * a') • (D * (Q - 1 - D)) +
          ((1 / 2 : ℝ) * a' * m - (a' - a)) • (1 : Matrix (Fin d) (Fin d) ℝ))) * P := by
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    smul_add, smul_sub, smul_smul, mul_assoc]
  module

/-- **The exact identity** `itoStrat = ∑_j (U_j + ½ a_{j+1} Δ_j R_j + e_j) Π_j`. -/
theorem itoStrat_eq (hh : ℝ) {t : ℝ≥0} {N K : ℕ} (hN : N ≠ 0) (hK : K ≠ 0) (ω : Ω) :
    itoStrat B hh t N K ω = ∑ j ∈ range N, (itoU B hh t N K j ω +
      (((1 / 2 : ℝ) * itoA hh t N (j + 1)) • (itoInc B t N j ω *
        (itoBlock B t N K j ω - 1 - itoInc B t N j ω)) +
        itoE hh t N j • (1 : Matrix (Fin d) (Fin d) ℝ))) * itoProd B t N K j ω := by
  have h0 : itoA hh t N 0 • itoProd B t N K 0 ω = 1 := by
    simp [itoA_zero, congrFun (itoProd_zero B t N K) ω]
  have htel : itoA hh t N N • itoProd B t N K N ω - 1 = ∑ j ∈ range N,
      (itoA hh t N (j + 1) • itoProd B t N K (j + 1) ω - itoA hh t N j • itoProd B t N K j ω) := by
    rw [sum_range_sub (fun j => itoA hh t N j • itoProd B t N K j ω) N, h0]
  rw [itoStrat, htel, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [itoProd_succ B hN hK j, itoStrat_step, itoU, itoE]

end MatrixChaos
