module

public import MatrixChaos.Common.Ito.Exist.Blocks
public import MatrixChaos.Common.Ito.Exist.Orth
import MatrixChaos.Common.Euler.Defs.Driver

/-! # The exact discrete Itô identity for the Euler partial products

`sections/06-pf-brownian.tex:19` (Step 2). For the partial products,
`Π_{j+1} - Π_j = ΔB_j Π_j + R_j Π_j` with `R_j = Q_j - 1 - ΔB_j` centred and independent of the past
at `s_j`, so `∑_j ΔB_j Π_j - (Π_N - 1) = -∑_j R_j Π_j` has energy at most `C t² / N`, uniformly in
the refinement `K`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Finset
open MatrixChaos.EulerL2
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {Λ : ℝ≥0} {C₀ : ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

/-- The telescoping identity `Π_N - 1 = ∑_j (ΔB_j + R_j) Π_j`. -/
theorem itoProd_sub_one {t : ℝ≥0} {N K : ℕ} (hN : N ≠ 0) (hK : K ≠ 0) (ω : Ω) :
    itoProd B t N K N ω - 1 = ∑ j ∈ range N, (itoInc B t N j ω +
      (itoBlock B t N K j ω - 1 - itoInc B t N j ω)) * itoProd B t N K j ω := by
  have h0 : itoProd B t N K 0 ω = 1 := congrFun (itoProd_zero B t N K) ω
  calc itoProd B t N K N ω - 1 = itoProd B t N K N ω - itoProd B t N K 0 ω := by rw [h0]
    _ = ∑ j ∈ range N, (itoProd B t N K (j + 1) ω - itoProd B t N K j ω) :=
        (sum_range_sub (fun j => itoProd B t N K j ω) N).symm
    _ = _ := sum_congr rfl fun j _ => by
        rw [itoProd_succ B hN hK j, show itoInc B t N j ω + (itoBlock B t N K j ω - 1 - itoInc B t N j ω)
          = itoBlock B t N K j ω - 1 by abel, sub_mul, one_mul]

private theorem frobNorm_neg' (M : Matrix (Fin d) (Fin d) ℝ) : frobNorm (-M) = frobNorm M := by
  simpa using frobNorm_smul_eq (-1) M

/-- **Finite-level bound.** The exact telescoping sum `∑_j ΔB_j Π_j - (Π_N - 1)` is square
integrable with energy at most `d k² e^{kΛ} · d e^{kΛ} · t² / N`, uniformly in the refinement `K`. -/
theorem itoEx_energy_le [IsProbabilityMeasure P] (h : IsEulerDriver P Λ C₀ B Sig) {t : ℝ≥0}
    (ht : 0 < t) (htΛ : t ≤ Λ) {N K : ℕ} (hN : 0 < N) (hK : 0 < K) :
    (∀ a b, MemLp (fun ω => (∑ j ∈ range N, itoInc B t N j ω * itoProd B t N K j ω -
        (itoProd B t N K N ω - 1)) a b) 2 P) ∧
      energy P (fun ω => ∑ j ∈ range N, itoInc B t N j ω * itoProd B t N K j ω -
        (itoProd B t N K N ω - 1)) ≤
        (d * varianceRate d C₀ ^ 2 * Real.exp (varianceRate d C₀ * Λ)) *
          (d * Real.exp (varianceRate d C₀ * Λ)) * (t : ℝ) ^ 2 / N := by
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  let R (j : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ := itoBlock B t N K j ω - 1 - itoInc B t N j ω
  have hS (ω : Ω) : ∑ j ∈ range N, itoInc B t N j ω * itoProd B t N K j ω -
      (itoProd B t N K N ω - 1) = ∑ j ∈ range N, (-R j ω) * itoProd B t N K j ω := by
    rw [itoProd_sub_one hN.ne' hK.ne']
    simp only [R, add_mul, sum_add_distrib, neg_mul, sum_neg_distrib]
    abel
  have hsΛ (j : ℕ) (hj : j ≤ N) : itoTime t N j ≤ Λ := (itoTime_le hN hj).trans htΛ
  have hbl (j : ℕ) (hj : j < N) := itoBlock_estimates h ht htΛ hN hK hj
  have hpr (j : ℕ) (hj : j < N) := itoProd_estimates h ht htΛ hN hK hj.le
  have hG := itoEx_energy_sum_le (P := P) (N := N)
    (Pa := fun j => itoPast B (itoTime t N j)) (Fu := fun j => itoFuture B Λ (itoTime t N j))
    (U := fun j ω => -R j ω) (W := fun j => itoProd B t N K j)
    (fun j hj => ((IndepFun_iff_Indep _ _ _).1 (h.indepFun_past_future (hsΛ j hj.le))).symm)
    (fun j hj => by
      have := euler_measurable_sub (euler_measurable_sub (measurable_itoBlock_future (B := B) t N K j htΛ hj)
        (measurable_const (a := (1 : Matrix (Fin d) (Fin d) ℝ)))) (measurable_itoInc_future (B := B) t N j htΛ hj)
      exact this.neg)
    (fun j _ => measurable_itoProd_past t N K j le_rfl)
    (fun i j hij hj => by
      have h1 : itoTime t N (i + 1) ≤ itoTime t N j := itoTime_mono hij
      exact (euler_measurable_sub (euler_measurable_sub (measurable_itoBlock_past (B := B) t N K i h1)
        (measurable_const (a := (1 : Matrix (Fin d) (Fin d) ℝ)))) (measurable_itoInc_past (B := B) t N i h1)).neg)
    (fun i j hij _ => measurable_itoProd_past t N K i (itoTime_mono hij.le))
    (fun j hj a b => ((hbl j hj).2.1 a b).neg)
    (fun j hj => (hpr j hj).1)
    (fun j hj a b => by
      have := (hbl j hj).2.2.1 a b
      simp only [Matrix.neg_apply, integral_neg]
      exact neg_eq_zero.2 this)
  simp only [hS]
  refine ⟨hG.1, hG.2.trans ?_⟩
  have hen (j : ℕ) : energy P (fun ω => -R j ω) = energy P (R j) := by
    simp only [energy, frobNorm_neg']
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  calc ∑ j ∈ range N, energy P (fun ω => -R j ω) * energy P (itoProd B t N K j)
      ≤ ∑ _j ∈ range N, ((d * varianceRate d C₀ ^ 2 * Real.exp (varianceRate d C₀ * Λ)) *
          ((t / N : ℝ≥0) : ℝ) ^ 2) * (d * Real.exp (varianceRate d C₀ * Λ)) := by
        refine sum_le_sum fun j hj => ?_
        rw [hen]
        exact mul_le_mul ((hbl j (mem_range.1 hj)).2.2.2) ((hpr j (mem_range.1 hj)).2)
          (energy_nonneg _) (by positivity)
    _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul, NNReal.coe_div, NNReal.coe_natCast]
        field_simp

end MatrixChaos
