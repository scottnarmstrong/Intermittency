module

public import MatrixChaos.Common.Ito.Exist.StratMom
import MatrixChaos.Common.Euler.L2.Block
import Mathlib.Analysis.Complex.Exponential

/-! # The centred part of the Stratonovich step

`sections/06-pf-brownian.tex:21`. The centred part `U_j` of the step is square integrable with mean
zero and energy at most `cU (t/N)²`, uniformly in the refinement `K`; the weights `a_j = e^{c s_j}`
change by `O(t/N)` per step and the scalar mean `e_j` is `O((t/N)²)`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Finset
open MatrixChaos.EulerL2
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {Λ : ℝ≥0} {C₀ : ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

theorem measurable_itoInc' (h : IsEulerDriver P Λ C₀ B Sig) (t : ℝ≥0) (N j : ℕ) :
    Measurable (itoInc B t N j) :=
  euler_measurable_sub (h.measurable _) (h.measurable _)

theorem measurable_itoBlock' (h : IsEulerDriver P Λ C₀ B Sig) (t : ℝ≥0) (N K j : ℕ) :
    Measurable (itoBlock B t N K j) := by
  rw [itoBlock_eq]
  exact measurable_eulerProd _ fun p _ => euler_measurable_sub (h.measurable _) (h.measurable _)

theorem measurable_itoProd' (h : IsEulerDriver P Λ C₀ B Sig) (t : ℝ≥0) (N K j : ℕ) :
    Measurable (itoProd B t N K j) :=
  measurable_eulerProd B fun _ _ => euler_measurable_sub (h.measurable _) (h.measurable _)

theorem itoA_pos (hh : ℝ) (t : ℝ≥0) (N j : ℕ) : 0 < itoA hh t N j := Real.exp_pos _

theorem itoA_le (hh : ℝ) {t : ℝ≥0} {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) :
    itoA hh t N j ≤ Real.exp (|hh| / 2 * t) := by
  refine Real.exp_le_exp.2 ?_
  have h1 : (itoTime t N j : ℝ) ≤ t := NNReal.coe_le_coe.2 (itoTime_le hN hj)
  calc hh / 2 * (itoTime t N j : ℝ) ≤ |hh / 2| * (itoTime t N j : ℝ) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (NNReal.coe_nonneg _)
    _ ≤ |hh| / 2 * t := by
        rw [abs_div, abs_two]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- `|a_{j+1} - a_j| ≤ 2 |x| e^{|hh| t / 2}` with `x = hh δ / 2`. -/
theorem abs_itoA_succ_sub_le (hh : ℝ) {t : ℝ≥0} {N j : ℕ} (hN : 0 < N) (hj : j < N)
    (hx : |hh / 2 * ((t / N : ℝ≥0) : ℝ)| ≤ 1) :
    |itoA hh t N (j + 1) - itoA hh t N j| ≤
      2 * |hh / 2 * ((t / N : ℝ≥0) : ℝ)| * Real.exp (|hh| / 2 * t) := by
  have h := Real.abs_exp_sub_one_le hx
  have := itoA_le hh (t := t) hN hj.le
  have hp := itoA_pos hh t N j
  rw [itoA_succ, show itoA hh t N j * Real.exp (hh / 2 * ((t / N : ℝ≥0) : ℝ)) - itoA hh t N j =
    itoA hh t N j * (Real.exp (hh / 2 * ((t / N : ℝ≥0) : ℝ)) - 1) by ring, abs_mul, abs_of_pos hp]
  calc itoA hh t N j * |Real.exp (hh / 2 * ((t / N : ℝ≥0) : ℝ)) - 1|
      ≤ Real.exp (|hh| / 2 * t) * (2 * |hh / 2 * ((t / N : ℝ≥0) : ℝ)|) :=
        mul_le_mul this h (abs_nonneg _) (Real.exp_pos _).le
    _ = _ := by ring

/-- `|e_j| ≤ 3 x² e^{|hh| t / 2}`. -/
theorem abs_itoE_le (hh : ℝ) {t : ℝ≥0} {N j : ℕ} (hN : 0 < N) (hj : j < N)
    (hx : |hh / 2 * ((t / N : ℝ≥0) : ℝ)| ≤ 1) :
    |itoE hh t N j| ≤ 3 * (hh / 2 * ((t / N : ℝ≥0) : ℝ)) ^ 2 * Real.exp (|hh| / 2 * t) := by
  set x := hh / 2 * ((t / N : ℝ≥0) : ℝ) with hxd
  have h1 := Real.abs_exp_sub_one_le hx
  have h2 := Real.abs_exp_sub_one_sub_id_le hx
  have hle := itoA_le hh (t := t) hN hj.le
  have hp := itoA_pos hh t N j
  have e : itoE hh t N j = itoA hh t N j * (x * (Real.exp x - 1) - (Real.exp x - 1 - x)) := by
    rw [itoE, itoA_succ, ← hxd]
    ring
  rw [e, abs_mul, abs_of_pos hp]
  have h3 : |x * (Real.exp x - 1) - (Real.exp x - 1 - x)| ≤ 3 * x ^ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    nlinarith [abs_nonneg x, sq_abs x, mul_le_mul_of_nonneg_left h1 (abs_nonneg x)]
  calc itoA hh t N j * |x * (Real.exp x - 1) - (Real.exp x - 1 - x)|
      ≤ Real.exp (|hh| / 2 * t) * (3 * x ^ 2) := mul_le_mul hle h3 (abs_nonneg _) (Real.exp_pos _).le
    _ = _ := by ring

/-- **The centred part.** `U_j` is square integrable and centred, with energy at most
`cU (t/N)²`, for every refinement `K`. -/
theorem itoU_estimates [IsProbabilityMeasure P] (h : IsEulerDriver P Λ C₀ B Sig) {hh : ℝ}
    (hΔ : ∀ a b : ℝ≥0, a ≤ b → b ≤ Λ → ∀ i k,
      ∫ ω, ((B b ω - B a ω) * (B b ω - B a ω)) i k ∂P =
        ((b : ℝ) - a) * (hh * (1 : Matrix (Fin d) (Fin d) ℝ) i k))
    {t : ℝ≥0} (ht : 0 < t) (htΛ : t ≤ Λ) :
    ∃ cU : ℝ, 0 ≤ cU ∧ ∀ {N K : ℕ}, 0 < N → 0 < K →
      |hh / 2 * ((t / N : ℝ≥0) : ℝ)| ≤ 1 → ∀ j < N,
      (∀ a b, MemLp (fun ω => itoU B hh t N K j ω a b) 2 P) ∧
        (∀ a b, ∫ ω, itoU B hh t N K j ω a b ∂P = 0) ∧
        energy P (itoU B hh t N K j) ≤ cU * ((t / N : ℝ≥0) : ℝ) ^ 2 := by
  obtain ⟨C₄, hC₄, hsq⟩ := itoEx_energy_sq_increment (d := d) (Ω := Ω) C₀
  let k := varianceRate d C₀
  have hk : 0 ≤ k := varianceRate_nonneg
  let Ea := Real.exp (|hh| / 2 * t)
  have hEa : 0 < Ea := Real.exp_pos _
  refine ⟨4 * ((hh / 2) ^ 2 * Ea ^ 2 * k * t + Ea ^ 2 / 4 * C₄ +
    Ea ^ 2 * (d * k ^ 2 * Real.exp (k * Λ))), by positivity, ?_⟩
  intro N K hN hK hx j hj
  set δ : ℝ := ((t / N : ℝ≥0) : ℝ) with hδ
  have hδ0 : 0 ≤ δ := NNReal.coe_nonneg _
  have hδt : δ ≤ t := by
    rw [hδ, NNReal.coe_le_coe]
    exact div_le_self zero_le (by exact_mod_cast hN)
  have hlej : itoTime t N j ≤ itoTime t N (j + 1) := itoTime_mono (Nat.le_succ j)
  have hb : itoTime t N (j + 1) ≤ Λ := (itoTime_le hN hj.succ_le).trans htΛ
  have ha : itoTime t N j ≤ Λ := hlej.trans hb
  have hba : ((itoTime t N (j + 1) : ℝ≥0) : ℝ) - itoTime t N j = δ := by
    rw [itoTime_succ, NNReal.coe_add, add_sub_cancel_left]
  have hD := fun a b => h.memLp_increment ha hb a b (p := 2) ENNReal.ofNat_ne_top
  have hDm := h.integral_increment ha hb
  have hDe := energy_increment_le h hlej hb
  obtain ⟨hS1, hS2, hS3⟩ := hsq h hlej hb (hh := hh) (hΔ _ _ hlej hb)
  rw [hba] at hS3 hS1 hS2
  obtain ⟨-, hR1, hR2, hR3⟩ := itoBlock_estimates h ht htΛ hN hK hj
  have hapos := itoA_pos hh t N (j + 1)
  have hale := itoA_le hh (t := t) hN hj.succ_le
  have hdiff := abs_itoA_succ_sub_le hh hN hj hx
  -- the three pieces
  let A : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω => ((1 / 2 : ℝ) * (itoA hh t N j - itoA hh t N (j + 1))) •
    itoInc B t N j ω
  let S : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω => itoInc B t N j ω * itoInc B t N j ω -
    (δ * hh) • (1 : Matrix (Fin d) (Fin d) ℝ)
  let R : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω => itoBlock B t N K j ω - 1 - itoInc B t N j ω
  have hUe : itoU B hh t N K j = fun ω => (A ω + ((1 / 2 : ℝ) * itoA hh t N (j + 1)) • S ω) +
      (-itoA hh t N (j + 1)) • R ω := by
    funext ω
    simp only [itoU, A, S, R, hδ, sub_eq_add_neg, neg_smul]
  have hA : ∀ a b, MemLp (fun ω => A ω a b) 2 P := fun a b => itoEx_memLp_smul _ (X := itoInc B t N j) hD a b
  have hS : ∀ a b, MemLp (fun ω => S ω a b) 2 P := hS1
  have hR : ∀ a b, MemLp (fun ω => R ω a b) 2 P := hR1
  have hA' := fun a b => itoEx_memLp_smul ((1 / 2 : ℝ) * itoA hh t N (j + 1)) hS a b
  have hC' := fun a b => itoEx_memLp_smul (-itoA hh t N (j + 1)) hR a b
  have hAB := fun a b => (hA a b).add (hA' a b)
  rw [hUe]
  refine ⟨fun a b => (hAB a b).add (hC' a b), fun a b => ?_, ?_⟩
  · have i1 := (hA a b).integrable one_le_two
    have i2 := (hA' a b).integrable one_le_two
    have i3 := (hC' a b).integrable one_le_two
    have hA0 : ∫ ω, A ω a b ∂P = 0 := by
      simp only [A, itoInc, Matrix.smul_apply, smul_eq_mul, integral_const_mul, hDm a b, mul_zero]
    have hS0 : ∫ ω, S ω a b ∂P = 0 := hS2 a b
    have hR0 : ∫ ω, R ω a b ∂P = 0 := hR2 a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at i1 i2 i3 ⊢
    rw [integral_add (i1.fun_add i2) i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
      hA0, hS0, hR0]
    simp
  · set a' := itoA hh t N (j + 1) with ha'
    have hsq0 : ∀ c : ℝ, |c| ≤ Ea → c ^ 2 ≤ Ea ^ 2 := fun c hc => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hc 2
    have e1 : energy P A ≤ (hh / 2) ^ 2 * Ea ^ 2 * k * t * δ ^ 2 := by
      have h0 : energy P (itoInc B t N j) ≤ k * δ := by
        rw [hba] at hDe
        exact hDe
      have hα : |(1 / 2 : ℝ) * (itoA hh t N j - a')| ≤ |hh / 2 * δ| * Ea := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_sub_comm]
        nlinarith [hdiff, abs_nonneg (hh / 2 * δ)]
      have hα2 : ((1 / 2 : ℝ) * (itoA hh t N j - a')) ^ 2 ≤ (hh / 2 * δ) ^ 2 * Ea ^ 2 := by
        calc _ = |(1 / 2 : ℝ) * (itoA hh t N j - a')| ^ 2 := (sq_abs _).symm
          _ ≤ (|hh / 2 * δ| * Ea) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hα 2
          _ = _ := by rw [mul_pow, sq_abs]
      calc energy P A = _ := itoEx_energy_smul _ _
        _ ≤ ((hh / 2 * δ) ^ 2 * Ea ^ 2) * (k * δ) :=
          mul_le_mul hα2 h0 (energy_nonneg _) (by positivity)
        _ ≤ ((hh / 2 * δ) ^ 2 * Ea ^ 2) * (k * t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδt hk) (by positivity)
        _ = _ := by ring
    have e2 : energy P (fun ω => ((1 / 2 : ℝ) * a') • S ω) ≤ Ea ^ 2 / 4 * C₄ * δ ^ 2 := by
      rw [itoEx_energy_smul]
      have : ((1 / 2 : ℝ) * a') ^ 2 ≤ Ea ^ 2 / 4 := by
        have := hsq0 a' (by rw [abs_of_pos hapos]; exact hale)
        nlinarith
      calc ((1 / 2 : ℝ) * a') ^ 2 * energy P S ≤ (Ea ^ 2 / 4) * (C₄ * δ ^ 2) :=
            mul_le_mul this hS3 (energy_nonneg _) (by positivity)
        _ = _ := by ring
    have e3 : energy P (fun ω => (-a') • R ω) ≤ Ea ^ 2 * (d * k ^ 2 * Real.exp (k * Λ)) * δ ^ 2 := by
      rw [itoEx_energy_smul]
      calc (-a') ^ 2 * energy P R ≤ Ea ^ 2 * ((d * k ^ 2 * Real.exp (k * Λ)) * δ ^ 2) :=
            mul_le_mul (hsq0 _ (by rw [abs_neg, abs_of_pos hapos]; exact hale)) hR3
              (energy_nonneg _) (by positivity)
        _ = _ := by ring
    have h1 : energy P (fun ω => (A ω + ((1 / 2 : ℝ) * a') • S ω) + (-a') • R ω) ≤
        2 * (energy P (fun ω => A ω + ((1 / 2 : ℝ) * a') • S ω) +
          energy P (fun ω => (-a') • R ω)) := energy_add_le hAB hC'
    have h3 : energy P (fun ω => A ω + ((1 / 2 : ℝ) * a') • S ω) ≤
        2 * (energy P A + energy P (fun ω => ((1 / 2 : ℝ) * a') • S ω)) := energy_add_le hA hA'
    have := energy_nonneg (P := P) (fun ω => (-a') • R ω)
    linarith [energy_nonneg (P := P) A, energy_nonneg (P := P) (fun ω => ((1 / 2 : ℝ) * a') • S ω)]

end MatrixChaos
