module

public import MatrixChaos.Common.Ito.Exist.StratAlg
import MatrixChaos.Common.Euler.Defs.Driver
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Moments.Variance

/-! # Second moments of the increments

`sections/06-pf-brownian.tex:21`. For an Euler driver whose increments satisfy
`E[Δ Δ] = (b - a) hh · 1` (the contraction `∑_m Σ_{imm k}` of the covariance density),
`Δ Δ - E[Δ Δ]` is centred with energy at most `C (b - a)²`, by the fourth moment of the Gaussian
increment.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Finset
open MatrixChaos.EulerL2
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {Λ : ℝ≥0} {C₀ : ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

/-- The energy of a scalar multiple. -/
theorem itoEx_energy_smul (c : ℝ) (X : Ω → Matrix (Fin d) (Fin d) ℝ) :
    energy P (fun ω => c • X ω) = c ^ 2 * energy P X := by
  simp only [energy, frobNorm_smul_eq, mul_pow, sq_abs]
  rw [integral_const_mul]

/-- Entries of a scalar multiple are square integrable. -/
theorem itoEx_memLp_smul (c : ℝ) {X : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hX : ∀ i j, MemLp (fun ω => X ω i j) 2 P) (i j : Fin d) :
    MemLp (fun ω => (c • X ω) i j) 2 P := by
  simpa only [Matrix.smul_apply, smul_eq_mul] using (hX i j).const_mul c

/-- `Δ Δ` has square integrable entries (the entries of `Δ` are in `L⁴`). -/
theorem itoEx_memLp_sq_increment (h : IsEulerDriver P Λ C₀ B Sig) {a b : ℝ≥0} (ha : a ≤ Λ)
    (hb : b ≤ Λ) (i k : Fin d) :
    MemLp (fun ω => ((B b ω - B a ω) * (B b ω - B a ω)) i k) 2 P := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    have : (4 : ENNReal) = 2 * 2 := by norm_num
    rw [this, ENNReal.mul_inv (by simp) (by simp), ← two_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩
  simp only [mul_apply]
  exact memLp_finsetSum _ fun m _ => (h.memLp_increment ha hb i m (p := 4) ENNReal.ofNat_ne_top).fun_mul
    (h.memLp_increment ha hb m k (p := 4) ENNReal.ofNat_ne_top)

private theorem integral_sub_sq_le [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    ∫ ω, (Y ω - ∫ ω', Y ω' ∂P) ^ 2 ∂P ≤ ∫ ω, Y ω ^ 2 ∂P := by
  have := variance_le_expectation_sq (μ := P) (X := Y) hY.aestronglyMeasurable
  rwa [variance_eq_integral hY.aemeasurable] at this

/-- **Centred square of an increment.** If `E[Δ Δ] = (b - a) hh · 1`, then `Δ Δ - (b - a) hh · 1`
is square integrable, centred, with energy at most `C (b - a)²`. -/
theorem itoEx_energy_sq_increment (C₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : Measure Ω} {Λ : ℝ≥0}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ},
    IsEulerDriver P Λ C₀ B Sig → ∀ {a b : ℝ≥0}, a ≤ b → b ≤ Λ → ∀ {hh : ℝ},
    (∀ i k, ∫ ω, ((B b ω - B a ω) * (B b ω - B a ω)) i k ∂P =
      ((b : ℝ) - a) * (hh * (1 : Matrix (Fin d) (Fin d) ℝ) i k)) →
    (∀ i k, MemLp (fun ω => ((B b ω - B a ω) * (B b ω - B a ω) -
        (((b : ℝ) - a) * hh) • (1 : Matrix (Fin d) (Fin d) ℝ)) i k) 2 P) ∧
      (∀ i k, ∫ ω, ((B b ω - B a ω) * (B b ω - B a ω) -
        (((b : ℝ) - a) * hh) • (1 : Matrix (Fin d) (Fin d) ℝ)) i k ∂P = 0) ∧
      energy P (fun ω => (B b ω - B a ω) * (B b ω - B a ω) -
        (((b : ℝ) - a) * hh) • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤ C * ((b : ℝ) - a) ^ 2 := by
  obtain ⟨C, hC, hmom⟩ := IsEulerDriver.integral_frobNorm_rpow_increment_le (d := d) (Ω := Ω) 4 (by norm_num) C₀
  refine ⟨C, hC, fun {P Λ B Sig} h {a b} hab hb {hh} hm => ?_⟩
  have := h.isProbabilityMeasure
  have ha := hab.trans hb
  have hX := itoEx_memLp_sq_increment h ha hb
  have hY (i k : Fin d) : MemLp (fun ω => ((B b ω - B a ω) * (B b ω - B a ω) -
      (((b : ℝ) - a) * hh) • (1 : Matrix (Fin d) (Fin d) ℝ)) i k) 2 P := by
    simp only [Matrix.sub_apply]
    exact (hX i k).sub (memLp_const (((((b : ℝ) - a) * hh) • (1 : Matrix (Fin d) (Fin d) ℝ)) i k))
  have hmean (i k : Fin d) : ∫ ω, ((B b ω - B a ω) * (B b ω - B a ω)) i k ∂P =
      ((((b : ℝ) - a) * hh) • (1 : Matrix (Fin d) (Fin d) ℝ)) i k := by
    rw [hm]
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  refine ⟨hY, fun i k => ?_, ?_⟩
  · simp only [Matrix.sub_apply]
    rw [integral_sub ((hX i k).integrable one_le_two) (integrable_const _), hmean]
    simp
  have e1 : energy P (fun ω => (B b ω - B a ω) * (B b ω - B a ω) -
      (((b : ℝ) - a) * hh) • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤
      energy P (fun ω => (B b ω - B a ω) * (B b ω - B a ω)) := by
    rw [energy_eq_sum hY, energy_eq_sum hX]
    refine sum_le_sum fun i _ => sum_le_sum fun k _ => ?_
    simp only [Matrix.sub_apply]
    simpa only [← hmean i k] using integral_sub_sq_le (hX i k)
  refine e1.trans ?_
  obtain ⟨hi, hI⟩ := hmom h hab hb
  have e4 (x : ℝ) : x ^ (4 : ℝ) = x ^ 4 := by exact_mod_cast Real.rpow_natCast x 4
  simp only [e4] at hi hI
  have e2 : ((b : ℝ) - a) ^ ((4 : ℝ) / 2) = ((b : ℝ) - a) ^ 2 := by
    rw [show (4 : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e2] at hI
  refine le_trans (integral_mono (integrable_sq_frobNorm hX) hi fun ω => ?_) hI
  calc frobNorm ((B b ω - B a ω) * (B b ω - B a ω)) ^ 2
      ≤ (frobNorm (B b ω - B a ω) * frobNorm (B b ω - B a ω)) ^ 2 :=
        pow_le_pow_left₀ (frobNorm_nonneg _) (frobNorm_mul_le _ _) 2
    _ = frobNorm (B b ω - B a ω) ^ 4 := by ring

end MatrixChaos
