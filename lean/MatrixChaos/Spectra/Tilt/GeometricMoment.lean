module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! The moment of the limit of a sequence with geometric increments (`12-spectra.tex:88`): the bound
which gives the cube moments of the tilt measures from the depth of the cube on. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MatrixChaos.Spectra

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem eLpNorm_limit_le_geometric {U : ℕ → Ω → ℝ} {L : Ω → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hU : ∀ j, AEStronglyMeasurable (U j) P)
    (hL : ∀ᵐ ω ∂P, Tendsto (fun j => U j ω) atTop (𝓝 (L ω))) {a b q : ℝ≥0∞}
    (h0 : eLpNorm (U 0) p P ≤ a) (hi : ∀ j, eLpNorm (U (j + 1) - U j) p P ≤ b * q ^ j) :
    eLpNorm L p P ≤ a + b * (1 - q)⁻¹ := by
  have hm (m : ℕ) : eLpNorm (U m) p P ≤ a + ∑ i ∈ Finset.range m, b * q ^ i := by
    induction m with
    | zero => simpa using h0
    | succ m ih =>
      rw [Finset.sum_range_succ, ← add_assoc]
      calc
        eLpNorm (U (m + 1)) p P = eLpNorm (U m + (U (m + 1) - U m)) p P := by
          rw [add_sub_cancel]
        _ ≤ _ := (eLpNorm_add_le hp).trans (add_le_add ih (hi m))
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hU L
    (aestronglyMeasurable_of_tendsto_ae _ hU hL) hL).trans ?_
  refine (liminf_le_liminf (.of_forall fun m => (hm m).trans ?_)).trans
    (liminf_const (a + b * (1 - q)⁻¹)).le
  rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
  exact add_le_add le_rfl (ENNReal.sum_le_tsum _)

private theorem eLpNorm_le_ofReal_iff {f : Ω → ℝ} {s b : ℝ}
    (hf : AEStronglyMeasurable f P) (hs : 0 < s) (hb : 0 ≤ b) :
    eLpNorm f (ENNReal.ofReal s) P ≤ ENNReal.ofReal b ↔
      ∫⁻ ω, ENNReal.ofReal (|f ω| ^ s) ∂P ≤ ENNReal.ofReal (b ^ s) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hs.le, ← ENNReal.ofReal_rpow_of_nonneg hb hs.le, one_div,
    ENNReal.rpow_inv_le_iff hs]
  simp only [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs.le]

/-- If `U_n` has the moment `r^{ds} e^{(s² - s) I n}` and its increments have the moments
`C r^d e^{-(s-1)(d - sI) j}`, then the limit has the moment `K r^{ds} r^{-(s² - s) I}`, with `K`
depending on `I` only through a lower bound of `d - sI`. -/
theorem lintegral_limit_rpow_le_of_increments {U : ℕ → Ω → ℝ} {L : Ω → ℝ} {s I C δ r : ℝ} {d : ℕ}
    (hs : 1 < s) (hI : 0 ≤ I) (hC : 0 ≤ C) (hδ : 0 < δ) (hgap : δ ≤ d - s * I) (hr : 0 < r)
    (hr1 : r ≤ 1) (hU : ∀ j, AEStronglyMeasurable (U j) P)
    (hL : ∀ᵐ ω ∂P, Tendsto (fun j => U j ω) atTop (𝓝 (L ω)))
    (h0 : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal (|U n ω| ^ s) ∂P ≤
      ENNReal.ofReal ((r ^ d) ^ s * Real.exp ((s ^ 2 - s) * I * n)))
    (hi : ∀ j : ℕ, ∫⁻ ω, ENNReal.ofReal (|U (j + 1) ω - U j ω| ^ s) ∂P ≤
      ENNReal.ofReal (C * r ^ d * Real.exp (-(s - 1) * (d - s * I) * j))) :
    ∫⁻ ω, ENNReal.ofReal (|L ω| ^ s) ∂P ≤ ENNReal.ofReal
      ((1 + C ^ s⁻¹ * Real.exp d * (1 - Real.exp (-((s - 1) * δ / s)))⁻¹) ^ s *
        (r ^ d) ^ s * r ^ (-(s ^ 2 - s) * I)) := by
  have hs0 : 0 < s := one_pos.trans hs
  let x := -Real.log r
  have hx : 0 ≤ x := neg_nonneg.2 (Real.log_nonpos hr.le hr1)
  have hrx : r = Real.exp (-x) := by rw [neg_neg, Real.exp_log hr]
  let n := ⌊x⌋₊
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx
  have hxn : x < n + 1 := Nat.lt_floor_add_one x
  let m := -(d * x) + (s - 1) * I * x
  let κ := (s - 1) * δ / s
  let κ' := (s - 1) * (d - s * I) / s
  have hκ : 0 < κ := div_pos (mul_pos (by linarith) hδ) hs0
  have hκκ : κ ≤ κ' := by
    have := sub_pos.2 hs
    dsimp only [κ, κ']
    gcongr
  have hκd : κ' ≤ d := by
    rw [div_le_iff₀ hs0]
    nlinarith [mul_nonneg hs0.le hI, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hrd : r ^ d = Real.exp (-(d * x)) := by rw [hrx, ← Real.exp_nat_mul]; congr 1; ring
  have hq : Real.exp (-κ) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hκ)
  let B := C ^ s⁻¹ * Real.exp d
  have hB : 0 ≤ B := by positivity
  have hstart : eLpNorm (U (0 + n)) (ENNReal.ofReal s) P ≤ ENNReal.ofReal (Real.exp m) := by
    rw [zero_add, eLpNorm_le_ofReal_iff (hU _) hs0 (Real.exp_nonneg _)]
    refine (h0 n).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hrd, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left hnx
      (mul_nonneg (mul_nonneg hs0.le (sub_pos.2 hs).le) hI)
    dsimp only [m]
    linarith
  have hstep (j : ℕ) : eLpNorm (U (j + 1 + n) - U (j + n)) (ENNReal.ofReal s) P ≤
      ENNReal.ofReal (B * Real.exp m) * ENNReal.ofReal (Real.exp (-κ)) ^ j := by
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      eLpNorm_le_ofReal_iff ((hU _).sub (hU _)) hs0 (by positivity)]
    have h := hi (j + n)
    rw [add_right_comm] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have he : (B * Real.exp m * Real.exp (-κ) ^ j) ^ s =
        C * Real.exp (s * (d + m - κ * j)) := by
      have : B * Real.exp m * Real.exp (-κ) ^ j = C ^ s⁻¹ * Real.exp (d + m - κ * j) := by
        rw [← Real.exp_nat_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring
      rw [this, Real.mul_rpow (by positivity) (Real.exp_nonneg _), Real.rpow_inv_rpow hC hs0.ne',
        ← Real.exp_mul, mul_comm s]
    rw [he, hrd, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
    have h₁ : -(s - 1) * (d - s * I) * ((j + n : ℕ) : ℝ) = -(s * κ' * (j + n)) := by
      dsimp only [κ']
      push_cast
      field_simp
    have h₂ : s * m = -(d * x) - s * κ' * x := by
      dsimp only [κ', m]
      field_simp
      ring
    have h₃ : κ * j ≤ κ' * j := by gcongr
    have h₄ : κ' * x ≤ κ' * (n + 1) :=
      mul_le_mul_of_nonneg_left hxn.le (hκ.le.trans hκκ)
    rw [h₁]
    nlinarith
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun j => U (j + n) ω) atTop (𝓝 (L ω)) :=
    hL.mono fun ω hω => hω.comp (tendsto_add_atTop_nat n)
  have hfin := eLpNorm_limit_le_geometric (U := fun j => U (j + n))
    (ENNReal.one_le_ofReal.2 hs.le) (fun j => hU _) hlim hstart hstep
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_nonneg _),
    ← ENNReal.ofReal_inv_of_pos (sub_pos.2 hq), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (Real.exp_nonneg _)
      (mul_nonneg (by positivity) (inv_nonneg.2 (sub_pos.2 hq).le))] at hfin
  have hK : 0 ≤ (1 - Real.exp (-κ))⁻¹ := inv_nonneg.2 (sub_pos.2 hq).le
  refine ((eLpNorm_le_ofReal_iff
    (aestronglyMeasurable_of_tendsto_ae _ hU hL) hs0 (by positivity)).1 hfin).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have hsplit : Real.exp m + B * Real.exp m * (1 - Real.exp (-κ))⁻¹ =
      (1 + B * (1 - Real.exp (-κ))⁻¹) * Real.exp m := by ring
  rw [hsplit, Real.mul_rpow (by positivity) (Real.exp_nonneg _), hrd, mul_assoc (_ ^ s)]
  congr 1
  rw [hrx, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  congr 1
  dsimp only [m]
  ring

end MatrixChaos.Spectra
