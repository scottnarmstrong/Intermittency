module

public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFn
public import LagrangianIntermittency.Frozen.Defs.heightError
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.height

import LagrangianIntermittency.Paths.Measurable.Observables
import LagrangianIntermittency.PathMoments.Parameters.Consequences

/-! # Markov and Borel–Cantelli for Corollary 3.3(c) (`sections/09-path.tex:164-166`)

From the bound of Corollary 3.3(a) at one order `q`, `s S^{L,*}_q(m,n;ξ) ≤ K e^{A H + E B_R(H)}` for
all `m ≥ n + 2` (`s = 3^{-nq}`), Markov's inequality gives
`ℙ[s S^{L,*}_q(m,n;ξ,·) > K e^{A H + E B_R(H) + ηH}] ≤ e^{-ηH}`, which is summable in `m` since
`H ≥ γ (m − n − 2) log 3 / (1 + R)`; Borel–Cantelli and `H ≤ γ (m − n) log 3`,
`B_R(H) ≤ H + ½ log (1 + R)` give an almost sure eventual bound with a linear exponent. -/

public section

open MeasureTheory Filter Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathMoments

variable {d : ℕ}

/-- The linear exponent: `A H + E B_R(H) + η H ≤ E ½ log(1+R) + (A + E + η) γ (m − n) log 3`. -/
private theorem ljquen_exponent_le {A E η γ R H : ℝ} {m n : ℤ} (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hη : 0 ≤ η) (hγ : 0 ≤ γ)
    (hH : H ≤ γ * ((m : ℝ) - n - 2) * Real.log 3) :
    A * H + E * heightError R H + η * H ≤
      E * (1 / 2 * Real.log (1 + R)) + (A + E + η) * γ * (((m - n : ℤ) : ℝ) * Real.log 3) := by
  have hB : heightError R H ≤ H + 1 / 2 * Real.log (1 + R) := min_le_right _ _
  have hl : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hH' : H ≤ γ * (((m - n : ℤ) : ℝ) * Real.log 3) := by
    refine hH.trans ?_
    push_cast
    nlinarith [mul_nonneg hγ hl]
  nlinarith [mul_le_mul_of_nonneg_left hB hE, mul_le_mul_of_nonneg_left hH'
    (by positivity : 0 ≤ A + E + η)]

/-- **Markov and Borel–Cantelli** (09:164–166): an eventual almost sure bound at one order `q`. -/
theorem ljquen_ae_eventually_le (M : ABKModel d) (hd : 2 ≤ d) {γ cstar : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (hM : IsShellModel M γ cstar)
    (ξ : Vec d) {R K A E η q : ℝ} {n : ℤ} (hK : 0 < K) (hA : 0 ≤ A) (hE : 0 ≤ E) (hη : 0 < η)
    (hR : molecularRatio M.nu γ cstar (n + 2) ≤ R)
    (hb : ∀ m : ℤ, n + 2 ≤ m →
      ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * q)) * lagMaxStructureFn M hd hγ q m n ξ ≤
        ENNReal.ofReal (K * Real.exp (A * height M.nu γ cstar m n +
          E * heightError R (height M.nu γ cstar m n)))) :
    ∀ᵐ ω ∂M.P.toMeasure, ∀ᶠ m : ℤ in atTop,
      ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * q)) * quenchedLagMaxStructureFn M hd hγ q m n ξ ω ≤
        ENNReal.ofReal (K * Real.exp (E * (1 / 2 * Real.log (1 + R)) +
          (A + E + η) * γ * (((m - n : ℤ) : ℝ) * Real.log 3))) := by
  have : NeZero d := ⟨by omega⟩
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set μ := M.P.toMeasure
  let mj : ℕ → ℤ := fun j ↦ n + 2 + j
  let t : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (K * Real.exp (E * (1 / 2 * Real.log (1 + R)) +
    (A + E + η) * γ * (((mj j - n : ℤ) : ℝ) * Real.log 3)))
  let f : ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun j ω ↦
    ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * q)) * quenchedLagMaxStructureFn M hd hγ q (mj j) n ξ ω
  let r : ℝ := Real.exp (-(η * γ * Real.log 3 / (1 + R)))
  have hmj : ∀ j : ℕ, n + 2 ≤ mj j := fun j ↦ by simp only [mj]; omega
  have hmeas : ∀ j, Measurable (f j) := fun j ↦
    ((Paths.measurable_quenchedLagMaxStructureFn M hM hcstar.1 hd hγ q (mj j) n).comp
      (measurable_id.prodMk (measurable_const (a := ξ)))).const_mul _
  have hheight := fun j : ℕ ↦ ljmpar_height_consequences (cstar := cstar) (γ := γ)
    (ν := M.nu) (h := 1) (Crow := 0) (R := R) hcstar ⟨hγ.1, by linarith [hγ.2]⟩ M.nu_pos.le
    (hmj j) hR one_pos le_rfl (by simp)
  have hR0 : 0 ≤ R := (hheight 0).1
  have hbad : ∀ j : ℕ, μ {ω | t j < f j ω} ≤ ENNReal.ofReal r ^ j := by
    intro j
    obtain ⟨-, hH0, hHlo, hHup, -⟩ := hheight j
    set H := height M.nu γ cstar (mj j) n
    have hX := ljquen_exponent_le (A := A) (E := E) (η := η) (R := R) hA hE hη.le hγ.1.le hHup
    have hint : ∫⁻ ω, f j ω ∂μ ≤ ENNReal.ofReal (K * Real.exp (A * H + E * heightError R H)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact hb _ (hmj j)
    have ht0 : t j ≠ 0 := by simp only [t]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have ht1 : t j ≠ ⊤ := ENNReal.ofReal_ne_top
    have hsub : {ω | t j < f j ω} ⊆ {ω | t j ≤ f j ω} := fun ω (hω : t j < f j ω) ↦ (le_of_lt hω : t j ≤ f j ω)
    refine (measure_mono hsub).trans
      ((meas_ge_le_lintegral_div (hmeas j).aemeasurable ht0 ht1).trans ?_)
    have key : ENNReal.ofReal (K * Real.exp (A * H + E * heightError R H)) ≤
        ENNReal.ofReal (Real.exp (-(η * H))) * t j := by
      simp only [t]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ hK.le
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    refine (ENNReal.div_le_of_le_mul (hint.trans key)).trans ?_
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have hj : ((mj j : ℝ) - n - 2) = j := by simp only [mj]; push_cast; ring
    have h1 : η * (γ * ((mj j : ℝ) - n - 2) * Real.log 3 / (1 + R)) ≤ η * H :=
      mul_le_mul_of_nonneg_left hHlo hη.le
    rw [hj] at h1
    have : (j : ℝ) * -(η * γ * Real.log 3 / (1 + R)) = -(η * (γ * j * Real.log 3 / (1 + R))) := by
      ring
    rw [this]
    linarith
  have hr1 : ENNReal.ofReal r < 1 := by
    rw [← ENNReal.ofReal_one]
    have : 0 < η * γ * Real.log 3 / (1 + R) := by have := hγ.1; positivity
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2
      (by simpa [r] using Real.exp_lt_exp.2 (neg_lt_zero.2 this))
  have hsum : ∑' j, μ {ω | t j < f j ω} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbad)
    rw [ENNReal.tsum_geometric]
    exact (ENNReal.inv_lt_top.2 (tsub_pos_of_lt hr1)).ne
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  rw [eventually_atTop] at hω ⊢
  obtain ⟨J, hJ⟩ := hω
  refine ⟨n + 2 + J, fun m hm ↦ ?_⟩
  have := hJ (m - n - 2).toNat (by omega)
  have hmm : n + 2 + (((m - n - 2).toNat : ℕ) : ℤ) = m := by omega
  simp only [t, f, mj, hmm] at this
  exact not_lt.1 this

end LagrangianIntermittency.PathMoments
