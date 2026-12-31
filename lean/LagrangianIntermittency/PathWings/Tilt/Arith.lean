module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.heightError
import LagrangianIntermittency.PathMoments.Parameters.Consequences

/-! # From the moment bounds to `(e.sim.input)` (`sections/04:104-107`)

`ljwing_abs_log_le` turns the two-sided bound `c^p e^{A−E} ≤ X ≤ (C p)^p e^{A+E}` of Theorem 3.1(b) into
`|log(κX) − A'| ≤ |log κ + A − A'| + E + p(−log c) + p log(Cp)`, and `ljwing_Ep_bound` bounds the
last three terms by `K p² (1 + H/h)`, `K = C(1 + log(1+R)) + log C − log c + 1`, using
`E = C h⁻¹ A_d(p) B_R(H)`, `A_d(p) ≤ p²/4` and `B_R(H) ≤ H + ½ log(1+R)`. -/

public section

open AnomalousScaling IntermittentField
open scoped ENNReal

namespace LagrangianIntermittency.PathWings

noncomputable section

/-- The two-sided bound of `ljwing_bounds` on `Y`, at order `p`. -/
@[expose] def ljwing_Bnd (c C p A E : ℝ) (Y : ℝ≥0∞) : Prop :=
  ENNReal.ofReal (c ^ p * Real.exp (A - E)) ≤ Y ∧
    Y ≤ ENNReal.ofReal ((C * p) ^ p * Real.exp (A + E))

theorem ljwing_Bnd_weaken {c₁ c C₁ C p A E₁ E₂ E x : ℝ} {Y : ℝ≥0∞} (hc : 0 < c) (hcc : c ≤ c₁)
    (hC₁ : 0 ≤ C₁) (hCC : C₁ ≤ C) (hx0 : 0 ≤ x) (hx : x ≤ p) (hp : 0 ≤ p) (hE₁ : E₁ ≤ E)
    (hE₂ : E₂ ≤ E) (hlow : ENNReal.ofReal (c₁ ^ p * Real.exp (A - E₁)) ≤ Y)
    (hup : Y ≤ ENNReal.ofReal ((C₁ * x) ^ p * Real.exp (A + E₂))) : ljwing_Bnd c C p A E Y := by
  refine ⟨le_trans (ENNReal.ofReal_le_ofReal ?_) hlow, hup.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have : 0 ≤ c₁ := hc.le.trans hcc
    gcongr
  · have : 0 ≤ C₁ * x := by positivity
    have : 0 ≤ C := hC₁.trans hCC
    gcongr

/-- `c^p e^{A−E} ≤ X ≤ (C p)^p e^{A+E}` gives `0 < κ X < ∞` and the bound on `|log(κ X) − A'|`. -/
theorem ljwing_abs_log_le {X : ℝ≥0∞} {κ c C p A A' E : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hC : 1 ≤ C) (hp : 1 ≤ p) (hB : ljwing_Bnd c C p A E X) :
    0 < ENNReal.ofReal κ * X ∧ ENNReal.ofReal κ * X < ⊤ ∧
      |Real.log (ENNReal.ofReal κ * X).toReal - A'| ≤
        |Real.log κ + A - A'| + E + p * -Real.log c + p * Real.log (C * p) := by
  obtain ⟨hl, hu⟩ := hB
  have hp0 : 0 < p := by linarith
  have hCp : 1 ≤ C * p := by nlinarith
  have hl0 : 0 < c ^ p * Real.exp (A - E) := by positivity
  have hXpos : 0 < X := lt_of_lt_of_le (ENNReal.ofReal_pos.2 hl0) hl
  have hXtop : X < ⊤ := lt_of_le_of_lt hu ENNReal.ofReal_lt_top
  have hXr : 0 < X.toReal := ENNReal.toReal_pos hXpos.ne' hXtop.ne
  have hlo : c ^ p * Real.exp (A - E) ≤ X.toReal := by
    have := ENNReal.toReal_mono hXtop.ne hl
    rwa [ENNReal.toReal_ofReal hl0.le] at this
  have hup : X.toReal ≤ (C * p) ^ p * Real.exp (A + E) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have h1 : Real.log (c ^ p * Real.exp (A - E)) ≤ Real.log X.toReal := Real.log_le_log hl0 hlo
  have h2 : Real.log X.toReal ≤ Real.log ((C * p) ^ p * Real.exp (A + E)) :=
    Real.log_le_log hXr hup
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_rpow hc, Real.log_exp] at h1
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_rpow (by linarith),
    Real.log_exp] at h2
  have hlc : Real.log c ≤ 0 := Real.log_nonpos hc.le hc1
  have hlC : 0 ≤ Real.log (C * p) := Real.log_nonneg hCp
  refine ⟨ENNReal.mul_pos (by simpa using hκ) hXpos.ne', ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    hXtop, ?_⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ.le, Real.log_mul hκ.ne' hXr.ne']
  have : Real.log κ + Real.log X.toReal - A' = (Real.log X.toReal - A) + (Real.log κ + A - A') := by
    ring
  rw [this]
  have hA : |Real.log X.toReal - A| ≤ E + p * -Real.log c + p * Real.log (C * p) := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hp0.le (neg_nonneg.2 hlc), mul_nonneg hp0.le hlC]
  linarith [abs_add_le (Real.log X.toReal - A) (Real.log κ + A - A')]

/-- `E + p(−log c) + p log(C p) ≤ K p² (1 + H/h)` for `E = C h⁻¹ A_d(p) B_R(H)`. -/
theorem ljwing_Ep_bound {c C p H h R : ℝ} (d : ℕ) (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C)
    (hp : 2 ≤ p) (hH : 0 ≤ H) (hh : 1 ≤ h) (hR : 0 ≤ R) :
    C / h * growthExponent d p * heightError R H + p * -Real.log c + p * Real.log (C * p) ≤
      (C * (1 + Real.log (1 + R)) + Real.log C - Real.log c + 1) * p ^ 2 * (1 + H / h) := by
  have hh0 : 0 < h := by linarith
  have hp0 : 0 < p := by linarith
  have hA := LagrangianIntermittency.PathMoments.ljmpar_growthExponent_le d hp
  have hA0 : 0 ≤ growthExponent d p := by
    unfold growthExponent; positivity
  have hB : heightError R H ≤ H + 1 / 2 * Real.log (1 + R) := min_le_right _ _
  have hLR : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
  have hlc : 0 ≤ -Real.log c := neg_nonneg.2 (Real.log_nonpos hc.le hc1)
  have hlC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hB0 : 0 ≤ heightError R H := by
    unfold heightError
    exact le_min (by positivity) (by positivity)
  have hE : C / h * growthExponent d p * heightError R H ≤
      C / h * (p ^ 2 / 4) * (H + 1 / 2 * Real.log (1 + R)) := by gcongr
  have hlogp : Real.log p ≤ p := (Real.log_le_sub_one_of_pos hp0).trans (by linarith)
  have hlogCp : Real.log (C * p) ≤ Real.log C + p := by
    rw [Real.log_mul (by linarith) hp0.ne']; linarith
  have h2 : p * Real.log (C * p) ≤ p * Real.log C + p ^ 2 := by nlinarith
  have h3 : p ≤ p ^ 2 / 2 := by nlinarith
  have h4 : C / h * (p ^ 2 / 4) * (H + 1 / 2 * Real.log (1 + R)) ≤
      C * p ^ 2 * (H / h) + C * Real.log (1 + R) * p ^ 2 := by
    have : C / h * (p ^ 2 / 4) * (H + 1 / 2 * Real.log (1 + R)) =
        C * p ^ 2 / 4 * (H / h) + C * p ^ 2 / 8 * (Real.log (1 + R) / h) := by field_simp; ring
    rw [this]
    have h5 : Real.log (1 + R) / h ≤ Real.log (1 + R) := div_le_self hLR hh
    have : 0 ≤ C * p ^ 2 := by positivity
    nlinarith [mul_nonneg this (div_nonneg hH hh0.le), mul_le_mul_of_nonneg_left h5 this]
  have h6 : 0 ≤ H / h := div_nonneg hH hh0.le
  have h7 : 0 ≤ p ^ 2 := sq_nonneg p
  nlinarith [mul_nonneg hlc (sub_nonneg.2 h3), mul_nonneg hlC (sub_nonneg.2 h3), mul_nonneg hlc h7,
    mul_nonneg hlC h7, mul_nonneg h7 h6, mul_nonneg (mul_nonneg hlc h7) h6,
    mul_nonneg (mul_nonneg hlC h7) h6, mul_nonneg (mul_nonneg hLR h7) h6, mul_nonneg hLR h7]

/-- `(e.sim.input)` for a moment `κ · X` with `X` as in `ljwing_Bnd` at order `p`: with
`E = C h⁻¹ A_d(p) B_R(H)` and `K = C(1 + log(1+R)) + log C − log c + 1`. -/
theorem ljwing_sim_core {Mom X : ℝ≥0∞} {κ c C p A' H h R : ℝ} (d : ℕ) (hκ : 0 < κ) (hc : 0 < c)
    (hc1 : c ≤ 1) (hC : 1 ≤ C) (hp : 2 ≤ p) (hH : 0 ≤ H) (hh : 1 ≤ h) (hR : 0 ≤ R)
    (hMom : Mom = ENNReal.ofReal κ * X)
    (hB : ljwing_Bnd c C p (growthExponent d p * H)
      (C / h * growthExponent d p * heightError R H) X) :
    0 < Mom ∧ Mom < ⊤ ∧ |Real.log Mom.toReal - A'| ≤
      |Real.log κ + growthExponent d p * H - A'| +
        (C * (1 + Real.log (1 + R)) + Real.log C - Real.log c + 1) * p ^ 2 * (1 + H / h) := by
  subst hMom
  obtain ⟨a, b, e⟩ := ljwing_abs_log_le hκ hc hc1 hC (by linarith) hB
  exact ⟨a, b, e.trans (by linarith [ljwing_Ep_bound d hc hc1 hC hp hH hh hR (h := h)])⟩

/-- `0 ≤ R` and `0 ≤ H` under `ϱ_{n+2} ≤ R`. -/
theorem ljwing_RH_nonneg {cstar γ ν R : ℝ} {n m : ℤ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hν : 0 ≤ ν) (hnm : n + 2 ≤ m)
    (hR : molecularRatio ν γ cstar (n + 2) ≤ R) : 0 ≤ R ∧ 0 ≤ height ν γ cstar m n := by
  obtain ⟨h0, h1, -⟩ := LagrangianIntermittency.PathMoments.ljmpar_height_consequences
    (h := 1) (Crow := 0) hcstar hγ hν hnm hR one_pos le_rfl (by norm_num [zero_mul, zero_le_one])
  exact ⟨h0, h1⟩

end

end LagrangianIntermittency.PathWings
