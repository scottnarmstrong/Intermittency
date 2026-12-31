module

public import LagrangianIntermittency.Frozen.Defs.cellGradientSum
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import LagrangianIntermittency.Ext.Floor.Main.Bounds
import LagrangianIntermittency.Ext.Floor.Main.Faces
import LagrangianIntermittency.Ext.Floor.Main.Rates
import LagrangianIntermittency.Floor.Face.Cell
import LagrangianIntermittency.Similarity.Ratios.Measurable
import LagrangianIntermittency.Similarity.Share.Average
import IntermittentField.Variance.Main.Large
import IntermittentField.Exponents.Dimension.Cells

/-! # Viscosity-uniform cell moments

The maximum principle and the strict flat-cell exceedance estimate give
the expectation bound of Proposition 3.16(b), `sections/06-floor.tex:215–219`. -/

public section

open MeasureTheory ProbabilityTheory Set Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

/-- The nonnegative integrand in the annealed exponent is an integrable cell average. -/
theorem floorMain_viscous_integrable (M : ABKModel d) (ξ : Vec d) (hξ : vecNorm ξ = 1)
    {p : ℝ} (hp : 0 < p) {m n : ℤ} (hnm : n + 2 ≤ m) :
    Integrable (cellGradientSum M p m n ξ) M.P.toMeasure := by
  have := neZero_of_model M
  unfold cellGradientSum
  refine Share.integrable_cellAvg (P := M.P.toMeasure) (finite_cellIndex d n (m - 2))
    (F := fun y ω ↦ ((3 : ℝ) ^ (-(m - n)) *
      vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ)) ^ p) fun y hy ↦ ?_
  have hmeas := liratio_aemeasurable_cubeMatrix_norm M m n (latticePt n y) ξ (crvar2_cell_subset_zero hnm hy).2
  refine Integrable.mono' (integrable_const ((d : ℝ) ^ p))
    (((hmeas.const_mul _).pow_const p).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  have hnonneg : 0 ≤ (3 : ℝ) ^ (-(m - n)) *
      vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ) :=
    mul_nonneg (by positivity) (vecNorm_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnonneg _)]
  exact Real.rpow_le_rpow hnonneg
    (by simpa only [hξ, mul_one] using liface_cellGradient_le M hnm hy ω ξ) hp.le

/-- The selected flatness scale bounds the probability of a strict exceedance of the
normalized cell gradient, uniformly over models and cells. -/
theorem floorMain_viscous_tail (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₂ c C : ℝ, 0 < γ₂ ∧ γ₂ ≤ 1 / 32 ∧ 0 < c ∧ 1 ≤ C ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₂ →
    ∀ p : ℝ,
      let Mγ : ℝ := (γ * (1 + |Real.log γ|) ^ 6)⁻¹
      let β := c * Mγ * Real.log (p / Mγ) ^ ((1 : ℝ) / ((d : ℝ) - 1))
      C * Mγ ≤ p →
      ∃ (Nstar : ℕ), 2 ≤ Nstar ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (ξ : Vec d), vecNorm ξ = 1 → ∀ m n : ℤ, (Nstar : ℤ) ≤ m - n →
      ∀ y ∈ cellIndex d n (m - 2),
        haveI := neZero_of_model M
        let t := β * ((m - n : ℤ) : ℝ) * Real.log 3
        M.P.toMeasure {ω | d * Real.exp (-(t / p)) <
          (3 : ℝ) ^ (-(m - n)) * vecNorm
            (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ)} ≤
          ENNReal.ofReal (2 * Real.exp (-t)) := by
  obtain ⟨Cgood, γLocal, γ₂, a₀, δ₀, b₀, cnb, D, cBad, a, ksep, rstar, Nstar, hCgood, ha₀,
    hγ₂, hγ₂L, hγL, hδ₀, hb₀, hb, hcnb, hcnb₁, hD, hcBad, ha, hksep, hgap, hrate,
    hosc, hrstar, hNstar, H⟩ := floorBounds d hd cstar hcstar
  obtain ⟨c, C, hc, hC, chooseScale⟩ := floorMain_choose_scale d hd rstar hD ha
  refine ⟨γ₂, c, C, hγ₂, hγ₂L.trans hγL, hc, hC, ?_⟩
  intro γ hγ hγle p Mγ β hp
  have hMγ : 0 < Mγ := by dsimp [Mγ]; positivity
  have hp₀ : 0 < p := (mul_pos (zero_lt_one.trans_le hC) hMγ).trans_le hp
  obtain ⟨r, hr, hrate₁, hrate₂⟩ := chooseScale Mγ hMγ p hp
  refine ⟨Nstar, by omega, ?_⟩
  intro M hM hrot ξ hξ m n hdepth y hy
  have := neZero_of_model M
  have hnm : n + 2 ≤ m := by omega
  let N := ((m - n : ℤ) : ℝ)
  let L : ℝ := (3 : ℝ) ^ r
  let ε := Real.exp (-(a * N * Real.exp (-(D * L ^ (d - 1)))))
  have hN : 0 ≤ N := Int.cast_nonneg (by omega)
  have hβ : β * Real.log 3 ≤ a * (Mγ * L) := hrate₁
  have hspeed : Mγ * L ≤ p * Real.exp (-(D * L ^ (d - 1))) := hrate₂
  have hprob : 2 * Real.exp (-(a * Mγ * L * N)) ≤ 2 * Real.exp (-(β * N * Real.log 3)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right hβ hN]
  have hε : ε ≤ Real.exp (-(β * N * Real.log 3 / p)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff, div_le_iff₀ hp₀]
    have h := hβ.trans (mul_le_mul_of_nonneg_left hspeed ha.le)
    nlinarith only [mul_le_mul_of_nonneg_right h hN]
  obtain ⟨_, hEP⟩ := ((H γ hγ (hγle.trans hγ₂L) M hM hrot).2.2 hγle).2 m n hdepth y hy r hr
  let T := ENNReal.ofReal (Real.sqrt d * (3 : ℝ) ^ m * ε)
  let Δ := fun ω : ℤ → ShellField d ↦
    ⨆ (η : Vec d) (_ : vecNorm η = 1) (x ∈ closure (cube (latticePt n y) n))
      (z ∈ closure (cube (latticePt n y) n)),
      ENNReal.ofReal (continuousSolution M m η ω x - continuousSolution M m η ω z)
  change M.P.toMeasure {ω | T < Δ ω} ≤ ENNReal.ofReal (2 * Real.exp (-(a * Mγ * L * N))) at hEP
  refine (measure_mono ?_).trans (hEP.trans (ENNReal.ofReal_le_ofReal hprob))
  intro ω hω
  by_contra! hΔ
  have hosc' (x : Vec d) (hx : x ∈ closure (cube (latticePt n y) n))
      (z : Vec d) (hz : z ∈ closure (cube (latticePt n y) n)) :
      continuousSolution M m ξ ω x - continuousSolution M m ξ ω z ≤
        Real.sqrt d * (3 : ℝ) ^ m * ε := by
    have hg : ENNReal.ofReal (continuousSolution M m ξ ω x - continuousSolution M m ξ ω z) ≤ Δ ω := by
      unfold Δ
      exact le_iSup_of_le ξ (le_iSup_of_le hξ (le_iSup_of_le x
        (le_iSup_of_le hx (le_iSup_of_le z (le_iSup_of_le hz le_rfl)))))
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hg.trans (le_of_not_gt hΔ))
  have hsmall := floorMain_cell_le_of_osc M hnm hy ξ ω
    (by positivity : 0 ≤ Real.sqrt d * (3 : ℝ) ^ m * ε) hosc'
  have heq : Real.sqrt d * (Real.sqrt d * (3 : ℝ) ^ m * ε) / (3 : ℝ) ^ m = d * ε := by
    calc
      _ = (Real.sqrt d * Real.sqrt d) * ε := by field_simp
      _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg d)]
  rw [heq] at hsmall
  exact (not_lt_of_ge (hsmall.trans (mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg d)))) hω

/-- Split the cell moment at the calibrated threshold. -/
theorem floorMain_moment_of_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : AEMeasurable g μ)
    (h₀ : ∀ ω, 0 ≤ g ω) {D p t : ℝ} (hD : 0 ≤ D) (hp : 0 < p)
    (hmax : ∀ᵐ ω ∂μ, g ω ≤ D)
    (htail : μ {ω | D * Real.exp (-(t / p)) < g ω} ≤ ENNReal.ofReal (2 * Real.exp (-t))) :
    ∫⁻ ω, ENNReal.ofReal (g ω ^ p) ∂μ ≤ ENNReal.ofReal (3 * D ^ p * Real.exp (-t)) := by
  let E := {ω | D * Real.exp (-(t / p)) < g ω}
  have hE : NullMeasurableSet E μ := nullMeasurableSet_lt aemeasurable_const hg
  let U := ENNReal.ofReal (D ^ p)
  let V := ENNReal.ofReal (Real.exp (-t))
  have hs : (D * Real.exp (-(t / p))) ^ p = D ^ p * Real.exp (-t) := by
    rw [Real.mul_rpow hD (Real.exp_nonneg _), ← Real.exp_mul]
    congr 2
    field_simp
  have hdom : ∀ᵐ ω ∂μ, ENNReal.ofReal (g ω ^ p) ≤ U * V + E.indicator (fun _ ↦ U) ω := by
    filter_upwards [hmax] with ω hω
    by_cases h : ω ∈ E
    · rw [indicator_of_mem h]
      exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (h₀ _) hω hp.le)).trans le_add_self
    · rw [indicator_of_notMem h, add_zero, ← ENNReal.ofReal_mul (Real.rpow_nonneg hD _)]
      refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (h₀ _) (le_of_not_gt h) hp.le).trans_eq hs)
  calc
    _ ≤ ∫⁻ ω, U * V + E.indicator (fun _ ↦ U) ω ∂μ := lintegral_mono_ae hdom
    _ = U * V + U * μ E := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_indicator_const₀ hE]
    _ ≤ U * V + U * ENNReal.ofReal (2 * Real.exp (-t)) :=
      add_le_add le_rfl (mul_le_mul' le_rfl htail)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hD _), ← ENNReal.ofReal_mul (Real.rpow_nonneg hD _),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end LagrangianIntermittency
