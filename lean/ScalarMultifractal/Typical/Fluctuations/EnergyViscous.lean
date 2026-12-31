module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.structureFn
public import ScalarMultifractal.Typical.Height.Trace
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Equipartition.ColumnMean
import IntermittentField.Equipartition.Comparison
import IntermittentField.Frozen.abs_log_sigmaBar_div_sub_height_le
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Split.Main.Scales
import IntermittentField.Variance.Main.Cells
import IntermittentField.Variance.Main.Middle
import ScalarMultifractal.Frozen.moments_order_one
import ScalarMultifractal.Typical.Fluctuations.EnergyMoments
import ScalarMultifractal.Typical.Fluctuations.Startup
import ScalarMultifractal.Typical.Height.Gradient
import ScalarMultifractal.Typical.Height.Mean

/-! # Energy and gradient of the cells at positive viscosity (Lemma 10.10, Steps 1 and 2)

Source: `sections/10b-heights.tex:112-117`. The mean absolute difference between the energy density
of the cells and `e^{-H}` times the squared mean gradient, at positive viscosity. The positive part
of the difference is controlled cell by cell, the difference of the means by the second moment at
the order two. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Typical.Fluctuations

variable {d : ℕ}

/-- The average of the cellwise inequality. -/
private theorem average_le {I : Set (Fin d → ℤ)} (hI : I.Finite) (hne : I.Nonempty) {a y e : I → ℝ}
    {r g b δ : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hy : ∀ i, 0 ≤ y i) (he : ∀ i, 0 ≤ e i) (hr : 0 < r) (hg : 0 < g)
    (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hδ : |b * r - 1| ≤ δ) (h : ∀ i, a i ≤ (1 + Real.sqrt 2 * e i + 2 * e i ^ 2) * (r * y i)) :
    cellAvg I (fun i ↦ |y i - b * a i|) + b * cellAvg I a ≤
      (1 + 2 * δ) * |cellAvg I y - 1| + ((1 + 2 * δ) + (3 * g * cellAvg I (fun i ↦ a i ^ 2) +
        2 * cellAvg I fun i ↦ (e i ^ 2 + e i ^ 4) / g)) := by
  have := hI.fintype
  have hc : (0 : ℝ) < Fintype.card I := by
    have : Nonempty I := hne.to_subtype
    exact_mod_cast Fintype.card_pos
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hδ
  have h1 : cellAvg I (fun i ↦ |y i - b * a i|) + b * cellAvg I a ≤ (1 + 2 * δ) * cellAvg I y +
      (3 * g * cellAvg I (fun i ↦ a i ^ 2) + 2 * cellAvg I fun i ↦ (e i ^ 2 + e i ^ 4) / g) := by
    simp only [crvar2_cellAvg_eq]
    have h2 : ∑ i, |y i - b * a i| ≤ ∑ i, ((1 + 2 * δ) * y i - b * a i + 3 * g * a i ^ 2 + 2 *
      ((e i ^ 2 + e i ^ 4) / g)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h3 := abs_energy_sub_le (ha i) (hy i) (he i) hr hg hb hb1 (h i)
      have h4 := mul_le_mul_of_nonneg_right hδ (hy i)
      linarith
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
    have h5 := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hc).le
    linarith
  have h6 := mul_le_mul_of_nonneg_left (le_abs_self (cellAvg I y - 1))
    (show 0 ≤ 1 + 2 * δ by positivity)
  linarith

/-- The expectation of the average of the cellwise inequality. -/
private theorem lintegral_average_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {I : Set (Fin d → ℤ)} (hI : I.Finite) (hne : I.Nonempty) {a y e : I → Ω → ℝ}
    {r g b δ A K ρ s : ℝ}
    (ma : ∀ i, AEMeasurable (a i) P) (me : ∀ i, Measurable (e i)) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s)
    (ha : ∀ i ω, 0 ≤ a i ω) (hy : ∀ i ω, 0 ≤ y i ω) (he : ∀ i ω, 0 ≤ e i ω) (hr : 0 < r)
    (hg : 0 < g) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hδ : |b * r - 1| ≤ δ) (h : ∀ i ω, a i ω ≤ (1 + Real.sqrt 2 * e i ω + 2 * e i ω ^ 2) *
      (r * y i ω))
    (h1 : ∫⁻ ω, ENNReal.ofReal (cellAvg I fun i ↦ a i ω ^ 2) ∂P ≤ ENNReal.ofReal A)
    (h2 : ∀ i, ∫⁻ ω, ENNReal.ofReal ((e i ω ^ 2 + e i ω ^ 4) / g) ∂P ≤ ENNReal.ofReal K)
    (h3 : ∫⁻ ω, ENNReal.ofReal |cellAvg I (fun i ↦ y i ω) - 1| ∂P ≤ ENNReal.ofReal ρ)
    (h4 : ENNReal.ofReal s ≤ ∫⁻ ω, ENNReal.ofReal (cellAvg I fun i ↦ a i ω) ∂P) :
    ∫⁻ ω, ENNReal.ofReal (cellAvg I fun i ↦ |y i ω - b * a i ω|) ∂P ≤
      ENNReal.ofReal ((1 + 2 * δ) * ρ + ((1 + 2 * δ) + (3 * g * A + 2 * K)) - b * s) := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hδ
  have c0 {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ cellAvg I f := by
    have := hI.fintype
    rw [crvar2_cellAvg_eq]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hf i)
  have m1 : AEMeasurable (fun ω ↦ cellAvg I fun i ↦ a i ω) P := gndesc_aemeasurable_cellAvg hI ma
  have m2 : AEMeasurable (fun ω ↦ cellAvg I fun i ↦ a i ω ^ 2) P :=
    gndesc_aemeasurable_cellAvg hI fun i ↦ (ma i).pow_const 2
  have me' (i : I) : Measurable fun ω ↦ (e i ω ^ 2 + e i ω ^ 4) / g :=
    (((me i).pow_const 2).add ((me i).pow_const 4)).div_const g
  have he' (i : I) (ω : Ω) : 0 ≤ (e i ω ^ 2 + e i ω ^ 4) / g := by have := he i ω; positivity
  have m3 : AEMeasurable (fun ω ↦ cellAvg I fun i ↦ (e i ω ^ 2 + e i ω ^ 4) / g) P :=
    gndesc_aemeasurable_cellAvg hI fun i ↦ (me' i).aemeasurable
  have h2' := crvar2_lintegral_avg_le (μ := P) hI hne (fun i ↦ (me' i).aemeasurable) he' h2
  have key : ∫⁻ ω, ENNReal.ofReal (cellAvg I fun i ↦ |y i ω - b * a i ω|) ∂P +
    ENNReal.ofReal (b * s) ≤
      ENNReal.ofReal ((1 + 2 * δ) * ρ + ((1 + 2 * δ) + (3 * g * A + 2 * K))) := by
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal (cellAvg I fun i ↦ |y i ω - b * a i ω|) ∂P +
          ∫⁻ ω, ENNReal.ofReal (b * cellAvg I fun i ↦ a i ω) ∂P := by
          refine add_le_add le_rfl ?_
          simp only [ENNReal.ofReal_mul hb]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul' le_rfl h4
      _ = ∫⁻ ω, ENNReal.ofReal ((cellAvg I fun i ↦ |y i ω - b * a i ω|) + b * cellAvg I fun i ↦
        a i ω) ∂P := by
          rw [← lintegral_add_right' _ (m1.const_mul b).ennreal_ofReal]
          exact lintegral_congr fun ω ↦
            (ENNReal.ofReal_add (c0 fun i ↦ abs_nonneg _) (mul_nonneg hb (c0 fun i ↦ ha i ω))).symm
      _ ≤ ∫⁻ ω, (ENNReal.ofReal (1 + 2 * δ) * ENNReal.ofReal |cellAvg I (fun i ↦ y i ω) - 1| +
        (ENNReal.ofReal (1 + 2 * δ) +
            (ENNReal.ofReal (3 * g) * ENNReal.ofReal (cellAvg I fun i ↦ a i ω ^ 2) +
              ENNReal.ofReal 2 * ENNReal.ofReal (cellAvg I fun i ↦ (e i ω ^ 2 + e i ω ^ 4) / g))))
                ∂P := by
          refine lintegral_mono fun ω ↦ ?_
          dsimp only
          have p1 : 0 ≤ cellAvg I fun i ↦ a i ω ^ 2 := c0 fun i ↦ sq_nonneg _
          have p2 : 0 ≤ cellAvg I fun i ↦ (e i ω ^ 2 + e i ω ^ 4) / g := c0 fun i ↦ he' i ω
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity)
              (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (average_le hI hne (fun i ↦ ha i ω) (fun i ↦
            hy i ω) (fun i ↦ he i ω) hr hg hb hb1 hδ fun i ↦ h i ω)
      _ = ENNReal.ofReal (1 + 2 * δ) * ∫⁻ ω, ENNReal.ofReal |cellAvg I (fun i ↦ y i ω) - 1| ∂P +
        (ENNReal.ofReal (1 + 2 * δ) +
            (ENNReal.ofReal (3 * g) * ∫⁻ ω, ENNReal.ofReal (cellAvg I fun i ↦ a i ω ^ 2) ∂P +
              ENNReal.ofReal 2 * ∫⁻ ω, ENNReal.ofReal (cellAvg I fun i ↦
                (e i ω ^ 2 + e i ω ^ 4) / g) ∂P)) := by
          have q2 := m2.ennreal_ofReal.const_mul (ENNReal.ofReal (3 * g))
          have q3 := m3.ennreal_ofReal.const_mul (ENNReal.ofReal 2)
          have q4 : AEMeasurable (fun ω ↦ ENNReal.ofReal (1 + 2 * δ) + (ENNReal.ofReal (3 * g) *
              ENNReal.ofReal (cellAvg I fun i ↦ a i ω ^ 2) + ENNReal.ofReal 2 *
                ENNReal.ofReal (cellAvg I fun i ↦ (e i ω ^ 2 + e i ω ^ 4) / g))) P :=
                  aemeasurable_const.add (q2.add q3)
          rw [lintegral_add_right' _ q4, lintegral_add_left' aemeasurable_const,
            lintegral_add_left' q2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (1 + 2 * δ) * ENNReal.ofReal ρ + (ENNReal.ofReal (1 + 2 * δ) +
            (ENNReal.ofReal (3 * g) * ENNReal.ofReal A + ENNReal.ofReal 2 * ENNReal.ofReal K)) :=
          add_le_add (mul_le_mul' le_rfl h3)
            (add_le_add le_rfl (add_le_add (mul_le_mul' le_rfl h1) (mul_le_mul' le_rfl h2')))
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity)
              (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [ENNReal.ofReal_sub _ (by positivity)]
  exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top key

/-- The second moment is at least `e^H (1 - C (√γ + H / h))`. -/
private theorem exists_second_moment_ge (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n m : ℤ, ∀ hnm : n + 2 ≤ m, molecularRatio M.nu γ cstar (n + 2) ≤ 1 → ∀ ξ : Vec d,
        vecNorm ξ = 1 →
        let H := height M.nu γ cstar m n
        ENNReal.ofReal (Real.exp (H - C * (Real.sqrt γ + H / blockLength κ γ))) ≤
          structureFn M ξ 2 m n hnm := by
  obtain ⟨c, C, Hs, γ₁, hc, hC, hHs, hγ₁, -, H1, -⟩ := moments_order_one d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, -, H2⟩ := Height.exists_threshold hκ.1 (max 1 (Hs * (1 + 1))) 2 hc
  refine ⟨4 * C, min γ₁ γ₂, by positivity, by positivity, fun γ hγ hle M hM hrot n m hnm hρ ξ hξ ↦
    ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨hh, -, hord⟩ := H2 γ hγ hle.2
  set h : ℝ := (blockLength κ γ : ℝ)
  have hh1 : 1 ≤ h := (le_max_left _ _).trans hh
  intro H
  have hH0 : 0 ≤ H := gnsplit_height_nonneg hγ hcstar.1 (by omega)
  obtain ⟨hval, hx, hlog⟩ := (H1 γ hγ hle.1 M hM hrot 2 (by norm_num) hord ξ hξ).1 1 zero_le_one
    ((le_max_right _ _).trans hh) n hρ
  obtain ⟨-, hS0, hSt⟩ := hval m hnm
  obtain ⟨-, hx0, hxt⟩ := hval (n + 2) le_rfl
  have hlog := hlog m hnm
  have hS := ENNReal.toReal_pos hS0.ne' hSt.ne
  rw [Real.log_div hS.ne' (ENNReal.toReal_pos hx0.ne' hxt.ne).ne'] at hlog
  have hA2 : growthExponent d 2 = 1 := by unfold growthExponent; field_simp; ring
  rw [hA2] at hlog
  have h2 : C * 1 / h * min ((1 + 1) * H) (H + Real.log (1 + 1) / 2) ≤ 2 * C * (H / h) := by
    calc _ ≤ C * 1 / h * ((1 + 1) * H) := mul_le_mul_of_nonneg_left (min_le_left _ _)
           (by positivity)
      _ = _ := by ring
  have h3 : 0 ≤ C * (H / h) := by positivity
  rw [← ENNReal.ofReal_toReal hSt.ne]
  refine ENNReal.ofReal_le_ofReal ((Real.le_log_iff_exp_le hS).1 ?_)
  rw [abs_le] at hlog hx
  change _ ≤ 2 * C * (H / h) at h2
  linarith [hlog.1, hx.1]

/-- **Lemma 10.10 at positive viscosity.** -/
theorem exists_viscous_energy (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ 1 →
        ∀ ξ : {ξ : Vec d // vecNorm ξ = 1},
        haveI := neZero_of_model M
        let H := height M.nu γ cstar m n
        ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          |Height.cellDensity (some ξ) (energyTensor M m (cube (latticePt n y) n) ω) -
            Real.exp (-H) * vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω)
              ξ.1) ^ 2|) ∂M.P.toMeasure ≤
          ENNReal.ofReal (C * Real.exp (C * H) * (γ ^ (1 / 8 : ℝ) + H / blockLength κ γ)) := by
  obtain ⟨C₁, γ₁, hC₁, hγ₁, H1⟩ := Height.exists_viscous_mean d hd cstar hcstar
  obtain ⟨γ₂, C₂, hγ₂, H2⟩ := abs_log_sigmaBar_div_sub_height_le d hd cstar hcstar
  obtain ⟨C₃, γ₃, hC₃, hγ₃, H3⟩ := exists_second_moment_ge d hd cstar hcstar κ hκ
  obtain ⟨C₄, γ₄, hC₄, hγ₄, H4⟩ := exists_column_fourth d hd cstar hcstar κ hκ
  obtain ⟨C₅, γ₅, hC₅, hγ₅, H5⟩ := exists_cubeError_moments d hd cstar hcstar κ hκ
  obtain ⟨γ₆, hγ₆, hγ₆', H6⟩ := Height.exists_threshold hκ.1 1 1 one_pos
  set D : ℝ := 3 * |C₂| + 4 with hD
  set D' : ℝ := D * Real.exp D with hD'
  have hD0 : 0 < D := by positivity
  have hD0' : 0 < D' := by positivity
  refine ⟨6 + ((1 + 2 * D') * (2 * C₁) + 2 * D' + 3 * C₄ + 2 * C₅ + C₃),
    min γ₁ (min γ₂ (min γ₃ (min γ₄ (min γ₅ γ₆)))), by positivity,
    by positivity, fun γ hγ hle M hM hrot n m hnm hρ ξ ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hle
  have := neZero_of_model M
  intro H
  set h : ℝ := (blockLength κ γ : ℝ)
  have hh1 : 1 ≤ h := (H6 γ hγ l6).1
  have hH0 : 0 ≤ H := gnsplit_height_nonneg hγ hcstar.1 (by omega)
  obtain ⟨r1, r2, r3, r4⟩ := rate_le hγ (by linarith)
  set q : ℝ := γ ^ (1 / 8 : ℝ)
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := Real.rpow_le_one hγ.le (by linarith) (by norm_num)
  have hg : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  set r : ℝ := sigmaBar M m / sigmaBar M n
  have hr : 0 < r := div_pos (Annealed.sigmaBar M m).2 (Annealed.sigmaBar M n).2
  have hδ : |Real.exp (-H) * r - 1| ≤ D' * q := by
    have h1 := H2 γ hγ l2 M hM hrot n m hnm
    have h2 : |Real.log r - H| ≤ D * q := by
      have a1 : C₂ * Real.sqrt γ * |Real.log γ| ≤ |C₂| * (3 * q) := by
        rw [mul_assoc]
        exact mul_le_mul (le_abs_self _) r3 (by positivity) (abs_nonneg _)
      have a2 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
      have a3 : 2 * γ * Real.log 3 ≤ 4 * q := by
        have := mul_le_mul_of_nonneg_left a2 (show 0 ≤ 2 * γ by positivity); linarith
      refine h1.trans ?_
      rw [hD]; linarith
    have h3 : Real.exp (-H) * r = Real.exp (Real.log r - H) := by
      rw [sub_eq_neg_add, Real.exp_add, Real.exp_log hr]
    rw [h3]
    have h4 : D * q ≤ D := mul_le_of_le_one_right hD0.le hq1
    calc _ ≤ |Real.log r - H| * Real.exp |Real.log r - H| := abs_exp_sub_one_le_mul _
      _ ≤ D * q * Real.exp D := mul_le_mul h2 (Real.exp_le_exp.2 (h2.trans h4))
        (Real.exp_pos _).le (by positivity)
      _ = _ := by rw [hD']; ring
  have hQ (y : cellIndex d n (m - 2)) : cube (latticePt n y.1) n ⊆ cube 0 m := by
    have h := cell_subset_cube (d := d) hnm (z := 0) (z' := y.1)
      (by simpa only [sub_zero] using y.2)
    change cube (latticePt n y.1) n ⊆ cube (latticePt n 0) m at h
    simpa only [TwoLevel.latticePt_zero] using h
  have hne : (cellIndex d n (m - 2)).Nonempty := ⟨0, Proof.recurrence_zero_mem_cellIndex d _ _⟩
  have m1 (y : cellIndex d n (m - 2)) :
      AEMeasurable (fun ω ↦
        vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ.1) ^ 2)
        M.P.toMeasure :=
    (measurable_sq_column ξ.1).comp_aemeasurable (aemeasurable_cell M hnm y)
  have m2 (y : cellIndex d n (m - 2)) := H5 γ hγ l5 M hM hrot m (latticePt n y) n (by omega)
  set t : ℝ := C₃ * (Real.sqrt γ + H / h) with ht
  have key := lintegral_average_le (P := M.P.toMeasure) (finite_cellIndex d n (m - 2)) hne
    (a := fun y ω ↦ vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ.1) ^
      2)
    (y := fun y ω ↦ Height.cellDensity (some ξ) (energyTensor M m (cube (latticePt n y) n) ω))
    (e := fun y ω ↦ cubeError M m (latticePt n y) n (1 / 32) ω) (r := r) (g := Real.sqrt γ)
    (b := Real.exp (-H)) (δ := D' * q)
    (A := C₄ * Real.exp (6 * H)) (K := C₅ * Real.sqrt γ)
    (ρ := C₁ * γ ^ (1 / 4 : ℝ) * |Real.log γ| ^ (1 / 2 : ℝ)) (s := Real.exp (H - t))
    m1 (fun y ↦ (m2 y).1) (by positivity) (by positivity) (by positivity) (by positivity)
      (fun _ _ ↦ sq_nonneg _)
    (fun y ω ↦ (Height.measurable_nonneg_energyTensor M hnm y ξ.1).2 ω)
    (fun y ω ↦ (m2 y).2.1 ω) hr hg (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 (by linarith)) hδ (fun y ω ↦
      equi_cubeMatrix_sq_le hd M m n (latticePt n y) (hQ y) ω ξ.1)
    (H4 γ hγ l4 M hM hrot n m hnm hρ ξ.1 ξ.2) (fun y ↦ (m2 y).2.2)
    (H1 γ hγ l1 M hM hrot (some ξ) n m hnm)
    ((H3 γ hγ l3 M hM hrot n m hnm hρ ξ.1 ξ.2).trans_eq (equi_forward_second_moment hd hcstar M hM
      hrot hnm ξ.1 ξ.2).symm)
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  clear key m1 m2 hQ hδ H1 H2 H3 H4 H5 H6
  have hη : 0 ≤ H / h := by positivity
  set η := H / h
  have k1 : C₁ * γ ^ (1 / 4 : ℝ) * |Real.log γ| ^ (1 / 2 : ℝ) ≤ 2 * C₁ * q := by
    have := mul_le_mul_of_nonneg_left r4 hC₁.le
    linarith
  have k2 : 1 - t ≤ Real.exp (-H) * Real.exp (H - t) := by
    rw [← Real.exp_add, show -H + (H - t) = -t by ring]
    linarith [Real.add_one_le_exp (-t)]
  have k3 : t ≤ C₃ * (q + η) := mul_le_mul_of_nonneg_left (by linarith) hC₃.le
  have hE1 : 1 ≤ Real.exp (6 * H) := Real.one_le_exp (by positivity)
  set K : ℝ := (1 + 2 * D') * (2 * C₁) + 2 * D' + 3 * C₄ + 2 * C₅ + C₃ with hK
  have hK0 : 0 < K := by positivity
  have k4 : (1 + 2 * (D' * q)) * (C₁ * γ ^ (1 / 4 : ℝ) * |Real.log γ| ^ (1 / 2 : ℝ)) ≤
    (1 + 2 * D') * (2 * C₁) * q := by
    have : D' * q ≤ D' := mul_le_of_le_one_right hD0'.le hq1
    calc _ ≤ (1 + 2 * D') * (2 * C₁ * q) := mul_le_mul (by linarith) k1 (by positivity)
           (by positivity)
      _ = _ := by ring
  have k5 : 3 * Real.sqrt γ * (C₄ * Real.exp (6 * H)) ≤ 3 * C₄ * q * Real.exp (6 * H) := by
    have := mul_le_mul_of_nonneg_right r2 (show 0 ≤ 3 * C₄ * Real.exp (6 * H) by positivity)
    linarith
  have k6 : C₅ * Real.sqrt γ ≤ C₅ * q := mul_le_mul_of_nonneg_left r2 hC₅.le
  have k7 : ((1 + 2 * D') * (2 * C₁) + 2 * D' + 2 * C₅ + C₃) * (q + η) ≤
      ((1 + 2 * D') * (2 * C₁) + 2 * D' + 2 * C₅ + C₃) * (q + η) * Real.exp (6 * H) :=
    le_mul_of_one_le_right (by positivity) hE1
  have k8 : K * Real.exp (6 * H) * (q + η) ≤ (6 + K) * Real.exp ((6 + K) * H) * (q + η) := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (by
      positivity) (by positivity)) (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) hH0
  have k9 : 0 ≤ 3 * C₄ * η * Real.exp (6 * H) := by positivity
  have k10 : 0 ≤ ((1 + 2 * D') * (2 * C₁) + 2 * D' + 2 * C₅) * η := by positivity
  refine le_trans ?_ k8
  have k11 : K * Real.exp (6 * H) * (q + η) = ((1 + 2 * D') * (2 * C₁) + 2 * D' + 2 * C₅ + C₃) *
    (q + η) * Real.exp (6 * H) +
      3 * C₄ * q * Real.exp (6 * H) + 3 * C₄ * η * Real.exp (6 * H) := by rw [hK]; ring
  rw [k11]
  linarith only [k2, k3, k4, k5, k6, k7, k9, k10]

end ScalarMultifractal.Typical.Fluctuations
