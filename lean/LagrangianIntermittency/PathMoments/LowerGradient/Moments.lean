module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.structureFn
public import LagrangianIntermittency.Frozen.Defs.heightError
public import LagrangianIntermittency.PathMoments.LowerGradient.Cells

import AnomalousScaling.Frozen.inner_smallest_scale
import IntermittentField.Crossover.Columns.Moments
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Frozen.log_structureFn_sub_height_le
import IntermittentField.Frozen.structureFn_eq_structureFunction
import IntermittentField.Genealogy.Split.Main.Scales

/-! # Moments of the cell gradients: rows and columns (`sections/09:79-85`)

`ljlowB_rows` is (e.mp.rows): `|log 𝒮_r(m;n;e') − A_d(r)H| ≤ J_r`, from *The intermittent field*,
Proposition 4.1(1),(2) and AZ, Proposition 3.8(c). `ljlowB_columns` is (e.mp.columns): the moment
`Φ_r` of `|𝔹_Q ξ|`, averaged over any law `π` of unit slopes (in particular `π = σ` and
`π = δ_{±e_a}`), lies between `d^{−r/2} e^{A_d(r)H − J_r}` and `d^{r/2} e^{A_d(r)H + J_r}`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace LagrangianIntermittency.PathMoments

variable {d : ℕ}

/-- (e.mp.rows), `sections/09:80-83`: `|log 𝒮_r(m;n;e') − A_d(r) H_m(n)| ≤ J_r`, where
`J_r = C_row r √γ + C_row h⁻¹ A_d(r) B_R(H_m(n))`. -/
theorem ljlowB_rows (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cr γrow Crow Hstar : ℝ, 0 < cr ∧ cr ≤ 1 ∧ 0 < γrow ∧ γrow ≤ 1 / 256 ∧ 1 ≤ Crow ∧
      1 ≤ Hstar ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γrow → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ r : ℝ, 2 ≤ r → r ≤ cr * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ (m : ℤ) (hm : n + 2 ≤ m),
      0 < structureFn M e' r m n hm ∧ structureFn M e' r m n hm < ⊤ ∧
      |Real.log (structureFn M e' r m n hm).toReal -
          growthExponent d r * height M.nu γ cstar m n| ≤
        Crow * r * Real.sqrt γ + Crow / blockLength κ γ * growthExponent d r *
          heightError R (height M.nu γ cstar m n) := by
  obtain ⟨c, γhat, C, Hstar, hc, hc1, hγhat, hγhat1, hC, hHstar, hcr⟩ :=
    log_structureFn_sub_height_le d hd cstar hcstar κ hκ
  obtain ⟨γ₀, CAZ, hγ₀, hγ₀1, hCAZ, haz⟩ := (inner_smallest_scale d hd cstar hcstar).2
  refine ⟨c, min γhat γ₀, C + CAZ, Hstar, hc, hc1, lt_min hγhat hγ₀, (min_le_left _ _).trans hγhat1,
    by linarith, hHstar, fun R hR γ hγ hγle hh M hM hRot n hn r hr hrle e' he' m hm ↦ ?_⟩
  have hγcr : γ ≤ γhat := hγle.trans (min_le_left _ _)
  have h1h : (1 : ℝ) ≤ blockLength κ γ :=
    (one_le_mul_of_one_le_of_one_le hHstar (le_add_of_nonneg_right hR)).trans hh
  have hrγ : r ≤ γ ^ (-(1 / 2 : ℝ)) := by
    have hmono : (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) ≤ γ ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hγ (le_mul_of_one_le_right hγ.le h1h) (by norm_num)
    refine hrle.trans (le_trans ?_ hmono)
    exact mul_le_of_le_one_left (Real.rpow_nonneg (mul_nonneg hγ.le (by linarith)) _) hc1
  have hm' := hcr R hR γ hγ hγcr hh M hM hRot n hn r hr hrle e' he' m hm
  have h2 := hcr R hR γ hγ hγcr hh M hM hRot n hn r hr hrle e' he' (n + 2) le_rfl
  have haz' := ((haz γ hγ (hγle.trans (min_le_right _ _)) M hM hRot).2 n e' e' he' he').2 r hr hrγ
  rw [← structureFn_eq_structureFunction d hd cstar hcstar γ
    ⟨hγ, hγcr.trans hγhat1⟩ M hM hRot n e' e' he' he' r hr (n + 2) le_rfl] at haz'
  obtain ⟨hpos, hlt, hdiff, -⟩ := hm'
  refine ⟨hpos, hlt, ?_⟩
  have hX : (structureFn M e' r m n hm).toReal ≠ 0 :=
    (ENNReal.toReal_pos hpos.ne' hlt.ne).ne'
  have hY : (structureFn M e' r (n + 2) n le_rfl).toReal ≠ 0 :=
    (ENNReal.toReal_pos h2.1.ne' h2.2.1.ne).ne'
  rw [Real.log_div hX hY] at hdiff
  have hsm := haz'.2.2
  have hH : 0 ≤ height M.nu γ cstar m n := gnsplit_height_nonneg hγ hcstar.1 (by omega)
  have hA : 0 ≤ growthExponent d r := by
    unfold growthExponent
    positivity
  have hB : 0 ≤ heightError R (height M.nu γ cstar m n) :=
    le_min (mul_nonneg (by linarith) hH)
      (add_nonneg hH (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))))
  have hr0 : 0 ≤ r * Real.sqrt γ := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have htail : C * growthExponent d r / blockLength κ γ *
        heightError R (height M.nu γ cstar m n) ≤
      (C + CAZ) / blockLength κ γ * growthExponent d r *
        heightError R (height M.nu γ cstar m n) := by
    rw [div_mul_eq_mul_div (C + CAZ)]
    gcongr
    linarith
  change _ ≤ C * r * Real.sqrt γ + C * growthExponent d r / blockLength κ γ *
    heightError R (height M.nu γ cstar m n) at hdiff
  rw [abs_le] at hdiff hsm ⊢
  constructor <;> linarith [hdiff.1, hdiff.2, hsm.1, hsm.2]

/-- (e.mp.columns), `sections/09:84-85`: for any law `π` of unit slopes, in particular the uniform
law `σ` and the point masses `δ_{±e_a}`, the moment `Φ_r = E_π ⨍_Q |𝔹_Q ξ|^r` satisfies
`d^{−r/2} e^{A_d(r)H − J_r} ≤ Φ_r ≤ d^{r/2} e^{A_d(r)H + J_r}`. -/
theorem ljlowB_columns (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cr γrow Crow Hstar : ℝ, 0 < cr ∧ cr ≤ 1 ∧ 0 < γrow ∧ γrow ≤ 1 / 256 ∧ 1 ≤ Crow ∧
      1 ≤ Hstar ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γrow → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ r : ℝ, 2 ≤ r → r ≤ cr * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ m : ℤ, n + 2 ≤ m →
    ∀ (π : Measure (Vec d)) [IsProbabilityMeasure π], (∀ᵐ ξ ∂π, Book.Ch02.vecNorm ξ = 1) →
      let AH := growthExponent d r * height M.nu γ cstar m n
      let J := Crow * r * Real.sqrt γ + Crow / blockLength κ γ * growthExponent d r *
        heightError R (height M.nu γ cstar m n)
      ENNReal.ofReal ((d : ℝ) ^ (-(r / 2)) * Real.exp (AH - J)) ≤
          ∫⁻ ξ, ljlowB_columnMoment M r m n Set.univ ξ ∂π ∧
        ∫⁻ ξ, ljlowB_columnMoment M r m n Set.univ ξ ∂π ≤
          ENNReal.ofReal ((d : ℝ) ^ (r / 2) * Real.exp (AH + J)) := by
  obtain ⟨cr, γrow, Crow, Hstar, hcr, hcr1, hγrow, hγrow1, hCrow, hHstar, hrows⟩ :=
    ljlowB_rows d hd cstar hcstar κ hκ
  refine ⟨cr, γrow, Crow, Hstar, hcr, hcr1, hγrow, hγrow1, hCrow, hHstar, ?_⟩
  intro R hR γ hγ hγle hh M hM hRot n hn r hr hrle m hm π _ hπ AH J
  have := neZero_of_model M
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have key : ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      ENNReal.ofReal ((d : ℝ) ^ (-(r / 2)) * Real.exp (AH - J)) ≤
          ljlowB_columnMoment M r m n Set.univ ξ ∧
        ljlowB_columnMoment M r m n Set.univ ξ ≤
          ENNReal.ofReal ((d : ℝ) ^ (r / 2) * Real.exp (AH + J)) := by
    intro ξ hξ
    obtain ⟨hpos, hlt, hlog⟩ := hrows R hR γ hγ hγle hh M hM hRot n hn r hr hrle ξ hξ m hm
    set Y := structureFn M ξ r m n hm with hY
    have hY0 : 0 < Y.toReal := ENNReal.toReal_pos hpos.ne' hlt.ne
    have hlog' : |Real.log Y.toReal - AH| ≤ J := hlog
    rw [abs_le] at hlog'
    have hYlo : ENNReal.ofReal (Real.exp (AH - J)) ≤ Y := by
      refine ENNReal.ofReal_le_of_le_toReal ?_
      rw [← Real.exp_log hY0, Real.exp_le_exp]
      linarith [hlog'.1]
    have hYhi : Y ≤ ENNReal.ofReal (Real.exp (AH + J)) := by
      rw [← ENNReal.ofReal_toReal hlt.ne]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.exp_log hY0, Real.exp_le_exp]
      linarith [hlog'.2]
    have hcol : ljlowB_columnMoment M r m n Set.univ ξ =
        ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦ Book.Ch02.vecNorm
          (matVecMul (cellMatrix M.nu_pos hm (z := 0) (z' := y) (by simp) ω) ξ) ^ r)
          ∂M.P.toMeasure := by
      refine lintegral_congr fun ω ↦ congrArg ENNReal.ofReal (congrArg (cellAvg _) ?_)
      funext y
      have hy : y.1 - 0 ∈ cellIndex d n (m - 2) := by simp
      have h0 : latticePt n (0 : Fin d → ℤ) = 0 := by
        funext i
        simp [latticePt]
      rw [Set.indicator_of_mem (Set.mem_univ _), ← cubeMatrix_eq_cellMatrix M.nu_pos hm hy ω, h0]
    have hb := columns_signedPerm_moment_bounds hd hcstar M hM hRot hm hr ξ hξ
    dsimp only at hb
    rw [← hcol, ← hY, neg_div] at hb
    obtain ⟨hZX, hXZ, hZY, hYZ⟩ := hb
    refine ⟨?_, ?_⟩
    · rw [ENNReal.ofReal_mul (Real.rpow_nonneg hd0.le _)]
      exact (mul_le_mul_right (hYlo.trans hYZ) _).trans hZX
    · have hinv : ENNReal.ofReal ((d : ℝ) ^ (r / 2)) * ENNReal.ofReal ((d : ℝ) ^ (-(r / 2))) = 1 := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hd0.le _), ← Real.rpow_add hd0, add_neg_cancel,
          Real.rpow_zero, ENNReal.ofReal_one]
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hd0.le _)]
      refine hXZ.trans ?_
      refine le_trans ?_ (mul_le_mul_right (hZY.trans hYhi) _)
      rw [← mul_assoc, hinv, one_mul]
  constructor
  · calc ENNReal.ofReal ((d : ℝ) ^ (-(r / 2)) * Real.exp (AH - J))
        = ∫⁻ _, ENNReal.ofReal ((d : ℝ) ^ (-(r / 2)) * Real.exp (AH - J)) ∂π := by simp
      _ ≤ _ := lintegral_mono_ae (hπ.mono fun ξ hξ ↦ (key ξ hξ).1)
  · calc ∫⁻ ξ, ljlowB_columnMoment M r m n Set.univ ξ ∂π
        ≤ ∫⁻ _, ENNReal.ofReal ((d : ℝ) ^ (r / 2) * Real.exp (AH + J)) ∂π :=
          lintegral_mono_ae (hπ.mono fun ξ hξ ↦ (key ξ hξ).2)
      _ = _ := by simp

end LagrangianIntermittency.PathMoments
