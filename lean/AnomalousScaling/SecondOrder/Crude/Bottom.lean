module

import AnomalousScaling.Ext.Second.Base
public import AnomalousScaling.Ext.Second.Defect
public import AnomalousScaling.Ext.Second.Range
public import AnomalousScaling.SecondOrder.Crude.Chain
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Frozen.inner_smallest_scale
import AnomalousScaling.Block.Defect3.CellDefect
import AnomalousScaling.SecondOrder.Window.Exponential
import AnomalousScaling.Common.SubGaussian.Lemma
import AnomalousScaling.Common.SubGaussian.Moments
import AnomalousScaling.Prelim.Pullback.Cells
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Fresh.Inner.Moments
import AnomalousScaling.Fresh.Fresh.Law
import AnomalousScaling.Proof.Recurrence.Sampling
import AnomalousScaling.Proof.Recurrence.Parameters
import AnomalousScaling.Proof.Recurrence.Matrix
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.Root.Near.Radius

/-!
# The first-order bound at the bottom of the chain

AZ Lemma l.so.crude(a) (`sections/11-second-order.tex:141-163`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

/-- Hölder's inequality with the exponents `4`, `4` and `2`. -/
theorem so_lintegral_holder_442 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B C : Ω → ℝ≥0∞} (hA : AEMeasurable A μ) (hB : AEMeasurable B μ) (hC : AEMeasurable C μ) :
    ∫⁻ ω, A ω * B ω * C ω ∂μ ≤ (∫⁻ ω, A ω ^ (4 : ℝ) ∂μ) ^ (1 / 4 : ℝ) *
      (∫⁻ ω, B ω ^ (4 : ℝ) ∂μ) ^ (1 / 4 : ℝ) * (∫⁻ ω, C ω ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_prod_norm_pow_le (μ := μ) (Finset.univ : Finset (Fin 3))
    (f := ![fun ω ↦ A ω ^ (4 : ℝ), fun ω ↦ B ω ^ (4 : ℝ), fun ω ↦ C ω ^ (2 : ℝ)])
    (fun i _ ↦ by
      fin_cases i
      exacts [hA.pow_const _, hB.pow_const _, hC.pow_const _])
    (p := ![1 / 4, 1 / 4, 1 / 2]) (by simp [Fin.sum_univ_three]; norm_num)
    (fun i _ ↦ by fin_cases i <;> norm_num)
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
  simpa only [← ENNReal.rpow_mul, show (4 : ℝ) * (1 / 4) = 1 by norm_num,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] using h

/-- At the lowest scale the window of a cell is centred at the cell. -/
theorem soCentre_bottom {d : ℕ} (n : ℤ) (y : Fin d → ℤ) : soCentre n (n + 2) y = y :=
  soCentre_eq le_rfl (fun i ↦ by rw [show (n + 2 - 2 - n).toNat = 0 by omega, pow_zero]
                                 exact one_dvd _)
    (by rw [sub_self]; exact Proof.recurrence_zero_mem_cellIndex d n _)

/-- The first fresh matrix of the chain, as the fresh matrix of the enclosing window averaged over
the cell. -/
theorem soFresh_bottom_eq {d : ℕ} (M : ABKModel d) {n : ℤ} {g : ℕ} (hl : n + 2 ≤ n + 2 + (g : ℤ))
    (y : Fin d → ℤ) (hgeo : MeasurableSet (cube (latticePt n y) n) ∧
      cube (latticePt n y) n ⊆ cube (latticePt n (soCentre n (n + 2 + g) y)) (n + 2 + g) ∧
      0 < volume (cube (latticePt n y) n)) (ω : ℤ → ShellField d) :
    soFresh M le_rfl hl y ω = freshMatrix M (latticePt n (soCentre n (n + 2 + g) y))
      (n + 2 + (g : ℤ)) g (cube (latticePt n y) n) hgeo ω := by
  have key : ∀ (y₁ : Fin d → ℤ) (k : ℤ) (g₁ : ℕ) (_ : y₁ = y) (_ : k = n) (_ : g₁ = g) h₁,
      freshMatrix M (latticePt n (soCentre n (n + 2 + g) y)) (n + 2 + g) g₁
          (cube (latticePt n y₁) k) h₁ ω =
        freshMatrix M (latticePt n (soCentre n (n + 2 + g) y)) (n + 2 + g) g
          (cube (latticePt n y) n) hgeo ω := by
    rintro y₁ k g₁ rfl rfl rfl h₁
    rfl
  exact key _ _ _ (soCentre_bottom n y) (by omega) (by omega) _

/-- `|Aᵗ e'| ≤ |A|` for a unit vector `e'`. -/
private theorem so_vecNorm_transpose_le {d : ℕ} {e' : Vec d} (he' : vecNorm e' = 1) (A : Mat d) :
    vecNorm (matVecMul (matTranspose A) e') ≤ matrixOperatorNorm A := by
  refine (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm _ _).trans_eq ?_
  rw [Proof.matrixOperatorNorm_matTranspose, he', mul_one]

/-- The pointwise bound for the three factors at the bottom of the chain. -/
private theorem so_bottom_pointwise {d : ℕ} {e' : Vec d} (he' : vecNorm e' = 1) {p q : ℝ}
    (hq : 0 ≤ q) (hqp : q ≤ p) (Qc D T : Mat d) :
    ENNReal.ofReal (Real.exp (2 * p * matrixOperatorNorm T) *
        vecNorm (matVecMul (matTranspose Qc) e') ^ (p - q) *
        vecNorm (matVecMul (matTranspose D) e') ^ q) ≤
      ENNReal.ofReal (Real.exp (2 * p * matrixOperatorNorm T)) *
        ENNReal.ofReal (Real.exp (p * matrixOperatorNorm (Qc - 1))) *
        ENNReal.ofReal (matrixOperatorNorm D) ^ q := by
  have heta : vecNorm (matVecMul (matTranspose Qc) e') ≤
      Real.exp (matrixOperatorNorm (Qc - 1)) := by
    have hsplit : matVecMul (matTranspose Qc) e' =
        e' + matVecMul (matTranspose (Qc - 1)) e' := by
      rw [show matTranspose (Qc - 1) = matTranspose Qc - 1 from
        (Matrix.transpose_sub _ _).trans (congrArg _ Matrix.transpose_one)]
      exact ((congrArg (e' + ·) ((Matrix.sub_mulVec _ _ e').trans
        (congrArg _ (Matrix.one_mulVec e')))).trans (add_sub_cancel _ _)).symm
    have htri : vecNorm (e' + matVecMul (matTranspose (Qc - 1)) e') ≤
        vecNorm e' + vecNorm (matVecMul (matTranspose (Qc - 1)) e') :=
      norm_add_le (WithLp.toLp 2 e') (WithLp.toLp 2 _)
    rw [hsplit]
    refine htri.trans ((add_le_add he'.le (so_vecNorm_transpose_le he' _)).trans ?_)
    rw [add_comm]
    exact Real.add_one_le_exp _
  have hpow : vecNorm (matVecMul (matTranspose Qc) e') ^ (p - q) ≤
      Real.exp (p * matrixOperatorNorm (Qc - 1)) := by
    refine (Real.rpow_le_rpow (vecNorm_nonneg _) heta (by linarith only [hqp])).trans ?_
    rw [← Real.exp_mul, mul_comm]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith only [hq])
      (matrixOperatorNorm_nonneg _))
  rw [ENNReal.ofReal_rpow_of_nonneg (matrixOperatorNorm_nonneg _) hq,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul (mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _))
    (Real.rpow_le_rpow (vecNorm_nonneg _) (so_vecNorm_transpose_le he' _) hq)
    (Real.rpow_nonneg (vecNorm_nonneg _) _) (by positivity))

/-- The exponential moment of the inner matrix of a cube of scale `L₀` centred in `3^n ℤ^d`, from
Proposition p.inner(a) at the origin. -/
private theorem so_inner_exp {d : ℕ} [NeZero d] (M : ABKModel d) (hrot : IsRotationInvariant M)
    {γ p CI : ℝ} (hγ : 0 < γ) (hCI : 0 ≤ CI) (hpγ : p ^ 2 * γ ≤ 1) (n : ℤ)
    (hI : ∀ s : ℝ, 1 ≤ s → eLpNorm (fun ω ↦ matrixOperatorNorm
      (innerMatrix M.nu_pos (n + 2) 0 ω - 1)) (ENNReal.ofReal s) M.P.toMeasure ≤
      ENNReal.ofReal (CI * Real.sqrt (s * γ))) (y : Fin d → ℤ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (4 * p * matrixOperatorNorm
        (innerMatrix M.nu_pos (n + 2) (latticePt n y) ω - 1))) ∂M.P.toMeasure ≤
      ENNReal.ofReal (2 * Real.exp (128 * CI ^ 2)) := by
  set X := fun ω ↦ matrixOperatorNorm (innerMatrix M.nu_pos (n + 2) (0 : Vec d) ω - 1) with hX
  have hnorm : Continuous fun A : Fin d → Fin d → ℝ ↦ matrixOperatorNorm (A : Mat d) :=
    ShellField.continuous_matrixOperatorNorm
  have hXm : Measurable X := (hnorm.comp (continuous_id.sub (continuous_const
    (y := fun i j ↦ (1 : Mat d) i j)))).measurable.comp
      (Fresh.measurable_innerMatrix M.nu_pos _ _)
  have hpsi : SubGaussian.psi2Norm X M.P.toMeasure ≤ ENNReal.ofReal (4 * (CI * Real.sqrt γ)) := by
    refine (SubGaussian.psi2Norm_le_iSup_moments hXm.aestronglyMeasurable).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    refine mul_le_mul' le_rfl (iSup₂_le fun s hs ↦ ?_)
    have hs0 : 0 < s := by linarith only [hs]
    have h := hI s hs
    rw [eLpNorm_eq_eLpNorm' (by simpa using hs0) ENNReal.ofReal_ne_top
      hXm.aestronglyMeasurable, ENNReal.toReal_ofReal hs0.le] at h
    refine (mul_le_mul' le_rfl h).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [Real.sqrt_mul hs0.le, Real.rpow_neg hs0.le, ← Real.sqrt_eq_rpow]
    field_simp
  have hexp := SubGaussian.lintegral_exp_mul_norm_le (by positivity) hpsi (4 * p)
  have htr : ∀ ω, innerMatrix M.nu_pos (n + 2) (latticePt n y) ω =
      innerMatrix M.nu_pos (n + 2) 0 (envPull 1 (latticePt n y) ω) := by
    intro ω
    have h0 : (0 : Fin d → ℤ) - 0 ∈ cellIndex d n (n + 2 - 2) := by
      rw [sub_zero]
      exact Proof.recurrence_zero_mem_cellIndex d n _
    have hy1 : y + 0 - y ∈ cellIndex d n (n + 2 - 2) := by
      rw [add_zero, sub_self]
      exact Proof.recurrence_zero_mem_cellIndex d n _
    have ht := cellMatrix_translate M.nu_pos le_rfl y h0 hy1 ω
    have key : ∀ (u : Fin d → ℤ) (_ : u = y) (h₁ : u - y ∈ cellIndex d n (n + 2 - 2)),
        cellMatrix M.nu_pos le_rfl h₁ ω = innerMatrix M.nu_pos (n + 2) (latticePt n y) ω := by
      rintro u rfl h₁
      exact AnomalousScaling.Block.blk_cellMatrix_child M.nu_pos n u le_rfl h₁ ω
    rw [key _ (add_zero y) hy1, AnomalousScaling.Block.blk_cellMatrix_child M.nu_pos n 0 le_rfl h0,
      show latticePt n (0 : Fin d → ℤ) = 0 from funext fun i ↦ by simp [latticePt]] at ht
    exact ht
  have hmp : MeasurePreserving (envPull (d := d) 1 (latticePt n y)) M.P.toMeasure
      M.P.toMeasure := ⟨measurable_envPull _ _, map_envPull M hrot (one_mem _) _⟩
  simp_rw [htr]
  refine (hmp.lintegral_comp (f := fun ω ↦ ENNReal.ofReal (Real.exp (4 * p * X ω)))
    (by fun_prop)).le.trans ?_
  have hXn : ∀ ω, ‖X ω‖ = X ω := fun ω ↦ Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)
  simp only [hXn] at hexp
  refine hexp.trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
  rw [show (4 * p) ^ 2 * (4 * (CI * Real.sqrt γ)) ^ 2 / 2 =
    128 * CI ^ 2 * (p ^ 2 * Real.sqrt γ ^ 2) by ring, Real.sq_sqrt hγ.le]
  exact mul_le_of_le_one_right (by positivity) hpγ

/-- The three factors give the right side of Lemma l.so.crude(a): the lower bound
`S_p(L₀) ≥ e^{-C}` absorbs the constants, as `q ≥ 1`. -/
private theorem so_bottom_close {CE A CI CD γ q : ℝ} {S : ℝ≥0∞} (hCE : 1 ≤ CE) (hA : 1 ≤ A)
    (hCI : 0 ≤ CI) (hCD : 1 ≤ CD) (hq : 1 ≤ q) (hStop : S ≠ ⊤)
    (hS : 1 ≤ Real.exp CI * S.toReal) :
    ENNReal.ofReal CE * ENNReal.ofReal A *
        ENNReal.ofReal ((CD * Real.sqrt (2 * q * γ)) ^ q) ≤
      ENNReal.ofReal ((CE * A * Real.exp CI * (2 * CD) * Real.sqrt (q * γ)) ^ q) * S := by
  have hq0 : 0 ≤ q := by linarith only [hq]
  have hK1 : 1 ≤ CE * A * Real.exp CI := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hCE hA) (Real.one_le_exp hCI)
  have hCE0 : 0 ≤ CE := zero_le_one.trans hCE
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hCD0 : 0 ≤ CD := zero_le_one.trans hCD
  rw [← ENNReal.ofReal_toReal hStop, ← ENNReal.ofReal_mul hCE0,
    ← ENNReal.ofReal_mul (mul_nonneg hCE0 hA0), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set s := Real.sqrt (q * γ) with hs
  have hs2 : CD * Real.sqrt (2 * q * γ) ≤ 2 * CD * s := by
    have h2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨zero_le_two, by norm_num⟩
    rw [mul_assoc 2 q, Real.sqrt_mul zero_le_two, ← hs, mul_comm 2 CD, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)) hCD0
  set K := CE * A * Real.exp CI with hK
  have hKq : K ≤ K ^ q :=
    (Real.rpow_one K).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hK1 hq)
  calc CE * A * (CD * Real.sqrt (2 * q * γ)) ^ q
      ≤ CE * A * (2 * CD * s) ^ q * (Real.exp CI * S.toReal) := by
        refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hS)
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hs2 hq0)
          (by positivity)
    _ = K * (2 * CD * s) ^ q * S.toReal := by rw [hK]; ring
    _ ≤ K ^ q * (2 * CD * s) ^ q * S.toReal := by gcongr
    _ = (K * (2 * CD) * s) ^ q * S.toReal := by
        rw [← Real.mul_rpow (by positivity) (by positivity), mul_assoc K]

/-- Hölder's inequality for the three factors at the bottom of the chain, from the exponential
moments of `T` and `Q_c - I` and the moment of the defect `Q - Q_c(I + T)`. -/
private theorem so_bottom_holder {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {e' : Vec d} (he' : vecNorm e' = 1) {p q CE A B : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p)
    (hCE : 1 ≤ CE) (hA : 1 ≤ A) (hB : 0 ≤ B) {Q Qc T : Ω → Mat d}
    (hQm : AEMeasurable (fun ω i j ↦ Q ω i j) μ)
    (hQcm : AEMeasurable (fun ω i j ↦ Qc ω i j) μ)
    (hTm : AEMeasurable (fun ω i j ↦ T ω i j) μ)
    (hTexp : ∫⁻ ω, ENNReal.ofReal (Real.exp (8 * p * matrixOperatorNorm (T ω))) ∂μ ≤
      ENNReal.ofReal CE)
    (hQexp : ∫⁻ ω, ENNReal.ofReal (Real.exp (4 * p * matrixOperatorNorm (Qc ω - 1))) ∂μ ≤
      ENNReal.ofReal A)
    (hD : eLpNorm (fun ω ↦ matrixOperatorNorm (Q ω - Qc ω * (1 + T ω)))
      (ENNReal.ofReal (2 * q)) μ ≤ ENNReal.ofReal B) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * p * matrixOperatorNorm (T ω)) *
        vecNorm (matVecMul (matTranspose (Qc ω)) e') ^ (p - q) *
        vecNorm (matVecMul (matTranspose (Q ω - Qc ω * (1 + T ω))) e') ^ q) ∂μ ≤
      ENNReal.ofReal CE * ENNReal.ofReal A * ENNReal.ofReal (B ^ q) := by
  have hq0 : 0 < q := by linarith only [hq]
  have h2q : 0 < 2 * q := by linarith only [hq0]
  have hof : Continuous fun A : Fin d → Fin d → ℝ ↦ (Matrix.of A : Mat d) := continuous_id
  have hnorm := ShellField.continuous_matrixOperatorNorm (d := d)
  have hnT : AEMeasurable (fun ω ↦ matrixOperatorNorm (T ω)) μ :=
    (hnorm.comp hof).measurable.comp_aemeasurable hTm
  have hnQc : AEMeasurable (fun ω ↦ matrixOperatorNorm (Qc ω - 1)) μ :=
    (hnorm.comp (hof.sub continuous_const)).measurable.comp_aemeasurable hQcm
  have hentry : ∀ {F : Ω → Mat d}, AEMeasurable (fun ω i j ↦ F ω i j) μ → ∀ i j,
      AEMeasurable (fun ω ↦ F ω i j) μ := fun h i j ↦
    (measurable_pi_apply j).comp_aemeasurable ((measurable_pi_apply i).comp_aemeasurable h)
  have hprod : AEMeasurable (fun ω i j ↦ (Q ω - Qc ω * (1 + T ω)) i j) μ := by
    refine aemeasurable_pi_iff.2 fun i ↦ aemeasurable_pi_iff.2 fun j ↦ ?_
    change AEMeasurable (fun ω ↦ Q ω i j - ∑ k, Qc ω i k * ((1 : Mat d) k j + T ω k j)) μ
    exact (hentry hQm i j).sub (Finset.aemeasurable_fun_sum _ fun k _ ↦
      (hentry hQcm i k).mul ((hentry hTm k j).const_add _))
  have hDm : AEMeasurable (fun ω ↦ matrixOperatorNorm (Q ω - Qc ω * (1 + T ω))) μ :=
    (hnorm.comp hof).measurable.comp_aemeasurable hprod
  have hDmom : ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (Q ω - Qc ω * (1 + T ω))) ^ (2 * q) ∂μ ≤
      ENNReal.ofReal B ^ (2 * q) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top
      hDm.aestronglyMeasurable, ENNReal.toReal_ofReal h2q.le] at hD
    have h := ENNReal.rpow_le_rpow hD h2q.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel h2q.ne', ENNReal.rpow_one] at h
    refine (lintegral_congr fun ω ↦ ?_).le.trans h
    rw [Real.enorm_of_nonneg (matrixOperatorNorm_nonneg _)]
  have hfour : ∀ a x : ℝ, ENNReal.ofReal (Real.exp (a * x)) ^ (4 : ℝ) =
      ENNReal.ofReal (Real.exp (4 * a * x)) := fun a x ↦ by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by norm_num), ← Real.exp_mul]
    congr 2
    ring
  have hroot : ∀ (X : ℝ≥0∞) (K : ℝ), 1 ≤ K → X ≤ ENNReal.ofReal K →
      X ^ (1 / 4 : ℝ) ≤ ENNReal.ofReal K := fun X K hK hX ↦
    (ENNReal.rpow_le_rpow hX (by norm_num)).trans ((ENNReal.rpow_le_rpow_of_exponent_le
      (ENNReal.one_le_ofReal.2 hK) (by norm_num)).trans_eq (ENNReal.rpow_one _))
  refine (lintegral_mono fun ω ↦ so_bottom_pointwise he' hq0.le hqp _ _ _).trans
    ((so_lintegral_holder_442 ((hnT.const_mul _).exp.ennreal_ofReal)
      ((hnQc.const_mul _).exp.ennreal_ofReal) (hDm.ennreal_ofReal.pow_const _)).trans ?_)
  refine mul_le_mul' (mul_le_mul' (hroot _ CE hCE ?_) (hroot _ A hA ?_)) ?_
  · simp only [hfour, show 4 * (2 * p) = 8 * p by ring]
    exact hTexp
  · simp only [hfour]
    exact hQexp
  · simp only [← ENNReal.rpow_mul, mul_comm q 2]
    refine (ENNReal.rpow_le_rpow hDmom (by norm_num)).trans_eq ?_
    rw [← ENNReal.rpow_mul, show 2 * q * (1 / 2) = q by ring,
      ENNReal.ofReal_rpow_of_nonneg hB hq0.le]

/-- **AZ Lemma l.so.crude(a)** (`11:144`): at the bottom of the chain, for every cell `y` and
every `q ∈ [1, p]`, `E[e^{2p|T_1|} |η_{0,y}|^{p-q} |r_{1,y}|^q] ≤ (C √(qγ))^q S_p(L_0)`. -/
theorem so_crude_bottom_of_order (a : ℝ) (ha : 1 ≤ a) (hCD : Interfaces.CellDefectFrom a) (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ Second.orderRange a κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ L L' : ℤ, L = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1) →
    L' = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1 - j) →
    ∀ hl : n + 2 ≤ soScale n L' L (J * blockLength κ M.gamma) 1,
    ∀ (y : Fin d → ℤ), ∀ q ∈ Set.Icc (1 : ℝ) p,
      ∫⁻ ω, ENNReal.ofReal
          (Real.exp (2 * p * matrixOperatorNorm (soFresh M le_rfl hl y ω)) *
            vecNorm (soEta M (le_refl (n + 2)) e' y ω) ^ (p - q) *
            vecNorm (soRem M le_rfl hl e' y ω) ^ q) ∂M.P.toMeasure ≤
        ENNReal.ofReal ((C * Real.sqrt (q * γ)) ^ q) * structureFunction M n e e' p (n + 2) := by
  obtain ⟨JE, hE⟩ := window_exponential_moments_of_one_le d hd cstar hcstar κ hκ
  refine ⟨max JE 1, fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  obtain ⟨CE, cE, hCE, hcE, hE⟩ := hE J j J₀ ((le_max_left _ _).trans hJ) hj hJ₀ 0
  obtain ⟨CD, cD, hCD, hcD, hcD1, hD⟩ :=
    hCD d hd cstar hcstar κ hκ J₀
  obtain ⟨γI, CI, hγI, hγI256, hCI, hI⟩ := (inner_smallest_scale d hd cstar hcstar).2
  obtain ⟨γB, hγB, CB, hCB, hB⟩ := Second.structureFunction_base_log_of_one_le d hd hcstar
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 * Real.exp (128 * CI ^ 2) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    have := Real.one_le_exp (show 0 ≤ 128 * CI ^ 2 by positivity)
    linarith only [this, hA]
  have hK1 : 1 ≤ CE * A * Real.exp CB := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hCE hA1) (Real.one_le_exp hCB)
  obtain ⟨CD', hCD'⟩ : ∃ CD' : ℝ, CD' = max CD 1 := ⟨_, rfl⟩
  have hCD1 : 1 ≤ CD' := hCD' ▸ le_max_right _ _
  refine ⟨CE * A * Real.exp CB * (2 * CD'), min cE cD,
    one_le_mul_of_one_le_of_one_le hK1 (by linarith only [hCD1]),
    ⟨lt_min hcE.1 hcD, (min_le_left _ _).trans hcE.2⟩, fun c hc ↦ ?_⟩
  obtain ⟨gE, hgE, hE⟩ := hE c ⟨hc.1, hc.2.trans (min_le_left _ _)⟩
  obtain ⟨gD, hgD, hgD256, hD⟩ := hD c hc.1 (hc.2.trans (min_le_right _ _))
  refine ⟨min gE (min gD (min γI γB)), ⟨lt_min hgE.1 (lt_min hgD (lt_min hγI hγB.1)),
    (min_le_left _ _).trans hgE.2⟩, ?_⟩
  intro γ p hr M hM hrot n e e' he he' r b hb hH L L' hL hL'
  generalize hlg : soScale n L' L (J * blockLength κ M.gamma) 1 = l
  intro hl y q hq
  have hγ : 0 < γ := hr.1
  have hγm := hr.2.1
  simp only [le_min_iff] at hγm
  have hp : 1 ≤ p := ha.trans hr.2.2.1
  have hrE : (γ, p) ∈ pressureRange κ c gE := ⟨hr.1, hγm.1, hp, hr.2.2.2⟩
  have hrD : (γ, p) ∈ Second.orderRange a κ c gD := ⟨hr.1, hγm.2.1, hr.2.2⟩
  have hp0 : 0 < p := by linarith only [hp]
  have hq1 : 1 ≤ q := hq.1
  have hq0 : 0 < q := by linarith only [hq1]
  obtain ⟨-, -, -, hpγ, hpsγ, -⟩ := Second.pressure_blockLength_range hκ.1 hc.1
    (hc.2.trans ((min_le_left _ _).trans hcE.2)) hgE.2 hrE
  have hMγ : M.gamma = γ := hM.1
  have hrr := r.2
  have hh0 : 0 < blockLength κ M.gamma := by omega
  have hJ1 : 1 ≤ J := (le_max_right _ _).trans hJ
  obtain ⟨w, hw⟩ : ∃ w : ℤ, w = J * blockLength κ M.gamma := ⟨_, rfl⟩
  rw [← hw] at hlg
  have hw0 : 0 < w := hw ▸ mul_pos (by omega : (0 : ℤ) < J) hh0
  have hscale : ∀ a a' : ℤ, a ≤ a' → residueScale n (blockLength κ M.gamma) r a ≤
      residueScale n (blockLength κ M.gamma) r a' := fun a a' h ↦ by
    have := mul_le_mul_of_nonneg_right h hh0.le
    unfold residueScale
    omega
  have hL'0 : n + 2 + w ≤ L' := by
    have := mul_le_mul_of_nonneg_right (show (J : ℤ) ≤ (b : ℤ) - 1 - j by omega) hh0.le
    rw [hL', residueScale, hw]
    omega
  have hwL : w ≤ L' - (n + 2) := by omega
  have hl1 := soScale_one (L := L) hw0 hwL
  rw [hlg] at hl1
  -- the two bounds on the fresh and inner matrices
  obtain ⟨g, hg⟩ : ∃ g : ℕ, l = n + 2 + g := ⟨(l - (n + 2)).toNat, by omega⟩
  have hg1 : 1 ≤ g := by omega
  have hgJ : (g : ℤ) ≤ J₀ * blockLength κ γ := by
    have := mul_le_mul_of_nonneg_right (show 2 * (J : ℤ) ≤ J₀ by omega) hh0.le
    rw [mul_assoc, ← hw] at this
    rw [← hMγ]
    omega
  subst hg
  have hzm := sub_soCentre_mem hl y
  have hgeo := (AnomalousScaling.Block.blk_cell_geometry (by omega : n + 3 ≤ n + 2 + (g : ℤ)) hzm).2
  have hTs := soFresh_bottom_eq M hl y hgeo
  have heta0 : ∀ ω, soEta M (le_refl (n + 2)) e' y ω =
      matVecMul (matTranspose (innerMatrix M.nu_pos (n + 2) (latticePt n y) ω)) e' := by
    intro ω
    have key : ∀ (y₁ : Fin d → ℤ) (_ : y₁ = y) (h₁ : y - y₁ ∈ cellIndex d n (n + 2 - 2)),
        cellMatrix M.nu_pos le_rfl h₁ ω = innerMatrix M.nu_pos (n + 2) (latticePt n y) ω := by
      rintro y₁ rfl h₁
      exact AnomalousScaling.Block.blk_cellMatrix_child M.nu_pos n y₁ le_rfl h₁ ω
    exact congrArg (fun A ↦ matVecMul (matTranspose A) e') (key _ (soCentre_bottom n y) _)
  have hrem : ∀ ω, soRem M le_rfl hl e' y ω = matVecMul (matTranspose
      (cellMatrix M.nu_pos hl hzm ω - innerMatrix M.nu_pos (n + 2) (latticePt n y) ω *
        (1 + soFresh M le_rfl hl y ω))) e' := by
    intro ω
    rw [soRem, heta0]
    exact so_transpose_defect _ _ _ _
  have hTm : AEMeasurable (fun ω i j ↦ soFresh M le_rfl hl y ω i j) M.P.toMeasure := by
    simp only [hTs]
    exact Proof.recurrence_aemeasurable_sigmaIoc (E := Fin d → Fin d → ℝ)
      (Fresh.freshMatrix_measurable_and_map_neg M _ _ g _ hgeo).1
  have hQm : Measurable fun ω i j ↦ cellMatrix M.nu_pos hl hzm ω i j :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ measurable_cellMatrix M.nu_pos hl hzm i j
  have hQcm : Measurable fun ω i j ↦ innerMatrix M.nu_pos (n + 2) (latticePt n y) ω i j :=
    Fresh.measurable_innerMatrix M.nu_pos _ _
  -- the exponential moment of the fresh matrix
  have hTexp : ∫⁻ ω, ENNReal.ofReal (Real.exp (8 * p * matrixOperatorNorm
      (soFresh M le_rfl hl y ω))) ∂M.P.toMeasure ≤ ENNReal.ofReal CE := by
    have hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ residueScale n (blockLength κ M.gamma) r b :=
      ⟨by omega, by rw [hL, hL']; exact hscale _ _ (by omega),
        by rw [hL]; exact hscale _ _ (by omega)⟩
    let i : pairIndex d n L' L (residueScale n (blockLength κ M.gamma) r b) :=
      ⟨(0, 0), ⟨fun _ ↦ dvd_zero _, Proof.recurrence_zero_mem_cellIndex d n _⟩, by
        rw [sub_self]
        exact ⟨fun _ ↦ dvd_zero _, Proof.recurrence_zero_mem_cellIndex d n _⟩⟩
    simp only [hTs]
    refine le_trans (le_add_left le_rfl) (hE γ p hrE M hM hrot n e e' he he' r b (by omega) hH
      _ L L' rfl hL hL' hs i _ _ g hg1 hgJ _ hgeo (8 * p) ⟨by positivity, ?_⟩)
    rw [Nat.cast_zero]
    linarith only [hp0]
  -- the exponential moment of the inner matrix
  have hIM := hI γ hγ hγm.2.2.1 M hM hrot
  have hQexp := so_inner_exp M hrot hγ (by linarith only [hCI]) hpγ n (hIM.1.2 (n + 2)).2 y
  rw [← hA] at hQexp
  -- the moment of the defect
  have hDmom : eLpNorm (fun ω ↦ matrixOperatorNorm (cellMatrix M.nu_pos hl hzm ω -
      innerMatrix M.nu_pos (n + 2) (latticePt n y) ω * (1 + soFresh M le_rfl hl y ω)))
      (ENNReal.ofReal (2 * q)) M.P.toMeasure ≤
        ENNReal.ofReal (CD' * Real.sqrt (2 * q * γ)) := by
    simp only [hTs]
    refine (hD γ p hrD M hM hrot n g hg1 hgJ _ y hzm (2 * q) (by linarith only [hq1])
      (by linarith only [hq.2, hp0])).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hCD' ▸ le_max_left _ _) (Real.sqrt_nonneg _)))
  have hbound := so_bottom_holder he' hq1 hq.2 hCE hA1 (by positivity) hQm.aemeasurable
    hQcm.aemeasurable hTm hTexp hQexp hDmom
  -- the lower bound for the structure function
  have hpγ' : p ≤ γ ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow, ← one_div, le_div_iff₀ (Real.sqrt_pos.2 hγ)]
    exact hpsγ
  obtain ⟨hS0, hStop, hlog⟩ := hB γ hγ hγm.2.2.2 M hM hrot n e e' he he' p hp hpγ'
  have hSlow : 1 ≤ Real.exp CB * (structureFunction M n e e' p (n + 2)).toReal := by
    have hpos : 0 < (structureFunction M n e e' p (n + 2)).toReal :=
      ENNReal.toReal_pos hS0.ne' hStop.ne
    have h1 : -CB ≤ Real.log (structureFunction M n e e' p (n + 2)).toReal := by
      have h2 : CB * p * Real.sqrt γ ≤ CB := by
        rw [mul_assoc]
        exact mul_le_of_le_one_right hCB hpsγ
      linarith only [hlog, h2]
    have h3 := Real.exp_le_exp.2 h1
    rw [Real.exp_log hpos, Real.exp_neg] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg CB)
    rwa [mul_inv_cancel₀ (Real.exp_ne_zero _)] at h4
  simp only [heta0, hrem]
  exact hbound.trans (so_bottom_close hCE hA1 hCB hCD1 hq1 hStop.ne hSlow)

/-- **AZ Lemma l.so.crude(a)** (`11:144`): at the bottom of the chain, for every cell `y` and
every `q ∈ [1, p]`, `E[e^{2p|T_1|} |η_{0,y}|^{p-q} |r_{1,y}|^q] ≤ (C √(qγ))^q S_p(L_0)`. -/
theorem so_crude_bottom (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ L L' : ℤ, L = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1) →
    L' = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1 - j) →
    ∀ hl : n + 2 ≤ soScale n L' L (J * blockLength κ M.gamma) 1,
    ∀ (y : Fin d → ℤ), ∀ q ∈ Set.Icc (1 : ℝ) p,
      ∫⁻ ω, ENNReal.ofReal
          (Real.exp (2 * p * matrixOperatorNorm (soFresh M le_rfl hl y ω)) *
            vecNorm (soEta M (le_refl (n + 2)) e' y ω) ^ (p - q) *
            vecNorm (soRem M le_rfl hl e' y ω) ^ q) ∂M.P.toMeasure ≤
        ENNReal.ofReal ((C * Real.sqrt (q * γ)) ^ q) * structureFunction M n e e' p (n + 2) := by
  exact so_crude_bottom_of_order 2 (by norm_num) Interfaces.CellDefectFrom_two d hd cstar κ hcstar hκ


end AnomalousScaling.SecondOrder
