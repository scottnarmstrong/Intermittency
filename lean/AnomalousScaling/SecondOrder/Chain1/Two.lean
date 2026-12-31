module

public import AnomalousScaling.SecondOrder.Chain1.Defect
public import AnomalousScaling.Frozen.Defs.pairCellAvg
public import AnomalousScaling.Root.Defs.Expansion
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import AnomalousScaling.Proof.Recurrence.Matrix
import AnomalousScaling.Proof.Recurrence.Sampling
import AnomalousScaling.Proof.Recurrence.BlockMeasurable
import AnomalousScaling.Proof.Recurrence.MajorantS
import AnomalousScaling.SecondOrder.Chain1.Weight
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.Fresh.Fresh.Law
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Two terms of the mixed moment

The convexity estimate (e.so.two), AZ `sections/11-second-order.tex:194-197`. The finite cell
average is written as the average of the individual nonnegative integrals.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

variable {d : ℕ}

private theorem so_norm_transpose_mul_le (A : Mat d) (v : Vec d) :
    vecNorm (matVecMul (matTranspose A) v) ≤ matrixOperatorNorm A * vecNorm v := by
  simpa only [AnomalousScaling.Proof.matrixOperatorNorm_matTranspose] using
    vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (matTranspose A) v

private theorem so_top_upsilon_aemeasurable [NeZero d] (M : ABKModel d) {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (top s : ℕ) :
    AEMeasurable (soUpsilon M hs i top s) M.P.toMeasure := by
  change AEMeasurable (fun ω ↦ soUpsilon M hs i top s ω) M.P.toMeasure
  by_cases hh : s < top
  · simp only [soUpsilon, ite_eq_left hh]
    exact aemeasurable_const
  let : MeasurableSpace.CountablyGenerated (Mat d) :=
    inferInstanceAs (MeasurableSpace.CountablyGenerated (Fin d → Fin d → ℝ))
  have hD := subcube_subset_cube (x := 0) (by omega : L - 2 ≤ L) hs.2.2
    (by simpa only [sub_zero] using i.2.1)
  have hT : AEMeasurable (blockFresh M hs i) M.P.toMeasure :=
    AnomalousScaling.Proof.recurrence_aemeasurable_sigmaIoc
      (Fresh.freshMatrix_measurable_and_map_neg M _ _ _ _ hD).1
  have hD' := subcube_subset_cube (by omega : L' - 2 ≤ L') hs.2.1 i.2.2
  have hT' := AnomalousScaling.Proof.recurrence_aemeasurable_sigmaIoc
    (Fresh.freshMatrix_measurable_and_map_neg M _ L (L - L').toNat _ hD').1
  have hP : AEMeasurable (laggedFactor M hs i) M.P.toMeasure :=
    AnomalousScaling.Proof.recurrence_aemeasurable_matMul (hT'.const_add 1) (hT.const_add 1)
  have hP' : AEMeasurable (fun ω ↦ laggedFactor M hs i ω - 1) M.P.toMeasure :=
    AnomalousScaling.Proof.recurrence_aemeasurable_matSub hP aemeasurable_const
  simp only [soUpsilon, ite_eq_right hh]
  exact Real.measurable_exp.comp_aemeasurable
    ((ShellField.continuous_matrixOperatorNorm.measurable.comp_aemeasurable hP').const_mul 2 |>.add
      (ShellField.continuous_matrixOperatorNorm.measurable.comp_aemeasurable hT))

private theorem so_two_integrand [NeZero d] {p q : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p)
    (v u r : Vec d) (T S : Mat d) {X : ℝ} (hX : 0 ≤ X) :
    let a := matVecMul (matTranspose (1 + T)) v + u
    let D := r - matVecMul (matTranspose S) v
    X ^ p * vecNorm a ^ (p - q) * vecNorm r ^ q ≤
      (2 : ℝ) ^ (q - 1) *
        (X ^ p * vecNorm a ^ (p - q) * vecNorm D ^ q +
          X ^ p * Real.exp ((p - q) * matrixOperatorNorm T) *
            (vecNorm v + vecNorm u) ^ (p - q) * vecNorm v ^ q * matrixOperatorNorm S ^ q) := by
  intro a D
  have hpq := sub_nonneg.2 hqp
  have hq₀ := zero_le_one.trans hq
  have hXpow := Real.rpow_nonneg hX p
  have ha : vecNorm a ≤ Real.exp (matrixOperatorNorm T) * (vecNorm v + vecNorm u) := by
    have hT := AnomalousScaling.Proof.matrixOperatorNorm_le_exp_sub_one (1 + T)
    rw [add_sub_cancel_left] at hT
    have hTv : vecNorm (matVecMul (matTranspose (1 + T)) v) ≤
        Real.exp (matrixOperatorNorm T) * vecNorm v :=
      (so_norm_transpose_mul_le (1 + T) v).trans
        (mul_le_mul_of_nonneg_right hT (vecNorm_nonneg v))
    have hu : vecNorm u ≤ Real.exp (matrixOperatorNorm T) * vecNorm u :=
      le_mul_of_one_le_left (vecNorm_nonneg u) (Real.one_le_exp (matrixOperatorNorm_nonneg T))
    change vecNorm (matVecMul (matTranspose (1 + T)) v + u) ≤ _
    rw [mul_add]
    exact (AnomalousScaling.TwoLevel.chain_vecNorm_add_le _ _).trans (add_le_add hTv hu)
  let V := matVecMul (matTranspose S) v
  have hr : vecNorm r ≤ vecNorm D + vecNorm V := by
    have h := AnomalousScaling.TwoLevel.chain_vecNorm_add_le D V
    rw [show D + V = r from sub_add_cancel _ _] at h
    exact h
  have hrq : vecNorm r ^ q ≤ (2 : ℝ) ^ (q - 1) * (vecNorm D ^ q + vecNorm V ^ q) := by
    refine (Real.rpow_le_rpow (vecNorm_nonneg r) hr hq₀).trans ?_
    have h := (convexOn_rpow hq).2
      (show (2 * vecNorm D : ℝ) ∈ Set.Ici 0 from mul_nonneg two_pos.le (vecNorm_nonneg _))
      (show (2 * vecNorm V : ℝ) ∈ Set.Ici 0 from mul_nonneg two_pos.le (vecNorm_nonneg _))
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul] at h
    rw [show (1 / 2 : ℝ) * (2 * vecNorm D) + 1 / 2 * (2 * vecNorm V) =
      vecNorm D + vecNorm V by ring,
      Real.mul_rpow two_pos.le (vecNorm_nonneg D), Real.mul_rpow two_pos.le (vecNorm_nonneg V)] at h
    refine h.trans_eq ?_
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    ring
  have h₂ : X ^ p * vecNorm a ^ (p - q) * vecNorm V ^ q ≤
      X ^ p * Real.exp ((p - q) * matrixOperatorNorm T) *
        (vecNorm v + vecNorm u) ^ (p - q) * vecNorm v ^ q * matrixOperatorNorm S ^ q := by
    refine (mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (vecNorm_nonneg _) ha hpq) hXpow)
      (Real.rpow_le_rpow (vecNorm_nonneg _) (so_norm_transpose_mul_le S v) hq₀)
      (Real.rpow_nonneg (vecNorm_nonneg _) _)
      (mul_nonneg hXpow (Real.rpow_nonneg (mul_nonneg (Real.exp_nonneg _)
        (add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))) _))).trans_eq ?_
    rw [Real.mul_rpow (Real.exp_nonneg _) (add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _)),
      Real.mul_rpow (matrixOperatorNorm_nonneg _) (vecNorm_nonneg _), ← Real.exp_mul,
      mul_comm (matrixOperatorNorm T) (p - q)]
    ring
  calc
    _ ≤ (2 : ℝ) ^ (q - 1) * (X ^ p * vecNorm a ^ (p - q) * vecNorm D ^ q +
          X ^ p * vecNorm a ^ (p - q) * vecNorm V ^ q) := by
      exact (mul_le_mul_of_nonneg_left hrq (mul_nonneg hXpow (Real.rpow_nonneg (vecNorm_nonneg _) _))).trans_eq
        (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl h₂) (by positivity)

/-- Equation (e.so.two) for the vectors `v`, `a` and `r` at three successive levels of the chain. -/
theorem so_two_of_vectors [NeZero d] (M : ABKModel d)
    {n k₀ k l L' L m : ℤ} (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l)
    (hT : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (top s : ℕ)
    (v a r : (Fin d → ℤ) → (ℤ → ShellField d) → Vec d)
    (ha : ∀ y, Measurable[completedSigma M] (fun ω ↦ ENNReal.ofReal (vecNorm (a y ω))))
    (hr : ∀ y, Measurable[completedSigma M] (fun ω ↦ ENNReal.ofReal (vecNorm
      (r y ω - matVecMul (matTranspose (so_chain_slope M hs y ω)) (v y ω)))))
    {p q : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    let X (ω : ℤ → ShellField d) (i : pairIndex d n L' L m) := soUpsilon M hT i top s ω
    let f₀ ω (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :=
      X ω i ^ p * vecNorm (a y.1 ω) ^ (p - q) *
        vecNorm (r y.1 ω) ^ q
    let f₁ ω (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :=
      X ω i ^ p * vecNorm (a y.1 ω) ^ (p - q) *
        vecNorm (r y.1 ω - matVecMul (matTranspose (so_chain_slope M hs y.1 ω)) (v y.1 ω)) ^ q
    let f₂ ω (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :=
      X ω i ^ p * Real.exp ((p - q) * matrixOperatorNorm (soFresh M hs.1 hs.2.1 y.1 ω)) *
        (vecNorm (v y.1 ω) + vecNorm (a y.1 ω -
          matVecMul (matTranspose (1 + soFresh M hs.1 hs.2.1 y.1 ω)) (v y.1 ω))) ^ (p - q) *
        vecNorm (v y.1 ω) ^ q * matrixOperatorNorm (so_chain_slope M hs y.1 ω) ^ q
    (∫⁻ ω, ENNReal.ofReal (pairCellAvg (f₀ ω)) ∂completedLaw M) ≤
      (2 : ℝ≥0∞) ^ (q - 1) *
        ((∫⁻ ω, ENNReal.ofReal (pairCellAvg (f₁ ω)) ∂completedLaw M) +
          (∫⁻ ω, ENNReal.ofReal (pairCellAvg (f₂ ω)) ∂completedLaw M)) := by
  classical
  intro X f₀ f₁ f₂
  let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
  let : Fintype I := @Fintype.ofFinite I (Proof.finite_pairCellSigma d n L' L m)
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  have hX₀ (ω : ℤ → ShellField d) (i : pairIndex d n L' L m) : 0 ≤ X ω i := by
    dsimp only [X, soUpsilon]
    split <;> positivity
  have h₁ (ω : ℤ → ShellField d) : 0 ≤ pairCellAvg (f₁ ω) := by
    rw [Proof.pairCellAvg_eq_sum]
    exact div_nonneg (Finset.sum_nonneg fun z _ ↦ mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (hX₀ ω z.1) _) (Real.rpow_nonneg (vecNorm_nonneg _) _))
      (Real.rpow_nonneg (vecNorm_nonneg _) _)) (Nat.cast_nonneg _)
  have h₂ (ω : ℤ → ShellField d) : 0 ≤ pairCellAvg (f₂ ω) := by
    rw [Proof.pairCellAvg_eq_sum]
    exact div_nonneg (Finset.sum_nonneg fun z _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (hX₀ ω z.1) _) (Real.exp_nonneg _))
      (Real.rpow_nonneg (add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _)) _))
      (Real.rpow_nonneg (vecNorm_nonneg _) _)) (Real.rpow_nonneg (matrixOperatorNorm_nonneg _) _))
      (Nat.cast_nonneg _)
  have hm : AEMeasurable (fun ω ↦ ENNReal.ofReal (pairCellAvg (f₁ ω))) (completedLaw M) := by
    simp only [Proof.pairCellAvg_eq_sum, div_eq_mul_inv]
    refine ((Finset.aemeasurable_fun_sum _ fun z _ ↦ ?_).mul_const _).ennreal_ofReal
    have hX := so_measurable_completed M (so_top_upsilon_aemeasurable M hT z.1 top s)
    have hn {f : (ℤ → ShellField d) → Vec d}
        (hf : Measurable[completedSigma M] (fun ω ↦ ENNReal.ofReal (vecNorm (f ω)))) :
        AEMeasurable (fun ω ↦ vecNorm (f ω)) (completedLaw M) :=
      hf.ennreal_toReal.aemeasurable.congr (ae_of_all _ fun _ ↦ ENNReal.toReal_ofReal (vecNorm_nonneg _))
    exact ((hX.aemeasurable.pow_const p).mul ((hn (ha z.2.1)).pow_const (p - q))).mul
      ((hn (hr z.2.1)).pow_const q)
  have hh (ω : ℤ → ShellField d) : pairCellAvg (f₀ ω) ≤
      (2 : ℝ) ^ (q - 1) * (pairCellAvg (f₁ ω) + pairCellAvg (f₂ ω)) := by
    refine (Proof.recurrence_pairCellAvg_mono (g := fun i y ↦
      (2 : ℝ) ^ (q - 1) * (f₁ ω i y + f₂ ω i y)) (fun i y ↦ ?_)).trans_eq ?_
    · have h := so_two_integrand hq hqp (v y.1 ω)
        (a y.1 ω - matVecMul (matTranspose (1 + soFresh M hs.1 hs.2.1 y.1 ω)) (v y.1 ω))
        (r y.1 ω) (soFresh M hs.1 hs.2.1 y.1 ω)
        (so_chain_slope M hs y.1 ω) (X := X ω i) (hX₀ ω i)
      dsimp only at h
      rw [add_sub_cancel] at h
      exact h
    · rw [Proof.recurrence_pairCellAvg_const_mul]
      simp only [Proof.pairCellAvg_eq_sum, Finset.sum_add_distrib, add_div]
  rw [← lintegral_add_left' hm, ← lintegral_const_mul' _ _
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hq) (by simp))]
  refine lintegral_mono fun ω ↦ (ENNReal.ofReal_le_ofReal (hh ω)).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (h₁ ω) (h₂ ω),
    ← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.2 hq),
    ENNReal.ofReal_ofNat]

/-- Equation (e.so.two) for the actual chain vectors, slope and weight. -/
theorem so_two [NeZero d] (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M)
    {n k₀ k l L' L m : ℤ} (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l)
    (hT : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (e' : Vec d) (top s : ℕ)
    {p q : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    let hk := hs.1.trans hs.2.1
    let X (ω : ℤ → ShellField d) (i : pairIndex d n L' L m) := soUpsilon M hT i top s ω
    let f₀ ω (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :=
      X ω i ^ p * vecNorm (soEta M hk e' y.1 ω) ^ (p - q) *
        vecNorm (soRem M hk hs.2.2 e' y.1 ω) ^ q
    let f₁ ω (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :=
      X ω i ^ p * vecNorm (soEta M hk e' y.1 ω) ^ (p - q) *
        vecNorm (so_chain_defect M hs e' y.1 ω) ^ q
    let f₂ ω (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :=
      X ω i ^ p * Real.exp ((p - q) * matrixOperatorNorm (soFresh M hs.1 hs.2.1 y.1 ω)) *
        (vecNorm (soEta M hs.1 e' y.1 ω) + vecNorm (soRem M hs.1 hs.2.1 e' y.1 ω)) ^ (p - q) *
        vecNorm (soEta M hs.1 e' y.1 ω) ^ q * matrixOperatorNorm (so_chain_slope M hs y.1 ω) ^ q
    (∫⁻ ω, ENNReal.ofReal (pairCellAvg (f₀ ω)) ∂completedLaw M) ≤
      (2 : ℝ≥0∞) ^ (q - 1) *
        ((∫⁻ ω, ENNReal.ofReal (pairCellAvg (f₁ ω)) ∂completedLaw M) +
          (∫⁻ ω, ENNReal.ofReal (pairCellAvg (f₂ ω)) ∂completedLaw M)) :=
  so_two_of_vectors M hs hT top s (soEta M hs.1 e') (soEta M (hs.1.trans hs.2.1) e')
    (soRem M (hs.1.trans hs.2.1) hs.2.2 e')
    (fun y ↦ (so_eta_norm_measurable M _ e' y).mono (sigmaLE_le_completedSigma M k _) le_rfl)
    (fun y ↦ (rootNear_continuous_vecNorm.measurable.comp (so_measurable_completed M
      (so_chain_defect_aemeasurable M hM hrot hs y e'))).ennreal_ofReal) hq hqp

end AnomalousScaling.SecondOrder
