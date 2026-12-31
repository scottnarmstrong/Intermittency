module

public import AnomalousScaling.Ext.Second.Defect
public import AnomalousScaling.Ext.Second.Range
public import AnomalousScaling.Interfaces.TwoLevel
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.obsGrand
public import AnomalousScaling.Frozen.Defs.obsRemV
public import AnomalousScaling.Frozen.Defs.obsRemW
public import AnomalousScaling.Frozen.Defs.pairCellAvg
public import AnomalousScaling.SecondOrder.Chain1.Geometry
public import AnomalousScaling.SecondOrder.Crude.Chain
public import AnomalousScaling.Frozen.Defs.sigmaLE
import AnomalousScaling.SecondOrder.Chain23.Chain
import AnomalousScaling.SecondOrder.Chain23.Shells
import AnomalousScaling.SecondOrder.Chain1.Defect
import AnomalousScaling.SecondOrder.Slopes.Sigma
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.SecondOrder.Slopes.Translate
import AnomalousScaling.Discharge.SecondOrder
import AnomalousScaling.Discharge.TwoLevel
import AnomalousScaling.TwoLevel.A2.Main
import AnomalousScaling.Weighted.Discharge.Main
import AnomalousScaling.Fresh.Fresh.Law
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.TwoLevel.Window.Objects
import AnomalousScaling.Proof.Recurrence.Parameters
import AnomalousScaling.Proof.Recurrence.Sampling
import AnomalousScaling.Proof.Recurrence.MajorantS
import AnomalousScaling.Proof.Recurrence.Matrix
import AnomalousScaling.Proof.Recurrence.BlockMeasurable
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith

/-!
# Second-order remainders

AZ Theorem (t.second), `sections/11-second-order.tex:261-280`, conditional on
Theorem (t.two.level)(b). Part (a) adds the chain bound (p.so.chain) at the top level, through
(e.so.top), to the coarse-slope bound (e.so.sigma). Part (b) is the (p)-moment of the second
difference of the block `(□_m, W_z, W'_i)`, the two-level configuration of the chain at the scales
`(L', L, m)` whose parent window is centred at the origin.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.SecondOrder

/-- The chain observation at the scale `L'` is the grandchild observation `η'_y`. -/
theorem so_block_eta {d : ℕ} [NeZero d] (M : ABKModel d) {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (e' : Vec d) {i : pairIndex d n L' L m}
    (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) :
    soEta M hs.1 e' y.1 ω = obsGrand M hs e' y ω := by
  have hc : ∀ {z z' : Fin d → ℤ} (_ : z = z') (h : y.1 - z ∈ cellIndex d n (L' - 2))
      (h' : y.1 - z' ∈ cellIndex d n (L' - 2)),
      cellMatrix M.nu_pos hs.1 h ω = cellMatrix M.nu_pos hs.1 h' ω := by
    rintro z _ rfl h h'
    rfl
  exact congrArg (fun Q ↦ matVecMul (matTranspose Q) e')
    (hc (so_chain_grandchild_centres (l := m) hs i y).1 _ _)

/-- The parent window of a cell of the block is `□_m`, and its pair in the chain is the pair of the
cell. -/
private theorem so_block_pair {d : ℕ} {n L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    {i : pairIndex d n L' L m} (y : pairCells d n L' i.1) :
    soCentre n m y.1 = 0 ∧ so_chain_pair n L' L m hs y.1 = i := by
  have h0 : soCentre n m y.1 = 0 := by
    refine soCentre_eq (hs.1.trans (hs.2.1.trans hs.2.2)) (fun _ ↦ dvd_zero _) ?_
    rw [sub_zero, ← Proof.pairCellEquiv_apply_val hs ⟨i, y⟩]
    exact (Proof.pairCellEquiv hs ⟨i, y⟩).2
  have h := so_chain_grandchild_centres (l := m) hs i y
  refine ⟨h0, Subtype.ext ?_⟩
  change (soCentre n L y.1 - soCentre n m y.1, soCentre n L' y.1 - soCentre n m y.1) = i.1
  rw [h0, h.1, h.2.1, sub_zero, sub_zero]

/-- The slope of the chain at the scales `(L', L, m)` is the coarse slope of the block. -/
theorem so_block_slope {d : ℕ} (M : ABKModel d) {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) {i : pairIndex d n L' L m} (y : pairCells d n L' i.1)
    (ω : ℤ → ShellField d) : so_chain_slope M hs y.1 ω = coarseSlope M hs i ω := by
  obtain ⟨h0, hi⟩ := so_block_pair hs y
  rw [so_chain_slope_eq, h0, hi, AnomalousScaling.TwoLevel.latticePt_zero, so_envPull_one_zero]

/-- The chain defect at the scales `(L', L, m)` is the second remainder `r^w_y`. -/
private theorem so_block_defect {d : ℕ} [NeZero d] (M : ABKModel d) {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (e' : Vec d) {i : pairIndex d n L' L m}
    (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) :
    so_chain_defect M hs e' y.1 ω = obsRemW M hs e' y ω := by
  obtain ⟨h0, hi⟩ := so_block_pair hs y
  have hc : ∀ {j : pairIndex d n L' L m} (_ : j = i) (z : pairCells d n L' j.1), z.1 = y.1 →
      obsRemW M hs e' z ω = obsRemW M hs e' y ω := by
    rintro j rfl z hz
    rw [Subtype.ext hz]
  rw [so_chain_defect_eq, h0, AnomalousScaling.TwoLevel.latticePt_zero, so_envPull_one_zero]
  refine hc hi _ ?_
  change y.1 - soCentre n m y.1 = y.1
  rw [h0, sub_zero]

/-- The convexity step of (a) (`11:266`). -/
theorem so_second_split {p q w a v s : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p) (hw : 0 ≤ w)
    (ha : 0 ≤ a) (hv : 0 ≤ v) (hs : 0 ≤ s) :
    w * a ^ (p - q) * (v + s * a) ^ q ≤
      (2 : ℝ) ^ (q - 1) * (w * a ^ (p - q) * v ^ q + w * a ^ p * s ^ q) := by
  have hq₀ := zero_le_one.trans hq
  have hadd : (v + s * a) ^ q ≤ (2 : ℝ) ^ (q - 1) * (v ^ q + (s * a) ^ q) := by
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ⟨v, hv⟩ ⟨s * a, mul_nonneg hs ha⟩ hq
  have haq : a ^ (p - q) * a ^ q = a ^ p := by
    rw [← Real.rpow_add_of_nonneg ha (sub_nonneg.2 hqp) hq₀, sub_add_cancel]
  refine (mul_le_mul_of_nonneg_left hadd
    (mul_nonneg hw (Real.rpow_nonneg ha _))).trans_eq ?_
  rw [Real.mul_rpow hs ha, ← haq]
  ring

/-- The weight of (e.so.top) is absorbed into `Υ_top^p` (`11:262`). -/
theorem so_second_top {p q P T a v t : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (hT : 0 ≤ T)
    (ha : 0 ≤ a) (hv : 0 ≤ v) (ht : 0 ≤ t) (hvt : v ≤ Real.exp T * t) :
    Real.exp (2 * p * P) * a ^ (p - q) * v ^ q ≤
      Real.exp (2 * P + T) ^ p * a ^ (p - q) * t ^ q := by
  have hvq : v ^ q ≤ Real.exp (q * T) * t ^ q := by
    refine (Real.rpow_le_rpow hv hvt hq).trans_eq ?_
    rw [Real.mul_rpow (Real.exp_nonneg _) ht, ← Real.exp_mul, mul_comm T]
  have h : Real.exp (2 * p * P) * Real.exp (q * T) ≤ Real.exp (2 * P + T) ^ p := by
    rw [← Real.exp_add, ← Real.exp_mul, Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_right hqp hT]
  have hA := Real.rpow_nonneg ha (p - q)
  refine (mul_le_mul_of_nonneg_left hvq (mul_nonneg (Real.exp_nonneg _) hA)).trans ?_
  refine le_of_eq_of_le (show _ =
    (Real.exp (2 * p * P) * Real.exp (q * T)) * a ^ (p - q) * t ^ q by ring) ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hA) (Real.rpow_nonneg ht _)

/-- **The first estimate of the second-order remainders, for vectors** (`11:261-280`): let `v` and
`w` be vectors of the shells up to `L'` and `L`. The mixed moment of `w - (1 + T)ᵗ v` with the last
weight of the chain, and the moment of the coarse slope, give the mixed moment of
`|𝐫^v| + |Σ_i| |v|` for the remainder `𝐫^v = (1 + T_i)ᵗ w - P_iᵗ v`. -/
theorem so_second_of_vectors {d : ℕ} [NeZero d] (M : ABKModel d) {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (top : ℕ) {v w : (Fin d → ℤ) → (ℤ → ShellField d) → Vec d}
    (hv : ∀ y, Measurable[sigmaLE M L' Set.univ] (v y))
    (hw : ∀ y, Measurable[Root.completedSigma M] (w y))
    {p q B : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p) (hB : 0 ≤ B) {P : ℝ≥0∞}
    (h₁ : ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun (i : pairIndex d n L' L m) y ↦
      soUpsilon M hs i top top ω ^ p * Book.Ch02.vecNorm (v y.1 ω) ^ (p - q) *
        Book.Ch02.vecNorm (w y.1 ω - matVecMul (matTranspose (1 + soFresh M hs.1 hs.2.1 y.1 ω))
          (v y.1 ω)) ^ q) ∂M.P.toMeasure ≤ ENNReal.ofReal B ^ q * P)
    (h₂ : ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun (i : pairIndex d n L' L m) y ↦
      Real.exp (2 * p * Book.Ch02.matrixOperatorNorm (laggedFactor M hs i ω - 1)) *
        Book.Ch02.vecNorm (v y.1 ω) ^ p *
          Book.Ch02.matrixOperatorNorm (coarseSlope M hs i ω) ^ q) ∂M.P.toMeasure ≤
        ENNReal.ofReal B ^ q * P) :
    ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun (i : pairIndex d n L' L m) y ↦
      Real.exp (2 * p * Book.Ch02.matrixOperatorNorm (laggedFactor M hs i ω - 1)) *
        Book.Ch02.vecNorm (v y.1 ω) ^ (p - q) *
        (Book.Ch02.vecNorm (matVecMul (matTranspose (1 + blockFresh M hs i ω)) (w y.1 ω) -
            matVecMul (matTranspose (laggedFactor M hs i ω)) (v y.1 ω)) +
          Book.Ch02.matrixOperatorNorm (coarseSlope M hs i ω) *
            Book.Ch02.vecNorm (v y.1 ω)) ^ q) ∂M.P.toMeasure ≤
      ENNReal.ofReal ((2 * B) ^ q) * P := by
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  let r (y : Fin d → ℤ) (ω : ℤ → ShellField d) : Vec d :=
    w y ω - matVecMul (matTranspose (1 + soFresh M hs.1 hs.2.1 y ω)) (v y ω)
  have hU (i : pairIndex d n L' L m) : AEMeasurable (soUpsilon M hs i top top) M.P.toMeasure := by
    let : MeasurableSpace.CountablyGenerated (Mat d) :=
      inferInstanceAs (MeasurableSpace.CountablyGenerated (Fin d → Fin d → ℝ))
    have hT : AEMeasurable (blockFresh M hs i) M.P.toMeasure :=
      Proof.recurrence_aemeasurable_sigmaIoc (Fresh.freshMatrix_measurable_and_map_neg M _ _ _ _
        (subcube_subset_cube (x := 0) (by omega : L - 2 ≤ L) hs.2.2
          (by simpa only [sub_zero] using i.2.1))).1
    have hT' : AEMeasurable (fun ω ↦ freshMatrix M (latticePt n i.1.1) L (L - L').toNat
        (cube (latticePt n i.1.2) (L' - 2))
        (subcube_subset_cube (by omega) hs.2.1 i.2.2) ω) M.P.toMeasure :=
      Proof.recurrence_aemeasurable_sigmaIoc
        (Fresh.freshMatrix_measurable_and_map_neg M _ _ _ _ _).1
    have hP : AEMeasurable (laggedFactor M hs i) M.P.toMeasure :=
      Proof.recurrence_aemeasurable_matMul (hT'.const_add 1) (hT.const_add 1)
    have hn {A : (ℤ → ShellField d) → Mat d} (hA : AEMeasurable A M.P.toMeasure) :=
      ShellField.continuous_matrixOperatorNorm.measurable.comp_aemeasurable hA
    have h := Real.measurable_exp.comp_aemeasurable (((hn (Proof.recurrence_aemeasurable_matSub hP
      (aemeasurable_const (b := (1 : Mat d))))).const_mul 2).add (hn hT))
    exact h.congr (.of_forall fun ω ↦ (ite_eq_right (lt_irrefl top)).symm)
  have hn {f : (ℤ → ShellField d) → Vec d} (hf : Measurable[Root.completedSigma M] f) :
      AEMeasurable (fun ω ↦ Book.Ch02.vecNorm (f ω)) M.P.toMeasure :=
    Root.rootNear_continuous_vecNorm.measurable.comp_aemeasurable (NullMeasurable.aemeasurable hf)
  have hvm (y : Fin d → ℤ) := hn ((hv y).mono (Root.sigmaLE_le_completedSigma M _ _) le_rfl)
  let : MeasurableSpace.CountablyGenerated (Mat d) :=
    inferInstanceAs (MeasurableSpace.CountablyGenerated (Fin d → Fin d → ℝ))
  have hrm (y : Fin d → ℤ) : AEMeasurable (fun ω ↦ Book.Ch02.vecNorm (r y ω)) M.P.toMeasure :=
    Root.rootNear_continuous_vecNorm.measurable.comp_aemeasurable
      ((NullMeasurable.aemeasurable (hw y)).sub (Proof.recurrence_aemeasurable_transposeMul
        ((Proof.recurrence_aemeasurable_sigmaIoc
          (so_chain_fresh_measurable M hs.1 hs.2.1 y)).const_add 1)
        (NullMeasurable.aemeasurable ((hv y).mono (Root.sigmaLE_le_completedSigma M _ _) le_rfl))))
  let : Fintype (Σ i : pairIndex d n L' L m, pairCells d n L' i.1) :=
    @Fintype.ofFinite _ (Proof.finite_pairCellSigma d n L' L m)
  let g₁ (ω : ℤ → ShellField d) (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :=
    soUpsilon M hs i top top ω ^ p *
      Book.Ch02.vecNorm (v y.1 ω) ^ (p - q) * Book.Ch02.vecNorm (r y.1 ω) ^ q
  let g₂ (ω : ℤ → ShellField d) (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :=
    Real.exp (2 * p * Book.Ch02.matrixOperatorNorm (laggedFactor M hs i ω - 1)) *
      Book.Ch02.vecNorm (v y.1 ω) ^ p * Book.Ch02.matrixOperatorNorm (coarseSlope M hs i ω) ^ q
  have h₁m : AEMeasurable (fun ω ↦ ENNReal.ofReal (pairCellAvg (g₁ ω))) M.P.toMeasure := by
    simp only [Proof.pairCellAvg_eq_sum, div_eq_mul_inv]
    exact ((Finset.aemeasurable_fun_sum _ fun z _ ↦ (((hU z.1).pow_const p).mul
      ((hvm z.2.1).pow_const (p - q))).mul ((hrm z.2.1).pow_const q)).mul_const _).ennreal_ofReal
  have hpt (ω : ℤ → ShellField d) : ENNReal.ofReal (pairCellAvg fun i y ↦
        Real.exp (2 * p * Book.Ch02.matrixOperatorNorm (laggedFactor M hs i ω - 1)) *
          Book.Ch02.vecNorm (v y.1 ω) ^ (p - q) *
          (Book.Ch02.vecNorm (matVecMul (matTranspose (1 + blockFresh M hs i ω)) (w y.1 ω) -
              matVecMul (matTranspose (laggedFactor M hs i ω)) (v y.1 ω)) + Book.Ch02.matrixOperatorNorm (coarseSlope M hs i ω) *
            Book.Ch02.vecNorm (v y.1 ω)) ^ q) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (q - 1)) *
        (ENNReal.ofReal (pairCellAvg (g₁ ω)) + ENNReal.ofReal (pairCellAvg (g₂ ω))) := by
    refine (ENNReal.ofReal_le_ofReal (Proof.recurrence_pairCellAvg_mono (g := fun i y ↦
      (2 : ℝ) ^ (q - 1) * (g₁ ω i y + g₂ ω i y)) fun i y ↦ ?_)).trans ?_
    · refine (so_second_split hq hqp (Real.exp_nonneg _) (Book.Ch02.vecNorm_nonneg _)
        (Book.Ch02.vecNorm_nonneg _) (Book.Ch02.matrixOperatorNorm_nonneg _)).trans ?_
      have hU' : soUpsilon M hs i top top ω =
          Real.exp (2 * Book.Ch02.matrixOperatorNorm (laggedFactor M hs i ω - 1) +
            Book.Ch02.matrixOperatorNorm (blockFresh M hs i ω)) :=
        ite_eq_right (lt_irrefl _)
      refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (Real.rpow_nonneg zero_le_two _)
      dsimp only [g₁]
      rw [hU']
      refine so_second_top hq₀ hqp (Book.Ch02.matrixOperatorNorm_nonneg _)
        (Book.Ch02.vecNorm_nonneg _) (Book.Ch02.vecNorm_nonneg _) (Book.Ch02.vecNorm_nonneg _)
        ?_
      rw [so_top_of_vectors M hs y ω]
      refine (Book.Ch02.vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm _ _).trans
        (mul_le_mul_of_nonneg_right ?_ (Book.Ch02.vecNorm_nonneg _))
      rw [Proof.matrixOperatorNorm_matTranspose]
      have h := Proof.matrixOperatorNorm_le_exp_sub_one (1 + blockFresh M hs i ω)
      rwa [add_sub_cancel_left] at h
    have hadd : pairCellAvg (fun i y ↦ g₁ ω i y + g₂ ω i y) =
        pairCellAvg (g₁ ω) + pairCellAvg (g₂ ω) := by
      simp only [Proof.pairCellAvg_eq_sum, Finset.sum_add_distrib, add_div]
    rw [Proof.recurrence_pairCellAvg_const_mul, hadd,
      ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
    exact mul_le_mul' le_rfl ENNReal.ofReal_add_le
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' h₁m]
  refine (mul_le_mul' le_rfl (add_le_add h₁ h₂)).trans_eq ?_
  have h2 : ENNReal.ofReal ((2 : ℝ) ^ (q - 1)) * 2 = ENNReal.ofReal ((2 : ℝ) ^ q) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
      ← Real.rpow_add_one two_ne_zero, sub_add_cancel]
  rw [← two_mul, ← mul_assoc, ← mul_assoc, h2, ENNReal.ofReal_rpow_of_nonneg hB hq₀,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _), ← Real.mul_rpow zero_le_two hB]

/-- **AZ Theorem 3.14** (second-order remainders), conditional on Theorem (t.two.level)(b). -/
theorem second_order_of_order (a : ℝ) (ha : 1 ≤ a) (hA : Interfaces.TwoLevelAFrom a) (hB : Interfaces.TwoLevelBFrom a)
    (hC : Interfaces.TwoLevelCFrom a) (hCD : Interfaces.CellDefectFrom a)
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ Second.orderRange a κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
      AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m,
      (∀ q : ℝ, 1 ≤ q → q ≤ p →
        ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦
          Real.exp (2 * p * Book.Ch02.matrixOperatorNorm (laggedFactor M hs i ω - 1)) *
            Book.Ch02.vecNorm (obsGrand M hs e' y ω) ^ (p - q) *
            (Book.Ch02.vecNorm (obsRemV M hs e' y ω) +
              Book.Ch02.matrixOperatorNorm (coarseSlope M hs i ω) *
                Book.Ch02.vecNorm (obsGrand M hs e' y ω)) ^ q) ∂M.P.toMeasure ≤
          ENNReal.ofReal ((C * Real.sqrt (q * γ)) ^ q) * structureFunction M n e e' p L') ∧
      ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun _ y ↦ Book.Ch02.vecNorm (obsRemW M hs e' y ω) ^ p)
          ∂M.P.toMeasure ≤
        ENNReal.ofReal ((C * p * γ) ^ p) * structureFunction M n e e' p L' := by
  have : NeZero d := ⟨by omega⟩
  have hcs : cstar ∈ Set.Ioc (0 : ℝ) (3 / 2) := hcstar
  have hκ' : κ ∈ Set.Ioo (2 / 3 : ℝ) 1 := hκ
  obtain ⟨JC, HC⟩ := so_chain_of_order a ha hA hB hC hCD d hd cstar κ hcs hκ'
  obtain ⟨JS, HS⟩ := so_sigma_of_order a ha hB d hd cstar κ hcs hκ'
  refine ⟨max 1 (max JC JS), fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  obtain ⟨CC, cC, hCC, hcC, HC⟩ := HC J j J₀ (by omega) hj hJ₀
  obtain ⟨CS, cS, hCS, hcS, HS⟩ := HS J j J₀ (by omega) hj hJ₀
  obtain ⟨_, CW, cW, hCW, hcW, HW⟩ :=
    so_defect_weighted_p_of_order a ha hC d hd cstar κ hcs hκ' J₀ (j + 1) (by omega)
  let K := max CC CS
  have hK : 1 ≤ K := hCC.trans (le_max_left _ _)
  refine ⟨max (2 * K) CW, min cC (min cS cW), hCW.trans (le_max_right _ _),
    lt_min hcC.1 (lt_min hcS.1 hcW.1), (min_le_left _ _).trans hcC.2, fun c hc hc₀ ↦ ?_⟩
  simp only [le_min_iff] at hc₀
  obtain ⟨gC, hgC, HC⟩ := HC c ⟨hc, hc₀.1⟩
  obtain ⟨gS, hgS, HS⟩ := HS c ⟨hc, hc₀.2.1⟩
  obtain ⟨gW, hgW, HW⟩ := HW c ⟨hc, hc₀.2.2⟩
  refine ⟨min gC (min gS gW), lt_min hgC.1 (lt_min hgS.1 hgW.1), (min_le_left _ _).trans hgC.2,
    fun γ p hr M hM hrot n e e' he he' r b hb hH m L L' hm hL hL' hs ↦ ?_⟩
  have hγs := hr.2.1
  simp only [le_min_iff] at hγs
  have hp : 1 ≤ p := ha.trans hr.2.2.1
  have hp₀ : 0 ≤ p := by linarith only [hp]
  obtain ⟨hhγ, -⟩ := Second.orderRange_blockLength_range ha hκ.1 hc (hc₀.1.trans hcC.2)
    ((min_le_left _ _).trans hgC.2) hr
  have hh : ((blockLength κ M.gamma).toNat : ℤ) = blockLength κ M.gamma := by
    rw [hM.1]; exact hhγ
  have hhpos : (0 : ℤ) < blockLength κ M.gamma := by
    rw [← hh]
    have := r.2
    omega
  constructor
  · intro q hq2 hqp
    have hq : 1 ≤ q := hq2
    have hq₀ : 0 ≤ q := zero_le_one.trans hq
    let w := (J : ℤ) * blockLength κ M.gamma
    have hw : 0 < w := mul_pos (by omega) hhpos
    have hwL : w ≤ L' - (n + 2) := by
      have := mul_le_mul_of_nonneg_right (show (J : ℤ) ≤ (b : ℤ) - 1 - j by omega) hhpos.le
      rw [hL', residueScale]
      dsimp only [w]
      omega
    have htop := two_le_soTop hw hwL
    have Hc := HC γ p ⟨hr.1, hγs.1, hr.2.2⟩ M hM hrot n e e' he he' r b hb hH m L L' hm hL hL'
      (soTop n L' w) (by omega) le_rfl
    dsimp only [w] at Hc hw hwL
    rw [soScale_top_sub_one hw hwL, soScale_top] at Hc
    have H₁ := Hc hs hs.1 hs.2.1 q (zero_lt_one.trans_le hq) hqp (fun _ ↦ hq)
    rw [max_eq_left hq] at H₁
    have H₂ := HS γ p ⟨hr.1, hγs.2.1, hr.2.2⟩ M hM hrot n e e' he he' r b hb hH
      m L L' hm hL hL' hs q hq2 hqp
    let top := soTop n L' ((J : ℤ) * blockLength κ M.gamma)
    have hmono (A : ℝ) (hA : A ≤ K) (S : ℝ≥0∞) :
        ENNReal.ofReal (A * Real.sqrt (q * γ)) ^ q * S ≤ ENNReal.ofReal (K * Real.sqrt (q * γ)) ^ q * S :=
      mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg _))) hq₀) le_rfl
    have hK₀ : 0 ≤ K * Real.sqrt (q * γ) := mul_nonneg (zero_le_one.trans hK) (Real.sqrt_nonneg _)
    rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (zero_le_one.trans hCS)
      (Real.sqrt_nonneg _)) hq₀] at H₂
    have H := so_second_of_vectors M hs top (so_eta_measurable M hs.1 e')
      (fun y ↦ (so_eta_measurable M (hs.1.trans hs.2.1) e' y).mono
        (Root.sigmaLE_le_completedSigma M _ _) le_rfl) hq hqp hK₀
      ((so_lintegral_le_completedLaw M _).trans (H₁.trans (hmono CC (le_max_left _ _) _)))
      (by simpa only [so_block_eta M hs e'] using H₂.trans (hmono CS (le_max_right _ _) _))
    have hrem (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) :=
      (so_top M hs e' y ω).trans (so_top_of_vectors M hs y ω (soEta M (hs.1.trans hs.2.1) e' y.1 ω)
        (soEta M hs.1 e' y.1 ω)).symm
    simp only [hrem, ← so_block_eta M hs e']
    refine H.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (mul_nonneg zero_le_two hK₀) ?_ hq₀)) le_rfl)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  · have hmL : m - L = blockLength κ M.gamma := by rw [hm, hL, residueScale, residueScale]; ring
    have hLL : L - L' = j * blockLength κ M.gamma := by
      rw [hL, hL', residueScale, residueScale]; ring
    have h1j : blockLength κ M.gamma ≤ j * blockLength κ M.gamma :=
      le_mul_of_one_le_left hhpos.le (by omega)
    have hjJ : (j : ℤ) * blockLength κ M.gamma ≤ J₀ * blockLength κ M.gamma :=
      mul_le_mul_of_nonneg_right (by omega) hhpos.le
    have h1J : blockLength κ M.gamma ≤ J₀ * blockLength κ M.gamma := h1j.trans hjJ
    have hsc : AnomalousScaling.TwoLevel.IsTwoScales n (blockLength κ M.gamma).toNat J₀ (j + 1) 0 L' L m := by
      have hN : ((j + 1 : ℕ) : ℤ) * blockLength κ M.gamma =
          j * blockLength κ M.gamma + blockLength κ M.gamma := by push_cast; ring
      unfold AnomalousScaling.TwoLevel.IsTwoScales
      rw [hh]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, Or.inl rfl, ?_, by omega⟩
      simpa only [Nat.cast_zero, sub_zero] using hs.1
    have hres : L' = residueScale n (blockLength κ M.gamma) r ((b - 1 - j : ℕ) : ℤ) :=
      hL'.trans (congrArg (residueScale n (blockLength κ M.gamma) r) (by omega))
    have H := HW γ p ⟨hr.1, hγs.2.2, hr.2.2⟩ M hM hrot n e e' he he' r (b - 1 - j)
      (fun u v huv hv ↦ hH u v huv (hv.trans (Nat.sub_le _ _))) L' L m m hsc le_rfl hres
      (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one) (fun _ ↦ measurable_const) (fun _ _ _ ↦ rfl) 1
      (fun _ ↦ by
        rw [ENNReal.ofReal_one, eLpNorm_const _
          (ENNReal.ofReal_pos.2 (by positivity)).ne' (IsProbabilityMeasure.ne_zero _)]
        simp only [enorm_eq_self, measure_univ, ENNReal.one_rpow, mul_one, le_refl])
    rw [mul_one, ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg (mul_nonneg (zero_le_one.trans hCW) hp₀) hr.1.le) hp₀] at H
    refine (so_lintegral_le_completedLaw M _).trans (le_trans (le_of_eq ?_) (H.trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)))
    · refine lintegral_congr fun ω ↦ congrArg ENNReal.ofReal ?_
      rw [← Proof.pairCellAvg_reindex hs]
      refine congrArg pairCellAvg (funext fun i ↦ funext fun y ↦ ?_)
      rw [Proof.pairCellEquiv_apply_val, Real.one_rpow, one_mul, so_block_defect M hs e' y]
    · refine Real.rpow_le_rpow (mul_nonneg (mul_nonneg (zero_le_one.trans hCW) hp₀) hr.1.le) ?_ hp₀
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hp₀) hr.1.le

/-- **AZ Theorem 3.14** (second-order remainders), conditional on Theorem (t.two.level)(b). -/
theorem second_order_of_if (hB : AnomalousScaling.Interfaces.TwoLevelBStmt)
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
      AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m,
      (∀ q : ℝ, 2 ≤ q → q ≤ p →
        ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦
          Real.exp (2 * p * Book.Ch02.matrixOperatorNorm (laggedFactor M hs i ω - 1)) *
            Book.Ch02.vecNorm (obsGrand M hs e' y ω) ^ (p - q) *
            (Book.Ch02.vecNorm (obsRemV M hs e' y ω) +
              Book.Ch02.matrixOperatorNorm (coarseSlope M hs i ω) *
                Book.Ch02.vecNorm (obsGrand M hs e' y ω)) ^ q) ∂M.P.toMeasure ≤
          ENNReal.ofReal ((C * Real.sqrt (q * γ)) ^ q) * structureFunction M n e e' p L') ∧
      ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun _ y ↦ Book.Ch02.vecNorm (obsRemW M hs e' y ω) ^ p)
          ∂M.P.toMeasure ≤
        ENNReal.ofReal ((C * p * γ) ^ p) * structureFunction M n e e' p L' := by
  have H := second_order_of_order 2 (by norm_num) AnomalousScaling.TwoLevel.two_level_a hB
    AnomalousScaling.TwoLevel.two_level_c Interfaces.CellDefectFrom_two d hd cstar hcstar κ hκ
  revert H
  gcongr
  · exact fun _ h ↦ h
  · norm_num


end AnomalousScaling.SecondOrder
