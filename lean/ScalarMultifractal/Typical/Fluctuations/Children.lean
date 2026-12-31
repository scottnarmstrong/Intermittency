module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.matInner
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.pairCellAvg
public import AnomalousScaling.Frozen.neZero_of_model
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Genealogy.Descent.Tile
import IntermittentField.Block.Factors.Scales
import IntermittentField.Block.Remainders.Columns
import IntermittentField.Frozen.block_decomposition
import IntermittentField.Genealogy.Descent.Algebra
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Descent.Combine
import IntermittentField.Genealogy.Descent.OneBlock
import IntermittentField.Genealogy.Descent.Pairs
import IntermittentField.Genealogy.Descent.Scales
import IntermittentField.Propagation.Step.Cells
import IntermittentField.Propagation.Step.Sizes
import IntermittentField.Propagation.Step.Step3
import LagrangianIntermittency.Peclet.Upper.Meas
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Probability.Independence.Integration
import ScalarMultifractal.Typical.Fluctuations.OneStep
import ScalarMultifractal.Typical.Height.Gradient

/-! # The cells and their children (Lemma 10.9, Step 2)

Source: `sections/10b-heights.tex:100`. The matrix of a cell of scale `n` in the cube of scale `m`
differs from its matrix in the child of scale `m - h` by at most `(γ h)^{1/2} e^{CH}` in mean
square, averaged over the cells. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
  IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Typical.Fluctuations

variable {d : ℕ}

private theorem matInner_split (A X T S : Mat d) :
    matInner (A - X) (A - X) ≤ 3 * (matInner (A - X * (1 + T) - S) (A - X * (1 + T) - S) +
      matInner S S +
      matInner (X * T) (X * T)) := by
  simp only [pgstep_matInner_self]
  have e : A - X = (A - X * (1 + T) - S) + S + X * T := by rw [mul_add, mul_one]; abel
  have h1 := (MatrixChaos.frobNorm_add_le (A - X * (1 + T) - S + S) (X * T)).trans
    (add_le_add_left (MatrixChaos.frobNorm_add_le (A - X * (1 + T) - S) S) _)
  rw [← e] at h1
  have h2 := MatrixChaos.frobNorm_nonneg (A - X)
  nlinarith [sq_nonneg (MatrixChaos.frobNorm (A - X * (1 + T) - S) - MatrixChaos.frobNorm S),
    sq_nonneg (MatrixChaos.frobNorm S - MatrixChaos.frobNorm (X * T)),
    sq_nonneg (MatrixChaos.frobNorm (A - X * (1 + T) - S) - MatrixChaos.frobNorm (X * T))]

private theorem matInner_mul_le (X T : Mat d) : matInner (X * T)
    (X * T) ≤ matInner X X * matrixOperatorNorm T ^ 2 := by
  simp only [pgstep_matInner_self]
  rw [← mul_pow]
  exact pow_le_pow_left₀ (MatrixChaos.frobNorm_nonneg _) (pgstep_frobNorm_mul_op_le X T) 2

/-- The second moment from the fourth. -/
private theorem lintegral_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : AEMeasurable f P) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ ω, ENNReal.ofReal (f ω ^ 4) ∂P ≤ ENNReal.ofReal (c ^ 2)) :
    ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂P ≤ ENNReal.ofReal c := by
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq P (Real.HolderConjugate.two_two)
    (hf.pow_const 2).ennreal_ofReal (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, lintegral_const, measure_univ, ENNReal.rpow_ofNat, one_pow,
    ENNReal.one_rpow] at h1
  refine h1.trans ?_
  have e (ω) : ENNReal.ofReal (f ω ^ 2) ^ 2 = ENNReal.ofReal (f ω ^ 4) := by
    rw [← ENNReal.ofReal_pow (sq_nonneg _)]; ring_nf
  simp only [e]
  refine (ENNReal.rpow_le_rpow h (by norm_num)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq hc]

private theorem measurable_sq : Measurable fun B : Mat d ↦ matInner B B := by
  have : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  exact gndesc_continuous_matInner_self.measurable

private theorem aemeasurable_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Mat d}
    (hX : AEMeasurable X P) :
    AEMeasurable (fun ω ↦ matInner (X ω) (X ω)) P :=
  measurable_sq.comp_aemeasurable hX

/-- One cell: the second moment of a product of independent factors. -/
private theorem fresh_one_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X T : Ω → Mat d}
    (aX : AEMeasurable X P) (aT : AEMeasurable T P) (hind : IndepFun X T P) {c : ℝ} (hc : 0 ≤ c)
    (hT : ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (T ω) ^ 4) ∂P ≤ ENNReal.ofReal (c ^ 2)) :
    ∫⁻ ω, ENNReal.ofReal (matInner (X ω) (X ω) * matrixOperatorNorm (T ω) ^ 2) ∂P ≤
      (∫⁻ ω, ENNReal.ofReal (matInner (X ω) (X ω)) ∂P) * ENNReal.ofReal c := by
  have mφ : Measurable fun B : Mat d ↦ ENNReal.ofReal (matInner B B) :=
    ENNReal.measurable_ofReal.comp measurable_sq
  have mψ : Measurable fun B : Mat d ↦ ENNReal.ofReal (matrixOperatorNorm B ^ 2) :=
    ENNReal.measurable_ofReal.comp (gndesc_measurable_matrixOperatorNorm.pow_const 2)
  have h1 : IndepFun (fun ω ↦ ENNReal.ofReal (matInner (X ω) (X ω)))
      (fun ω ↦ ENNReal.ofReal (matrixOperatorNorm (T ω) ^ 2)) P := hind.comp mφ mψ
  have h2 := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (mφ.comp_aemeasurable aX)
    (mψ.comp_aemeasurable aT) h1
  have h3 : ∫⁻ ω, ENNReal.ofReal (matInner (X ω) (X ω) * matrixOperatorNorm (T ω) ^ 2) ∂P =
      ∫⁻ ω, ENNReal.ofReal (matInner (X ω) (X ω)) * ENNReal.ofReal (matrixOperatorNorm (T ω) ^ 2)
        ∂P :=
    lintegral_congr fun ω ↦ ENNReal.ofReal_mul (gndesc_matInner_self_nonneg _)
  rw [h3]
  exact h2.le.trans
    (mul_le_mul' le_rfl (lintegral_sq_le (gndesc_measurable_matrixOperatorNorm.comp_aemeasurable aT)
    hc hT))

section Pairs

variable {n L' L m : ℤ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {A X U : ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → Ω → Mat d}
    {T R S : pairIndex d n L' L m → Ω → Mat d}

/-- The fresh factor is independent of the matrices of the child. -/
private theorem pair_fresh_le [IsProbabilityMeasure P] (aX : ∀ i y, AEMeasurable (X i y) P)
    (aT : ∀ i, AEMeasurable (T i) P)
    (hind : ∀ i y, IndepFun (X i y) (T i) P) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hX : ∫⁻ ω, ENNReal.ofReal
      (pairCellAvg fun (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) ↦
      matInner (X i y ω) (X i y ω)) ∂P ≤ ENNReal.ofReal a)
    (hT : ∀ i, ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (T i ω) ^ 4) ∂P ≤ ENNReal.ofReal (c ^ 2)) :
    ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) ↦
      matInner (X i y ω) (X i y ω) * matrixOperatorNorm (T i ω) ^ 2) ∂P ≤
      ENNReal.ofReal (a * c) := by
  have aO (i : pairIndex d n L' L m) : AEMeasurable (fun ω ↦ matrixOperatorNorm (T i ω)) P :=
    gndesc_measurable_matrixOperatorNorm.comp_aemeasurable (aT i)
  have h2 := gndesc_lintegral_pairCellAvg_le (μ := P)
    (f := fun (i : pairIndex d n L' L m) y ω ↦ matInner (X i y ω) (X i y ω) *
      matrixOperatorNorm (T i ω) ^ 2)
    (g := fun (i : pairIndex d n L' L m) y ω ↦ matInner (X i y ω) (X i y ω))
    (fun i y ↦ (aemeasurable_sq (aX i y)).mul ((aO i).pow_const 2))
    (fun i y ↦ aemeasurable_sq (aX i y))
    (fun i y ω ↦ mul_nonneg (gndesc_matInner_self_nonneg _) (sq_nonneg _))
    (fun i y ω ↦ gndesc_matInner_self_nonneg _) (ENNReal.ofReal c)
    fun i y ↦ fresh_one_le (aX i y) (aT i) (hind i y) hc (hT i)
  rw [ENNReal.ofReal_mul ha]
  exact h2.trans (mul_le_mul' hX le_rfl)

/-- The three parts of `A - X`: the remainder, the correction and the fresh factor. -/
private theorem pair_split_le (aA : ∀ i y, AEMeasurable (A i y) P)
    (aX : ∀ i y, AEMeasurable (X i y) P)
    (aU : ∀ i y, AEMeasurable (U i y) P) (aT : ∀ i, AEMeasurable (T i) P)
    (aR : ∀ i, AEMeasurable (R i) P)
    (aS : ∀ i, AEMeasurable (S i) P) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h1 : ∫⁻ ω, ENNReal.ofReal
      (pairCellAvg fun (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) ↦
      matInner (A i y ω - X i y ω * (1 + T i ω) - U i y ω * S i ω)
      (A i y ω - X i y ω * (1 + T i ω) - U i y ω * S i ω)) ∂P ≤ ENNReal.ofReal a)
    (h2 : ∫⁻ ω, ENNReal.ofReal
      (pairCellAvg fun (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) ↦
      matInner (X i y ω * (1 + T i ω) - U i y ω * R i ω)
      (X i y ω * (1 + T i ω) - U i y ω * R i ω) + matInner (U i y ω * S i ω) (U i y ω * S i ω)) ∂P ≤
        ENNReal.ofReal b)
    (h3 : ∫⁻ ω, ENNReal.ofReal
      (pairCellAvg fun (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) ↦
      matInner (X i y ω) (X i y ω) * matrixOperatorNorm (T i ω) ^ 2) ∂P ≤
      ENNReal.ofReal c) :
    ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) ↦
      matInner (A i y ω - X i y ω) (A i y ω - X i y ω)) ∂P ≤
      ENNReal.ofReal (3 * (a + b + c)) := by
  have aS' (i : pairIndex d n L' L m) (y : pairCells d n L' i.1)
    : AEMeasurable (fun ω ↦ U i y ω * S i ω) P :=
    gndesc_aemeasurable_mul (aU i y) (aS i)
  have aW (i : pairIndex d n L' L m) (y : pairCells d n L' i.1)
    : AEMeasurable (fun ω ↦ X i y ω * (1 + T i ω)) P :=
    gndesc_aemeasurable_mul (aX i y)
      (gndesc_aemeasurable_add_sub (U := fun _ ↦ (1 : Mat d)) aemeasurable_const (aT i)).1
  have m1 (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :
      AEMeasurable (fun ω ↦ A i y ω - X i y ω * (1 + T i ω) - U i y ω * S i ω) P :=
    (gndesc_aemeasurable_add_sub (gndesc_aemeasurable_add_sub (aA i y) (aW i y)).2 (aS' i y)).2
  have m2 (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :
      AEMeasurable (fun ω ↦ X i y ω * (1 + T i ω) - U i y ω * R i ω) P :=
    (gndesc_aemeasurable_add_sub (aW i y) (gndesc_aemeasurable_mul (aU i y) (aR i))).2
  have hF (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) (ω : Ω) :
      matInner (A i y ω - X i y ω) (A i y ω - X i y ω) ≤
        3 * (matInner (A i y ω - X i y ω * (1 + T i ω) - U i y ω * S i ω) (A i y ω - X i y ω *
          (1 + T i ω) - U i y ω * S i ω) +
          (matInner (X i y ω * (1 + T i ω) - U i y ω * R i ω) (X i y ω * (1 + T i ω) -
            U i y ω * R i ω) +
            matInner (U i y ω * S i ω) (U i y ω * S i ω)) + matInner (X i y ω) (X i y ω) *
              matrixOperatorNorm (T i ω) ^ 2) := by
    have h3 := matInner_split (A i y ω) (X i y ω) (T i ω) (U i y ω * S i ω)
    have h4 := gndesc_matInner_self_nonneg (X i y ω * (1 + T i ω) - U i y ω * R i ω)
    have h5 := matInner_mul_le (X i y ω) (T i ω)
    linarith
  have h4 := gndesc_lintegral_pairCellAvg_le3 (μ := P)
    (F := fun (i : pairIndex d n L' L m) y ω ↦ matInner (A i y ω - X i y ω) (A i y ω - X i y ω))
    (f₁ := fun (i : pairIndex d n L' L m) y ω ↦
      matInner (A i y ω - X i y ω * (1 + T i ω) - U i y ω * S i ω)
      (A i y ω - X i y ω * (1 + T i ω) - U i y ω * S i ω))
    (f₂ := fun (i : pairIndex d n L' L m) y ω ↦ matInner (X i y ω * (1 + T i ω) - U i y ω * R i ω)
      (X i y ω * (1 + T i ω) - U i y ω * R i ω) + matInner (U i y ω * S i ω) (U i y ω * S i ω))
    (f₃ := fun (i : pairIndex d n L' L m) y ω ↦ matInner (X i y ω) (X i y ω) *
      matrixOperatorNorm (T i ω) ^ 2)
    (fun i y ↦ aemeasurable_sq (m1 i y))
    (fun i y ↦ (aemeasurable_sq (m2 i y)).add (aemeasurable_sq (aS' i y))) hF
    (fun i y ω ↦ gndesc_matInner_self_nonneg _)
    (fun i y ω ↦ add_nonneg (gndesc_matInner_self_nonneg _) (gndesc_matInner_self_nonneg _))
    (fun i y ω ↦ mul_nonneg (gndesc_matInner_self_nonneg _) (sq_nonneg _)) h1 h2 h3
  refine h4.trans_eq ?_
  rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (by positivity) hc,
    show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]

end Pairs

/-- The bound from the independence and the remainders of the block decomposition. -/
private theorem child_core (M : ABKModel d) [NeZero d] {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    {T : Vec d → (ℤ → ShellField d) → Mat d} {R S : Vec d × Vec d → (ℤ → ShellField d) → Mat d}
    (hTm : ∀ z, Measurable (T z)) (hRm : ∀ i, Measurable (R i)) (hSm : ∀ i, Measurable (S i))
    (hI : ∀ i ∈ pairIndex d n L' L m, IndepFun (T (latticePt n i.1))
      (fun ω (c : {c : ℤ × (Fin d → ℤ) // n ≤ c.1 ∧
        cube (latticePt c.1 c.2) c.1 ⊆ cube (latticePt n i.1) (L - 2)}) ↦
        cubeMatrix M.nu_pos L (latticePt n i.1) (cube (latticePt c.1.1 c.1.2) c.1.1) ω)
          M.P.toMeasure)
    {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hT : ∀ i ∈ pairIndex d n L' L m,
      ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (T (latticePt n i.1) ω) ^ 4) ∂M.P.toMeasure ≤
      ENNReal.ofReal (c ^ 2))
    (kX : ∫⁻ ω, ENNReal.ofReal (pairCellAvg (n := n) (L' := L') (L := L) (m := m) fun i y ↦
      matInner (cubeMatrix M.nu_pos L (latticePt n i.1.1) (cube (latticePt n y) n) ω)
        (cubeMatrix M.nu_pos L (latticePt n i.1.1) (cube (latticePt n y) n) ω)) ∂M.P.toMeasure ≤
          ENNReal.ofReal e)
    (k1 : ∫⁻ ω, ENNReal.ofReal (pairCellAvg (n := n) (L' := L') (L := L) (m := m) fun i y ↦
      matInner (cubeMatrix M.nu_pos L (latticePt n i.1.1) (cube (latticePt n y) n) ω *
        (1 + T (latticePt n i.1.1) ω) -
          cubeMatrix M.nu_pos L' (latticePt n i.1.2) (cube (latticePt n y) n) ω *
            R (latticePt n i.1.1, latticePt n i.1.2) ω)
        (cubeMatrix M.nu_pos L (latticePt n i.1.1) (cube (latticePt n y) n) ω *
          (1 + T (latticePt n i.1.1) ω) -
          cubeMatrix M.nu_pos L' (latticePt n i.1.2) (cube (latticePt n y) n) ω *
            R (latticePt n i.1.1, latticePt n i.1.2) ω) +
      matInner (cubeMatrix M.nu_pos L' (latticePt n i.1.2) (cube (latticePt n y) n) ω *
        S (latticePt n i.1.1, latticePt n i.1.2) ω)
        (cubeMatrix M.nu_pos L' (latticePt n i.1.2) (cube (latticePt n y) n) ω *
          S (latticePt n i.1.1, latticePt n i.1.2) ω))
      ∂M.P.toMeasure ≤ ENNReal.ofReal b)
    (k2 : ∫⁻ ω, ENNReal.ofReal (pairCellAvg (n := n) (L' := L') (L := L) (m := m) fun i y ↦
      matInner (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
          cubeMatrix M.nu_pos L (latticePt n i.1.1) (cube (latticePt n y) n) ω *
            (1 + T (latticePt n i.1.1) ω) -
          cubeMatrix M.nu_pos L' (latticePt n i.1.2) (cube (latticePt n y) n) ω *
            S (latticePt n i.1.1, latticePt n i.1.2) ω)
        (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
          cubeMatrix M.nu_pos L (latticePt n i.1.1) (cube (latticePt n y) n) ω *
            (1 + T (latticePt n i.1.1) ω) -
          cubeMatrix M.nu_pos L' (latticePt n i.1.2) (cube (latticePt n y) n) ω *
            S (latticePt n i.1.1, latticePt n i.1.2) ω))
      ∂M.P.toMeasure ≤ ENNReal.ofReal a) :
    ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
      matInner (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
          cubeMatrix M.nu_pos L (descentCentre n L y) (cube (latticePt n y) n) ω)
        (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
          cubeMatrix M.nu_pos L (descentCentre n L y) (cube (latticePt n y) n) ω)) ∂M.P.toMeasure ≤
      ENNReal.ofReal (3 * (a + b + e * c)) := by
  let A (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) : Mat d :=
    cubeMatrix M.nu_pos m 0 (cube (latticePt n (y : Fin d → ℤ)) n) ω
  let X (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) : Mat d :=
    cubeMatrix M.nu_pos L (latticePt n i.1.1) (cube (latticePt n (y : Fin d → ℤ)) n) ω
  let U (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) : Mat d :=
    cubeMatrix M.nu_pos L' (latticePt n i.1.2) (cube (latticePt n (y : Fin d → ℤ)) n) ω
  have aX (i : pairIndex d n L' L m) (y : pairCells d n L' i.1)
    : AEMeasurable (X i y) M.P.toMeasure :=
    (gndesc_aemeasurable_pairCells M hs i y).1
  have aU (i : pairIndex d n L' L m) (y : pairCells d n L' i.1)
    : AEMeasurable (U i y) M.P.toMeasure :=
    (gndesc_aemeasurable_pairCells M hs i y).2
  have aA (i : pairIndex d n L' L m) (y : pairCells d n L' i.1)
    : AEMeasurable (A i y) M.P.toMeasure :=
    gndesc_aemeasurable_cubeMatrix M m 0 (cube_isDomain _ _).1.measurableSet
      (pgstep_pair_cell_sub hs i y).2.2
  have hind (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :
      IndepFun (X i y) (T (latticePt n i.1.1)) M.P.toMeasure :=
    (hI i.1 i.2).symm.comp (measurable_pi_apply (⟨(n, (y : Fin d → ℤ)), le_rfl,
      gndesc_cube_subset_cell (by omega) (gndesc_pair_sub_mem hs i y)⟩ : {c : ℤ × (Fin d → ℤ) // n ≤
        c.1 ∧
        cube (latticePt c.1 c.2) c.1 ⊆ cube (latticePt n i.1.1) (L - 2)})) measurable_id
  have b3 := pair_fresh_le (X := X) (T := fun i ↦ T (latticePt n i.1.1)) aX (fun i ↦
    (hTm _).aemeasurable) hind he hc kX
    fun i ↦ hT i.1 i.2
  have hB := pair_split_le (A := A) (X := X) (U := U) (T := fun i ↦ T (latticePt n i.1.1))
    (R := fun i ↦ R (latticePt n i.1.1, latticePt n i.1.2))
    (S := fun i ↦ S (latticePt n i.1.1, latticePt n i.1.2))
    aA aX aU (fun i ↦ (hTm _).aemeasurable) (fun i ↦ (hRm _).aemeasurable)
      (fun i ↦ (hSm _).aemeasurable)
    ha hb (mul_nonneg he hc) k2 k1 b3
  refine le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_)) hB
  exact congrArg ENNReal.ofReal (gndesc_cellAvg_descentCentre_eq hs (fun c y ↦
    matInner (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
      cubeMatrix M.nu_pos L c (cube (latticePt n y) n) ω)
      (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
        cubeMatrix M.nu_pos L c (cube (latticePt n y) n) ω)))

/-- **The matrix of a cell and its matrix in the child**:
`E ⨍ |𝔹_Q - 𝔹_{V(Q),Q}|² ≤ C γ h e^{3H/2}`. -/
theorem exists_child_difference (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ → j₁ = j₀ + J + 1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n m : ℤ, n + 2 + j₁ * blockLength κ γ ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ 1 →
        haveI := neZero_of_model M
        ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          matInner (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
              cubeMatrix M.nu_pos (m - blockLength κ γ) (descentCentre n (m - blockLength κ γ) y)
                (cube (latticePt n y) n) ω)
            (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
              cubeMatrix M.nu_pos (m - blockLength κ γ) (descentCentre n (m - blockLength κ γ) y)
                (cube (latticePt n y) n) ω))
          ∂M.P.toMeasure ≤
          ENNReal.ofReal (C * (γ * blockLength κ γ) *
            Real.exp (3 / 2 * height M.nu γ cstar m n)) := by
  obtain ⟨Hs, -, J₁, H1⟩ := block_decomposition d hd cstar hcstar κ hκ
  obtain ⟨C₂, γ₂, hC₂, hγ₂, H2⟩ := exists_structureFn_le d hd cstar hcstar κ hκ 2 le_rfl
  obtain ⟨γ₃, hγ₃, hγ₃', H3⟩ := Height.exists_threshold hκ.1 (max 1 (Hs * (1 + 1))) 1 one_pos
  refine ⟨J₁, fun J j₀ j₁ hJ hJ1 hj₀ hj₁ ↦ ?_⟩
  obtain ⟨C₁, γ₁, hγ₁, H1⟩ := H1 J j₀ j₁ hJ hJ1 hj₀ hj₁
  refine ⟨3 * (|C₁| + |C₁| + d ^ 2 * (|C₁| + 1)) * C₂, min γ₁ (min γ₂ γ₃), by positivity, by
    positivity,
    fun γ hγ hle M hM hrot n m hnm hρ ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨hB, -, -⟩ := H3 γ hγ hle.2.2
  have hγ1 : γ ≤ 1 := by linarith [hle.2.2]
  have hh1 : (1 : ℝ) ≤ blockLength κ γ := (le_max_left _ _).trans hB
  have hhZ : 1 ≤ blockLength κ γ := by exact_mod_cast hh1
  have := neZero_of_model M
  obtain ⟨T, P, Sig, hTm, hPm, hSm, hI, hT, -, hR, -⟩ :=
    H1 1 zero_le_one γ hγ hle.1 ((le_max_right _ _).trans hB) M hM hrot n hρ m hnm
  have hs := bkfac_scale_le (h := blockLength κ γ) (n := n) (m := m) (j₀ := j₀) (j₁ := j₁)
    (by omega) (by omega) hnm
  have he' := bkrem_vecNorm_single (d := d) ⟨0, by omega⟩
  obtain ⟨k1, k2⟩ := hR _ he' n le_rfl hnm hs.1
  have hS (t : ℤ) (ht : n + 2 ≤ t) (htm : t ≤ m) := H2 γ hγ hle.2.1 M hM hrot n t m ht htm hρ _ he'
  have hA2 : growthExponent d 2 = 1 := by unfold growthExponent; field_simp; ring
  simp only [hA2, mul_one] at hS
  have hSL := hS (m - blockLength κ γ) (by omega) hs.2.2
  have hSL' := hS (m - blockLength κ γ - j₀ * blockLength κ γ) hs.1 (by omega)
  have kX := pgstep_pair_second_child hd hcstar M hM hrot hs _ he'
  set E := C₂ * Real.exp (3 / 2 * height M.nu γ cstar m n) with hEd
  have hE : 0 < E := by positivity
  have hγh0 : 0 < γ * blockLength κ γ := by positivity
  have hγh : γ ≤ γ * blockLength κ γ := le_mul_of_one_le_right hγ.le hh1
  have b2 :=
    k1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (show C₁ * γ ≤ |C₁| * (γ * blockLength κ γ) from
    mul_le_mul (le_abs_self _) hγh hγ.le (abs_nonneg _))) hSL')
  have b1 :=
    k2.trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (show C₁ * γ ^ 2 ≤ |C₁| * (γ * blockLength κ γ) from
    mul_le_mul (le_abs_self _) (by nlinarith) (sq_nonneg _) (abs_nonneg _))) hSL')
  have bX := kX.trans (mul_le_mul' le_rfl hSL)
  rw [← ENNReal.ofReal_mul (by positivity)] at b1 b2 bX
  refine (child_core M hs hTm hPm hSm (fun i hi ↦ (hI i hi).1) (by positivity) (by positivity)
    (c := (|C₁| + 1) * (γ * blockLength κ γ)) (by positivity) (by positivity)
    (fun i hi ↦ (hT i hi).2.1.trans
      (ENNReal.ofReal_le_ofReal (by
        have : C₁ ≤ (|C₁| + 1) ^ 2 := by nlinarith [le_abs_self C₁, abs_nonneg C₁]
        rw [mul_pow (|C₁| + 1)]
        exact mul_le_mul_of_nonneg_right this (sq_nonneg (γ * (blockLength κ γ : ℝ)))))) bX b2
          b1).trans_eq (congrArg ENNReal.ofReal ?_)
  rw [hEd]
  ring

end ScalarMultifractal.Typical.Fluctuations
