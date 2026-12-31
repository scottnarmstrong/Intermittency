module

public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Frozen.Defs.spatialAvg
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import MatrixChaos.Frozen.Defs.frobNorm
import IntermittentField.Exponents.Conventions.Frob.Pos
import IntermittentField.Exponents.Conventions.Frob.Pull
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Variance.Main.Cells
import IntermittentField.Exponents.Existence.Holder
import IntermittentField.Corollaries.Moments.Tree
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Window.Objects
import MatrixChaos.Composition.Double.Limit.Cascade
import IntermittentField.Propagation.Step.Concrete
import IntermittentField.Isotropy.Viscous.Harmonics
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! Positive-viscosity moment comparisons used for the upper rates of Theorem 3.14. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

/-- The Frobenius cell moment dominates the spatial moment in every direction and is controlled
in expectation by the structure function used in Theorem 3.14. -/
theorem qmix_frobenius_envelope (M : ABKModel d) (hrot : IsRotationInvariant M)
    {p : ℝ} (hp : 2 ≤ p) {m n : ℤ} (hm : n + 2 ≤ m)
    {e : Vec d} (he : vecNorm e = 1) :
    haveI := neZero_of_model M
    let Z : (ℤ → ShellField d) → ℝ := fun ω ↦ cellAvg (cellIndex d n (m - 2)) fun y ↦
      MatrixChaos.frobNorm (cellMatrix M.nu_pos hm (z := 0) (z' := y) (by simp) ω) ^ p
    Measurable (fun ω ↦ ENNReal.ofReal (Z ω)) ∧
      (∀ ω ξ, vecNorm ξ = 1 → spatialAvg M p m n hm ξ ω ≤ Z ω) ∧
      (∫⁻ ω, ENNReal.ofReal (Z ω) ∂M.P.toMeasure) ≤
        ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * structureFn M e p m n hm := by
  let : NeZero d := neZero_of_model M
  intro Z
  refine ⟨exconv_measurable_cellAvg M hm (pgstep_measurable_frobNorm.pow_const p),
    ?_, (exconv_frob M hrot he he hp hm).2⟩
  intro ω ξ hξ
  have hdξ : ξ ⬝ᵥ ξ = 1 := IntermittentField.Isotropy.vecDot_self_eq_one hξ
  unfold spatialAvg
  dsimp only [Z]
  refine gndesc_cellAvg_mono (finite_cellIndex d n (m - 2)) fun y ↦ ?_
  have hB := cubeMatrix_eq_cellMatrix M.nu_pos hm (z := 0) (z' := y.1) (by simp) ω
  rw [AnomalousScaling.TwoLevel.latticePt_zero] at hB
  rw [hB]
  refine Real.rpow_le_rpow (vecNorm_nonneg _) ?_ (by linarith)
  rw [IntermittentField.Corollaries.Moments.vecNorm_eq]
  exact MatrixChaos.euclidNorm_mulVec_le_frobNorm hdξ

/-- The fixed-depth annealed moments satisfy Hölder and Lyapunov in the order. -/
theorem qmix_structureFn_order (M : ABKModel d) (e : Vec d) {m n : ℤ} (hm : n + 2 ≤ m)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (∀ t : ℝ, 0 < t → t < 1 →
      structureFn M e (t * p + (1 - t) * q) m n hm ≤
        structureFn M e p m n hm ^ t * structureFn M e q m n hm ^ (1 - t)) ∧
    (p ≤ q → structureFn M e p m n hm ≤ structureFn M e q m n hm ^ (p / q)) := by
  let : NeZero d := neZero_of_model M
  let I := cellIndex d n (m - 2)
  let : Fintype I := (finite_cellIndex d n (m - 2)).fintype
  let : Nonempty I := ⟨⟨0, crvar2_zero_mem n (m - 2)⟩⟩
  let g (y : I) (ω : ℤ → ShellField d) :=
    vecNorm (matVecMul (matTranspose (cellMatrix M.nu_pos hm (z := 0) (z' := y) (by simp) ω)) e)
  have hg (y : I) : AEMeasurable (g y) M.P.toMeasure := by
    refine ((gndesc_continuous_vecNorm_transpose e).measurable.comp ?_).aemeasurable
    exact measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦
      measurable_cellMatrix M.nu_pos hm _ i j
  have h0 (y : I) (ω : ℤ → ShellField d) : 0 ≤ g y ω := vecNorm_nonneg _
  have heq (r : ℝ) : structureFn M e r m n hm = exexistMom M.P.toMeasure g r := by
    simp only [structureFn, exexistMom, cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, I, g]
  simp only [heq]
  exact ⟨fun _ ht ht' ↦ exexistMom_convex g h0 hg hp hq ht ht',
    fun hpq ↦ exexistMom_mono g h0 hg hp hpq⟩

/-- Lyapunov's inequality for the pathwise spatial averages. -/
theorem qmix_spatialAvg_order (M : ABKModel d) (ξ : Vec d) (ω : ℤ → ShellField d)
    {m n : ℤ} (hm : n + 2 ≤ m) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    ENNReal.ofReal (spatialAvg M p m n hm ξ ω) ≤
      ENNReal.ofReal (spatialAvg M q m n hm ξ ω) ^ (p / q) := by
  let : NeZero d := neZero_of_model M
  let I := cellIndex d n (m - 2)
  let : Fintype I := (finite_cellIndex d n (m - 2)).fintype
  let : Nonempty I := ⟨⟨0, crvar2_zero_mem n (m - 2)⟩⟩
  let g (y : I) (_ : Unit) :=
    vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ)
  have heq (r : ℝ) :
      ENNReal.ofReal (spatialAvg M r m n hm ξ ω) = exexistMom (Measure.dirac ()) g r := by
    simp only [exexistMom, g, lintegral_const, measure_univ, mul_one, spatialAvg, cellAvg,
      finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, I]
  rw [heq, heq]
  exact exexistMom_mono g (fun _ _ ↦ vecNorm_nonneg _) (fun _ ↦ aemeasurable_const) hp hpq

end QuenchedIntermittency
