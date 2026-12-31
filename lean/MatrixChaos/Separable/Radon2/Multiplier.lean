module

public import MatrixChaos.Separable.Radon2.Positive
import MatrixChaos.Separable.Radon1.Aligned
import MatrixChaos.Common.RandDist.Test
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! # Smooth changes of density on a compact support

Right multiplication of a density acts by the transposed multiplier on tests.
Smooth invertible multipliers preserve finiteness of local variation.
-/

public section

open MeasureTheory TopologicalSpace Set Matrix
open scoped ENNReal

namespace MatrixChaos.Separable

variable {d : ℕ}

private abbrev XSpace := EuclideanSpace ℝ (Fin d)
private abbrev DMat := Matrix (Fin d) (Fin d) ℝ
private abbrev MatrixTests := Fin d → Fin d → TestFunction (⊤ : Opens (@XSpace d)) ℝ ⊤

/-- The test paired with the original density when the density is multiplied by `B` on the right. -/
noncomputable def radonRightTest (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i j))
    (Ψ : Fin d → Fin d → TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    Fin d → Fin d → TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤ :=
  fun i j => ∑ k, TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) (hB j k) (Ψ i k)

/-- Evaluation of the transformed test field. -/
theorem testMatrix_radonRightTest (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i j))
    (Ψ : Fin d → Fin d → TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (x : EuclideanSpace ℝ (Fin d)) :
    testMatrix (radonRightTest B hB Ψ) x = testMatrix Ψ x * (B x)ᵀ := by
  ext i j
  let ev : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤ →+ ℝ :=
    { toFun := fun f => f x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev (∑ k, TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) (hB j k) (Ψ i k)) =
    (testMatrix Ψ x * (B x)ᵀ) i j
  rw [map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) (hB j k) (Ψ i k)) x =
    (Ψ i k) x * B x j k
  rw [TestFunction.bilinLeftCLM_apply]
  rfl

/-- Transformed tests depend continuously on the original test. -/
theorem continuous_radonRightTest (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i j)) :
    Continuous (radonRightTest B hB) :=
  continuous_pi fun i => continuous_pi fun j =>
    continuous_finsetSum _ fun k _ =>
      ((TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) (hB j k)).continuous).comp
        ((continuous_apply k).comp (continuous_apply i))

/-- The transformed field has the same pairing as the original test against the multiplied density. -/
theorem funPairing_radonRightTest (B A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i j))
    (Ψ : Fin d → Fin d → TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    funPairing (testMatrix (radonRightTest B hB Ψ)) A =
      funPairing (testMatrix Ψ) (fun x => A x * B x) := by
  unfold funPairing
  congr 1
  funext x
  rw [testMatrix_radonRightTest, frob, transpose_mul, transpose_transpose,
    trace_mul_comm, ← mul_assoc, trace_mul_comm (A x * B x)]
  rfl

/-- A smooth multiplier preserves the support of a test on a closed set. -/
theorem tsupport_radonRightTest_subset {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsClosed K)
    {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i j))
    {Ψ : Fin d → Fin d → TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤} (hΨ : ∀ i j, tsupport (Ψ i j) ⊆ K) :
    ∀ i j, tsupport (radonRightTest B hB Ψ i j) ⊆ K := by
  intro i j
  apply closure_minimal _ hK
  intro x hx
  by_contra h
  have hzero : testMatrix Ψ x = 0 := by
    ext a b
    exact image_eq_zero_of_notMem_tsupport (f := ⇑(Ψ a b)) (fun hy => h (hΨ a b hy))
  apply hx
  change testMatrix (radonRightTest B hB Ψ) x i j = 0
  rw [testMatrix_radonRightTest, hzero, zero_mul, Matrix.zero_apply]

private theorem radonVariation_mul_ne_top {K : Set (@XSpace d)} (hK : IsCompact K)
    {B : @XSpace d → @DMat d} (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i j))
    {L : @MatrixTests d → ℝ} (hL : ∀ c Ψ, L (c • Ψ) = c * L Ψ)
    (hV : (⨆ Ψ : radonUnitTests K, ‖L Ψ.val‖ₑ) ≠ ⊤) :
    (⨆ Ψ : radonUnitTests K, ‖L (radonRightTest B hB Ψ.val)‖ₑ) ≠ ⊤ := by
  let V := ⨆ Ψ : radonUnitTests K, ‖L Ψ.val‖ₑ
  have hBc : Continuous B := continuous_pi fun i => continuous_pi fun j => (hB i j).continuous
  have hn : Continuous (fun x => frobNorm ((B x)ᵀ)) := by
    simpa only [Real.rpow_one, Function.comp_def] using
      (continuous_frobNorm_rpow (d := d) (q := 1) zero_le_one).comp (hBc.matrix_transpose)
  obtain ⟨C, hC⟩ := hK.bddAbove_image hn.continuousOn
  let D := max C 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal D * V) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV) (iSup_le fun Ψ => ?_)
  let Φ := radonRightTest B hB Ψ.val
  have hΦ := tsupport_radonRightTest_subset hK.isClosed hB Ψ.prop.1
  have hnorm (x : @XSpace d) : frobNorm (testMatrix Φ x) ≤ D := by
    by_cases hx : x ∈ K
    · rw [testMatrix_radonRightTest]
      exact (frobNorm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (Ψ.prop.2 x)
        (frobNorm_nonneg _)).trans (by rw [one_mul]; exact (hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)))
    · have hzero : testMatrix Φ x = 0 := by
        ext i j
        exact image_eq_zero_of_notMem_tsupport (f := ⇑(Φ i j)) (fun hy => hx (hΦ i j hy))
      rw [hzero, show frobNorm (0 : @DMat d) = 0 by simp [frobNorm, frob]]
      exact hD.le
  let Θ : radonUnitTests K := ⟨D⁻¹ • Φ, fun i j => (tsupport_smul_subset_right (fun _ => D⁻¹) (Φ i j)).trans (hΦ i j),
    fun x => by
      have he : testMatrix (D⁻¹ • Φ) x = D⁻¹ • testMatrix Φ x := by ext i j; rfl
      rw [he, frobNorm_smul_eq, abs_of_nonneg (inv_nonneg.mpr hD.le)]
      exact (mul_le_mul_of_nonneg_left (hnorm x) (inv_nonneg.mpr hD.le)).trans_eq (inv_mul_cancel₀ hD.ne')⟩
  have he : Φ = D • Θ.val := by rw [show Θ.val = D⁻¹ • Φ from rfl, smul_smul, mul_inv_cancel₀ hD.ne', one_smul]
  change ‖L Φ‖ₑ ≤ ENNReal.ofReal D * V
  rw [he, hL, Real.enorm_eq_ofReal_abs, abs_mul, abs_of_pos hD, ENNReal.ofReal_mul hD.le,
    ← Real.enorm_eq_ofReal_abs]
  exact mul_le_mul_of_nonneg_left (le_iSup (fun Φ : radonUnitTests K => ‖L Φ.val‖ₑ) Θ) (show 0 ≤ ENNReal.ofReal D from bot_le)

/-- Multiplication by a smooth invertible field preserves the event of infinite variation. -/
theorem radonVariation_eq_top_iff_rightTest {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i j)) (hdet : ∀ x, (B x).det ≠ 0)
    (M : Distribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (Matrix (Fin d) (Fin d) ℝ) ⊤) :
    radonVariation K M = ⊤ ↔
      (⨆ Ψ : radonUnitTests K, ‖matPairing (radonRightTest B hB Ψ.val) M‖ₑ) = ⊤ := by
  let L : @MatrixTests d → ℝ := fun Ψ => matPairing Ψ M
  let L' : @MatrixTests d → ℝ := fun Ψ => L (radonRightTest B hB Ψ)
  have hL : ∀ c Ψ, L (c • Ψ) = c * L Ψ := RandDist.matPairing_smul M
  have hL' (c : ℝ) (Ψ : @MatrixTests d) : L' (c • Ψ) = c * L' Ψ := by
    have he : radonRightTest B hB (c • Ψ) = c • radonRightTest B hB Ψ := by
      funext i j
      simp only [radonRightTest, Pi.smul_apply, map_smul, Finset.smul_sum]
    exact (congrArg L he).trans (hL _ _)
  let Binv := fun x => (B x)⁻¹
  have hi := contDiff_radon_matrix_inv hB hdet
  have hinv (Ψ : @MatrixTests d) :
      radonRightTest B hB (radonRightTest Binv hi Ψ) = Ψ := by
    ext i j x
    change testMatrix (radonRightTest B hB (radonRightTest Binv hi Ψ)) x i j = _
    rw [testMatrix_radonRightTest, testMatrix_radonRightTest, mul_assoc, ← transpose_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet x)), transpose_one, mul_one]
    rfl
  change (⨆ Ψ : radonUnitTests K, ‖L Ψ.val‖ₑ) = ⊤ ↔
    (⨆ Ψ : radonUnitTests K, ‖L' Ψ.val‖ₑ) = ⊤
  refine ⟨fun h => by_contra fun h' => ?_, fun h => by_contra fun h' => ?_⟩
  · have hn := radonVariation_mul_ne_top hK (B := Binv) hi hL' h'
    have hEq : (fun Ψ : radonUnitTests K => ‖L' (radonRightTest Binv hi Ψ.val)‖ₑ) =
        fun Ψ : radonUnitTests K => ‖L Ψ.val‖ₑ := funext fun Ψ => by simp only [L', hinv]
    exact hn ((congrArg iSup hEq).trans h)
  · exact (radonVariation_mul_ne_top hK hB hL h') h

end MatrixChaos.Separable
