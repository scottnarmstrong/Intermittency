module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.SatisfiesK1
import MatrixChaos.Spectra.FlowSpace
import MatrixChaos.Spectra.QR.Algebra
import MatrixChaos.Lengths.Law.Frames
import MatrixChaos.Frozen.det_leftBrownian
import MatrixChaos.Frozen.sepChaos_eq_leftBrownian
import Mathlib.Algebra.BigOperators.Fin

/-! # Pathwise properties of the QR lengths in Lemma 12.4 -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The normalized flow at a fixed point has determinant one simultaneously at all times. -/
theorem ae_det_detOneFlow (hd : 2 ≤ d) (hS : 0 < σS2)
    (hΩ : 0 ≤ σΩ2) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hE' : IsContJointVersion hX β E') (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, ∀ t, (detOneFlow σS2 σΩ2 β E' t ω x).det = 1 := by
  have hne : (σS2, σΩ2) ≠ (0, 0) := fun h => hS.ne' (congrArg Prod.fst h)
  obtain ⟨hG, hsep⟩ := sepChaos_eq_leftBrownian hd hS.le hΩ hne hk₀ hk₀1 hX β x
  have hY : IsContinuousVersion P (fun t ω => E' t ω x) (leftBrownian hG β) :=
    ⟨fun t => (hE'.2.2.1 t).comp (measurable_id.prodMk measurable_const),
      fun ω => hE'.2.1 ω x, fun t => hsep t ▸ hE'.2.2.2 t x⟩
  filter_upwards [det_leftBrownian hd hS.le hΩ hne hG β hY] with ω hω
  intro t
  rw [detOneFlow, det_smul, Fintype.card_fin, hω t, ← Real.exp_nat_mul, ← Real.exp_add]
  rw [← Real.exp_zero]
  congr 1
  ring

/-- The normalized flow has determinant one at all points and times, on a common event. -/
theorem ae_forall_det_detOneFlow (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hE' : IsSmoothContVersion hX β E') :
    ∀ᵐ ω ∂P, ∀ t x, (detOneFlow σS2 σΩ2 β E' t ω x).det = 1 := by
  filter_upwards [ae_all_iff.2 fun n => ae_det_detOneFlow hd hS hΩ hk₀ hk₀1 hE'.1
    (TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)) n)] with ω hω t x
  exact congrFun ((Spectra.continuous_detOneFlow hE' t ω).matrix_det.ext_on
    (TopologicalSpace.denseRange_denseSeq _) continuous_const (by
      rintro _ ⟨n, rfl⟩
      exact hω n t)) x

/-- The QR log process in a deterministic frame stays in the sum-zero hyperplane. -/
theorem ae_qrLog_detOneFlow_mem_sumZero (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hE' : IsSmoothContVersion hX β E')
    (x : EuclideanSpace ℝ (Fin d)) {Ξ : Matrix (Fin d) (Fin d) ℝ}
    (hΞ : Ξ ∈ orthogonalGroup (Fin d) ℝ) :
    ∀ᵐ ω ∂P, ∀ t,
      qrLog (detOneFlow σS2 σΩ2 β E' t ω x * Ξ)
        (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ) t ω x) ∈ sumZero d := by
  have hΞdet : |Ξ.det| = 1 := by
    rw [← Real.norm_eq_abs]
    exact CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hΞ)
  filter_upwards [ae_det_detOneFlow hd hS hΩ hk₀ hk₀1 hE'.1 x] with ω hω
  intro t
  apply qrLog_mem_sumZero
  rw [det_mul, abs_mul, hω t, abs_one, one_mul, hΞdet]

/-- Lemma 12.4(iii): operator norm bounds for the QR lengths, simultaneously at all times. -/
theorem ae_qrLog_detOneFlow_bounds (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hE' : IsSmoothContVersion hX β E')
    (x : EuclideanSpace ℝ (Fin d)) {Ξ : Matrix (Fin d) (Fin d) ℝ}
    (hΞ : Ξ ∈ orthogonalGroup (Fin d) ℝ) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i : Fin d),
      let Γ := detOneFlow σS2 σΩ2 β E' t ω x
      let L := qrLog (Γ * Ξ) (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ) t ω x)
      (matrixOpNorm Γ⁻¹)⁻¹ ≤ Real.exp (L i) ∧ Real.exp (L i) ≤ matrixOpNorm Γ ∧
        |L i| ≤ ((d : ℝ) - 1) * Real.log (matrixOpNorm Γ) := by
  filter_upwards [ae_det_detOneFlow hd hS hΩ hk₀ hk₀1 hE'.1 x] with ω hω
  intro t i Γ L
  have hG := detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ) t ω x
  have hb := qrLog_exp_bounds Γ Ξ hΞ hG i
  have hΓ : |Γ.det| = 1 := by
    change |(detOneFlow σS2 σΩ2 β E' t ω x).det| = 1
    rw [hω t, abs_one]
  exact ⟨hb.1, hb.2, abs_qrLog_le Γ Ξ hΞ hG hΓ i⟩

/-- Continuity of the QR log-lengths along a continuous path of invertible matrices. -/
theorem continuous_qrLog_of_det_ne_zero {T : Type*} [TopologicalSpace T]
    {G : T → Matrix (Fin d) (Fin d) ℝ} (hc : Continuous G) (hG : ∀ t, (G t).det ≠ 0) :
    Continuous (fun t => qrLog (G t) (hG t)) := by
  classical
  have hp (k : ℕ) (hk : k ≤ d) :
      Continuous (fun t => prefixSum k hk (qrLog (G t) (hG t))) := by
    let A (t : T) := (G t).submatrix id (Fin.castLE hk)
    have hA : Continuous A := continuous_matrix fun i j =>
      (continuous_apply i).comp ((continuous_apply (Fin.castLE hk j)).comp hc.matrix_transpose)
    have hw : Continuous (fun t => wedgeNorm (fun i => (G t).col (Fin.castLE hk i))) := by
      change Continuous (fun t => Real.sqrt ((A t)ᵀ * A t).det)
      exact Real.continuous_sqrt.comp (hA.matrix_transpose.matrix_mul hA).matrix_det
    have hz (t : T) : 0 < wedgeNorm (fun i => (G t).col (Fin.castLE hk i)) := by
      let e (i : Fin k) : Fin d → ℝ := Pi.single (Fin.castLE hk i) 1
      have he (i j : Fin k) : e i ⬝ᵥ e j = if i = j then 1 else 0 := by
        simp [e, dotProduct, Pi.single_apply, (Fin.castLE_injective hk).eq_iff, eq_comm]
      simpa only [e, mulVec_single_one] using
        Lengths.wedgeNorm_mulVec_pos (isUnit_iff_ne_zero.mpr (hG t)) he
    simpa only [prefixSum_qrLog_eq_log_wedgeNorm] using hw.log (fun t => (hz t).ne')
  refine continuous_pi fun i => ?_
  have hi : (Finset.univ.filter fun j : Fin d => j.val < i.val + 1) =
      insert i (Finset.univ.filter fun j : Fin d => j.val < i.val) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, ← Fin.val_inj]
    omega
  have he (t : T) : prefixSum (i.val + 1) i.isLt (qrLog (G t) (hG t)) -
      prefixSum i.val i.isLt.le (qrLog (G t) (hG t)) = qrLog (G t) (hG t) i := by
    rw [prefixSum, hi, Finset.sum_insert (by simp), prefixSum, add_sub_cancel_right]
  have h : Continuous (fun t => prefixSum (i.val + 1) i.isLt (qrLog (G t) (hG t)) -
      prefixSum i.val i.isLt.le (qrLog (G t) (hG t))) := (hp _ i.isLt).sub (hp _ i.isLt.le)
  simpa only [he] using h

/-- The QR log increment restarts in the frame at the starting time. -/
theorem qrLog_detOneFlow_sub_eq_bandFlow (hE' : IsSmoothContVersion hX β E')
    (x : EuclideanSpace ℝ (Fin d)) {Ξ : Matrix (Fin d) (Fin d) ℝ}
    (hΞ : Ξ ∈ orthogonalGroup (Fin d) ℝ) {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    let G := fun u => detOneFlow σS2 σΩ2 β E' u ω x * Ξ
    have hG := fun u => detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ) u ω x
    let B := bandFlow σS2 σΩ2 β E' s t ω x hst (detOneFlow_det_ne_zero hE' s ω x)
    let O := qrFrame (G s) (hG s)
    have hBO : (B * O).det ≠ 0 := by
      dsimp [B, bandFlow]
      rw [det_mul, det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
      exact mul_ne_zero (mul_ne_zero (detOneFlow_det_ne_zero hE' t ω x)
        (inv_ne_zero (detOneFlow_det_ne_zero hE' s ω x)))
        (UnitaryGroup.det_isUnit ⟨O, qrFrame_mem_orthogonalGroup (G s) (hG s)⟩).ne_zero
    qrLog (G t) (hG t) - qrLog (G s) (hG s) = qrLog (B * O) hBO := by
  dsimp only
  let A (u : ℝ≥0) := detOneFlow σS2 σΩ2 β E' u ω x
  let B := bandFlow σS2 σΩ2 β E' s t ω x hst (detOneFlow_det_ne_zero hE' s ω x)
  have hB : B.det ≠ 0 := by
    dsimp [B, bandFlow]
    rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero (detOneFlow_det_ne_zero hE' t ω x)
      (inv_ne_zero (detOneFlow_det_ne_zero hE' s ω x))
  have hm : B * (A s * Ξ) = A t * Ξ := by
    change (A t * (A s)⁻¹) * (A s * Ξ) = _
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (A t), Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (detOneFlow_det_ne_zero hE' s ω x)), Matrix.mul_one]
  have h := qrLog_mul B (A s * Ξ) hB
    (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ) s ω x)
  have hBG : (B * (A s * Ξ)).det ≠ 0 := by
    rw [hm]
    exact detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ) t ω x
  have hqr := congrArg (fun M : {M : Matrix (Fin d) (Fin d) ℝ // M.det ≠ 0} =>
    qrLog M.1 M.2) (Subtype.ext hm :
      (⟨B * (A s * Ξ), hBG⟩ : {M : Matrix (Fin d) (Fin d) ℝ // M.det ≠ 0}) =
        ⟨A t * Ξ, detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ) t ω x⟩)
  exact sub_eq_of_eq_add (hqr.symm.trans h)

end MatrixChaos
