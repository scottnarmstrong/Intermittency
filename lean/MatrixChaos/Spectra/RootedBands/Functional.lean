module

public import MatrixChaos.Frozen.Defs.matrixOpNorm
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import MatrixChaos.Energy.Pair.Near
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Instances.Matrix

/-! # The band modulus as a function of countably many values

The supremum over a closed ball of the operator norms of a smooth matrix field, of its inverse and
of its derivative (`12-spectra.tex:49`) is a measurable function of the values of the field at
countably many points: the points of a dense sequence and their small translates. All statements
about the law and the measurability of the band modulus reduce to this function. -/

public section

open MeasureTheory Filter Topology Set Matrix TopologicalSpace
open scoped ENNReal ContDiff

namespace MatrixChaos.Spectra

variable {d : ℕ}

/-- The sample points: the dense sequence `D n` and the translates `D n + D m / (k + 1)`. -/
@[expose] noncomputable def modulusPoint (d : ℕ) :
    ℕ × Option (ℕ × ℕ) → EuclideanSpace ℝ (Fin d)
  | (n, none) => denseSeq (EuclideanSpace ℝ (Fin d)) n
  | (n, some (m, k)) => denseSeq (EuclideanSpace ℝ (Fin d)) n +
      ((k : ℝ) + 1)⁻¹ • denseSeq (EuclideanSpace ℝ (Fin d)) m

/-- The band modulus on the closed ball of radius `R`, computed from the values at the sample
points; the operator norm of the derivative is a supremum of limits of difference quotients. -/
@[expose] noncomputable def modulusFunctional (R : ℝ)
    (g : ℕ × Option (ℕ × ℕ) → Matrix (Fin d) (Fin d) ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (_ : denseSeq (EuclideanSpace ℝ (Fin d)) n ∈ Metric.ball 0 R),
    (ENNReal.ofReal (matrixOpNorm (g (n, none)) + matrixOpNorm (g (n, none))⁻¹) +
      ⨆ m : ℕ, limsup (fun k : ℕ => ENNReal.ofReal
        (matrixOpNorm (((k : ℝ) + 1) • (g (n, some (m, k)) - g (n, none))) /
          ‖denseSeq (EuclideanSpace ℝ (Fin d)) m‖)) atTop)

private theorem continuous_opNorm : Continuous (matrixOpNorm (d := d)) :=
  Energy.continuous_energyPair_matrixOpNorm

private theorem inv_eq_smul_adjugate (A : Matrix (Fin d) (Fin d) ℝ) :
    A⁻¹ = (A.det)⁻¹ • A.adjugate := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv]

theorem measurable_matrix_inv {S : Type*} [MeasurableSpace S]
    {A : S → Matrix (Fin d) (Fin d) ℝ} (hA : Measurable A) : Measurable fun p => (A p)⁻¹ := by
  simp only [inv_eq_smul_adjugate]
  exact (continuous_id.matrix_det.measurable.comp hA).inv.smul
    (continuous_id.matrix_adjugate.measurable.comp hA)

theorem measurable_modulusFunctional (R : ℝ) :
    Measurable (modulusFunctional (d := d) R) := by
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have hinv : Measurable (fun A : Matrix (Fin d) (Fin d) ℝ => A⁻¹) :=
    measurable_matrix_inv measurable_id
  have hn := (continuous_opNorm (d := d)).measurable
  refine Measurable.iSup fun n => Measurable.iSup_Prop _ (Measurable.fun_add ?_
    (Measurable.iSup fun m => Measurable.limsup fun k => ?_))
  · exact ((hn.comp (measurable_pi_apply _)).add
      (hn.comp (hinv.comp (measurable_pi_apply _)))).ennreal_ofReal
  · have hs : Measurable fun g : ℕ × Option (ℕ × ℕ) → Matrix (Fin d) (Fin d) ℝ =>
        g (n, some (m, k)) - g (n, none) := (measurable_pi_apply _).sub (measurable_pi_apply _)
    exact ((hn.comp (hs.const_smul ((k : ℝ) + 1))).div_const _).ennreal_ofReal

private theorem iSup_dense_ball {R : ℝ} (hR : 0 < R)
    {H : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hH : Continuous H) :
    ⨆ (n : ℕ) (_ : denseSeq (EuclideanSpace ℝ (Fin d)) n ∈ Metric.ball 0 R),
        H (denseSeq (EuclideanSpace ℝ (Fin d)) n) =
      ⨆ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, H y := by
  refine le_antisymm (iSup₂_le fun n hn => le_iSup₂_of_le _ (Metric.ball_subset_closedBall hn) le_rfl)
    (iSup₂_le fun y hy => ?_)
  set M := ⨆ (n : ℕ) (_ : denseSeq (EuclideanSpace ℝ (Fin d)) n ∈ Metric.ball 0 R),
    H (denseSeq (EuclideanSpace ℝ (Fin d)) n)
  have hc : IsClosed {z | H z ≤ M} := isClosed_le hH continuous_const
  have hs : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ∩
      range (denseSeq (EuclideanSpace ℝ (Fin d))) ⊆ {z | H z ≤ M} := by
    rintro _ ⟨hz, n, rfl⟩
    exact le_iSup₂_of_le (f := fun (n : ℕ)
      (_ : denseSeq (EuclideanSpace ℝ (Fin d)) n ∈ Metric.ball 0 R) =>
        H (denseSeq (EuclideanSpace ℝ (Fin d)) n)) n hz le_rfl
  have hb := (denseRange_denseSeq (EuclideanSpace ℝ (Fin d))).open_subset_closure_inter
    (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin d))) (ε := R))
  rw [← closure_ball _ hR.ne'] at hy
  exact closure_minimal (hb.trans (closure_minimal hs hc)) hc hy

/-- The matrix-to-operator map as a continuous linear map on arrays. -/
private noncomputable def opMap (d : ℕ) : (Fin d → Fin d → ℝ) →L[ℝ]
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)).toAlgEquiv.toLinearEquiv.toLinearMap.toContinuousLinearMap

/-- A smooth matrix field is smooth as a field of operators. -/
theorem contDiff_toEuclideanCLM {F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hF : ∀ i j, ContDiff ℝ ∞ fun y => F y i j) :
    ContDiff ℝ ∞ fun y => Matrix.toEuclideanCLM (𝕜 := ℝ) (F y) :=
  (opMap d).contDiff.comp (contDiff_pi.2 fun i => contDiff_pi.2 fun j => hF i j)

private theorem iSup_limsup_eq_fderiv
    {F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hF : ∀ i j, ContDiff ℝ ∞ fun y => F y i j) (y : EuclideanSpace ℝ (Fin d)) :
    ⨆ m : ℕ, limsup (fun k : ℕ => ENNReal.ofReal
      (matrixOpNorm (((k : ℝ) + 1) • (F (y + ((k : ℝ) + 1)⁻¹ •
        denseSeq (EuclideanSpace ℝ (Fin d)) m) - F y)) /
          ‖denseSeq (EuclideanSpace ℝ (Fin d)) m‖)) atTop =
      ENNReal.ofReal ‖fderiv ℝ (fun y' => Matrix.toEuclideanCLM (𝕜 := ℝ) (F y')) y‖ := by
  let G (z : EuclideanSpace ℝ (Fin d)) := Matrix.toEuclideanCLM (𝕜 := ℝ) (F z)
  let u := denseSeq (EuclideanSpace ℝ (Fin d))
  have hG : DifferentiableAt ℝ G y := (contDiff_toEuclideanCLM hF).differentiable (by simp) y
  have hlim (m : ℕ) : Tendsto (fun k : ℕ => ENNReal.ofReal
      (matrixOpNorm (((k : ℝ) + 1) • (F (y + ((k : ℝ) + 1)⁻¹ • u m) - F y)) / ‖u m‖)) atTop
      (𝓝 (ENNReal.ofReal (‖fderiv ℝ G y (u m)‖ / ‖u m‖))) := by
    have hline : HasDerivAt (fun r : ℝ => y + r • u m) (u m) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (u m)).const_add y
    have hp : HasFDerivAt G (fderiv ℝ G y) (y + (0 : ℝ) • u m) := by
      simpa using hG.hasFDerivAt
    have hs := hasDerivAt_iff_tendsto_slope_zero.mp (hp.comp_hasDerivAt 0 hline)
    have h0 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun k => ?_⟩
      · simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      · exact inv_ne_zero (by positivity)
    have ht := ((hs.comp h0).norm.div_const ‖u m‖)
    refine (ENNReal.tendsto_ofReal ht).congr fun k => ?_
    simp only [Function.comp_def, inv_inv, zero_add, zero_smul, add_zero, G, matrixOpNorm, map_smul,
      map_sub]
  have he (m : ℕ) := (hlim m).limsup_eq
  simp only [u] at he
  simp only [he]
  refine le_antisymm (iSup_le fun m => ENNReal.ofReal_le_ofReal ?_) ?_
  · exact div_le_of_le_mul₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _) (ContinuousLinearMap.le_opNorm _ _)
  · set M := ⨆ m : ℕ, ENNReal.ofReal (‖fderiv ℝ G y (u m)‖ / ‖u m‖) with hM
    have hMle : M ≤ ENNReal.ofReal ‖fderiv ℝ G y‖ := iSup_le fun m => ENNReal.ofReal_le_ofReal
      (div_le_of_le_mul₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _) (ContinuousLinearMap.le_opNorm _ _))
    have hMt : M ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hMle
    refine ENNReal.ofReal_le_of_le_toReal
      (ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun z => ?_)
    refine (denseRange_denseSeq (EuclideanSpace ℝ (Fin d))).induction_on z
      (isClosed_le (by fun_prop) (by fun_prop)) fun m => ?_
    rcases eq_or_ne (u m) 0 with h0 | h0
    · simp only [u] at h0
      simp [h0]
    · rw [← div_le_iff₀ (norm_pos_iff.2 h0)]
      exact (ENNReal.ofReal_le_iff_le_toReal hMt).1
        (le_iSup (fun m : ℕ => ENNReal.ofReal (‖fderiv ℝ G y (u m)‖ / ‖u m‖)) m)

/-- For a smooth nonsingular field the functional is the supremum over the closed ball. -/
theorem modulusFunctional_eq {R : ℝ} (hR : 0 < R)
    {F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hF : ∀ i j, ContDiff ℝ ∞ fun y => F y i j) (hdet : ∀ y, (F y).det ≠ 0) :
    modulusFunctional R (fun p => F (modulusPoint d p)) =
      ⨆ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ENNReal.ofReal (matrixOpNorm (F y) + matrixOpNorm (F y)⁻¹ +
          ‖fderiv ℝ (fun y' => Matrix.toEuclideanCLM (𝕜 := ℝ) (F y')) y‖) := by
  have hFc : Continuous F := continuous_matrix fun i j => (hF i j).continuous
  have hic : Continuous fun y => (F y)⁻¹ := by
    simp_rw [inv_eq_smul_adjugate]
    exact (hFc.matrix_det.inv₀ hdet).smul hFc.matrix_adjugate
  have hdc := (contDiff_toEuclideanCLM hF).continuous_fderiv (by simp)
  refine Eq.trans ?_ (iSup_dense_ball hR (H := fun y => ENNReal.ofReal (matrixOpNorm (F y) +
    matrixOpNorm (F y)⁻¹ + ‖fderiv ℝ (fun y' => Matrix.toEuclideanCLM (𝕜 := ℝ) (F y')) y‖))
    (ENNReal.continuous_ofReal.comp
      (((continuous_opNorm.comp hFc).add (continuous_opNorm.comp hic)).add hdc.norm)))
  refine iSup_congr fun n => iSup_congr fun _ => ?_
  simp only [modulusPoint, iSup_limsup_eq_fderiv hF]
  exact (ENNReal.ofReal_add (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (ContinuousLinearMap.opNorm_nonneg _)).symm

private theorem norm_fderiv_comp_affine {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : EuclideanSpace ℝ (Fin d) → W} (hG : Differentiable ℝ G) {s : ℝ} (hs : 0 < s)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fun y' => G (x + s • y')) y‖ = s * ‖fderiv ℝ G (x + s • y)‖ := by
  have h := (hG (x + s • y)).hasFDerivAt.comp y (((hasFDerivAt_id y).const_smul s).const_add x)
  have he : fderiv ℝ (fun y' => G (x + s • y')) y = s • fderiv ℝ G (x + s • y) := by
    refine h.fderiv.trans ?_
    ext v
    simp
  rw [he, norm_smul, Real.norm_of_nonneg hs.le]

/-- The rescaled supremum on a ball of radius `R s`, with the derivative multiplied by `s`. -/
theorem modulusFunctional_eq_scaled {R s : ℝ} (hR : 0 < R) (hs : 0 < s)
    {F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hF : ∀ i j, ContDiff ℝ ∞ fun y => F y i j) (hdet : ∀ y, (F y).det ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    modulusFunctional R (fun p => F (x + s • modulusPoint d p)) =
      ⨆ y ∈ Metric.closedBall x (R * s),
        ENNReal.ofReal (matrixOpNorm (F y) + matrixOpNorm (F y)⁻¹ +
          s * ‖fderiv ℝ (fun y' => Matrix.toEuclideanCLM (𝕜 := ℝ) (F y')) y‖) := by
  let a (y : EuclideanSpace ℝ (Fin d)) := x + s • y
  have ha : ContDiff ℝ ∞ a := contDiff_const.add (contDiff_id.const_smul s)
  have hd (y : EuclideanSpace ℝ (Fin d)) :
      ‖fderiv ℝ (fun y' => Matrix.toEuclideanCLM (𝕜 := ℝ) (F (a y'))) y‖ =
        s * ‖fderiv ℝ (fun y' => Matrix.toEuclideanCLM (𝕜 := ℝ) (F y')) (a y)‖ :=
    norm_fderiv_comp_affine ((contDiff_toEuclideanCLM hF).differentiable (by simp)) hs x y
  rw [modulusFunctional_eq hR (F := fun y => F (a y)) (fun i j => (hF i j).comp ha)
    fun y => hdet _]
  simp only [hd]
  refine le_antisymm (iSup₂_le fun y hy => ?_) (iSup₂_le fun y hy => ?_)
  · refine le_iSup₂_of_le (a y) ?_ le_rfl
    rw [mem_closedBall_zero_iff] at hy
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hs.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hy hs.le
  · have hy' : a (s⁻¹ • (y - x)) = y := by simp only [a, smul_inv_smul₀ hs.ne', add_sub_cancel]
    refine le_iSup₂_of_le (s⁻¹ • (y - x)) ?_ (by rw [hy'])
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hs.le,
      inv_mul_le_iff₀ hs, mul_comm s]
    exact mem_closedBall_iff_norm.1 hy

end MatrixChaos.Spectra
