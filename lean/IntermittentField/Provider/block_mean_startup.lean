module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.matInner
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.meanFactor
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Frozen.cubeMatrix_eq_innerMatrix
import IntermittentField.Frozen.integral_cubeMatrix_eq_meanFactor
import AnomalousScaling.FirstOrder.Mean.Cells
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.TwoLevel.ChainB.Geometry
import AnomalousScaling.TwoLevel.B4.AssemblyBasics
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Block.Defect3.CellDefect
import AnomalousScaling.Block.Block.Matrix
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Common.SubGaussian.Moments
import AnomalousScaling.Fresh.Inner.Cells
import AnomalousScaling.Fresh.Inner.Moments
import AnomalousScaling.Frozen.fresh_field
import AnomalousScaling.Frozen.inner_smallest_scale
import AnomalousScaling.Prelim.Shared.ShellSigma
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.Proof.Recurrence.BlockMeasurable
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Proof of `IntermittentField.block_mean_startup`, Theorem 4.3(7). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Homogenization.Book.Ch02
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

private theorem startup_latticePt_refine {n k : ℤ} (hn : n ≤ k) (z : Fin d → ℤ) :
    latticePt n (fun i ↦ (3 : ℤ) ^ (k - n).toNat * z i) = latticePt k z := by
  have he : ((k - n).toNat : ℤ) = k - n := Int.toNat_of_nonneg (sub_nonneg.mpr hn)
  have hk : n + ((k - n).toNat : ℤ) = k := by omega
  ext i
  simp only [latticePt, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), hk]

private def startupCellEquiv {n k : ℤ} (hn : n ≤ k) (z : Fin d → ℤ) :
    cellIndex d n k ≃ {y | cube (latticePt n y) n ⊆ cube (latticePt n z) k} where
  toFun y := ⟨z + y.1, by
    apply Set.Subset.trans _ ((cube_cellPartition hn (latticePt n z)).2.1 y.1 y.2)
    intro x hx
    have hc := TwoLevel.chain_mem_cube.mp hx
    apply TwoLevel.chain_mem_cube.mpr
    simpa only [latticePt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, mul_add] using hc⟩
  invFun y := ⟨y.1 - z, by
    have hc : latticePt n y.1 ∈ cube (latticePt n y.1) n :=
      TwoLevel.twoRem_centre_mem_cube _ _
    have hy := TwoLevel.chain_mem_cube.mp (y.2 hc)
    change latticePt n (y.1 - z) ∈ openCubeSet (originCube d k)
    rw [mem_openCubeSet_originCube_iff]
    intro i
    have hi := abs_lt.mp (hy i)
    simp only [latticePt, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Int.cast_sub, mul_sub] at hi ⊢
    constructor <;> linarith only [hi.1, hi.2]⟩
  left_inv y := Subtype.ext (add_sub_cancel_left _ _)
  right_inv y := Subtype.ext (add_sub_cancel _ _)

private theorem startup_cellAvg_reindex {n k : ℤ} (hn : n ≤ k) (z : Fin d → ℤ)
    (f : {y | cube (latticePt n y) n ⊆ cube (latticePt n z) k} → ℝ) :
    cellAvg _ f = cellAvg (cellIndex d n k) (f ∘ startupCellEquiv hn z) := by
  let e := startupCellEquiv hn z
  classical
  let : Fintype (cellIndex d n k) := (finite_cellIndex d n k).fintype
  let : Fintype {y | cube (latticePt n y) n ⊆ cube (latticePt n z) k} :=
    Fintype.ofEquiv _ e
  rw [cellAvg, cellAvg, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Nat.card_congr e]
  exact congrArg (fun x : ℝ ↦ x / _) (e.sum_comp f).symm

private theorem startup_mean_entries (M : ABKModel d) (hRot : IsRotationInvariant M)
    {n s : ℤ} (hn : n ≤ s - 2) (z : Fin d → ℤ) (a b : Fin d) :
    haveI := neZero_of_model M
    let S : Set (Fin d → ℤ) :=
      {y | cube (latticePt n y) n ⊆ cube (latticePt n z) (s - 2)}
    let f ω := cellAvg S fun y ↦
      cubeMatrix M.nu_pos s (latticePt n z) (cube (latticePt n y) n) ω a b
    Integrable f M.P.toMeasure ∧
      ∫ ω, f ω ∂M.P.toMeasure = meanFactor M s * (1 : Mat d) a b := by
  let := neZero_of_model M
  have htiling (ω : ℤ → ShellField d) :
      cellAvg _ (fun y : {y | cube (latticePt n y) n ⊆ cube (latticePt n z) (s - 2)} ↦
        cubeMatrix M.nu_pos s (latticePt n z) (cube (latticePt n y.1) n) ω a b) =
      innerMatrix M.nu_pos s (latticePt n z) ω a b := by
    rw [startup_cellAvg_reindex hn z]
    have hl : n + 2 ≤ s := by omega
    rw [← FirstOrder.cellAvg_cellMatrix_eq_innerMatrix M.nu_pos hl z ω a b]
    congr 1
    funext y
    change cubeMatrix M.nu_pos s (latticePt n z) (cube (latticePt n (z + y.1)) n) ω a b = _
    exact congrArg (fun A : Mat d ↦ A a b)
      (cubeMatrix_eq_cellMatrix M.nu_pos hl
        (by simpa only [add_sub_cancel_left] using y.2) ω)
  dsimp only
  simp_rw [htiling, FirstOrder.innerMatrix_envPull_translate M.nu_pos s (latticePt n z),
    ← cubeMatrix_eq_innerMatrix]
  let P := M.P.toMeasure
  have hpres : MeasurePreserving (envPull 1 (latticePt n z)) P P :=
    ⟨measurable_envPull _ _, map_envPull M hRot (one_mem _) _⟩
  obtain ⟨hint, hval⟩ := integral_cubeMatrix_eq_meanFactor M s
  have hint' := (hint.eval a).eval b
  refine ⟨hpres.integrable_comp_of_integrable hint', ?_⟩
  have hmap : AEStronglyMeasurable
      (fun ω ↦ cubeMatrix M.nu_pos s 0 (cube 0 (s - 2)) ω a b)
      (Measure.map (envPull 1 (latticePt n z)) P) := by
    rw [hpres.map_eq]
    exact hint'.aestronglyMeasurable
  have hm : (∫ ω, cubeMatrix M.nu_pos s 0 (cube 0 (s - 2))
          (envPull 1 (latticePt n z) ω) a b ∂P) =
      ∫ ω, cubeMatrix M.nu_pos s 0 (cube 0 (s - 2)) ω a b ∂P := by
    calc
      _ = ∫ ω, cubeMatrix M.nu_pos s 0 (cube 0 (s - 2)) ω a b
          ∂(Measure.map (envPull 1 (latticePt n z)) P) :=
        (integral_map hpres.measurable.aemeasurable hmap).symm
      _ = _ := by rw [hpres.map_eq]
  have he := (hval (meanFactor M s)).2 rfl
  change (∫ ω, cubeMatrix M.nu_pos s 0 (cube 0 (s - 2))
    (envPull 1 (latticePt n z) ω) a b ∂P) = _
  rw [hm, ← eval_integral (fun i ↦ (hint.eval a).eval i) b,
    ← eval_integral (fun i ↦ hint.eval i) a]
  exact congrArg (fun A : Mat d ↦ A a b) he


private theorem startup_l2_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) (h0 : ∀ ω, 0 ≤ X ω)
    {r : ℝ} (hr : 0 ≤ r) (h : eLpNorm X 2 μ ≤ ENNReal.ofReal r) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂μ ≤ ENNReal.ofReal (r ^ 2) := by
  calc
    _ = eLpNorm X 2 μ ^ (2 : ℝ) := by
      have htwo := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hX
      norm_num only [ENNReal.coe_ofNat, NNReal.coe_ofNat] at htwo
      rw [htwo]
      congr 1
      funext ω
      rw [← ofReal_norm, Real.norm_of_nonneg (h0 ω)]
      norm_num [ENNReal.ofReal_pow (h0 ω), ENNReal.rpow_natCast]
    _ ≤ ENNReal.ofReal r ^ (2 : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)
    _ = _ := by norm_num [ENNReal.ofReal_pow hr, ENNReal.rpow_natCast]

private theorem startup_matInner_self_eq_sq (A : Mat d) :
    matInner A A = matrixFrobeniusNorm A ^ 2 := by
  rw [matrixFrobeniusNorm, Real.sq_sqrt (matrixFrobeniusNormSq_nonneg _)]
  simp only [matInner, matTranspose, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.transpose_apply, matrixFrobeniusNormSq, pow_two]
  exact Finset.sum_comm

private theorem startup_matInner_l2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Ω → Mat d} (hA : AEMeasurable A μ) {r : ℝ} (hr : 0 ≤ r)
    (h : eLpNorm (fun ω ↦ matrixOperatorNorm (A ω)) 2 μ ≤ ENNReal.ofReal r) :
    ∫⁻ ω, ENNReal.ofReal (matInner (A ω) (A ω)) ∂μ ≤ ENNReal.ofReal ((d * r) ^ 2) := by
  have hN := Block.blk_aestronglyMeasurable_norm hA
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((d : ℝ) ^ 2) *
        ENNReal.ofReal (matrixOperatorNorm (A ω) ^ 2) ∂μ := by
      refine lintegral_mono fun ω ↦ ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
      apply ENNReal.ofReal_le_ofReal
      rw [startup_matInner_self_eq_sq]
      exact pow_le_pow_left₀ (matrixFrobeniusNorm_nonneg _)
        (matrixFrobeniusNorm_le_dim_mul_matrixOperatorNorm _) 2
    _ = ENNReal.ofReal ((d : ℝ) ^ 2) *
        (∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (A ω) ^ 2) ∂μ) :=
      lintegral_const_mul'' _ (hN.aemeasurable.pow_const _).ennreal_ofReal
    _ ≤ ENNReal.ofReal ((d * r) ^ 2) := by
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
      gcongr
      exact startup_l2_sq hN (fun _ ↦ matrixOperatorNorm_nonneg _) hr h

private theorem startup_average_lintegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Set (Fin d → ℤ)} [Fintype S] [Nonempty S] {f : Ω → S → ℝ} {B : ℝ}
    (hf : ∀ y, AEMeasurable (fun ω ↦ f ω y) μ) (h0 : ∀ ω y, 0 ≤ f ω y)
    (hb : ∀ y, (∫⁻ ω, ENNReal.ofReal (f ω y) ∂μ) ≤ ENNReal.ofReal B) :
    ∫⁻ ω, ENNReal.ofReal (cellAvg S (f ω)) ∂μ ≤ ENNReal.ofReal B := by
  classical
  have he (ω : Ω) : ENNReal.ofReal (cellAvg S (f ω)) =
      (Fintype.card S : ℝ≥0∞)⁻¹ * ∑ y : S, ENNReal.ofReal (f ω y) := by
    rw [cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, div_eq_inv_mul,
      ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)), ENNReal.ofReal_inv_of_pos]
    · rw [ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ h0 ω y)]
    · exact Nat.cast_pos.mpr Fintype.card_pos
  simp_rw [he]
  have hc : (Fintype.card S : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hc), lintegral_finsetSum' _ fun y _ ↦ (hf y).ennreal_ofReal]
  calc
    _ ≤ (Fintype.card S : ℝ≥0∞)⁻¹ * ∑ _y : S, ENNReal.ofReal B :=
      by gcongr; exact hb _
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
      rw [ENNReal.inv_mul_cancel hc (ENNReal.natCast_ne_top _), one_mul]


private theorem startup_operator_l2_add_fresh [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Q U T : Ω → Mat d} (hQ : AEMeasurable Q μ)
    {K a b c : ℝ} (hK : 0 ≤ K)
    (hbounded : ∀ᵐ ω ∂μ, matrixOperatorNorm (U ω - 1) ≤ K)
    (ha : eLpNorm (fun ω ↦ matrixOperatorNorm (U ω - 1)) 2 μ ≤ ENNReal.ofReal a)
    (hb : eLpNorm (fun ω ↦ matrixOperatorNorm (Q ω - U ω * (1 + T ω))) 2 μ ≤ ENNReal.ofReal b)
    (hc : eLpNorm (fun ω ↦ matrixOperatorNorm (T ω)) 2 μ ≤ ENNReal.ofReal c) :
    eLpNorm (fun ω ↦ matrixOperatorNorm (Q ω - 1)) 2 μ ≤
      ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal ((1 + K) * c) := by
  let X ω := matrixOperatorNorm (U ω - 1)
  let Y ω := matrixOperatorNorm (Q ω - U ω * (1 + T ω))
  let Z ω := (1 + K) * matrixOperatorNorm (T ω)
  have hpt : ∀ᵐ ω ∂μ, ‖matrixOperatorNorm (Q ω - 1)‖ ≤ (X + Y + Z) ω := by
    filter_upwards [hbounded] with ω hω
    let D := Q ω - U ω * (1 + T ω)
    have hsplit : Q ω - 1 - (U ω - 1) = Q ω - U ω := by abel
    have hdefect : Q ω - U ω - D = U ω * T ω := by dsimp [D]; rw [mul_add, mul_one]; abel
    have hUbound : matrixOperatorNorm (U ω) ≤ 1 + K := by
      have h := matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub (U ω) 1
      rw [matrixOperatorNorm_one] at h
      exact h.trans (add_le_add_right hω 1)
    rw [Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)]
    calc
      _ ≤ matrixOperatorNorm (U ω - 1) + matrixOperatorNorm (Q ω - U ω) := by
        rw [← hsplit]
        exact matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub (Q ω - 1) (U ω - 1)
      _ ≤ X ω + (Y ω + Z ω) := by
        apply add_le_add_right
        refine (matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub _ D).trans ?_
        rw [hdefect]
        exact add_le_add_right ((matrixOperatorNorm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right hUbound (matrixOperatorNorm_nonneg _))) _
      _ = _ := (add_assoc _ _ _).symm
  have hm := Block.blk_aestronglyMeasurable_norm (hQ.sub_const (1 : Mat d))
  refine (eLpNorm_mono_ae_real hm hpt).trans ?_
  have hZ : eLpNorm Z 2 μ ≤ ENNReal.ofReal ((1 + K) * c) := by
    change eLpNorm ((1 + K) • fun ω ↦ matrixOperatorNorm (T ω)) 2 μ ≤ _
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg (by positivity), ENNReal.ofReal_mul (by positivity)]
    gcongr
  exact (eLpNorm_add_le (by norm_num)).trans
    (add_le_add ((eLpNorm_add_le (by norm_num)).trans (add_le_add ha hb)) hZ)

private theorem startup_cell_average_l2 (M : ABKModel d) [NeZero d] {s n : ℤ}
    (hn : n ≤ s - 2) (w : Fin d → ℤ) {r : ℝ} (hr : 0 ≤ r)
    (hcell : ∀ (y : cellIndex d n (s - 2)),
      eLpNorm (fun ω ↦ matrixOperatorNorm (cellMatrix M.nu_pos (by omega : n + 2 ≤ s)
        (z := w) (z' := w + y.1) (by simpa only [add_sub_cancel_left] using y.2) ω - 1))
        2 M.P.toMeasure ≤ ENNReal.ofReal r) :
    ∫⁻ ω, ENNReal.ofReal (cellAvg
      {y | cube (latticePt n y) n ⊆ cube (latticePt n w) (s - 2)} fun y ↦
        matInner (cubeMatrix M.nu_pos s (latticePt n w) (cube (latticePt n y) n) ω - 1)
          (cubeMatrix M.nu_pos s (latticePt n w) (cube (latticePt n y) n) ω - 1))
      ∂M.P.toMeasure ≤ ENNReal.ofReal ((d * r) ^ 2) := by
  let I := cellIndex d n (s - 2)
  let : Fintype I := (finite_cellIndex d n (s - 2)).fintype
  let : Nonempty I := ⟨⟨0, Proof.recurrence_zero_mem_cellIndex d _ _⟩⟩
  let Q (y : I) := cellMatrix M.nu_pos (by omega : n + 2 ≤ s)
    (z := w) (z' := w + y.1) (by simpa only [add_sub_cancel_left] using y.2)
  have hQ (y : I) : Measurable (Q y) :=
    Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ measurable_cellMatrix _ _ _ a b
  simp_rw [startup_cellAvg_reindex hn w]
  calc
    _ = ∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ matInner (Q y ω - 1) (Q y ω - 1)) ∂M.P.toMeasure := by
      refine lintegral_congr fun ω ↦ congrArg ENNReal.ofReal ?_
      congr 1
      funext y
      exact congrArg (fun A : Mat d ↦ matInner (A - 1) (A - 1))
        (cubeMatrix_eq_cellMatrix _ _ _ _)
    _ ≤ _ := startup_average_lintegral (f := fun ω y ↦ matInner (Q y ω - 1) (Q y ω - 1))
      (fun y ↦ ?_) (fun ω y ↦ ?_) (fun y ↦
        startup_matInner_l2 ((hQ y).aemeasurable.sub_const (1 : Mat d)) hr (hcell y))
  · exact Proof.recurrence_aemeasurable_matInner
      ((hQ y).aemeasurable.sub_const (1 : Mat d)) ((hQ y).aemeasurable.sub_const (1 : Mat d))
  · exact (sq_nonneg _).trans (startup_matInner_self_eq_sq (Q y ω - 1)).ge

private theorem startup_l2_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {pull : Ω → Ω} {f g : Ω → ℝ} {K r : ℝ} (hpres : MeasurePreserving pull μ μ)
    (he : f = g ∘ pull) (hg : AEStronglyMeasurable g μ)
    (hbound : ∀ᵐ ω ∂μ, g ω ≤ K) (hL : eLpNorm g 2 μ ≤ ENNReal.ofReal r) :
    (∀ᵐ ω ∂μ, f ω ≤ K) ∧ eLpNorm f 2 μ ≤ ENNReal.ofReal r := by
  subst f
  exact ⟨hpres.quasiMeasurePreserving.tendsto_ae hbound,
    (eLpNorm_comp_measurePreserving hg hpres).trans_le hL⟩

private theorem startup_inner_l2_translate (M : ABKModel d) [NeZero d] (hRot : IsRotationInvariant M)
    (l : ℤ) (x : Vec d) {K r : ℝ}
    (hbound : ∀ᵐ ω ∂M.P.toMeasure, matrixOperatorNorm (innerMatrix M.nu_pos l 0 ω - 1) ≤ K)
    (hL : eLpNorm (fun ω ↦ matrixOperatorNorm (innerMatrix M.nu_pos l 0 ω - 1)) 2
      M.P.toMeasure ≤ ENNReal.ofReal r) :
    (∀ᵐ ω ∂M.P.toMeasure, matrixOperatorNorm (innerMatrix M.nu_pos l x ω - 1) ≤ K) ∧
      eLpNorm (fun ω ↦ matrixOperatorNorm (innerMatrix M.nu_pos l x ω - 1)) 2
        M.P.toMeasure ≤ ENNReal.ofReal r := by
  let N (ω : ℤ → ShellField d) := matrixOperatorNorm (innerMatrix M.nu_pos l 0 ω - 1)
  have hN : AEStronglyMeasurable N M.P.toMeasure := Block.blk_aestronglyMeasurable_norm
    ((Fresh.measurable_innerMatrix M.nu_pos l (0 : Vec d)).aemeasurable.sub_const (1 : Mat d))
  have hpres : MeasurePreserving (envPull 1 x) M.P.toMeasure M.P.toMeasure :=
    ⟨measurable_envPull _ _, map_envPull M hRot (one_mem _) _⟩
  have he : (fun ω ↦ matrixOperatorNorm (innerMatrix M.nu_pos l x ω - 1)) =
      N ∘ envPull 1 x :=
    funext fun ω ↦ congrArg (fun A : Mat d ↦ matrixOperatorNorm (A - 1))
      (FirstOrder.innerMatrix_envPull_translate M.nu_pos l x ω)
  exact startup_l2_comp hpres he hN hbound hL

private theorem startup_fresh_l2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω → Mat d} (hT : AEMeasurable T μ) {r : ℝ}
    (h : SubGaussian.psi2Norm (fun ω ↦ matrixOperatorNorm (T ω)) μ ≤ ENNReal.ofReal r) :
    eLpNorm (fun ω ↦ matrixOperatorNorm (T ω)) 2 μ ≤ ENNReal.ofReal (2 * √2 * r) := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by simp) (Block.blk_aestronglyMeasurable_norm hT)]
  norm_num only [ENNReal.toReal_ofNat]
  calc
    _ ≤ ENNReal.ofReal (2 * √2) * SubGaussian.psi2Norm
        (fun ω ↦ matrixOperatorNorm (T ω)) μ := SubGaussian.eLpNorm'_le_psi2Norm (by norm_num)
    _ ≤ ENNReal.ofReal (2 * √2) * ENNReal.ofReal r := mul_le_mul_right h _
    _ = _ := (ENNReal.ofReal_mul (show 0 ≤ (2 : ℝ) * √2 by positivity)).symm

private theorem startup_cell_zero_gap [NeZero d] {ν : ℝ} (hν : 0 < ν)
    {s n : ℤ} (hs : s = n + 2) (w y : Fin d → ℤ)
    (hl : n + 2 ≤ s) (hy : w + y - w ∈ cellIndex d n (s - 2)) :
    cellMatrix hν hl hy = innerMatrix hν (n + 2) (latticePt n (w + y)) := by
  have he : y = 0 := by
    rwa [hs, add_sub_cancel_left, add_sub_cancel_right, Fresh.cellIndex_self_eq_singleton,
      Set.mem_singleton_iff] at hy
  have hw : latticePt n (w + y) = latticePt n w := congrArg (latticePt n) (by rw [he, add_zero])
  funext ω
  calc
    cellMatrix hν hl hy ω = cubeMatrix hν s (latticePt n w) (cube (latticePt n (w + y)) n) ω :=
      (cubeMatrix_eq_cellMatrix hν hl hy ω).symm
    _ = cubeMatrix hν (n + 2) (latticePt n (w + y))
        (cube (latticePt n (w + y)) ((n + 2) - 2)) ω := by
      rw [hs, hw, add_sub_cancel_right]
    _ = _ := cubeMatrix_eq_innerMatrix hν _ _ ω

private theorem startup_cell_scale_congr [NeZero d] {ν : ℝ} (hν : 0 < ν)
    {s t n : ℤ} (he : s = t) {w y : Fin d → ℤ}
    (hs : n + 2 ≤ s) (ht : n + 2 ≤ t)
    (hyₛ : y - w ∈ cellIndex d n (s - 2)) (hyₜ : y - w ∈ cellIndex d n (t - 2)) :
    cellMatrix hν hs hyₛ = cellMatrix hν ht hyₜ := by
  subst t
  rfl

private theorem startup_p_two {κ γ c : ℝ} (hκ : 0 ≤ κ) (hγ : 0 < γ) (hc : 0 < c)
    (hthreshold : ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
      1 ≤ (h : ℝ) ∧ γ ^ (1 : ℝ) * (h : ℝ) ^ (1 : ℝ) ≤ (c / 2) ^ 2) :
    1 ≤ (blockLength κ γ : ℝ) ∧
      (2 : ℝ) ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) := by
  have hblock0 : 0 ≤ blockLength κ γ := Int.ceil_nonneg (mul_nonneg hκ (abs_nonneg _))
  let h := (blockLength κ γ).toNat
  have hh : (h : ℤ) = blockLength κ γ := Int.toNat_of_nonneg hblock0
  have hhR : (blockLength κ γ : ℝ) = h := by exact_mod_cast hh.symm
  obtain ⟨hh1, hsmall⟩ := hthreshold h hh
  rw [Real.rpow_one, Real.rpow_one, ← hhR] at hsmall
  rw [← hhR] at hh1
  refine ⟨hh1, ?_⟩
  have hband : 0 < γ * blockLength κ γ := mul_pos hγ (zero_lt_one.trans_le hh1)
  rw [Real.rpow_neg hband.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
    le_div_iff₀ (Real.sqrt_pos.mpr hband)]
  have hs := Real.sqrt_le_sqrt hsmall
  rw [Real.sqrt_sq (by positivity : 0 ≤ c / 2)] at hs
  linarith only [hs]

/-- Theorem 4.3(7): mean and start-up (`e.block.start`). For `V = z + □_s`, `z ∈ 3^{s−2}ℤ^d`, and
`n ≤ s − 2`: `E ⨍_{Q ∈ 𝒞_n(z + □_{s−2})} 𝔹_{V,Q} = b_s I`, `|b_s − 1| ≤ C√γ ≤ 1/4`, and if
`s − n − 2 ≤ j₁h`, `E ⨍_Q |𝔹_{V,Q} − I|_F² ≤ Cγh`. -/
theorem block_mean_startup (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ → j₁ = j₀ + J + 1 →
    ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (s : ℤ) (z : Fin d → ℤ) (n : ℤ), n ≤ s - 2 →
      haveI := neZero_of_model M
      let S : Set (Fin d → ℤ) :=
        {y | cube (latticePt n y) n ⊆ cube (latticePt (s - 2) z) (s - 2)}
      (∀ a b : Fin d,
        Integrable (fun ω ↦ cellAvg S fun y ↦
          cubeMatrix M.nu_pos s (latticePt (s - 2) z) (cube (latticePt n y) n) ω a b)
          M.P.toMeasure ∧
        ∫ ω, cellAvg S (fun y ↦ cubeMatrix M.nu_pos s (latticePt (s - 2) z)
            (cube (latticePt n y) n) ω a b) ∂M.P.toMeasure = meanFactor M s * (1 : Mat d) a b) ∧
      |meanFactor M s - 1| ≤ C * Real.sqrt γ ∧ C * Real.sqrt γ ≤ 1 / 4 ∧
      (s - n - 2 ≤ j₁ * blockLength κ γ →
        ∫⁻ ω, ENNReal.ofReal (cellAvg S fun y ↦
            matInner (cubeMatrix M.nu_pos s (latticePt (s - 2) z) (cube (latticePt n y) n) ω - 1)
              (cubeMatrix M.nu_pos s (latticePt (s - 2) z) (cube (latticePt n y) n) ω - 1))
            ∂M.P.toMeasure ≤ ENNReal.ofReal (C * γ * blockLength κ γ)) := by
  obtain ⟨J₁, hfreshAll⟩ := fresh_field d hd cstar hcstar κ hκ
  obtain ⟨δi, Ci, hδi, _, hCi, hinner⟩ := (inner_smallest_scale d hd cstar hcstar).2
  let : NeZero d := ⟨by omega⟩
  refine ⟨J₁, ?_⟩
  intro J j₀ j₁ hJ hJpos hj₀ hj₁
  obtain ⟨Cf, cf, hCf, hcf, _, hfreshC⟩ := hfreshAll J j₀ j₁ hJ hj₀ hj₁
  clear hfreshAll
  obtain ⟨Cd, cd, hCd, hcd, _, hdefectC⟩ :=
    Block.blk_exists_cell_defect d hd cstar hcstar κ hκ j₁
  let c := min cf cd
  have hc : 0 < c := lt_min hcf hcd
  obtain ⟨δf, hδf, _, hfresh⟩ := hfreshC c hc (min_le_left _ _)
  clear hfreshC
  obtain ⟨δd, hδd, _, hdefect⟩ := hdefectC c hc (min_le_right _ _)
  clear hdefectC
  obtain ⟨δh, hδh, _, hthreshold⟩ := Range.exists_block_length_threshold hκ.1
    1 zero_lt_one 1 (c' := (c / 2) ^ 2) (by positivity)
  let δ := min δh (min δf (min δd δi))
  let K := Ci * √2 + Cd * √2 + (1 + Ci) * (2 * √2 * Cf)
  have hCi0 : 0 ≤ Ci := zero_le_one.trans hCi
  have hCf0 : 0 ≤ Cf := zero_le_one.trans hCf
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let C := max Ci ((d * K) ^ 2 * (1 + (j₁ : ℝ)))
  have hC : 0 < C := (zero_lt_one.trans_le hCi).trans_le (le_max_left _ _)
  refine ⟨C, min δ ((1 / (4 * C)) ^ 2),
    lt_min (lt_min hδh (lt_min hδf (lt_min hδd hδi))) (by positivity), ?_⟩
  intro γ hγ hγle M hM hRot s z n hn
  let := neZero_of_model M
  have hδle := (le_min_iff.mp hγle).1
  have hδh' : γ ≤ δh := hδle.trans (min_le_left _ _)
  have hδf' : γ ≤ δf := hδle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδd' : γ ≤ δd := hδle.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hδi' : γ ≤ δi := hδle.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hbeta, hinner⟩ := (hinner γ hγ hδi' M hM hRot).1
  have hκ0 : 0 ≤ κ := by linarith only [hκ.1]
  obtain ⟨hh1, hp⟩ := startup_p_two hκ0 hγ hc (hthreshold γ hγ hδh')
  have hrF : (γ, (2 : ℝ)) ∈ admissibleRange κ c δf := ⟨hγ, hδf', le_rfl, hp⟩
  have hrD : (γ, (2 : ℝ)) ∈ admissibleRange κ c δd := ⟨hγ, hδd', le_rfl, hp⟩
  let w : Fin d → ℤ := fun i ↦ (3 : ℤ) ^ (s - 2 - n).toNat * z i
  have hw : latticePt n w = latticePt (s - 2) z := startup_latticePt_refine hn z
  let goalAt (x : Vec d) : Prop :=
      let S : Set (Fin d → ℤ) :=
        {y | cube (latticePt n y) n ⊆ cube (x) (s - 2)}
      (∀ a b : Fin d,
        Integrable (fun ω ↦ cellAvg S fun y ↦
          cubeMatrix M.nu_pos s (x) (cube (latticePt n y) n) ω a b)
          M.P.toMeasure ∧
        ∫ ω, cellAvg S (fun y ↦ cubeMatrix M.nu_pos s (x)
            (cube (latticePt n y) n) ω a b) ∂M.P.toMeasure = meanFactor M s * (1 : Mat d) a b) ∧
      |meanFactor M s - 1| ≤ C * Real.sqrt γ ∧ C * Real.sqrt γ ≤ 1 / 4 ∧
      (s - n - 2 ≤ j₁ * blockLength κ γ →
        ∫⁻ ω, ENNReal.ofReal (cellAvg S fun y ↦
            matInner (cubeMatrix M.nu_pos s (x) (cube (latticePt n y) n) ω - 1)
              (cubeMatrix M.nu_pos s (x) (cube (latticePt n y) n) ω - 1))
            ∂M.P.toMeasure ≤ ENNReal.ofReal (C * γ * blockLength κ γ))
  change goalAt (latticePt (s - 2) z)
  rw [← hw]
  dsimp only [goalAt]
  refine ⟨startup_mean_entries M hRot hn w, ?_, ?_, ?_⟩
  · have hb : |meanFactor M s - 1| ≤ Ci * Real.sqrt γ := by
      simpa only [meanFactor, add_sub_cancel_left, betaAt] using
        hbeta ⟨M.nu * (3 : ℝ) ^ (-(M.gamma * s)), mul_pos M.nu_pos (by positivity)⟩
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · have hs := Real.sqrt_le_sqrt (le_min_iff.mp hγle).2
    rw [Real.sqrt_sq (by positivity : 0 ≤ 1 / (4 * C))] at hs
    calc
      _ ≤ C * (1 / (4 * C)) := mul_le_mul_of_nonneg_left hs hC.le
      _ = _ := by field_simp
  intro hgap
  let g := (s - n - 2).toNat
  have hs : s = n + 2 + (g : ℤ) := by
    dsimp only [g]
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ s - n - 2)]
    omega
  have hgh : (g : ℤ) ≤ j₁ * blockLength κ γ := by
    rw [show (g : ℤ) = s - n - 2 by omega]
    exact_mod_cast hgap
  let L : ℝ := γ * ((1 + (j₁ : ℝ)) * blockLength κ γ)
  have hγL : γ ≤ L := by
    apply le_mul_of_one_le_right hγ.le
    exact one_le_mul_of_one_le_of_one_le (by linarith only [Nat.cast_nonneg (α := ℝ) j₁]) hh1
  have hgL : γ * g ≤ L := by
    have hgR : (g : ℝ) ≤ j₁ * blockLength κ γ := by exact_mod_cast hgh
    apply mul_le_mul_of_nonneg_left _ hγ.le
    exact hgR.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (zero_le_one.trans hh1))
  have hLi : √(2 * γ) ≤ √2 * √L := by
    rw [← Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hγL (by norm_num))
  have hLf : √(γ * g) ≤ √L := Real.sqrt_le_sqrt hgL
  let B := (d * (K * √L)) ^ 2
  have hB : B ≤ C * γ * blockLength κ γ := by
    have heq : B = ((d * K) ^ 2 * (1 + (j₁ : ℝ))) * γ * blockLength κ γ := by
      dsimp only [B]
      rw [mul_pow, mul_pow, Real.sq_sqrt (hγ.le.trans hγL)]
      dsimp only [L]
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hγ.le) (zero_le_one.trans hh1)
  refine (startup_cell_average_l2 M hn w (r := K * √L) (by positivity) ?_).trans
    (ENNReal.ofReal_le_ofReal hB)
  intro y
  have hyₛ : w + y.1 - w ∈ cellIndex d n (s - 2) := by
    simpa only [add_sub_cancel_left] using y.2
  have hns : n + 2 ≤ s := by omega
  let Q := cellMatrix M.nu_pos hns hyₛ
  change eLpNorm (fun ω ↦ matrixOperatorNorm (Q ω - 1)) 2 M.P.toMeasure ≤ _
  have hQ : Measurable Q :=
    Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ measurable_cellMatrix _ _ _ a b
  let x := latticePt n (w + y.1)
  let U := innerMatrix M.nu_pos (n + 2) x
  have hi₀ : eLpNorm (fun ω ↦ matrixOperatorNorm (innerMatrix M.nu_pos (n + 2) 0 ω - 1)) 2
      M.P.toMeasure ≤ ENNReal.ofReal (Ci * √2 * √L) := by
    have hi := (hinner (n + 2)).2 2 (by norm_num)
    rw [ENNReal.ofReal_ofNat] at hi
    exact hi.trans (ENNReal.ofReal_le_ofReal (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hLi hCi0))
  obtain ⟨hUbounded, hi⟩ := startup_inner_l2_translate M hRot (n + 2) x (hinner _).1 hi₀
  by_cases hg : g = 0
  · have hsn : s = n + 2 := by omega
    have hQU : Q = U := startup_cell_zero_gap M.nu_pos hsn w y.1 hns hyₛ
    rw [hQU]
    refine hi.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)))
    dsimp only [K]
    calc
      Ci * √2 ≤ Ci * √2 + Cd * √2 :=
        le_add_of_nonneg_right (mul_nonneg hCd.le (Real.sqrt_nonneg _))
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  have hg1 : 1 ≤ g := Nat.one_le_iff_ne_zero.mpr hg
  have hm : n + 3 ≤ n + 2 + (g : ℤ) := by omega
  have hy : w + y.1 - w ∈ cellIndex d n (n + 2 + (g : ℤ) - 2) := by
    simpa only [← hs, add_sub_cancel_left] using y.2
  let hD := (Block.blk_cell_geometry hm hy).2
  let T := freshMatrix M (latticePt n w) (n + 2 + (g : ℤ)) g (cube x n) hD
  have hQdef : Q = cellMatrix M.nu_pos (by omega : n + 2 ≤ n + 2 + (g : ℤ)) hy :=
    startup_cell_scale_congr M.nu_pos hs hns _ hyₛ hy
  have hdL : eLpNorm (fun ω ↦ matrixOperatorNorm (Q ω - U ω * (1 + T ω))) 2 M.P.toMeasure ≤
      ENNReal.ofReal (Cd * √2 * √L) := by
    have hd := hdefect γ 2 hrD M hM hRot n g hg1 hgh w (w + y.1) hy 2
      (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 16 * 2)
    simp only [ENNReal.ofReal_ofNat] at hd
    rw [hQdef]
    refine hd.trans ?_
    rw [mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hLi hCd.le)
  obtain ⟨hTm, _, hψ⟩ :=
    (hfresh γ 2 hrF M hM hRot (n + 2 + (g : ℤ)) (latticePt n w) g hg1 hgh).1 (cube x n) hD
  have hT : AEMeasurable T M.P.toMeasure := Proof.recurrence_aemeasurable_sigmaIoc
    (E := Fin d → Fin d → ℝ) hTm
  have htL : eLpNorm (fun ω ↦ matrixOperatorNorm (T ω)) 2 M.P.toMeasure ≤
      ENNReal.ofReal ((2 * √2 * Cf) * √L) := by
    refine (startup_fresh_l2 (r := Cf * √(γ * g)) hT hψ).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hLf (by positivity)
  have hAi : 0 ≤ Ci * √2 * √L := by positivity
  have hAd : 0 ≤ Cd * √2 * √L := by positivity
  have hAf : 0 ≤ (1 + Ci) * ((2 * √2 * Cf) * √L) := by positivity
  have hsum : Ci * √2 * √L + Cd * √2 * √L + (1 + Ci) * ((2 * √2 * Cf) * √L) =
      K * √L := by dsimp only [K]; ring
  exact (startup_operator_l2_add_fresh hQ.aemeasurable hCi0 hUbounded hi hdL htL).trans_eq
    (by rw [← ENNReal.ofReal_add hAi hAd, ← ENNReal.ofReal_add (add_nonneg hAi hAd) hAf, hsum])

end

end IntermittentField.Provider
