module

public import AnomalousScaling.Ext.Decor.Cutoff
public import AnomalousScaling.Proof.Recurrence.Observations
public import AnomalousScaling.Frozen.Defs.meanSlope
import AnomalousScaling.Proof.Recurrence.LinearIdentity
import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.Block.Block.Matrix
import AnomalousScaling.Prelim.Pullback.Measurable
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The scalar mean of the cutoff test

At the identity the test has trace `|x|^p`. The grandchild averages have
a common law, so averaging against the expected slopes reads out the
scalar mean from AZ Theorem 3.15. This includes order one.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Decor

variable {d : ℕ} {n L' L m : ℤ}

private theorem decor_at_identity (p : ℝ) (x : Vec d) :
    cutoffSlopeTest p x 1 = vecNorm x ^ (p - 2) • Matrix.vecMulVec x x := by
  have hχ := (slopeCutoff_bounds (1 : Mat d)).2.1 (by
    simp [matrixFrobeniusNorm, matrixFrobeniusNormSq])
  have hx : matVecMul (matTranspose (1 : Mat d)) x = x := by
    change (1 : Mat d).transpose.mulVec x = x
    rw [Matrix.transpose_one, Matrix.one_mulVec]
  ext i j
  simp only [cutoffSlopeTest, hχ, Proof.recurrenceTest, hx,
    Proof.recurrenceVectorPower, Matrix.vecMulVec_apply, Matrix.smul_apply, PiLp.smul_apply,
    smul_eq_mul, one_mul]
  change x i * (vecNorm x ^ (p - 2) * x j) = _
  ring

private theorem decor_rpow_mul_sq {p : ℝ} (hp : 0 < p) (x : Vec d) :
    vecNorm x ^ (p - 2) * vecNorm x ^ 2 = vecNorm x ^ p := by
  rcases (vecNorm_nonneg x).eq_or_lt with h | h
  · rw [← h, Real.zero_rpow hp.ne']
    simp
  rw [← Real.rpow_natCast, ← Real.rpow_add h]
  congr 1
  push_cast
  ring

private theorem decor_pair_identity_one {p : ℝ} (hp : 0 < p) (x : Vec d) :
    matInner (cutoffSlopeTest p x 1) 1 = vecNorm x ^ p := by
  rw [decor_at_identity]
  have h (y : Vec d) : matVecMul (matTranspose (1 : Mat d)) y = y := by
    change (1 : Mat d).transpose.mulVec y = y
    rw [Matrix.transpose_one, Matrix.one_mulVec]
  have he : vecNorm x ^ (p - 2) • Matrix.vecMulVec x x =
      Matrix.vecMulVec x (vecNorm x ^ (p - 2) • x) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he, Proof.matInner_vecMulVec, h, vecDot_smul_left, ← vecNormSq,
    ← vecNorm_sq_eq_vecNormSq, decor_rpow_mul_sq hp]

private theorem decor_identity_norm_le {p : ℝ} (hp : 0 < p) (x : Vec d) :
    matrixOperatorNorm (cutoffSlopeTest p x 1) ≤ vecNorm x ^ p := by
  rw [decor_at_identity]
  have h := Proof.matrixOperatorNorm_vecMulVec_le x x
  rw [Block.blk_matrixOperatorNorm_smul, abs_of_nonneg (Real.rpow_nonneg (vecNorm_nonneg x) _)]
  rw [← decor_rpow_mul_sq hp, pow_two]
  exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (vecNorm_nonneg x) _)

private noncomputable def decorCellTest (p : ℝ) (e' : Vec d) (A : Mat d) : Mat d :=
  cutoffSlopeTest p (matVecMul (matTranspose A) e') 1

private theorem decor_measurable_cellTest {p : ℝ} (hp : 0 < p) (e' : Vec d) :
    Measurable (decorCellTest p e') := by
  let obs (Q : Mat d) := matVecMul (matTranspose Q) e'
  have hentry (i j : Fin d) : Measurable (fun Q : Mat d ↦ Q i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hX : Measurable obs := by
    refine Measurable.of_eval fun i ↦ ?_
    change Measurable (fun Q : Mat d ↦ ∑ j : Fin d, Q j i * e' j)
    exact Finset.measurable_fun_sum _ fun j _ ↦ (hentry j i).mul_const (e' j)
  let pair (Q : Mat d) : Vec d × Mat d := (obs Q, 1)
  have hpair : Measurable pair := hX.prodMk measurable_const
  have htest := measurable_cutoffSlopeTest (d := d) hp
  change Measurable ((fun z : Vec d × Mat d ↦ cutoffSlopeTest p z.1 z.2) ∘ pair)
  exact htest.comp hpair

private theorem decor_integrable_cellTest (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    {i : pairIndex d n L' L m} (y : pairCells d n L' i.1) {p : ℝ} (hp : 0 < p) (e' : Vec d)
    (h : Integrable (fun w ↦ vecNorm (obsGrand M hs e' y w) ^ p) M.P.toMeasure) :
    Integrable (fun w ↦ decorCellTest p e' (grandCell M hs y w)) M.P.toMeasure := by
  let : NeZero d := neZero_of_model M
  have hm := (decor_measurable_cellTest hp e').comp (Measurable.of_eval_matrix (grandCell M hs y)
    fun a b ↦ measurable_cellMatrix M.nu_pos hs.1 y.2 a b)
  refine Integrable.of_eval fun a ↦ Integrable.of_eval fun b ↦ ?_
  refine h.mono' ((hm.eval_matrix (i := a) (j := b)).aestronglyMeasurable) (ae_of_all _ fun w ↦ ?_)
  exact (abs_entry_le_matrixOperatorNorm _ a b).trans (decor_identity_norm_le hp _)

private noncomputable def decorPairLeft (B : Mat d) : Mat d →L[ℝ] ℝ :=
  ((Matrix.traceLinearMap (Fin d) ℝ ℝ).comp
    ((LinearMap.mulRight ℝ B).comp
      (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℝ ℝ).toLinearMap)).toContinuousLinearMap

private theorem decor_cellTest_mean (M : ABKModel d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 256) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    {e e' : Vec d} (he : vecNorm e = 1) (he' : vecNorm e' = 1)
    {p : ℝ} (hp : 0 < p) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i j : pairIndex d n L' L m)
    (h : ∀ (k : pairIndex d n L' L m) (y : pairCells d n L' k.1),
      Integrable (fun w ↦ decorCellTest p e' (grandCell M hs y w)) M.P.toMeasure)
    (B : Mat d) :
    let μ := M.P.toMeasure
    let T₀ := (Nat.card (pairCells d n L' j.1) : ℝ)⁻¹ •
      ∑ᶠ y : pairCells d n L' j.1, integral μ (fun w ↦ decorCellTest p e' (grandCell M hs y w))
    cellAvg _ (fun y ↦ integral μ (fun w ↦
      matInner (decorCellTest p e' (grandCell M hs (i := i) y w)) B)) = matInner T₀ B := by
  classical
  intro μ T₀
  let pairWith := decorPairLeft B
  let F (A : Mat d)  := pairWith (decorCellTest p e' A)
  have hF : Measurable F := pairWith.continuous.measurable.comp (decor_measurable_cellTest hp e')
  have hFi (k : pairIndex d n L' L m) (y : pairCells d n L' k.1) :
      Integrable (fun w ↦ F (grandCell M hs y w)) μ := pairWith.integrable_comp (h k y)
  let : Finite (pairCells d n L' i.1) := Proof.finite_pairCells i.1
  let : Finite (pairCells d n L' j.1) := Proof.finite_pairCells j.1
  let : Fintype (pairCells d n L' j.1) := Fintype.ofFinite _
  have law (k : pairIndex d n L' L m) := Proof.recurrence_grandCellAvg_map M hγ hcstar hM hR he he' hs k hF
  have hid (ν : Measure ℝ) : AEStronglyMeasurable (fun x : ℝ ↦ x) ν :=
    continuous_id.aestronglyMeasurable
  have hEq := congrArg (fun ν : Measure ℝ ↦ integral ν (fun x ↦ x))
    ((law i).2.2.trans (law j).2.2.symm)
  rw [integral_map (law i).1 (hid _), integral_map (law j).1 (hid _),
    Proof.recurrence_integral_cellAvg (hFi i), Proof.recurrence_integral_cellAvg (hFi j)] at hEq
  change cellAvg _ (fun y ↦ integral μ (fun w ↦ F (grandCell M hs (i := i) y w))) = pairWith T₀
  rw [hEq]
  simp only [T₀, finsum_eq_sum_of_fintype, map_smul, map_sum, F,
    cellAvg, div_eq_inv_mul, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun y _ ↦ pairWith.integral_comp_comm (h j y)

/-- The cutoff identity test paired with the mean slopes gives the scalar mean term. -/
theorem cutoffSlopeTest_identity_mean
    (M : ABKModel d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 256) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    {e e' : Vec d} (he : vecNorm e = 1) (he' : vecNorm e' = 1)
    {p : ℝ} (hp : 0 < p) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (hS : let _ := neZero_of_model M; structureFunction M n e e' p L' < ⊤)
    (K : pairIndex d n L' L m → Mat d)
    (hK : (Nat.card (pairIndex d n L' L m) : ℝ)⁻¹ • (∑ᶠ i, K i) =
      meanSlope M hs • (1 : Mat d)) :
    let _ := neZero_of_model M
    pairCellAvg (fun i y ↦
      ∫ ω, matInner (cutoffSlopeTest p (obsGrand M hs e' y ω) 1) (K i) ∂M.P.toMeasure) =
      meanSlope M hs * (structureFunction M n e e' p L').toReal := by
  classical
  let : NeZero d := neZero_of_model M
  let I := pairIndex d n L' L m
  let : Finite I := Proof.finite_pairIndex d n L' L m
  let : Fintype I := Fintype.ofFinite I
  let i₀ : I := Classical.choice (Proof.recurrence_nonempty_pairIndex d n L' L m)
  let μ := M.P.toMeasure
  let T (Q : Mat d) := decorCellTest p e' Q
  have hObs (i : I) := Proof.recurrence_grand_moments_of_pos M hγ hcstar hM hR he he' hp hs hS i
  have hTInt (i : I) (y : pairCells d n L' i.1) :
      Integrable (fun w ↦ T (grandCell M hs y w)) μ :=
    decor_integrable_cellTest M hs y hp e' ((hObs i).1 y)
  let T₀ : Mat d := (Nat.card (pairCells d n L' i₀.1) : ℝ)⁻¹ •
    ∑ᶠ y : pairCells d n L' i₀.1, integral μ (fun w ↦ T (grandCell M hs y w))
  have havg (i : I) (B : Mat d) :
      cellAvg _ (fun y ↦ integral μ (fun w ↦ matInner (T (grandCell M hs (i := i) y w)) B)) =
        matInner T₀ B :=
    decor_cellTest_mean M hγ hcstar hM hR he he' hp hs i i₀ hTInt B
  let R : Mat d →ₗ[ℝ] ℝ :=
    (Matrix.traceLinearMap (Fin d) ℝ ℝ).comp (LinearMap.mulLeft ℝ (matTranspose T₀))
  have hRone : R 1 = (structureFunction M n e e' p L').toReal := by
    change matInner T₀ 1 = _
    rw [← havg i₀ 1]
    have htrace (y : pairCells d n L' i₀.1) (w : ℤ → ShellField d) :
        matInner (T (grandCell M hs y w)) 1 = vecNorm (obsGrand M hs e' y w) ^ p :=
      decor_pair_identity_one hp _
    simp_rw [htrace]
    exact (hObs i₀).2
  change pairCellAvg (fun i y ↦ integral μ (fun w ↦
    matInner (T (grandCell M hs y w)) (K i))) = _
  rw [Proof.pairCellAvg_eq_pairAvg]
  simp_rw [havg]
  change (∑ᶠ i : I, R (K i)) / (Nat.card I : ℝ) = _
  rw [finsum_eq_sum_of_fintype] at hK ⊢
  calc
    _ = R ((Nat.card I : ℝ)⁻¹ • ∑ i : I, K i) := by
      rw [map_smul, map_sum, smul_eq_mul, div_eq_inv_mul]
    _ = _ := by rw [hK, map_smul, hRone, smul_eq_mul]

end AnomalousScaling.Decor
