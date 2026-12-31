module

public import AnomalousScaling.FirstOrder.Mean.Cells
public import AnomalousScaling.Frozen.Defs.betaAt
import AnomalousScaling.Frozen.inner_smallest_scale
import AnomalousScaling.Fresh.Inner.Moments
import AnomalousScaling.Fresh.Fresh.Law
import AnomalousScaling.Block.Block.Factors
import AnomalousScaling.Block.Block.Matrix
import AnomalousScaling.Block.Block.Shells
import AnomalousScaling.Proof.Recurrence.Sampling
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Probability.Independence.Integration
import AnomalousScaling.Prelim.Pullback.Measurable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Mean inner matrices in the child and grandchild terms

The inner-matrix mean, the centered second moment, and the fresh product in AZ 13:513.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.FirstOrder

/-- The expected inner matrix on any translated cube. -/
theorem integral_innerMatrix_eq_betaAt {d : ℕ} [NeZero d] (M : ABKModel d)
    (hR : IsRotationInvariant M) (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (l : ℤ) (x : Vec d) :
    ∫ ω, innerMatrix M.nu_pos l x ω ∂M.P.toMeasure = (1 + betaAt M l) • (1 : Mat d) := by
  have H := ((inner_smallest_scale d hd cstar hcstar).1 M l M.nu M.nu_pos).2
  have hm := map_envPull M hR (R := 1) (one_mem _) x
  have ha : AEStronglyMeasurable (innerMatrix M.nu_pos l 0) (M.P.toMeasure.map (envPull 1 x)) :=
    hm.symm ▸ (Fresh.integrable_innerMatrix M M.nu_pos l 0).aestronglyMeasurable
  simp_rw [innerMatrix_envPull_translate M.nu_pos l x]
  have He := integral_map (measurable_envPull (1 : Mat d) x).aemeasurable ha
  rw [hm] at He
  exact He.symm.trans H

/-- Centering the inner matrix at its mean preserves the order of its second moment. -/
theorem exists_innerMatrix_centered_moment (d : ℕ) [NeZero d] {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ γ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ (l : ℤ) (x : Vec d),
        (∀ ω, matrixOperatorNorm (innerMatrix M.nu_pos l x ω - (1 + betaAt M l) • 1) ≤ C) ∧
        eLpNorm (fun ω ↦ matrixOperatorNorm (innerMatrix M.nu_pos l x ω - (1 + betaAt M l) • 1))
          2 M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt γ) := by
  obtain ⟨C, γ₀, hC, hγ₀, H⟩ := Fresh.inner_norm_moment d cstar hcstar
  refine ⟨3 * C, γ₀, by linarith only [hC], hγ₀, fun γ M hM hR hγ₀' l x ↦ ?_⟩
  obtain ⟨hβ, H⟩ := H γ M hM hR hγ₀'
  obtain ⟨hbound, hnorm⟩ := H l x
  have hβ : |betaAt M l| ≤ C * Real.sqrt γ := hβ _
  let Q := fun ω ↦ innerMatrix M.nu_pos l x ω
  let F := fun ω ↦ matrixOperatorNorm (Q ω - 1)
  let G := fun ω ↦ matrixOperatorNorm (Q ω - (1 + betaAt M l) • 1)
  have hsum (ω : ℤ → ShellField d) : G ω ≤ F ω + |betaAt M l| := by
    have hsplit : Q ω - (1 + betaAt M l) • (1 : Mat d) = Q ω - 1 + (-betaAt M l) • 1 := by
      rw [add_smul, one_smul, neg_smul]
      abel
    change matrixOperatorNorm (Q ω - (1 + betaAt M l) • 1) ≤ _
    rw [hsplit]
    unfold F matrixOperatorNorm
    rw [map_add]
    refine (norm_add_le _ _).trans_eq ?_
    change matrixOperatorNorm (Q ω - 1) + matrixOperatorNorm ((-betaAt M l) • (1 : Mat d)) =
      matrixOperatorNorm (Q ω - 1) + |betaAt M l|
    rw [Block.blk_matrixOperatorNorm_smul, abs_neg, matrixOperatorNorm_one, mul_one]
  have hsqrt : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.2 (hγ₀'.trans (hγ₀.2.trans (by norm_num)))
  refine ⟨fun ω ↦ (hsum ω).trans ((add_le_add (hbound ω)
    (hβ.trans (mul_le_of_le_one_right (zero_le_one.trans hC) hsqrt))).trans (by linarith only [hC])), ?_⟩
  have hm : Measurable (fun ω ↦ Q ω - (1 + betaAt M l) • (1 : Mat d)) := by
    refine Measurable.of_eval_matrix _ fun a b ↦ ?_
    exact ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp
      (Fresh.measurable_innerMatrix M.nu_pos l x))).sub measurable_const
  have hG : AEStronglyMeasurable G M.P.toMeasure := Block.blk_aestronglyMeasurable_norm hm.aemeasurable
  have hsqrt₂ : Real.sqrt (2 * γ) ≤ 2 * Real.sqrt γ := by
    have hγ : 0 ≤ γ := (hM.1 ▸ M.shellPrefix.gamma_pos).le
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 (by norm_num)) (Real.sqrt_nonneg _)
  have hF : eLpNorm F 2 M.P.toMeasure ≤ ENNReal.ofReal (2 * C * Real.sqrt γ) := by
    have H2 := hnorm 2 (by norm_num)
    rw [ENNReal.ofReal_ofNat] at H2
    refine H2.trans ?_
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hsqrt₂ (zero_le_one.trans hC)).trans_eq (by ring))
  change eLpNorm G 2 M.P.toMeasure ≤ _
  refine (eLpNorm_mono_real hG (fun ω ↦ (Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)).trans_le
    (hsum ω))).trans ?_
  have hadd := eLpNorm_add_le (μ := M.P.toMeasure) (f := F)
    (g := fun _ ↦ |betaAt M l|) (p := 2) one_le_two
  rw [eLpNorm_const' _ (by norm_num) (by simp)] at hadd
  simp only [measure_univ, ENNReal.one_rpow, mul_one, Real.enorm_of_nonneg (abs_nonneg _)] at hadd
  exact hadd.trans ((add_le_add hF (ENNReal.ofReal_le_ofReal hβ)).trans_eq
    (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring))

/-- The fresh matrix is centered and independent of the inner matrix on the child. -/
theorem integral_innerMatrix_mul_one_add_fresh {d : ℕ} [NeZero d]
    (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (x z : Vec d) {L m : ℤ} (hLm : L ≤ m) (D : Set (Vec d))
    (hD : MeasurableSet D ∧ D ⊆ cube x m ∧ 0 < volume D) (a b : Fin d) :
    let Q := innerMatrix M.nu_pos L z
    let T := freshMatrix M x m (m - L).toNat D hD
    Integrable (fun ω ↦ (Q ω * (1 + T ω)) a b) M.P.toMeasure ∧
      (∫ ω, (Q ω * (1 + T ω)) a b ∂M.P.toMeasure) = ∫ ω, Q ω a b ∂M.P.toMeasure := by
  intro Q T
  have hT : Measurable[sigmaIoc M L m] T := by
    have H := (Fresh.freshMatrix_measurable_and_map_neg M x m (m - L).toNat D hD).1
    rwa [show m - ((m - L).toNat : ℤ) = L by omega] at H
  have hQ (a c : Fin d) : Measurable[sigmaLE M L Set.univ] (fun ω ↦ Q ω a c) :=
    measurable_innerMatrix_of M.nu_pos L z
      (fun _ _ i j ↦ measurable_coeffField_entry_sigmaLE M M.nu L (Set.mem_univ _) i j) a c
  have hind : Indep (MeasurableSpace.comap T inferInstance) (sigmaLE M L Set.univ) M.P.toMeasure :=
    indep_of_indep_of_le_left (indep_of_indep_of_le_right
      (Block.blk_indep_shellSigma M (S := Set.Ioc L m) (T := Set.Iic L)
        (Set.Iic_disjoint_Ioc le_rfl).symm)
      (Block.blk_sigmaLE_le_shellSigma M L Set.univ)) hT.comap_le
  have h (c : Fin d) : Integrable (fun ω ↦ Q ω a c * T ω c b) M.P.toMeasure ∧
      (∫ ω, Q ω a c * T ω c b ∂M.P.toMeasure) = 0 := by
    let Tcb : Mat d →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ c b).toContinuousLinearMap
    let Qac : Mat d →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ a c).toContinuousLinearMap
    have hQint : Integrable (fun ω ↦ Q ω a c) M.P.toMeasure :=
      Qac.integrable_comp (Fresh.integrable_innerMatrix M M.nu_pos L z)
    have hTint := Block.blk_fresh_centred M hM x m (m - L).toNat D hD c b
    have hI : IndepFun (fun ω ↦ Q ω a c) (fun ω ↦ T ω c b) M.P.toMeasure :=
      (Proof.recurrence_indepFun_sigmaLE hind (hQ a c)).symm.comp measurable_id Tcb.continuous.measurable
    refine ⟨hI.integrable_mul hQint hTint.1, ?_⟩
    rw [hI.integral_fun_mul_eq_mul_integral hQint.aestronglyMeasurable hTint.1.aestronglyMeasurable,
      hTint.2, mul_zero]
  let L_ab : Mat d →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap
  have hQi : Integrable (fun ω ↦ Q ω a b) M.P.toMeasure :=
    L_ab.integrable_comp (Fresh.integrable_innerMatrix M M.nu_pos L z)
  have he (ω : ℤ → ShellField d) : (Q ω * (1 + T ω)) a b =
      Q ω a b + ∑ c, Q ω a c * T ω c b := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
  have hP := integrable_finsetSum Finset.univ fun c _ ↦ (h c).1
  refine ⟨(hQi.add hP).congr (.of_forall fun ω ↦ (he ω).symm), ?_⟩
  simp_rw [he]
  rw [integral_add hQi hP, integral_finsetSum _ fun c _ ↦ (h c).1,
    Finset.sum_eq_zero (fun c _ ↦ (h c).2), add_zero]

end AnomalousScaling.FirstOrder
