module

public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Frozen.Defs.obsGrand
public import AnomalousScaling.Frozen.Defs.laggedFactor
import AnomalousScaling.Ext.Fresh.Field
import AnomalousScaling.Ext.Range.Block
import AnomalousScaling.Ext.Step.CellAlgebra
import AnomalousScaling.Ext.Step.Exceptional
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Proof.Recurrence.Sampling
import AnomalousScaling.Proof.Recurrence.FreshBlock
import AnomalousScaling.Fresh.Vector.Moments
import Algsuperdiff.Assumptions.ShellField.J2Observable

/-! # The exceptional set of the AZ lagged factor

Both factors have sub-Gaussian increments. Independence of the lagged factor
from the lower shells then controls restriction of the grandchild weight.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Step

open AnomalousScaling.Root

private theorem step_measurable_frobenius_sub_one {d : ℕ} :
    Measurable (fun A : Mat d ↦ matrixFrobeniusNorm (A - 1)) := by
  apply Real.continuous_sqrt.measurable.comp
  unfold matrixFrobeniusNormSq
  exact Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦
    (((Matrix.measurable_apply (i := i) (j := j)).sub_const ((1 : Mat d) i j)).pow_const 2)

private theorem step_lagged_measure_from_psi {d : ℕ} {n L' L m : ℤ} (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
    (hd : 2 ≤ d) {K γ h p : ℝ} (hK : 0 < K) (hγ : 0 < γ) (hh : 0 < h) :
    let t : ℝ := 1 / (32 * d)
    let A ω := matrixOperatorNorm (freshMatrix M (latticePt n i.1.1) L (L - L').toNat
      (cube (latticePt n i.1.2) (L' - 2)) (subcube_subset_cube (by omega) hs.2.1 i.2.2) ω)
    let B ω := matrixOperatorNorm (blockFresh M hs i ω)
    AEMeasurable (fun ω ↦ ‖A ω‖) M.P.toMeasure →
    AEMeasurable (fun ω ↦ ‖B ω‖) M.P.toMeasure →
    SubGaussian.psi2Norm A M.P.toMeasure ≤ ENNReal.ofReal (K * Real.sqrt (γ * h)) →
    SubGaussian.psi2Norm B M.P.toMeasure ≤ ENNReal.ofReal (K * Real.sqrt (γ * h)) →
    Real.exp (-(t ^ 2 / (4 * K ^ 2)) / (γ * h)) ≤ γ ^ p →
    M.P.toMeasure {ω | 1 / 8 < matrixFrobeniusNorm (laggedFactor M hs i ω - 1)} ≤
      ENNReal.ofReal (4 * γ ^ p) := by
  intro t A B hAm hBm hA hB hpay
  have ht : 0 < t := by dsimp [t]; positivity
  have hcover : {ω | 1 / 8 < matrixFrobeniusNorm (laggedFactor M hs i ω - 1)} ⊆
      {ω | t < ‖A ω‖} ∪ {ω | t < ‖B ω‖} := by
    intro ω hω
    by_contra hn
    simp only [A, B, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt,
      Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)] at hn
    exact (not_lt_of_ge (step_lagged_product_on_plateau (by omega) _ _ hn.1 hn.2)) hω
  exact (step_exceptional_measure_of_fresh_factors hAm hBm hK hγ hh ht hA hB hcover).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpay (by norm_num)))

private theorem step_scaled_fresh_psi {d : ℕ} (M : ABKModel d)
    {C γ : ℝ} (hC : 1 ≤ C) (hγ : 0 < γ) {h g J₀ : ℕ} (hg : g ≤ J₀ * h)
    {l : ℤ} {F : (ℤ → ShellField d) → Mat d} (hFm : Measurable[sigmaIoc M (l - g) l] F)
    (hF : SubGaussian.psi2Norm (fun ω ↦ matrixOperatorNorm (F ω)) M.P.toMeasure ≤
      ENNReal.ofReal (C * Real.sqrt (γ * g))) :
    AEMeasurable (fun ω ↦ ‖matrixOperatorNorm (F ω)‖) M.P.toMeasure ∧
      SubGaussian.psi2Norm (fun ω ↦ matrixOperatorNorm (F ω)) M.P.toMeasure ≤
        ENNReal.ofReal ((C * Real.sqrt J₀) * Real.sqrt (γ * h)) := by
  have hle : sigmaIoc M (l - g) l ≤ completedSigma M :=
    completion_le_completedSigma M (iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le)
  have hmeas : Measurable[completedSigma M] (fun ω ↦ ‖matrixOperatorNorm (F ω)‖) := by
    let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
    have hh : Measurable F := hFm.mono hle le_rfl
    exact (ShellField.continuous_matrixOperatorNorm.measurable.comp hh).norm
  refine ⟨NullMeasurable.aemeasurable hmeas, hF.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg J₀)]
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) (zero_le_one.trans hC)
  have hgR : (g : ℝ) ≤ ↑J₀ * ↑h := by exact_mod_cast hg
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hgR hγ.le

private theorem step_lagged_measure_from_fresh {d : ℕ} {n L' L m : ℤ} (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (hd : 2 ≤ d)
    {C γ κ p : ℝ} (hC : 1 ≤ C) (hγ : 0 < γ) {h J j J₀ : ℕ} (hhn : 1 ≤ h)
    (hj : 2 * J + 2 ≤ j) (hJ₀ : J₀ = j + J + 1) (hh : (h : ℤ) = blockLength κ γ)
    (hm : m - L = blockLength κ γ) (hL : L - L' = (j : ℤ) * blockLength κ γ)
    (hf : ∀ (l : ℤ) (x : Vec d) (g : ℕ), 1 ≤ g → g ≤ J₀ * h →
      ∀ (D : Set (Vec d)) (hD : MeasurableSet D ∧ D ⊆ cube x l ∧ 0 < volume D),
        Measurable[sigmaIoc M (l - g) l] (freshMatrix M x l g D hD) ∧
        SubGaussian.psi2Norm (fun ω ↦ matrixOperatorNorm (freshMatrix M x l g D hD ω))
          M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (γ * g)))
    (hpay : Real.exp (-((1 / (32 * d : ℝ)) ^ 2 / (4 * (C * Real.sqrt J₀) ^ 2)) / (γ * h)) ≤ γ ^ p) :
    M.P.toMeasure {ω | 1 / 8 < matrixFrobeniusNorm (laggedFactor M hs i ω - 1)} ≤
      ENNReal.ofReal (4 * γ ^ p) := by
  let K := C * Real.sqrt J₀
  have hhR : (0 : ℝ) < h := Nat.cast_pos.mpr hhn
  have hK : 0 < K := by
    have hJ₀' : 0 < J₀ := by omega
    dsimp [K]
    positivity
  let g := (L - L').toNat
  have hg : (g : ℤ) = (j * h : ℕ) := by
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ L - L'), hL, ← hh, Nat.cast_mul]
  have hgEq : g = j * h := by exact_mod_cast hg
  have hj₁ : 1 ≤ j := by omega
  have hg₁ : 1 ≤ g := hgEq ▸ Nat.mul_pos hj₁ hhn
  have hg₂ : g ≤ J₀ * h := hgEq ▸ Nat.mul_le_mul_right h (by omega)
  have hchild := subcube_subset_cube (n := n) (k := L') (k' := L' - 2) (l := L)
    (v := i.1.2) (x := i.1.1) (sub_le_self L' (by norm_num)) hs.2.1 i.2.2
  obtain ⟨hAm, hA⟩ := hf L (latticePt n i.1.1) g hg₁ hg₂ _ hchild
  have hh₂ : h ≤ J₀ * h := by
    simpa only [one_mul] using Nat.mul_le_mul_right h (show 1 ≤ J₀ by omega)
  obtain ⟨hQ, _, _, hQeq⟩ := AnomalousScaling.Proof.recurrence_blockFresh_geometry M hs i h (hm.trans hh.symm)
  obtain ⟨hBm, hB⟩ := hf m (latticePt n 0) h hhn hh₂ _ hQ
  obtain ⟨hAmeas, hA⟩ := step_scaled_fresh_psi M hC hγ hg₂ hAm hA
  obtain ⟨hBmeas, hB⟩ := step_scaled_fresh_psi M hC hγ hh₂ hBm hB
  rw [hQeq] at hBmeas hB
  exact step_lagged_measure_from_psi M hs i hd hK hγ hhR hAmeas hBmeas hA hB hpay

/-- The bad event for the actual lagged matrix has probability at most four
times the intensity to order p, after shrinking the intensity threshold. -/
theorem step_lagged_exceptional_measure (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ → p ≤ 2 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n L' L m : ℤ, m - L = blockLength κ γ → L - L' = j * blockLength κ γ →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
      M.P.toMeasure {ω | 1 / 8 < matrixFrobeniusNorm (laggedFactor M hs i ω - 1)} ≤
        ENNReal.ofReal (4 * γ ^ p) := by
  obtain ⟨J₁, hf⟩ := fresh_field_of_one_le d hd cstar hcstar κ hκ
  refine ⟨J₁, fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  obtain ⟨C, c₀, hC, hc₀, hc₀₁, hf⟩ := hf J j J₀ hJ hj hJ₀
  refine ⟨c₀, hc₀, hc₀₁, fun c hc hcc ↦ ?_⟩
  obtain ⟨γf, hγf, hγfmax, hf⟩ := hf c hc hcc
  let t : ℝ := 1 / (32 * d)
  let K := C * Real.sqrt J₀
  have hK : 0 < K := by
    have hJ₀' : 0 < J₀ := by omega
    dsimp [K]
    positivity
  let a := t ^ 2 / (4 * K ^ 2)
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨γh, hγh, _, hsmall⟩ := Range.exists_block_length_threshold hκ.1
    1 (a := 1) one_pos 2 (show 0 < a / 4 by positivity)
  refine ⟨min γf γh, lt_min hγf hγh, (min_le_left _ _).trans hγfmax, ?_⟩
  intro γ p hγp hp₂ M hM hR n L' L m hm hL hs i
  have hf' := hf γ p ⟨hγp.1, hγp.2.1.trans (min_le_left _ _), hγp.2.2⟩ M hM hR
  let h := (blockLength κ γ).toNat
  have hh : (h : ℤ) = blockLength κ γ := Int.toNat_of_nonneg
    (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  obtain ⟨hh₁, hsmall'⟩ := hsmall γ hγp.1 (hγp.2.1.trans (min_le_right _ _)) h hh
  have hhn : 1 ≤ h := by exact_mod_cast hh₁
  have hpay : Real.exp (-a / (γ * h)) ≤ γ ^ p := by
    apply step_exp_block_tail_le_rpow hκ.1 hγp.1
      (hγp.2.1.trans ((min_le_left _ _).trans (hγfmax.trans (by norm_num))))
      hhn hh hp₂
    rw [Real.rpow_one, Real.rpow_two] at hsmall'
    linarith only [hsmall']
  exact step_lagged_measure_from_fresh M hs i hd hC hγp.1 hhn
    hj hJ₀ hh hm hL (fun l x g hg hgc D hD ↦ by
      have hgf : (g : ℤ) ≤ J₀ * blockLength κ γ := by rw [← hh]; exact_mod_cast hgc
      have H := (hf' l x g hg hgf).1 D hD
      exact ⟨H.1, H.2.2⟩) hpay

/-- The grandchild moment on the exceptional set is precisely its full
moment multiplied by the probability of the set. -/
theorem step_lagged_restricted_grand_moment {d : ℕ} {n L' L m : ℤ} (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (e' : Vec d) (p : ℝ)
    (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :
    let B := {ω | 1 / 8 < matrixFrobeniusNorm (laggedFactor M hs i ω - 1)}
    MeasurableSet[completedSigma M] B ∧
      (∫ ω in B, vecNorm (obsGrand M hs e' y ω) ^ p ∂completedLaw M) =
        M.P.toMeasure.real B * ∫ ω, vecNorm (obsGrand M hs e' y ω) ^ p ∂completedLaw M := by
  intro B
  let G := MeasurableSpace.comap (laggedFactor M hs i) (inferInstance : MeasurableSpace (Mat d))
  let η := obsGrand M hs e' y
  let H := MeasurableSpace.comap η (inferInstance : MeasurableSpace (Vec d))
  have hIoc : sigmaIoc M L' m ≤ completedSigma M :=
    completion_le_completedSigma M (iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le)
  have hblock := AnomalousScaling.Block.block_factors_indep_past M hs i
  have hG : G ≤ completedSigma M := hblock.2.1.comap_le.trans hIoc
  have hObs := (AnomalousScaling.Block.block_observations_measurable M hs i e').2
  have hη : Measurable[sigmaLE M L' (cube (latticePt n i.1.2) L')] η :=
    (measurable_pi_apply y).comp hObs
  have hH : H ≤ completedSigma M := hη.comap_le.trans (sigmaLE_le_completedSigma M _ _)
  have hind : @Indep _ G H (completedSigma M) (completedLaw M) :=
    (IndepFun_iff_Indep _ _ _).1 (AnomalousScaling.Proof.recurrence_indepFun_sigmaLE hblock.2.2.2 hη)
  have hB : MeasurableSet[G] B :=
    ⟨{A | 1 / 8 < matrixFrobeniusNorm (A - 1)},
      measurableSet_lt measurable_const step_measurable_frobenius_sub_one, rfl⟩
  have hpow : Measurable[H] (fun ω ↦ vecNorm (η ω) ^ p) :=
    (AnomalousScaling.Fresh.Vector.continuous_euclideanVecNorm.measurable.comp
      (comap_measurable η)).pow_const _
  exact ⟨hG _ hB, step_setIntegral_eq_mul_of_indep (mΩ := completedSigma M) (μ := completedLaw M)
    hG hH hind hB hpow⟩

end AnomalousScaling.Step
