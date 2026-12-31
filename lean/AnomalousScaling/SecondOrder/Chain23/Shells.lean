module

public import AnomalousScaling.SecondOrder.Chain1.Weight
import AnomalousScaling.Fresh.Fresh.Law
import AnomalousScaling.SecondOrder.Slopes.Data
public import AnomalousScaling.Block.Block.Shells
public import AnomalousScaling.FirstOrder.OneShell12.ConditionalNorm
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.SecondOrder.Slopes.Conditional
import Mathlib.Probability.Independence.Integration

/-!
# Shell measurability and independence in the chain

The previous fresh matrix only uses shells in the band between its two scales.
The previous remainder uses only shells up to its upper scale. These facts
permit the factorizations of the weights at AZ `sections/11-second-order.tex:221,239`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.FirstOrder
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

variable {d : ℕ}

/-- Shell measurability of the fresh matrix of a chain cell. -/
theorem so_chain_fresh_measurable [NeZero d] (M : ABKModel d) {n k l : ℤ}
    (hk : n + 2 ≤ k) (hkl : k ≤ l) (y : Fin d → ℤ) :
    Measurable[sigmaIoc M k l] (soFresh M hk hkl y) := by
  have H := (Fresh.freshMatrix_measurable_and_map_neg M _ _ (l - k).toNat _ (soFresh_domain hk hkl y)).1
  change Measurable[sigmaIoc M (l - ((l - k).toNat : ℤ)) l] (soFresh M hk hkl y) at H
  rwa [Int.toNat_of_nonneg (sub_nonneg.2 hkl), sub_sub_cancel] at H

/-- The shells up to `a`, in any window, are among the shells up to `l ≥ a`. -/
theorem so_sigmaLE_le_shells (M : ABKModel d) {a l : ℤ} (hal : a ≤ l) :
    sigmaLE M a Set.univ ≤ Block.blkShellSigma M (Set.Iic l) :=
  (Block.blk_sigmaLE_le_shellSigma M a Set.univ).trans
    (Block.blk_shellSigma_mono M (Set.Iic_subset_Iic.2 hal))

/-- The cell vector is measurable for the shells up to its scale. -/
theorem so_eta_measurable [NeZero d] (M : ABKModel d) {n l : ℤ} (hl : n + 2 ≤ l) (e' : Vec d)
    (y : Fin d → ℤ) : Measurable[sigmaLE M l Set.univ] (soEta M hl e' y) := by
  let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M l Set.univ
  refine Measurable.of_eval fun j ↦ ?_
  change Measurable (fun ω ↦ ∑ i, cellMatrix M.nu_pos hl (sub_soCentre_mem hl y) ω i j * e' i)
  refine Finset.measurable_sum _ fun i _ ↦ Measurable.mul_const ?_ _
  exact (measurable_cellMatrix_sigmaLE M M.nu_pos hl (sub_soCentre_mem hl y) i j).mono
    (sup_le_sup_right (iSup₂_mono fun _ _ ↦ biSup_mono fun _ _ ↦ Set.mem_univ _) _) le_rfl

/-- The remainder `v - (1 + T)ᵗ u` of two vectors of the shells up to `l` is measurable for these
shells. -/
theorem so_vec_rem_measurable (M : ABKModel d) {n k l : ℤ}
    (hk : n + 2 ≤ k) (hkl : k ≤ l) (y : Fin d → ℤ) {v u : (ℤ → ShellField d) → Vec d}
    (hv : Measurable[Block.blkShellSigma M (Set.Iic l)] v)
    (hu : Measurable[Block.blkShellSigma M (Set.Iic l)] u) :
    Measurable[Block.blkShellSigma M (Set.Iic l)]
      (fun ω ↦ v ω - matVecMul (matTranspose (1 + soFresh M hk hkl y ω)) (u ω)) := by
  have : NeZero d := neZero_of_model M
  have hT := (so_chain_fresh_measurable M hk hkl y).mono
    (Block.blk_shellSigma_mono M (T := Set.Iic l) fun _ hz ↦ hz.2) le_rfl
  let : MeasurableSpace (ℤ → ShellField d) := Block.blkShellSigma M (Set.Iic l)
  refine Measurable.of_eval fun j ↦ ?_
  change Measurable (fun ω ↦ v ω j -
    ∑ i, ((1 : Mat d) i j + soFresh M hk hkl y ω i j) * u ω i)
  exact ((measurable_pi_apply j).comp hv).sub (Finset.measurable_sum _ fun i _ ↦
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hT)).const_add _ |>.mul
      ((measurable_pi_apply i).comp hu))

/-- The norm of the previous remainder is measurable for the lower block of shells. -/
theorem so_chain_rem_norm_measurable [NeZero d] (M : ABKModel d) {n k l : ℤ}
    (hk : n + 2 ≤ k) (hkl : k ≤ l) (e' : Vec d) (y : Fin d → ℤ) :
    Measurable[Block.blkShellSigma M (Set.Iic l)]
      (fun ω ↦ ENNReal.ofReal (vecNorm (soRem M hk hkl e' y ω))) :=
  ENNReal.measurable_ofReal.comp (rootNear_continuous_vecNorm.measurable.comp
    (so_vec_rem_measurable M hk hkl y
      ((so_eta_measurable M (hk.trans hkl) e' y).mono (so_sigmaLE_le_shells M le_rfl) le_rfl)
      ((so_eta_measurable M hk e' y).mono (so_sigmaLE_le_shells M hkl) le_rfl)))

/-- Nonnegative functions of two disjoint shell bands factor under the completed law. -/
theorem so_chain_lintegral_shells_mul (M : ABKModel d) {I J : Set ℤ} (hIJ : Disjoint I J)
    {F H : (ℤ → ShellField d) → ℝ≥0∞}
    (hF : Measurable[Block.blkShellSigma M I] F)
    (hH : Measurable[Block.blkShellSigma M J] H) :
    (∫⁻ ω, F ω * H ω ∂completedLaw M) =
      (∫⁻ ω, F ω ∂completedLaw M) * (∫⁻ ω, H ω ∂completedLaw M) := by
  have hind : @Indep _ (Block.blkShellSigma M I) (Block.blkShellSigma M J)
      (completedSigma M) (completedLaw M) := by
    refine (Indep_iff _ _ _).2 fun s t hs ht ↦ ?_
    exact (Indep_iff _ _ _).1 (Block.blk_indep_shellSigma M hIJ) s t hs ht
  have hF' := hF.mono (completion_le_completedSigma M (shellsSigma_le_pi I)) le_rfl
  have hH' := hH.mono (completion_le_completedSigma M (shellsSigma_le_pi J)) le_rfl
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' hF'.aemeasurable hH'.aemeasurable
    (indep_of_indep_of_le_right (indep_of_indep_of_le_left hind hF.comap_le) hH.comap_le)

/-- The factor containing the two fresh weights in the conditional Hölder inequality. -/
theorem so_chain_cond_weight_le (M : ABKModel d) {a k L' m : ℤ} (hak : a ≤ k) (hk : k ≤ L') (hLm : L' ≤ m)
    {U V : (ℤ → ShellField d) → ℝ≥0∞}
    (hU : Measurable[sigmaIoc M L' m] U) (hV : Measurable[sigmaIoc M a k] V)
    {C : ℝ≥0∞} (hC : 1 ≤ C)
    (hU₄ : (∫⁻ ω, U ω ^ (4 : ℝ) ∂completedLaw M) ≤ C)
    (hV₄ : (∫⁻ ω, V ω ^ (4 : ℝ) ∂completedLaw M) ≤ C) :
    @foCondNorm _ (completedSigma M) (sigmaLE M a Set.univ) (completedLaw M) 4
        (fun ω ↦ U ω * V ω) ≤ᵐ[completedLaw M] fun _ ↦ C := by
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  have ha := sigmaLE_le_completedSigma M a Set.univ
  have hUV : Measurable[sigmaIoc M a m] (fun ω ↦ U ω * V ω) :=
    (hU.mono (Block.blk_shellSigma_mono M (S := Set.Ioc L' m) (T := Set.Ioc a m)
      fun _ hz ↦ ⟨hak.trans_lt (hk.trans_lt hz.1), hz.2⟩) le_rfl).mul
      (hV.mono (Block.blk_shellSigma_mono M (S := Set.Ioc a k) (T := Set.Ioc a m)
        fun _ hz ↦ ⟨hz.1, hz.2.trans (hk.trans hLm)⟩) le_rfl)
  have hW := hUV.mono (completion_le_completedSigma M (shellsSigma_le_pi (Set.Ioc a m))) le_rfl
  have hind := so_indep_sigmaIoc M a m hUV.comap_le
  have h := so_condNorm_indep ha hW hind (show (0 : ℝ) < 4 by norm_num)
  filter_upwards [h] with ω hω
  rw [hω, so_eLpNorm_ofReal hW.aemeasurable (show (0 : ℝ) < 4 by norm_num)]
  have he (ω : ℤ → ShellField d) : (U ω * V ω) ^ (4 : ℝ) = U ω ^ (4 : ℝ) * V ω ^ (4 : ℝ) :=
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
  simp only [he]
  rw [so_chain_lintegral_shells_mul M
    (Set.disjoint_left.2 fun _ (hu : _ ∈ Set.Ioc L' m) (hv : _ ∈ Set.Ioc a k) ↦ (not_lt_of_ge (hv.2.trans hk)) hu.1)
    (hU.pow_const (4 : ℝ)) (hV.pow_const (4 : ℝ))]
  refine (ENNReal.rpow_le_rpow (mul_le_mul' hU₄ hV₄) (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans ?_
  rw [show C * C = C ^ (2 : ℝ) by rw [ENNReal.rpow_two, pow_two], ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
  exact (ENNReal.rpow_le_rpow_of_exponent_le hC (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans
    (le_of_eq (ENNReal.rpow_one C))

end AnomalousScaling.SecondOrder
