module

import AnomalousScaling.Ext.Second.Range
public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.SecondOrder.Crude.Chain
public import AnomalousScaling.Root.Defs.Windows
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.sigmaIoc
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Prelim.Pullback.Environment
public import AnomalousScaling.Weighted.Defs.Window
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.Block.Block.Shells
import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.Proof.Recurrence.Parameters
import AnomalousScaling.SecondOrder.Slopes.Translate
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.SecondOrder.Window.Exponential
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Frozen.block_independence
import AnomalousScaling.Proof.Recurrence.Sampling
import AnomalousScaling.Weighted.Basic.Means
import Mathlib.Probability.Independence.Integration

/-!
# Laws of the chain weights and cell observations

The independence and moment estimates for the upper-shell weight, used in Step 1
(AZ `sections/11-second-order.tex:135-137,200,205-209`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

variable {d : ℕ}

theorem so_sigmaIoc_le_sigmaGT (M : ABKModel d) {k a b : ℤ} (h : k ≤ a) :
    sigmaIoc M a b ≤ sigmaGT M k := by
  change Block.blkShellSigma M (Set.Ioc a b) ≤ Block.blkShellSigma M (Set.Ioi k)
  exact Block.blk_shellSigma_mono M (fun _ ht ↦ h.trans_lt ht.1)

private theorem so_sigmaIoc_mono_left (M : ABKModel d) {a b c : ℤ} (h : a ≤ b) :
    sigmaIoc M b c ≤ sigmaIoc M a c := by
  change Block.blkShellSigma M (Set.Ioc b c) ≤ Block.blkShellSigma M (Set.Ioc a c)
  exact Block.blk_shellSigma_mono M (fun _ ht ↦ ⟨h.trans_lt ht.1, ht.2⟩)

/-- Translations preserve the σ-algebra of the shells above a cutoff. -/
theorem so_envPull_measurable_sigmaGT (M : ABKModel d) (hrot : IsRotationInvariant M)
    (k : ℤ) (x : Vec d) :
    @Measurable _ _ (sigmaGT M k) (sigmaGT M k) (envPull (d := d) 1 x) := by
  have hmp : MeasurePreserving (envPull (d := d) 1 x) M.P.toMeasure M.P.toMeasure :=
    ⟨measurable_envPull _ _, map_envPull M hrot (one_mem _) x⟩
  refine measurable_iff_comap_le.2 ?_
  unfold sigmaGT completion
  rw [MeasurableSpace.comap_sup]
  refine sup_le (le_trans ?_ le_sup_left) ?_
  · simp only [MeasurableSpace.comap_iSup]
    refine iSup₂_le fun j hj ↦ le_iSup₂_of_le j hj ?_
    rw [MeasurableSpace.comap_comp]
    change MeasurableSpace.comap ((shellPull (1 : Mat d) x) ∘ (fun ω : ℤ → ShellField d ↦ ω j))
      inferInstance ≤ MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω j) inferInstance
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_shellPull (1 : Mat d) x).comap_le
  · rw [MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨s, hs, rfl⟩
    refine le_sup_right (α := MeasurableSpace (ℤ → ShellField d)) _
      (MeasurableSpace.measurableSet_generateFrom ?_)
    exact (hmp.measure_preimage (NullMeasurableSet.of_null hs)).trans hs

/-- The nonnegative (p)-moment of the chain observation on one window. -/
theorem so_eta_window_average [NeZero d] (M : ABKModel d) {n k : ℤ} (hk : n + 2 ≤ k)
    (z : Fin d → ℤ) (hz : ∀ j, (3 : ℤ) ^ (k - 2 - n).toNat ∣ z j)
    (e' : Vec d) (p : ℝ) (ω : ℤ → ShellField d) :
    cellAvg (pairCells d n k (z, z)) (fun y ↦ vecNorm (soEta M hk e' y.1 ω) ^ p) =
      windowCellMatrixMoment M.nu_pos hk z e' p ω := by
  rw [cellAvg, windowCellMatrixMoment, Nat.card_congr (AnomalousScaling.Proof.pairCellOffsetEquiv (z, z)),
    Nat.card_coe_set_eq]
  refine congrArg (fun t : ℝ ↦ t / ((cellIndex d n (k - 2)).ncard : ℝ)) (finsum_congr fun y ↦ ?_)
  have hc : soCentre n k y.1 = z := soCentre_eq hk hz y.2
  have hcell {w : Fin d → ℤ} (hw : soCentre n k y.1 = w)
      (hy : y.1 - w ∈ cellIndex d n (k - 2)) :
      cellMatrix M.nu_pos hk (sub_soCentre_mem hk y.1) ω = cellMatrix M.nu_pos hk hy ω := by
    subst w
    rfl
  rw [soEta, hcell hc y.2]

/-- Shell measurability of a chain cell observation. -/
theorem so_eta_norm_measurable [NeZero d] (M : ABKModel d) {n k : ℤ} (hk : n + 2 ≤ k)
    (e' : Vec d) (y : Fin d → ℤ) :
    Measurable[sigmaLE M k Set.univ] fun ω ↦ ENNReal.ofReal (vecNorm (soEta M hk e' y ω)) := by
  have hm : Measurable[sigmaLE M k Set.univ] fun ω ↦ soEta M hk e' y ω := by
    let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M k Set.univ
    exact @Measurable.of_eval _ _ _ (sigmaLE M k Set.univ) _ _ (fun j ↦ by
      change Measurable[sigmaLE M k Set.univ] fun ω ↦
        ∑ i, cellMatrix M.nu_pos hk (sub_soCentre_mem hk y) ω i j * e' i
      refine Finset.measurable_sum _ fun i _ ↦ Measurable.mul_const ?_ _
      exact (measurable_cellMatrix_sigmaLE M M.nu_pos hk (sub_soCentre_mem hk y) i j).mono
        (sup_le_sup_right (iSup₂_mono fun _ _ ↦ biSup_mono fun _ _ ↦ Set.mem_univ _) _) le_rfl)
  exact ENNReal.measurable_ofReal.comp (rootNear_continuous_vecNorm.measurable.comp hm)

/-- Factoring a weight from higher shells out of a lower-shell (p)-moment. -/
theorem so_lintegral_shell_product (M : ABKModel d) {k m : ℤ}
    {X F : (ℤ → ShellField d) → ℝ≥0∞}
    (hX : Measurable[sigmaIoc M k m] X) (hF : Measurable[sigmaLE M k Set.univ] F) :
    (∫⁻ ω, X ω * F ω ∂completedLaw M) =
      (∫⁻ ω, X ω ∂completedLaw M) * (∫⁻ ω, F ω ∂completedLaw M) := by
  have hind := so_indep_sigmaIoc M k m hX.comap_le
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  have hXF : IndepFun X F (completedLaw M) :=
    (indep_of_indep_of_le_left hind hF.comap_le).symm
  have hX' : Measurable[completedSigma M] X :=
    hX.mono (completion_le_completedSigma M (shellsSigma_le_pi (Set.Ioc k m))) le_rfl
  have hF' : Measurable[completedSigma M] F := hF.mono (sigmaLE_le_completedSigma M k _) le_rfl
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' hX'.aemeasurable hF'.aemeasurable hXF

/-- The moments of `Υ_s` and its measurability above `L'`. Both bounds hold for every step,
including the constant weight on the intermediate steps. -/
theorem so_upsilon_moments_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∀ D : ℕ, ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
    L = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1) →
    L' = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1 - j) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (top s : ℕ),
      let X := fun ω ↦ ENNReal.ofReal (soUpsilon M hs i top s ω)
      Measurable[sigmaIoc M L' m] X ∧
      ∀ t ∈ Set.Icc (1 : ℝ) (128 * (16 * ((D : ℝ) + 3)) * p),
        (∫⁻ ω, X ω ^ t ∂completedLaw M) ≤ ENNReal.ofReal C := by
  obtain ⟨JE, HE⟩ := window_exponential_moments_of_one_le d hd cstar hcstar κ hκ
  obtain ⟨JB, HB⟩ := block_independence d hd cstar hcstar κ hκ
  refine ⟨max JE JB, fun J j J₀ hJ hj hJ₀ D ↦ ?_⟩
  obtain ⟨C, c₀, hC, hc₀, HE⟩ := HE J j J₀ ((le_max_left _ _).trans hJ) hj hJ₀ D
  obtain ⟨Hmeas, -⟩ := HB J j J₀ ((le_max_right _ _).trans hJ) hj hJ₀
  refine ⟨C, c₀, hC, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, HE⟩ := HE c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr M hM hrot n e e' he he' r b hb hH m L L' hm hL hL' hs i top s X
  have hC₁ : 1 ≤ ENNReal.ofReal C := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hC
  by_cases ht : s < top
  · have hX (ω) : X ω = 1 := by simp only [X, soUpsilon, ite_eq_left ht, ENNReal.ofReal_one]
    rw [show X = fun _ ↦ 1 from funext hX]
    simp only [ENNReal.one_rpow, lintegral_one, measure_univ]
    exact ⟨measurable_const, fun _ _ ↦ hC₁⟩
  have hLp : L = residueScale n (blockLength κ M.gamma) r (b - 1) := by
    exact hL.trans (congrArg (residueScale n (blockLength κ M.gamma) r) (by omega))
  have hL'p : L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) := by
    exact hL'.trans (congrArg (residueScale n (blockLength κ M.gamma) r) (by omega))
  have hγ : γ ≤ 1 / 256 := hr.2.1.trans hγ₀.2
  obtain ⟨hT, hP, -⟩ := Hmeas γ hr.1 hγ M hM hrot n r b hb m L L' hm hLp hL'p hs i
  have hXm : Measurable[sigmaIoc M L' m] X := by
    have hX (ω) : X ω = ENNReal.ofReal (Real.exp (2 *
        matrixOperatorNorm (laggedFactor M hs i ω - 1) +
        matrixOperatorNorm (blockFresh M hs i ω))) := by simp only [X, soUpsilon, ite_eq_right ht]
    rw [show X = _ from funext hX]
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((ShellField.continuous_matrixOperatorNorm.comp
        (continuous_id.sub continuous_const)).measurable.comp hP).const_mul 2 |>.add
          (ShellField.continuous_matrixOperatorNorm.measurable.comp
            (hT.mono (so_sigmaIoc_mono_left M hs.2.1) le_rfl))))
  refine ⟨hXm, fun t ht₁ ↦ ?_⟩
  have hXae := AnomalousScaling.Proof.recurrence_aemeasurable_sigmaIoc hXm
  rw [so_lintegral_completedLaw M (hXae.pow_const t)]
  have heq (ω) : X ω ^ t = ENNReal.ofReal (Real.exp (t *
      (2 * matrixOperatorNorm (laggedFactor M hs i ω - 1) +
        matrixOperatorNorm (blockFresh M hs i ω)))) := by
    simp only [X, soUpsilon, ite_eq_right ht]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (zero_le_one.trans ht₁.1),
      ← Real.exp_mul, mul_comm t]
  have hDom := soFresh_domain (n := n) (k := L) (l := L) (hs.1.trans hs.2.1) le_rfl (0 : Fin d → ℤ)
  obtain ⟨hh, h4, -⟩ := AnomalousScaling.Second.pressure_blockLength_range hκ.1 hc.1 (hc.2.trans hc₀.2) hγ₀.2 hr
  have hg : (1 : ℤ) ≤ J₀ * blockLength κ γ := by
    have hh' : (1 : ℤ) ≤ blockLength κ γ := by omega
    exact hh'.trans (le_mul_of_one_le_left (by omega) (by omega))
  have hExp := HE γ p hr M hM hrot n e e' he he' r b hb hH m L L' hm hLp hL'p hs i
    L _ 1 le_rfl hg _ hDom (2 * t)
    ⟨by linarith only [ht₁.1], by linarith only [ht₁.2]⟩
  refine (lintegral_mono fun ω ↦ ?_).trans (le_self_add.trans hExp)
  rw [heq]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hzero := matrixOperatorNorm_nonneg (blockFresh M hs i ω)
  nlinarith only [mul_nonneg (show 0 ≤ t by linarith only [ht₁.1]) hzero]

/-- The moments of `Υ_s` and its measurability above `L'`. Both bounds hold for every step,
including the constant weight on the intermediate steps. -/
theorem so_upsilon_moments (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∀ D : ℕ, ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
    L = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1) →
    L' = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1 - j) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (top s : ℕ),
      let X := fun ω ↦ ENNReal.ofReal (soUpsilon M hs i top s ω)
      Measurable[sigmaIoc M L' m] X ∧
      ∀ t ∈ Set.Icc (1 : ℝ) (128 * (16 * ((D : ℝ) + 3)) * p),
        (∫⁻ ω, X ω ^ t ∂completedLaw M) ≤ ENNReal.ofReal C := by
  have H := so_upsilon_moments_of_one_le d hd cstar κ hcstar hκ
  revert H
  gcongr
  exact admissibleRange_subset_pressureRange _ _ _


end AnomalousScaling.SecondOrder
