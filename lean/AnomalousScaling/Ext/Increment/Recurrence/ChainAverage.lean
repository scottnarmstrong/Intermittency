module

public import AnomalousScaling.Ext.Increment.Recurrence.ChainRemainder
public import AnomalousScaling.FirstOrder.OneShell12.ConditionalNorm
public import AnomalousScaling.Frozen.Defs.sigmaIoc
import AnomalousScaling.Ext.Increment.Recurrence.Bounded
import AnomalousScaling.Ext.Increment.Recurrence.ChainCrude
import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.SecondOrder.Chain1.First
import AnomalousScaling.SecondOrder.Chain1.Weight
import AnomalousScaling.SecondOrder.Chain23.Shells

/-!
# Window estimates for the increments, averaged over the cells

AZ, Proposition 14.18 (`sections/14-increments.tex:252-275`): the bounds on the windows of the chain
give the hypotheses of Lemma 14.8 on the cells of the block.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.FirstOrder AnomalousScaling.SecondOrder
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ} {n L' L m k₀ k l : ℤ} {r : ℝ} {e' : Vec d}

/-- The defects against the last weight of the chain. -/
theorem increment_chain_defect_average_le [NeZero d] (hd : 2 ≤ d) (M : ABKModel d)
    (hrot : IsRotationInvariant M) (hT : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l) (hk : k ≤ m) (hkL' : k₀ ≤ L') (ϑ : cube (0 : Vec d) 0)
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) (he' : vecNorm e' = 1) {p K : ℝ}
    (hp : 1 ≤ p) (hK : 1 ≤ K) (top s : ℕ)
    (hU : ∀ i, Measurable[sigmaIoc M L' m] fun ω ↦ ENNReal.ofReal (soUpsilon M hT i top s ω))
    (hUp : ∀ i, (∫⁻ ω, ENNReal.ofReal (soUpsilon M hT i top s ω) ^ (4 * p) ∂completedLaw M) ≤
      ENNReal.ofReal K) {A P : ℝ≥0∞}
    (hD : ∀ (i : pairIndex d n k₀ k m) (X : (ℤ → ShellField d) → ℝ≥0∞), Measurable[sigmaGT M k₀] X →
      ∫⁻ ω, X ω ^ p * ENNReal.ofReal (cellAvg _ fun y : pairCells d n k₀ i.1 ↦
        vecNorm (incrementChainDefect M hs ϑ hr he' y.1 ω) ^ p) ∂completedLaw M ≤
          (A * eLpNorm X (ENNReal.ofReal (4 * p)) (completedLaw M)) ^ p * P) :
    let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    (∫⁻ i : I, (∫⁻ ω, ENNReal.ofReal (soUpsilon M hT i.1 top s ω) ^ p *
      ENNReal.ofReal (vecNorm (incrementChainDefect M hs ϑ hr he' i.2.1 ω)) ^ p ∂completedLaw M)
        ∂((Nat.card I : ℝ≥0∞)⁻¹ • Measure.count)) ≤ (A * ENNReal.ofReal K) ^ p * P := by
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  have hp0 := zero_le_one.trans hp
  have hU₀ (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) : 0 ≤ soUpsilon M hT i top s ω := by
    unfold soUpsilon
    split <;> positivity
  have hUm (i : pairIndex d n L' L m) := (hU i).mono (completion_le_completedSigma M
    (shellsSigma_le_pi (Set.Ioc L' m))) le_rfl
  have hUr (i : pairIndex d n L' L m) :
      Measurable[completedSigma M] fun ω ↦ soUpsilon M hT i top s ω := by
    simpa only [ENNReal.toReal_ofReal (hU₀ i _)] using (hUm i).ennreal_toReal
  have h := so_weighted_average_of_windows (μ := completedLaw M) hT ⟨hs.1, hs.2.1, hk⟩ hp0
    (X := fun z ↦ soUpsilon M hT ((Proof.pairCellEquiv hT).symm z).1 top s)
    (D := fun y ω ↦ vecNorm (incrementChainDefect M hs ϑ hr he' y ω)) (fun _ _ ↦ hU₀ _ _)
    (fun _ _ ↦ vecNorm_nonneg _)
    (fun z ↦ (hUr _).aemeasurable)
    (fun y ↦ (rootNear_continuous_vecNorm.measurable.comp
      (incrementChainDefect_measurable hd M hrot hs ϑ hr he' y)).aemeasurable)
    (fun y z hyz ↦ by rw [so_top_pair_eq_of_same_centre hT hs.1 hkL' y z hyz])
    fun i z _ ↦ (hD i _ ((hU _).mono (so_sigmaIoc_le_sigmaGT M hkL') le_rfl)).trans
      (mul_le_mul' (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (so_ennreal_eLpNorm_le
        (hUm _).aemeasurable (by linarith only [hp]) (ENNReal.one_le_ofReal.2 hK) (hUp _))) hp0)
          le_rfl)
  simpa only [Equiv.symm_apply_apply] using h

private theorem soFresh_congr (M : ABKModel d) (hk : n + 2 ≤ k) (hkl : k ≤ l) {y z : Fin d → ℤ}
    (h : soCentre n k y = soCentre n k z) : soFresh M hk hkl y = soFresh M hk hkl z := by
  have h' : soCentre n l y = soCentre n l z := by
    rw [← soCentre_enclosing hk hkl y, ← soCentre_enclosing hk hkl z, h]
  have key : ∀ (u u₁ w w₁ : Fin d → ℤ) (_ : u = u₁) (_ : w = w₁) h h₁,
      freshMatrix M (latticePt n u) l (l - k).toNat (cube (latticePt n w) (k - 2)) h =
        freshMatrix M (latticePt n u₁) l (l - k).toNat (cube (latticePt n w₁) (k - 2)) h₁ := by
    rintro u _ w _ rfl rfl h h₁
    rfl
  exact funext fun ω ↦ congrFun (key _ _ _ _ h' h _ _) ω

/-- **The crude moments of the remainders above the lowest scales**, from the moments of the
defects and of the slopes on the windows of the preceding scale. -/
theorem increment_chain_crude_average_le [NeZero d] (hd : 2 ≤ d) (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M)
    (hT : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l) (hk : k ≤ m) (ϑ : cube (0 : Vec d) 0)
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) (he' : vecNorm e' = 1) {p K C : ℝ}
    (hγ : 0 < γ) (hp : 2 ≤ p) (hK : 1 ≤ K) (hC : 1 ≤ C)
    (hF : ∀ y, (∫⁻ ω, ENNReal.ofReal (Real.exp (8 * p * matrixOperatorNorm
      (soFresh M (hs.1.trans hs.2.1) hs.2.2 y ω))) ∂completedLaw M) ≤ ENNReal.ofReal K)
    {A : ℝ≥0∞}
    (hD : ∀ (i : pairIndex d n k₀ k m) (X : (ℤ → ShellField d) → ℝ≥0∞), Measurable[sigmaGT M k₀] X →
      ∫⁻ ω, X ω ^ p * ENNReal.ofReal (cellAvg _ fun y : pairCells d n k₀ i.1 ↦
        vecNorm (incrementChainDefect M hs ϑ hr he' y.1 ω) ^ p) ∂completedLaw M ≤
          (A * eLpNorm X (ENNReal.ofReal (4 * p)) (completedLaw M)) ^ p *
            incrementCellStructure M n r hr ϑ e' he' p hp ⟨k₀, hs.1⟩)
    {Z : pairIndex d n k₀ k m → (ℤ → ShellField d) → ℝ≥0∞}
    (hZ : ∀ i, Measurable[sigmaLE M k₀ Set.univ] (Z i))
    (hZc : ∀ i, ∀ y : pairCells d n k₀ i.1, ∀ q : ℝ, 1 ≤ q → q ≤ p → ∀ᵐ ω ∂completedLaw M,
      @foCondNorm _ (completedSigma M) (sigmaLE M k₀ Set.univ) (completedLaw M) (4 * q)
        (fun η ↦ ENNReal.ofReal (matrixOperatorNorm (so_chain_slope M hs y.1 η))) ω ≤
          ENNReal.ofReal (C * Real.sqrt (q * γ)) * Z i ω)
    (hZw : ∀ i, ∫⁻ ω, Z i ω ^ (2 * p) * incrementWindowMean ϑ hr he' M hs.1 p i.1.2 ω
      ∂completedLaw M ≤ ENNReal.ofReal (C ^ (2 * p)) *
        incrementCellStructure M n r hr ϑ e' he' p hp ⟨k₀, hs.1⟩) :
    let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    (∫⁻ i : I, (∫⁻ ω, ENNReal.ofReal (Real.exp (2 * p * matrixOperatorNorm
        (soFresh M (hs.1.trans hs.2.1) hs.2.2 i.2.1 ω))) *
      ENNReal.ofReal (vecNorm (incrementChain M (hs.1.trans (hs.2.1.trans hs.2.2)) ϑ hr he' i.2.1 ω -
        matVecMul (matTranspose (1 + soFresh M (hs.1.trans hs.2.1) hs.2.2 i.2.1 ω))
          (incrementChain M (hs.1.trans hs.2.1) ϑ hr he' i.2.1 ω))) ^ p ∂completedLaw M)
        ∂((Nat.card I : ℝ≥0∞)⁻¹ • Measure.count)) ≤
      ENNReal.ofReal (2 ^ (p - 1)) * ((A * ENNReal.ofReal K) ^ p *
          incrementCellStructure M n r hr ϑ e' he' p hp ⟨k₀, hs.1⟩ +
        ENNReal.ofReal ((K * C ^ 2 * Real.sqrt (p * γ)) ^ p) *
          incrementCellStructure M n r hr ϑ e' he' p hp ⟨k₀, hs.1⟩) := by
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have hp0 : 0 ≤ p := zero_le_one.trans hp1
  let T (y : Fin d → ℤ) (ω : ℤ → ShellField d) :=
    matrixOperatorNorm (soFresh M (hs.1.trans hs.2.1) hs.2.2 y ω)
  let R (y : Fin d → ℤ) (ω : ℤ → ShellField d) :=
    incrementChain M (hs.1.trans (hs.2.1.trans hs.2.2)) ϑ hr he' y ω -
      matVecMul (matTranspose (1 + soFresh M (hs.1.trans hs.2.1) hs.2.2 y ω))
        (incrementChain M (hs.1.trans hs.2.1) ϑ hr he' y ω)
  have hTm (y : Fin d → ℤ) : Measurable[sigmaIoc M k₀ l] fun ω ↦ Real.exp (2 * T y ω) :=
    (Real.measurable_exp.comp ((ShellField.continuous_matrixOperatorNorm.measurable.comp
      (so_chain_fresh_measurable M (hs.1.trans hs.2.1) hs.2.2 y)).const_mul 2)).mono
        (Block.blk_shellSigma_mono M fun _ hz ↦ ⟨hs.2.1.trans_lt hz.1, hz.2⟩) le_rfl
  have hTc (y : Fin d → ℤ) := (hTm y).mono (completion_le_completedSigma M
    (shellsSigma_le_pi (Set.Ioc k₀ l))) le_rfl
  have hRm (y : Fin d → ℤ) : Measurable[completedSigma M] (R y) :=
    (so_vec_rem_measurable M (hs.1.trans hs.2.1) hs.2.2 y
      ((incrementChain_measurable ϑ hr he' hd M _ y).mono (so_sigmaLE_le_shells M le_rfl) le_rfl)
      ((incrementChain_measurable ϑ hr he' hd M _ y).mono (so_sigmaLE_le_shells M hs.2.2) le_rfl)).mono
        (completion_le_completedSigma M (shellsSigma_le_pi (Set.Iic l))) le_rfl
  have hpow (y : Fin d → ℤ) (t : ℝ) (ht : 0 ≤ t) (ω : ℤ → ShellField d) :
      ENNReal.ofReal (Real.exp (2 * T y ω)) ^ t = ENNReal.ofReal (Real.exp (2 * t * T y ω)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) ht, ← Real.exp_mul]
    congr 2
    ring
  have hmom (y : Fin d → ℤ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 4 * p) :
      ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * T y ω)) ^ t ∂completedLaw M ≤ ENNReal.ofReal K := by
    refine (lintegral_mono fun ω ↦ ?_).trans (hF y)
    rw [hpow y t ht]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (by linarith only [ht']) (matrixOperatorNorm_nonneg _)))
  have h := so_weighted_average_of_windows (μ := completedLaw M) hT ⟨hs.1, hs.2.1, hk⟩ hp0
    (X := fun z ω ↦ Real.exp (2 * T z.1 ω)) (D := fun y ω ↦ vecNorm (R y ω))
    (fun _ _ ↦ Real.exp_nonneg _) (fun _ _ ↦ vecNorm_nonneg _) (fun z ↦ (hTc z.1).aemeasurable)
    (fun y ↦ (rootNear_continuous_vecNorm.measurable.comp (hRm y)).aemeasurable)
    (fun y z hyz ↦ by
      have h : soCentre n k y.1 = soCentre n k z.1 := by
        rw [← soCentre_enclosing hs.1 hs.2.1 y.1, ← soCentre_enclosing hs.1 hs.2.1 z.1, hyz]
      simp only [T, soFresh_congr M (hs.1.trans hs.2.1) hs.2.2 h])
    fun i z _ ↦ chain_crude_window_le M hM hrot hs i hγ hp1 hK hC (hTm z.1).ennreal_ofReal
      (hmom z.1 (2 * p) (by positivity) (by linarith only [hp0]))
      (v := incrementChain M hs.1 ϑ hr he') (R := R)
      (incrementChain_measurable ϑ hr he' hd M hs.1)
      (P := incrementCellStructure M n r hr ϑ e' he' p hp ⟨k₀, hs.1⟩) (by
        simp only [incrementChain_window_average ϑ hr he' M hs.1 hs.2.1 p i]
        exact lintegral_incrementWindowMean ϑ hr he' hd M hrot hs.1 hp i.1.2
          (incrementCellStructure_lt_top hd M n hr ϑ he' hp _))
      (hZ i) (hZc i) (by
        simp only [incrementChain_window_average ϑ hr he' M hs.1 hs.2.1 p i]
        exact hZw i)
      ((hD i _ ((hTm z.1).ennreal_ofReal.mono (so_sigmaIoc_le_sigmaGT M le_rfl) le_rfl)).trans
        (mul_le_mul' (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (so_ennreal_eLpNorm_le
          (hTc z.1).ennreal_ofReal.aemeasurable (by linarith only [hp1]) (ENNReal.one_le_ofReal.2 hK)
            (hmom z.1 (4 * p) (by positivity) le_rfl))) hp0) le_rfl))
  simpa only [hpow _ p hp0, Proof.pairCellEquiv_apply_val] using h

end AnomalousScaling
