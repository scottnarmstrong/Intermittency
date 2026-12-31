module

public import AnomalousScaling.Block.Defect12.Reduction
public import AnomalousScaling.Block.Defect12.Pathwise
import AnomalousScaling.Block.Defect3.DefectMoments
import AnomalousScaling.Fresh.Fresh.Law
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Sampling
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.TwoLevel.ChainB.Geometry
import Algsuperdiff.Section3.Cutoff.Summability
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import AnomalousScaling.Proof.Recurrence.Parameters

/-!
# The cell defect

The Step 3 moments, Step 4 summation and the pathwise cell estimate
give the cell defect at every order of AZ Lemma l.blk.defect.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.Block

/-- AZ Lemma l.blk.defect, sections/10-block.tex:51–53. -/
theorem blk_exists_cell_defect_of_sqrt_bound (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (J₀ : ℕ) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
    ∀ γ p : ℝ, 0 < γ → γ ≤ γ₀ → 1 ≤ p → p * Real.sqrt γ ≤ 1 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (g : ℕ) (hg : 1 ≤ g), (g : ℤ) ≤ J₀ * blockLength κ γ →
    ∀ (z z' : Fin d → ℤ) (hz : z' - z ∈ cellIndex d n (n + 2 + (g : ℤ) - 2)),
      let hl : n + 2 ≤ n + 2 + (g : ℤ) := le_add_of_nonneg_right (Int.natCast_nonneg g)
      let hD := (blk_cell_geometry (by omega : n + 3 ≤ n + 2 + (g : ℤ)) hz).2
      let Q := cellMatrix M.nu_pos hl hz
      let T := freshMatrix M (latticePt n z) (n + 2 + (g : ℤ)) g (cube (latticePt n z') n) hD
      let Qc := innerMatrix M.nu_pos (n + 2) (latticePt n z')
      ∀ q : ℝ, 1 ≤ q → q ≤ 16 * p →
        eLpNorm (fun ω ↦ matrixOperatorNorm (Q ω - Qc ω * (1 + T ω))) (ENNReal.ofReal q)
          M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  let s : ℝ := 1 / (128 * (1 + (J₀ : ℝ)))
  have hs : 0 < s := by dsimp only [s]; positivity
  have hs8 : s ≤ 1 / 8 := by
    dsimp only [s]
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [Nat.cast_nonneg (α := ℝ) J₀]
  have hsJ : s * J₀ ≤ 1 / 128 := by
    dsimp only [s]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith only [Nat.cast_nonneg (α := ℝ) J₀]
  obtain ⟨Cm, K, δm, hCm, hK, hδm, hδm256, hmoment⟩ :=
    blk_exists_defect_step3_of_sqrt_bound d hd cstar hcstar κ hκ.1 J₀ hs hs8
  obtain ⟨Cs, δs, hCs, hδs, hδs256, hsum⟩ := blk_exists_sum_moments_of_sqrt_bound κ hκ J₀ Cm K hCm.le hK
  obtain ⟨Cp, hCp, hpath⟩ := blk_exists_pathwise_bound d hd hs hs8
  obtain ⟨Cr, δr, hCr, hδr, hδr256, hreduce⟩ :=
    blk_exists_defect_reduction_of_sqrt_bound d hd cstar hcstar κ hκ.1 J₀
  let B := Cp * Cs
  have hB : 0 < B := mul_pos hCp hCs
  refine ⟨Cr * (B + 1), min δr (min δm δs), by positivity,
    lt_min hδr (lt_min hδm hδs), (min_le_left _ _).trans hδr256, ?_⟩
  intro γ p hγ hγle hp hpsγ M hM hrot n g hg hgh z z' hz hl hD Q T Qc
  simp only [le_min_iff] at hγle
  refine hreduce γ p hγ hγle.1 hp hpsγ M hM hrot n g hg hgh z z' hl hz hD B hB.le ?_
  intro j q hq hqp
  let x : Vec d := latticePt n z
  let y : Vec d := latticePt n z'
  let L : ℤ := n + 2
  let m : ℤ := L + (g : ℤ)
  let ξ : Vec d := basisVec j
  have hξ : vecNorm ξ = 1 := by
    have hh : vecNorm ξ ^ 2 = 1 := by
      rw [vecNorm_sq_eq_vecNormSq]
      simp [ξ, vecNormSq, vecDot, basisVec_apply]
    nlinarith only [hh, vecNorm_nonneg ξ]
  have hy : y ∈ cube x (m - 2) := by
    have h : (3 : ℝ) ^ n • (fun i ↦ (((z' - z) i : ℤ) : ℝ)) ∈ cube (0 : Vec d) (m - 2) :=
      ⟨_, hz, zero_add _⟩
    rw [chain_mem_cube] at h ⊢
    intro i
    simpa [x, y, latticePt, Pi.smul_apply, smul_eq_mul, Int.cast_sub, mul_sub] using h i
  obtain ⟨ℓ, f, ψ, hℓ, hf, hψ, hMom⟩ :=
    hmoment γ p hγ hγle.2.1 hp hpsγ M hM hrot x y L g hg hgh ξ hξ hy
  obtain ⟨hval, hR⟩ := hMom q hq hqp
  let r (i : ℤ) (ω : ℤ → ShellField d) := blkDefectR s (Annealed.sigmaBar M L) M.nu y i
    (coeffField M.nu L ω) (ℓ + (f ω).toH1Function).grad
    (partitionForcingBand ω L m x m (ℓ + (f ω).toH1Function).toFun)
    (partitionForcingBand ω L m x m (f ω).toH1Function.toFun)
  let χ ω := (3 : ℝ) ^ (-m) * normalizedL2On (cube x m) (f ω).toH1Function.toFun
  let φ ω := (3 : ℝ) ^ (-m) * normalizedL2On (cube x m) (ψ ω).toH1Function.toFun
  let S ω := χ ω + φ ω + ∑ i ∈ Finset.Icc (n + 1) (n + 1 + (g : ℤ)), r i ω
  have hSm : eLpNorm S (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (Cs * Real.sqrt (q * γ)) := by
    refine hsum γ p hγ hγle.2.2 hpsγ s hs.le hsJ g hg hgh _ _ M.P.toMeasure n r χ φ q hq hqp
      ?_ ?_ hval
    · have h₁ : L - 1 ≤ n + 1 := by dsimp only [L]; omega
      have h₂ : n + 1 ≤ m - 1 := by dsimp only [m, L]; omega
      have h₃ : n + 1 < L := by dsimp only [L]; omega
      simpa only [ite_eq_left h₃, mul_one] using hR (n + 1) h₁ h₂
    · intro t ht
      have h₁ : L - 1 ≤ n + 2 + (t : ℤ) := by dsimp only [L]; omega
      have h₂ : n + 2 + (t : ℤ) ≤ m - 1 := by dsimp only [m, L]; omega
      have h₃ : ¬ n + 2 + (t : ℤ) < L := by dsimp only [L]; omega
      have he : (↑(n + 2 + (t : ℤ)) : ℝ) - (L : ℝ) = t := by
        dsimp only [L]; push_cast; ring
      simpa only [ite_eq_right h₃, he] using hR (n + 2 + (t : ℤ)) h₁ h₂
  let Z ω := vecNorm (matVecMul (Q ω - 1 - T ω) ξ)
  have hTm : AEMeasurable T M.P.toMeasure :=
    AnomalousScaling.Proof.recurrence_aemeasurable_sigmaIoc (E := Fin d → Fin d → ℝ)
      (AnomalousScaling.Fresh.freshMatrix_measurable_and_map_neg M x m g (cube y n) hD).1
  have hQm : Measurable Q := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    measurable_cellMatrix M.nu_pos hl hz i j
  have hv : AEMeasurable (fun ω ↦ matVecMul (Q ω - 1 - T ω) ξ) M.P.toMeasure := by
    refine aemeasurable_pi_iff.2 fun i ↦ ?_
    change AEMeasurable (fun ω ↦ ∑ j, ((Q ω - 1 - T ω) i j) * ξ j) M.P.toMeasure
    refine Finset.aemeasurable_fun_sum _ fun j _ ↦ ?_
    have hQij : Measurable (fun ω ↦ Q ω i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hQm)
    have hTij : AEMeasurable (fun ω ↦ T ω i j) M.P.toMeasure :=
      (measurable_pi_apply j).comp_aemeasurable ((measurable_pi_apply i).comp_aemeasurable hTm)
    exact ((hQij.aemeasurable.sub_const ((1 : Mat d) i j)).sub hTij).mul_const _
  have hZm : AEStronglyMeasurable Z M.P.toMeasure :=
    (Root.rootNear_continuous_vecNorm.measurable.comp_aemeasurable hv).aestronglyMeasurable
  have hdom : ∀ᵐ ω ∂M.P.toMeasure, Z ω ≤ Cp * S ω := by
    filter_upwards [hψ, Cutoff.ae_lowerTailGood M] with ω hψ' hω
    obtain ⟨hident, _, hchain⟩ :=
      (hpath M n g hg z z' hl hz hD ω hω ξ).2 ℓ (f ω) (ψ ω)
        ⟨Filter.Eventually.of_forall hℓ, hf ω, hψ'⟩
    change vecNorm (matVecMul (Q ω - 1 - T ω) ξ) ≤ _
    rw [hident]
    have hm : m - 1 = n + 1 + (g : ℤ) := by dsimp only [m, L]; omega
    change vecNorm _ ≤ Cp * (χ ω + φ ω + ∑ i ∈ Finset.Icc (n + 1) (n + 1 + (g : ℤ)), r i ω)
    rw [← hm]
    exact hchain
  refine (eLpNorm_mono_ae_real (g := fun ω ↦ Cp * S ω) hZm ?_).trans ?_
  · refine hdom.mono fun ω hω ↦ ?_
    have hZ0 : 0 ≤ Z ω := vecNorm_nonneg _
    rwa [Real.norm_of_nonneg hZ0]
  change eLpNorm (Cp • S) (ENNReal.ofReal q) M.P.toMeasure ≤ _
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg hCp.le]
  refine (mul_le_mul' le_rfl hSm).trans_eq ?_
  rw [← ENNReal.ofReal_mul hCp.le]
  congr 1
  dsimp only [B]
  ring

theorem blk_exists_cell_defect (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (J₀ : ℕ) :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (g : ℕ) (hg : 1 ≤ g), (g : ℤ) ≤ J₀ * blockLength κ γ →
    ∀ (z z' : Fin d → ℤ) (hz : z' - z ∈ cellIndex d n (n + 2 + (g : ℤ) - 2)),
      let hl : n + 2 ≤ n + 2 + (g : ℤ) := le_add_of_nonneg_right (Int.natCast_nonneg g)
      let hD := (blk_cell_geometry (by omega : n + 3 ≤ n + 2 + (g : ℤ)) hz).2
      let Q := cellMatrix M.nu_pos hl hz
      let T := freshMatrix M (latticePt n z) (n + 2 + (g : ℤ)) g (cube (latticePt n z') n) hD
      let Qc := innerMatrix M.nu_pos (n + 2) (latticePt n z')
      ∀ q : ℝ, 1 ≤ q → q ≤ 16 * p →
        eLpNorm (fun ω ↦ matrixOperatorNorm (Q ω - Qc ω * (1 + T ω))) (ENNReal.ofReal q)
          M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  obtain ⟨C, γ₀, hC, hγ₀, hγ₀max, h⟩ := blk_exists_cell_defect_of_sqrt_bound d hd cstar hcstar.1 κ hκ J₀
  refine ⟨C, 1, hC, one_pos, le_rfl, ?_⟩
  intro c hc hc1
  refine ⟨γ₀, hγ₀, hγ₀max, ?_⟩
  rintro γ p ⟨hγ, hγle, hp, hpc⟩
  apply h γ p hγ hγle (one_le_two.trans hp)
  exact (Proof.recurrence_blockLength_range hκ.1 hc hc1 hγ₀max ⟨hγ, hγle, hp, hpc⟩).2.2.2.2.1

end AnomalousScaling.Block
