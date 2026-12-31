module

public import SpontaneousStochasticity.Interfaces.Dirmean
import SpontaneousStochasticity.Dirmean.GlobalEnergy
import SpontaneousStochasticity.Dirmean.SignedCutoff
import SpontaneousStochasticity.Fixed.IntegratedEnergy
import SpontaneousStochasticity.Defect.Class

/-! # Local stationary gradient energy at the fixed cutoff -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization MeasureTheory Grad Diffstat Interfaces.Fixed
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section3.Cutoff (shellIndexSigma shellIndexSigma_le_borel)
open scoped ENNReal

/-- On each fixed larger cube the stationary gradient has an order-eight
normalized energy majorant, for either orientation. -/
theorem exists_dirichlet_stationary_energy_majorant (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ B γ₀ : ℝ, 0 < B ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : Set.Ioi (0 : ℝ)) (m n : ℤ), m ≤ n →
      ∀ (z e : Vec d), vecNormSq e = 1 →
      let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
      let F := stationaryCorrection hP hκ ν e
      let H := stationaryCorrection hP (stationarySkewField_neg hκ) ν e
      let s := (effectiveDiffusivity P hP m ν : ℝ)
      let U := openCube z ((3 : ℝ) ^ n)
      ∃ Y : ShellSequence d → ℝ, AEStronglyMeasurable Y P.toMeasure ∧
        eLpNorm Y 8 P.toMeasure ≤ ENNReal.ofReal B ∧
        ∀ᵐ ω ∂P.toMeasure, ∀ u v : H1Function U,
          (u.grad = fun x => e + (shellRealization F ω x).toVec) →
          (v.grad = fun x => e + (shellRealization H ω x).toVec) →
          Interfaces.Energy.blockNormalizedEnergy ν s U u.grad ≤ Y ω ∧
          Interfaces.Energy.blockNormalizedEnergy ν s U v.grad ≤ Y ω := by
  obtain ⟨γ₀, hg₀, hg₀', HM⟩ := Fixed.fixedCutoffEnergyStmt_holds d cstar hcstar
  obtain ⟨B, hB, HM⟩ := HM 4 (by norm_num)
  refine ⟨Real.sqrt B, γ₀, Real.sqrt_pos.mpr hB, hg₀, hg₀', ?_⟩
  intro γ hγ hsmall P hP ν m n hmn z e he hκ F H s U
  let κ := fun (ω : ShellSequence d) x => Blocks.retainedShellSum m ∅ ∅ ω x
  let G : {M : MeasurableSpace (ShellSequence d) // M ≤ MeasurableSpace.pi} :=
    ⟨shellIndexSigma (Set.Iic m), shellIndexSigma_le_borel (d := d) (Set.Iic m)⟩
  have hfield : isFixedCutoffField γ m m κ G := by
    refine ⟨false, Or.inl ⟨rfl, rfl, ?_⟩⟩
    funext ω x
    exact (one_smul ℝ _).symm
  have hF := stationaryCorrection_spec hP hκ ν e
  have hH := stationaryCorrection_spec hP (stationarySkewField_neg hκ) ν e
  have ht : (fun ω => (ν.1 • (1 : Mat d) + κ ω 0).transpose) =
      fun ω => ν.1 • (1 : Mat d) + -κ ω 0 := by
    funext ω
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      Blocks.retainedShellSum_skew m ∅ ∅ ω 0]
  have hHt : IsShellStationaryGradient P (fun ω => (ν.1 • (1 : Mat d) + κ ω 0).transpose) e H :=
    ht.symm ▸ hH
  let E (ω : ShellSequence d) := ν.1 / s * fixedCutoffEnergy F H e z n ω
  have hE : eLpNorm E 4 P.toMeasure ≤ ENNReal.ofReal B := by
    have hh := HM γ hγ hsmall P hP ν m m κ G hfield e z he n hmn F H hF hHt
    simpa only [ENNReal.ofReal_ofNat] using hh
  have hEm := aestronglyMeasurable_of_eLpNorm_ne_top (hE.trans_lt ENNReal.ofReal_lt_top).ne
  have hE₀ (ω : ShellSequence d) : 0 ≤ E ω := by
    have hh : 0 ≤ fixedCutoffEnergy F H e z n ω := by
      unfold fixedCutoffEnergy volumeAverage
      exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        (integral_nonneg fun x => add_nonneg (sq_nonneg _) (sq_nonneg _))
    exact mul_nonneg (div_nonneg ν.2.le (effectiveDiffusivity P hP m ν).2.le) hh
  let Y := fun ω => Real.sqrt (E ω)
  have hYeq : Y = fun ω => ‖E ω‖ ^ (1 / 2 : ℝ) := by
    funext ω
    rw [Real.norm_of_nonneg (hE₀ ω), ← Real.sqrt_eq_rpow]
  have hr : (8 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 4 := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
    norm_num
  have hY : eLpNorm Y 8 P.toMeasure ≤ ENNReal.ofReal (Real.sqrt B) := by
    calc
      _ = eLpNorm E 4 P.toMeasure ^ (1 / 2 : ℝ) := by
        rw [hYeq, eLpNorm_norm_rpow E hEm (by norm_num), hr]
      _ ≤ (ENNReal.ofReal B) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hE (by norm_num)
      _ = _ := by rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hB.le (by norm_num)]
  refine ⟨Y, Real.continuous_sqrt.comp_aestronglyMeasurable hEm, hY, ?_⟩
  let : IsFiniteMeasure (volumeMeasureOn U) :=
    (Resolvent.killed_openCube_domain z ((3 : ℝ) ^ n)).isFiniteMeasure_restrict_volume
  let f (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
  let g (ω : ShellSequence d) := HilbertVec.ofVec e + H ω
  have hfm : StronglyMeasurable f := stronglyMeasurable_const.add (Lp.stronglyMeasurable F)
  have hgm : StronglyMeasurable g := stronglyMeasurable_const.add (Lp.stronglyMeasurable H)
  filter_upwards [ae_memLp_two_shellRealization hP hfm.measurable
      ((memLp_const (HilbertVec.ofVec e)).add (Lp.memLp F)) (volumeMeasureOn U),
    ae_memLp_two_shellRealization hP hgm.measurable
      ((memLp_const (HilbertVec.ofVec e)).add (Lp.memLp H)) (volumeMeasureOn U)] with ω hf hg u v hu hv
  have huf (x : Vec d) : vecNormSq (u.grad x) = ‖shellRealization f ω x‖ ^ 2 := by
    rw [hu, HilbertVec.norm_sq_eq_vecDot]
    rfl
  have hvg (x : Vec d) : vecNormSq (v.grad x) = ‖shellRealization g ω x‖ ^ 2 := by
    rw [hv, HilbertVec.norm_sq_eq_vecDot]
    rfl
  have hsum : (Interfaces.Energy.blockNormalizedEnergy ν s U u.grad) ^ (2 : ℕ) +
      (Interfaces.Energy.blockNormalizedEnergy ν s U v.grad) ^ (2 : ℕ) = E ω := by
    have h₁ := dirichlet_blockEnergy_sq ν.2.le (effectiveDiffusivity P hP m ν).2 u
    have h₂ := dirichlet_blockEnergy_sq ν.2.le (effectiveDiffusivity P hP m ν).2 v
    change s * _ = _ at h₁ h₂
    simp_rw [huf] at h₁
    simp_rw [hvg] at h₂
    apply mul_left_cancel₀ (show s ≠ 0 from (effectiveDiffusivity P hP m ν).2.ne')
    rw [mul_add, h₁, h₂]
    change ν.1 * volumeAverage U _ + ν.1 * volumeAverage U _ =
      s * (ν.1 / s * volumeAverage U (fun x => ‖shellRealization f ω x‖ ^ 2 + ‖shellRealization g ω x‖ ^ 2))
    rw [← mul_assoc, mul_div_cancel₀ _ (show s ≠ 0 from (effectiveDiffusivity P hP m ν).2.ne'), ← mul_add]
    simp only [volumeAverage]
    rw [integral_add (by simpa only [Pi.pow_apply] using (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)
      (by simpa only [Pi.pow_apply] using (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg), mul_add]
    ring
  have hy : 0 ≤ Y ω := Real.sqrt_nonneg _
  have hx : Y ω ^ 2 = E ω := Real.sq_sqrt (hE₀ ω)
  have hnn (w : H1Function U) : 0 ≤ Interfaces.Energy.blockNormalizedEnergy ν s U w.grad :=
    mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)
  exact ⟨(sq_le_sq₀ (hnn u) hy).mp (by
      nlinarith only [hsum, hx, sq_nonneg (Interfaces.Energy.blockNormalizedEnergy ν s U v.grad)]),
    (sq_le_sq₀ (hnn v) hy).mp (by
      nlinarith only [hsum, hx, sq_nonneg (Interfaces.Energy.blockNormalizedEnergy ν s U u.grad)])⟩

end SpontaneousStochasticity.Dirmean
