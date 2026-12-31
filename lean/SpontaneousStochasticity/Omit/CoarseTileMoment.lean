module

public import SpontaneousStochasticity.Omit.CoarseOscillation
public import SpontaneousStochasticity.Diffstat.Gradients
import SpontaneousStochasticity.Blocksetup.BlockHarmonic
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Finite.Properties
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The uniform moment of the normalized moving-tile oscillation -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Section4.Support Interfaces.Blocksetup Interfaces.Energy Grad Blocksetup
open scoped ENNReal

private theorem omission_coarse_tile_majorant {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L D : Ω → ℝ} (hL : MemLp L 24 μ) (hD : MemLp D 24 μ)
    {A B C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hLn : eLpNorm L 24 μ ≤ ENNReal.ofReal A) (hDn : eLpNorm D 24 μ ≤ ENNReal.ofReal B) :
    let M := (fun _ : Ω => (1 : ℝ)) + L
    let V := C • (M * D)
    MemLp V 12 μ ∧ eLpNorm V 12 μ ≤ ENNReal.ofReal (C * (1 + A) * B) := by
  intro M V
  let : ENNReal.HolderTriple 24 24 12 := by
    have H : (24 : ℝ).HolderTriple 24 12 := by norm_num [Real.holderTriple_iff]
    simpa only [ENNReal.ofReal_ofNat] using H.ennrealOfReal
  have hM : MemLp M 24 μ := (memLp_const (1 : ℝ)).add hL
  have hMn : eLpNorm M 24 μ ≤ ENNReal.ofReal (1 + A) := by
    apply (eLpNorm_add_le (f := fun _ : Ω => (1 : ℝ)) (g := L) (by norm_num)).trans
    rw [eLpNorm_const (1 : ℝ) (by norm_num) (NeZero.ne _), measure_univ, ENNReal.one_rpow, mul_one, enorm_one,
      ENNReal.ofReal_add zero_le_one hA, ENNReal.ofReal_one]
    exact add_le_add_right hLn _
  have hMD : MemLp (M * D) 12 μ := hM.smul hD
  have hMDn : eLpNorm (M * D) 12 μ ≤ ENNReal.ofReal ((1 + A) * B) := by
    rw [ENNReal.ofReal_mul (add_nonneg zero_le_one hA)]
    exact (eLpNorm_smul_le_mul_eLpNorm hM.aestronglyMeasurable hD.aestronglyMeasurable).trans
      (mul_le_mul' hMn hDn)
  refine ⟨hMD.const_smul C, ?_⟩
  rw [show V = C • (M * D) by rfl, eLpNorm_const_smul, Real.enorm_eq_ofReal hC, mul_assoc,
    ENNReal.ofReal_mul hC]
  exact mul_le_mul' le_rfl hMDn

/-- At each translated cube, the coarse Poincaré estimate converts the
actual normalized inverse ellipticity and energy into a common order-12
majorant for all representatives of the potential. -/
theorem exists_omission_coarse_tile_moment (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)},
      ∀ (_hP : ShellLaw d γ cstar P) (ν σ : {v : ℝ // 0 < v}) (z : Vec d) (ℓ : ℤ)
        (k : ShellSequence d → C(Vec d, Mat d))
        (hskew : ∀ ω x, (k ω x).transpose = -k ω x) (adjoint : Bool) (e : Vec d)
        (F : ShellGradientL2 P),
        let U := openCube z ((3 : ℝ) ^ ℓ)
        let A := fun ω x => Interfaces.Compare.comparisonOrient adjoint (ν.1 • (1 : Mat d) + k ω x)
        let L := fun ω => blockInverseEllipticity ℓ σ (blockCenteredCoeffFamily ν z (k ω) (hskew ω) adjoint)
        let D := fun ω => blockNormalizedEnergy ν σ U (blockGradientRealization e F ω)
        ∀ {a b : ℝ}, 0 ≤ a → MemLp L 24 P.toMeasure → eLpNorm L 24 P.toMeasure ≤ ENNReal.ofReal a →
        MemLp D 24 P.toMeasure → eLpNorm D 24 P.toMeasure ≤ ENNReal.ofReal b →
        (∀ᵐ ω ∂P.toMeasure, ∀ u : H1Function U, isBlockPotentialOn e F ω u →
          IsDivFormWeakSolutionOn (A ω) U u 0) →
        ∃ V : ShellSequence d → ℝ, MemLp V 12 P.toMeasure ∧
          eLpNorm V 12 P.toMeasure ≤ ENNReal.ofReal (C * (1 + a) * b) ∧
          (∀ᵐ ω ∂P.toMeasure, ∀ u : H1Function U, isBlockPotentialOn e F ω u →
            (3 : ℝ) ^ (-ℓ) * normalizedL2On U (fun x => u.toFun x - volumeAverage U u.toFun) ≤ V ω) := by
  obtain ⟨C, hC, HC⟩ := exists_omission_coarse_oscillation d
  refine ⟨C, hC, ?_⟩
  intro γ cstar P hP ν σ z ℓ k hskew adjoint e F U A L D a b ha hL hLn hD hDn hsol
  let V := C • (((fun _ : ShellSequence d => (1 : ℝ)) + L) * D)
  obtain ⟨hV, hVn⟩ := omission_coarse_tile_majorant hL hD ha hC.le hLn hDn
  refine ⟨V, hV, hVn, ?_⟩
  filter_upwards [hsol] with ω hω
  intro u hu
  have h := HC ℓ z ν σ (k ω) (hskew ω) adjoint u (hω u hu)
  have he : blockNormalizedEnergy ν σ U u.grad = D ω := by
    unfold Interfaces.Common.blockNormalizedEnergy normalizedL2On volumeAverage
    congr 3
    exact integral_congr_ae (hu.fun_comp fun y => ‖HilbertVec.ofVec y‖ ^ (2 : ℕ))
  dsimp only at h
  rw [he] at h
  have hL₀ : 0 ≤ L ω := mul_nonneg σ.2.le
    (inv_nonneg.mpr (lambdaSq_finite_nonneg _ _ (by norm_num) (by norm_num)))
  have hsqrt : Real.sqrt (L ω) ≤ 1 + L ω := by
    nlinarith only [Real.sq_sqrt hL₀, sq_nonneg (Real.sqrt (L ω) - 1)]
  have hD₀ : 0 ≤ D ω := mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)
  have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt hC.le) hD₀
  exact h.trans (hp.trans_eq (by change _ = C * ((1 + L ω) * D ω); ring))

end SpontaneousStochasticity.Omit
