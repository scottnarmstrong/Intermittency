module

public import SpontaneousStochasticity.Reinsert.Close.EvenLoadSlack
public import SpontaneousStochasticity.Reinsert.RadialBudgetMoments
import SpontaneousStochasticity.Reinsert.Close.MixedEnergy
import SpontaneousStochasticity.Reinsert.Close.PhysicalEnergy
import SpontaneousStochasticity.Reinsert.Close.PhysicalLoadMoments
import SpontaneousStochasticity.Cellprob.RegularLaw
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The radial budget of the even correction -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book.Ch02 Homogenization.Book.Ch03.ABK26 MeasureTheory
open Interfaces Interfaces.Blocksetup Grad Gauge CoarseObservables Algsuperdiff.Section3.Cutoff
open Radial FractionalNecas Algsuperdiff.Section4.Support
open scoped ENNReal

private theorem reinsertion_even_radial_constant {A B C x : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hx : 0 ≤ x) :
    ENNReal.ofReal (A * Real.sqrt x) * ENNReal.ofReal (B * Real.sqrt x) +
      (1 + ENNReal.ofReal A ^ 2) * ENNReal.ofReal (C * x) =
    ENNReal.ofReal ((A * B + (1 + A ^ 2) * C) * x) := by
  rw [← ENNReal.ofReal_pow hA, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (sq_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg hA (Real.sqrt_nonneg _)),
    ← ENNReal.ofReal_mul (add_nonneg zero_le_one (sq_nonneg _)),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [show A * Real.sqrt x * (B * Real.sqrt x) = A * B * (Real.sqrt x) ^ 2 by ring, Real.sq_sqrt hx]
  ring

/-- On both comparison cubes the physical radial budget of the even
corrector is second order in the block length parameter. -/
theorem exists_reinsertion_even_radial_budget (d : ℕ) (cstar : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hg : 0 < γ), γ ≤ γ₀ → IsContractionRegime γ Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P),
    ∀ (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ),
      Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
    let h := Blocks.blockWidth c1 γ
    let σ := (effectiveDiffusivity P hP m ν : ℝ)
    let _β := Creg * Real.sqrt γ
    ∀ (e z : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
    ∀ (j : ℤ), j = m + 1 ∨ j = m + 3 →
    ∀ F : Option Bool → ShellGradientL2 P,
      (∀ s, IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0) e (F s)) →
    ∀ adjoint : Bool,
    let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
    let T : OmegaReg d γ → OmegaReg d γ := if adjoint then negateOmegaReg else id
    let U := openCube z ((3 : ℝ) ^ j)
    let Q := originCube d j
    let k : OmegaReg d γ → CoeffField d := fun ω => finiteShellIncrement (T ω).1 m (m + h₀)
    let b : OmegaReg d γ → CoeffField d := fun ω => finiteShellIncrement (T ω).1 (m + h₀) (m + h)
    let a (ω : OmegaReg d γ) := coefficientCutoffCoeffOn (cutoffABKModel P hP ν) m
      (cutoffSampleOfOmegaReg hg (translateOmegaReg z (if adjoint then negateOmegaReg ω else ω))) Q
    ∃ δ : Bool → OmegaReg d γ → H1Function U,
      let w (ω : OmegaReg d γ) := (1 / 2 : ℝ) • (δ false ω + δ true ω)
      let v (ω : OmegaReg d γ) := (1 / 2 : ℝ) • (δ false ω + (-1 : ℝ) • δ true ω)
      let G (ω : OmegaReg d γ) := reinsertionCenteredLoad U (k ω) (v ω).toFun +
        reinsertionCenteredLoad U (b ω) (w ω).toFun
      let B (ω : OmegaReg d γ) := radialPhysicalBudget z j (a ω) ν.1 σ (w ω) (G ω)
      (∀ᵐ ω ∂μ, ∀ s : Bool, (δ s ω).grad =ᵐ[volumeMeasureOn U] fun x =>
        (shellRealization (F (some s)) (T ω).1 x).toVec -
        (shellRealization (F none) (T ω).1 x).toVec) ∧
      (MemLp B 4 μ ∧ eLpNorm B 4 μ ≤ ENNReal.ofReal (C * (γ * (h₀ : ℝ)))) ∧
      ∀ᵐ ω ∂μ, MemLp (cubeEuclideanWspKernel ⟨3 / 8, by norm_num, by norm_num⟩
        FiniteLpExponent.two (G ω)) 2 ((necasCubeMeasure z ((3 : ℝ) ^ j)).prod (volume.restrict U)) := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨CL, g₁, hCL, hg₁, h32, HL⟩ :=
    exists_reinsertion_even_load_slack d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨CD, g₂, hCD, hg₂, _, HD⟩ :=
    exists_reinsertion_mixed_energy d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨g₃, hg₃, _, HE⟩ := reinsertion_regular_cutoff_defect_moments d cstar hcstar
  obtain ⟨CE, hCE, HE⟩ := HE 48 (by norm_num)
  let C := CE * CD + (1 + CE ^ 2) * CL
  let γ₀ := min g₁ (min g₂ g₃)
  refine ⟨C, γ₀, by dsimp only [C]; positivity,
    lt_min hg₁ (lt_min hg₂ hg₃), (min_le_left _ _).trans h32, ?_⟩
  intro γ hg hγ hr P hP ν m c1 h₀ hb h σ β e z he j hj F hF adjoint μ T U Q k b a
  let : IsProbabilityMeasure μ := Cellprob.cellprob_isProbabilityMeasure_regular P hP
  obtain ⟨δ, hδ, ⟨hLm, hLn⟩, _, G', hGm, hGe⟩ :=
    HL γ hg (hγ.trans (min_le_left _ _)) hr P hP ν m c1 h₀ hb e z he j hj F hF adjoint
  refine ⟨δ, hδ, ?_⟩
  let w (ω : OmegaReg d γ) := (1 / 2 : ℝ) • (δ false ω + δ true ω)
  let v (ω : OmegaReg d γ) := (1 / 2 : ℝ) • (δ false ω + (-1 : ℝ) • δ true ω)
  let G (ω : OmegaReg d γ) := reinsertionCenteredLoad U (k ω) (v ω).toFun +
    reinsertionCenteredLoad U (b ω) (w ω).toFun
  let r := (3 : ℝ) ^ j
  let E (ω : OmegaReg d γ) := ENNReal.ofReal (Book.Ch02.HomogenizationErrorOnCube Q
    (1 / 32) .infinity (.finite 2) (rootPointwiseCoeffFamily Q (a ω)) (scalarMatrix σ))
  let D (ω : OmegaReg d γ) := (ENNReal.ofReal (ν.1 / σ)) ^ (1 / 2 : ℝ) *
    eLpNorm (fun x => HilbertVec.ofVec ((w ω).grad x)) 2 (necasCubeMeasure z r)
  let L (ω : OmegaReg d γ) := (ENNReal.ofReal σ)⁻¹ * ENNReal.ofReal (Real.rpow 3 (3 / 8 * (j : ℝ))) *
    eLpNorm (cubeEuclideanWspKernel ⟨3 / 8, by norm_num, by norm_num⟩ FiniteLpExponent.two (G ω)) 2
      ((necasCubeMeasure z r).prod (volume.restrict U))
  have hσ := (effectiveDiffusivity P hP m ν).2
  obtain ⟨⟨hLp, hLr⟩, hK⟩ := reinsertion_physical_fractional_load_moment
    (p := ENNReal.ofReal (24 / 5)) (by norm_num) m j z σ β hσ G G' hGm hGe hLm
  have hL : MemLp L (ENNReal.ofReal (24 / 5)) μ := hLp
  obtain ⟨hEp, hEn⟩ := HE γ hg ((hγ.trans (min_le_right _ _)).trans (min_le_right _ _)) P hP m ν z j adjoint hj
  rw [ENNReal.ofReal_ofNat] at hEp hEn
  have hE : MemLp E 48 μ := hEp
  obtain ⟨i, hi, hi', rfl⟩ : ∃ i : ℕ, 1 ≤ i ∧ i ≤ 3 ∧ j = m + (i : ℤ) := by
    rcases hj with rfl | rfl
    · exact ⟨1, by decide, by decide, rfl⟩
    · exact ⟨3, by decide, by decide, rfl⟩
  obtain ⟨w', hw', hw'p, hw'n⟩ := HD γ hg ((hγ.trans (min_le_right _ _)).trans (min_le_left _ _))
    hr P hP ν m c1 h₀ hb e z he i hi hi' F hF adjoint false
  let D' (ω : OmegaReg d γ) := ENNReal.ofReal (Energy.blockNormalizedEnergy ν.1 σ U (w' ω).grad)
  have heD : D' =ᵐ[μ] D := by
    filter_upwards [hδ, hw'] with ω hδω hwω
    let g (s : Bool) (x : Vec d) := (shellRealization (F (some s)) (T ω).1 x).toVec -
      (shellRealization (F none) (T ω).1 x).toVec
    have hc : (w ω).grad =ᵐ[volumeMeasureOn U] (1 / 2 : ℝ) • (g false + g true) := by
      change ((1 / 2 : ℝ) • (δ false ω + δ true ω)).grad =ᵐ[volumeMeasureOn U] _
      rw [H1Function.smul_grad, H1Function.add_grad]
      exact ((hδω false).add (hδω true)).fun_comp ((1 / 2 : ℝ) • ·)
    have hc' : (w' ω).grad =ᵐ[volumeMeasureOn U] (1 / 2 : ℝ) • (g false + g true) := by
      simpa only [Bool.false_eq_true, ite_false, neg_smul, one_smul, sub_neg_eq_add] using hwω
    have hn : (fun x => ‖HilbertVec.ofVec ((w' ω).grad x)‖ ^ 2) =ᵐ[volumeMeasureOn U]
        fun x => ‖HilbertVec.ofVec ((w ω).grad x)‖ ^ 2 :=
      (hc'.trans hc.symm).fun_comp (fun y => ‖HilbertVec.ofVec y‖ ^ 2)
    change ENNReal.ofReal (Energy.blockNormalizedEnergy ν.1 σ U (w' ω).grad) = D ω
    rw [show D ω = ENNReal.ofReal (Energy.blockNormalizedEnergy ν.1 σ U (w ω).grad) from
      reinsertion_physical_energy_eq z (by positivity : 0 < r) ν.1 σ (div_nonneg ν.2.le hσ.le) (w ω)]
    simp only [Energy.blockNormalizedEnergy, normalizedL2On, volumeAverage, integral_congr_ae hn]
  have hD : MemLp D 8 μ := hw'p.ae_eq heD
  have hDn := (eLpNorm_congr_ae heD.symm).trans_le hw'n
  obtain ⟨hBp, hBn⟩ := reinsertion_physical_even_radial_budget_moment z (m + (i : ℤ)) a ν.1 σ w G hE hD hL
  let x := γ * (h₀ : ℝ)
  have hn : 1 ≤ h₀ := hb.2.2.2.2.1
  have hx : 0 ≤ x := mul_nonneg hg.le (by exact_mod_cast (show 0 ≤ h₀ by omega))
  have hs : Real.sqrt γ ≤ Real.sqrt x :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right hg.le (by exact_mod_cast hn))
  have hs₁ : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.mpr (hγ.trans
    ((min_le_left _ _).trans (h32.trans (by norm_num))))
  have hE₈ : eLpNorm E 8 μ ≤ ENNReal.ofReal (CE * Real.sqrt x) :=
    (eLpNorm_le_eLpNorm_of_exponent_le (p := 8) (q := 48) (by norm_num)).trans
      (hEn.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hs hCE.le)))
  have hb₄ : 1 + eLpNorm E 48 μ ^ 2 ≤ 1 + ENNReal.ofReal CE ^ 2 :=
    add_le_add_right (pow_le_pow_left' (hEn.trans
      (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hCE.le hs₁))) 2) 1
  have hL₄ : eLpNorm L (ENNReal.ofReal (24 / 5)) μ ≤ ENNReal.ofReal (CL * x) := hLr.trans hLn
  have hBound := add_le_add (mul_le_mul' hE₈ hDn) (mul_le_mul' hb₄ hL₄)
  exact ⟨⟨hBp, hBn.trans (hBound.trans_eq (reinsertion_even_radial_constant hCE.le hCD.le hCL.le hx))⟩, hK⟩

end SpontaneousStochasticity.Reinsert
