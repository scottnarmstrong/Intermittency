module

public import SpontaneousStochasticity.Omit.LocalHolderCover
public import SpontaneousStochasticity.Interfaces.Omit
import SpontaneousStochasticity.Omit.DerivativeGap
import SpontaneousStochasticity.Omit.LoadGauge
import SpontaneousStochasticity.Omit.LoadMoments
import SpontaneousStochasticity.Omit.LoadProduct
import SpontaneousStochasticity.Blocks.DerivativeMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # The order-12 forcing estimate on the expansion cube -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff Homogenization
open MeasureTheory Pairing Interfaces.Omit Interfaces.Blocksetup Interfaces.Energy
open CoarseObservables Blocks Grad Diffstat
open scoped ENNReal Matrix.Norms.Elementwise

/-- The actual centered load from the upper shell band has a measurable
order-12 majorant of size `ε√γ` in the normalization of the large box.
The same bound applies to each of the two signs. -/
theorem exists_omission_small_load (d : ℕ) [NeZero d] (cstar : ℝ) (hd : 2 ≤ d) (hcstar : 0 < cstar)
    (Creg K1 cH Chom : ℝ)
    (hCreg : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg)
    (hconstants : Interfaces.Common.isOmissionBlockEnergyConstants d cstar cH K1)
    (hChom : isOmissionHomogenizationConstant d Chom) :
    ∃ C : ℝ, 0 < C ∧ ∀ eps ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
      ∀ gamma : ℝ, gamma ≤ gamma0 → IsContractionRegime gamma Creg →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
          (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ),
          let h := blockWidth c1 gamma
          let h₀ := omissionLowerWidth d Chom eps gamma
          let n₂ := m + omissionFirstWidth Chom eps + ⌈Real.log gamma⁻¹ / Real.log 3⌉
          IsActiveEnergyBlock gamma cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
          ∀ (e : Vec d), ‖HilbertVec.ofVec e‖ = 1 → ∀ adjoint : Bool,
          let β := Creg * Real.sqrt gamma
          let σ : ℝ := effectiveDiffusivity P hP m ν
          let s : ℝ := if adjoint then -1 else 1
          let κ := fun ω x => s • retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ ω x
          ∀ {ρ : ℝ} (hκ : IsStationarySkewField P κ ρ),
          let Fstat := stationaryCorrection hP hκ ν e
          let Q := openCube (0 : Vec d) ((3 : ℝ) ^ (n₂ + 2))
          let W := openCube (0 : Vec d) ((3 : ℝ) ^ (n₂ + 4))
          ∃ M : ShellSequence d → ℝ, MemLp M 12 P.toMeasure ∧
            eLpNorm M 12 P.toMeasure ≤ ENNReal.ofReal (C * eps * Real.sqrt gamma) ∧
            ∀ᵐ ω ∂P.toMeasure, ∃ u : H1Function W,
              isBlockPotentialOn e Fstat ω u ∧ ContinuousOn u.toFun (closure Q) ∧
              let H := fun x => s • finiteShellIncrement ω (m + h₀) (m + h) x
              let F := fun x => (u.toFun x - volumeAverage Q u.toFun) • blockColumnDivergence H x
              ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * ((n₂ + 2 : ℤ) : ℝ))) *
                pairingHolderSeminormOn Q (1 - β) (HilbertVec.ofVec ∘ F) ≤ ENNReal.ofReal (M ω) := by
  obtain ⟨CP, hCP, HP⟩ := exists_omission_large_load_product d
  obtain ⟨CU, gU, hCU, hgU, hgU32, HU⟩ :=
    exists_omission_neutral_holder_cover d cstar hd hcstar Creg K1 cH hCreg hconstants
  obtain ⟨gD, CD, hgD, _, hCD, HD⟩ := Blocks.normalized_upperBlock_derivative_moment d cstar hcstar
  let c := CP * (4 * (d : ℝ))
  have hc : 0 < c := by dsimp only [c]; positivity
  let A := CD * Real.sqrt 24
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let C := c * (A * CU * (3 : ℝ) ^ ((d : ℝ) / 8))
  refine ⟨C, by dsimp only [C, A]; positivity, ?_⟩
  intro eps heps
  refine ⟨min gU gD, lt_min hgU hgD, (min_le_left _ _).trans hgU32, ?_⟩
  intro gamma hgamma hreg P hP ν m c1 h h₀ n₂ hblock e he adjoint β σ s κ ρ hκ Fstat Q W
  have hγ := hreg.1
  have hγ1 : gamma ≤ 1 := hgamma.trans ((min_le_left _ _).trans (hgU32.trans (by norm_num)))
  have hK : 1 ≤ contractionBlockK K1 Creg cH := hreg.2.1.trans
    ((le_max_left _ _).trans (le_max_right _ _))
  have hc1 : c1 ≤ 1 := hblock.2.2.1.trans (inv_le_one_of_one_le₀ hK)
  have hquarter : (h₀ : ℝ) ≤ (h : ℝ) / 4 := by
    have H : 4 * (h₀ : ℝ) ≤ (h : ℝ) := by exact_mod_cast hblock.2.2.2.2.2
    linarith only [H]
  obtain ⟨h0, hlt, hhi, hj, hmn, hn⟩ := omission_scale_admissibility d hChom.1 hγ hγ1 hc1 m hquarter
  have hn₂ : m + 1 ≤ n₂ := by
    have hfirst : 4 ≤ omissionFirstWidth Chom eps := by
      exact (by
        unfold omissionFirstWidth
        have hle : (0 : ℤ) ≤ ⌈2 * Chom * |Real.log (eps ^ (2 : ℕ))|⌉ :=
          Int.ceil_nonneg (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hChom.1)) (abs_nonneg _))
        omega)
    omega
  obtain ⟨N, hN, hNnorm, hU⟩ :=
    HU gamma (hgamma.trans (min_le_left _ _)) hreg P hP ν m c1 h₀ hblock n₂ hn₂ e he adjoint hκ
  let R : ℝ≥0∞ := (↑(3 ^ (d * (n₂ - m + 3).toNat) : ℕ) : ℝ≥0∞) ^ (1 / 24 : ℝ)
  have hR : R ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp)
  obtain ⟨_, hNreal, hNr⟩ := omission_cover_majorant_toReal P.toMeasure hN
    (ENNReal.mul_ne_top hR ENNReal.ofReal_ne_top) hNnorm
  have hNnorm' : eLpNorm (fun ω => (N ω).toReal) 24 P.toMeasure ≤
      ENNReal.ofReal (CU * ((3 : ℝ) ^ (d * (n₂ - m + 3).toNat)) ^ (1 / 24 : ℝ)) := by
    refine hNr.trans_eq ?_
    have he : R = ENNReal.ofReal (((3 : ℝ) ^ (d * (n₂ - m + 3).toNat)) ^ (1 / 24 : ℝ)) := by
      dsimp only [R]
      rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
      norm_cast
    rw [he, mul_comm, ENNReal.ofReal_mul hCU.le]
  let D := fun ω => |blockDerivativeSize (n₂ + 2) 0 (normalizedUpperBlock P hP ν m h h₀ ω)|
  have hD₁ := HD gamma hγ (hgamma.trans (min_le_right _ _)) P hP ν m h₀ h (n₂ + 2) h0 hlt hhi
    (hj.trans (le_add_of_nonneg_right zero_le_one)) 0 24 (by norm_num)
  rw [ENNReal.ofReal_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 24)] at hD₁
  have hD' : eLpNorm D 24 P.toMeasure ≤ ENNReal.ofReal (A * Real.sqrt gamma *
      (3 : ℝ) ^ (n₂ + 2 - m - h₀)) := by
    unfold D
    have hnon (ω : ShellSequence d) :
        0 ≤ blockDerivativeSize (n₂ + 2) 0 (normalizedUpperBlock P hP ν m h h₀ ω) := by
      unfold blockDerivativeSize
      exact add_nonneg
        (mul_nonneg (by positivity) (Real.iSup_nonneg fun _ => ShellField.matrixDerivativeNorm_nonneg _))
        (mul_nonneg (by positivity) (Real.iSup_nonneg fun _ => ShellField.matrixSecondDerivativeNorm_nonneg _))
    simpa only [abs_of_nonneg (hnon _), A, mul_assoc] using hD₁
  obtain ⟨hProd, hProdNorm⟩ := omission_load_majorant_moment P.toMeasure d Chom
    heps hγ hγ1 m (by omega) (hD'.trans_lt ENNReal.ofReal_lt_top) hNreal hA hCU.le hD' hNnorm'
  let M := c • (D * fun ω => (N ω).toReal)
  have hM : MemLp M 12 P.toMeasure := hProd.const_smul c
  have hMnorm : eLpNorm M 12 P.toMeasure ≤ ENNReal.ofReal (C * eps * Real.sqrt gamma) := by
    unfold M
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hc.le]
    refine (mul_le_mul_right hProdNorm _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hc.le]
    congr 1
    dsimp only [C]
    ring
  refine ⟨M, hM, hMnorm, ?_⟩
  filter_upwards [hU] with ω hω
  obtain ⟨hNfin, u, hu, huC, huH⟩ := hω
  let H := fun x => s • finiteShellIncrement ω (m + h₀) (m + h) x
  let F := fun x => (u.toFun x - volumeAverage Q u.toFun) • blockColumnDivergence H x
  refine ⟨u, hu, huC, ?_⟩
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  have hβ : 0 ≤ β := mul_nonneg (zero_le_one.trans hreg.2.1) (Real.sqrt_nonneg _)
  have hβ₁ : β ≤ 1 / 4 := by
    have hh := hreg.2.2.1
    dsimp only [β]
    linarith only [hh, hγ]
  have hufin : pairingHolderSeminormOn Q (1 - β) u.toFun < ⊤ :=
    huH.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hNfin)
  obtain ⟨hHC, hHskew, hGauge⟩ := omission_upper_shell_load_gauge hP ν m h h₀ (n₂ + 2) adjoint ω
  have hGauge' : forcingHolderGauge (n₂ + 2) σ Q H ≤ ENNReal.ofReal (D ω) :=
    hGauge.trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
  have hscale : ENNReal.ofReal ((3 : ℝ) ^ (-β * ((n₂ + 2 : ℤ) : ℝ))) *
      pairingHolderSeminormOn Q (1 - β) u.toFun ≤ ENNReal.ofReal (4 * (d : ℝ)) * N ω := by
    refine (mul_le_mul_right huH _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← Real.rpow_add (by norm_num),
      neg_mul, neg_add_cancel, Real.rpow_zero, one_mul]
  have hprod := HP 0 (n₂ + 2) σ β hσ hβ hβ₁ H hHC.contDiffOn
    (fun x _ => hHskew x) u.toFun hufin
  refine hprod.trans ((mul_le_mul' (mul_le_mul_right hGauge' _) hscale).trans_eq ?_)
  have hNcast : N ω = ENNReal.ofReal (N ω).toReal := (ENNReal.ofReal_toReal hNfin.ne).symm
  rw [hNcast, ← ENNReal.ofReal_mul (show 0 ≤ 4 * (d : ℝ) by positivity),
    ← ENNReal.ofReal_mul hCP.le, ← ENNReal.ofReal_mul (mul_nonneg hCP.le (abs_nonneg _))]
  congr 1
  change _ = c * (D ω * (N ω).toReal)
  dsimp only [c]
  ring

end SpontaneousStochasticity.Omit
