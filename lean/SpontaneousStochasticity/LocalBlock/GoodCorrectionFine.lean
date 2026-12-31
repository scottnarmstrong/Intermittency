module

public import SpontaneousStochasticity.LocalBlock.GoodFineHolder
public import SpontaneousStochasticity.LocalBlock.ChildGood
import SpontaneousStochasticity.LocalBlock.GoodFineTests
import SpontaneousStochasticity.LocalBlock.GoodForcedCorrection
import SpontaneousStochasticity.LocalBlock.HomogeneousChildEnergy
import SpontaneousStochasticity.LocalBlock.ChildEnergyRestriction
import SpontaneousStochasticity.LocalBlock.ChildLoad
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-! # Fine pair norms of the two child Dirichlet remainders -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Interfaces.Common Pairing
open scoped ENNReal

/-- The good fine tests simultaneously control the pair norms of the
harmonic and forced remainders. The input sizes are the scaled value
of the harmonic remainder and the scaled child load. -/
theorem localBlock_goodCorrectionFine (d : ℕ) [NeZero d] (cstar Creg : ℝ)
    (hcs : 0 < cstar) (hreg : isCutoffPairingRegularityConstant d cstar Creg) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < C ∧
      ∀ {γ : ℝ} (hγ : 0 < γ), γ ≤ γ₀ →
      ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m : ℤ) (l : Fin d → ℤ),
        let s := (effectiveDiffusivity P hP m ν).1
        let β := Creg * Real.sqrt γ
        let y : Vec d := (3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ)
        let V := openCube y ((3 : ℝ) ^ (m + 1))
        ∀ᵐ ω ∂P.toMeasure, ∀ (hω : ω ∈ OmegaReg d γ)
          (k : ℤ) (hk : 2 ≤ k) (z : Vec d) (b : Bool) (δ E B : ℝ),
          0 ≤ E → 0 ≤ B → β ≤ 1 / 4 →
          l ∈ localBlock_fineNeighbors m k z →
          ω ∈ localBlock_childGood hP ν Creg δ 40 m k hk z →
          let j := m + k + 2
          let Q := openCube z ((3 : ℝ) ^ j)
          let A : CoeffField d := fun x => ν.1 • (1 : Mat d) +
            (if b then -1 else (1 : ℝ)) • cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ⟨ω, hω⟩) x
          ∀ (η : H1Function Q) (w : H10Function Q) (F : Vec d → Vec d),
            IsDivFormWeakSolutionOn A Q η 0 →
            IsDivFormWeakSolutionOn A Q w.toH1Function F → ContinuousOn F (closure Q) →
            (3 : ℝ) ^ (-(m + k)) * normalizedL2On Q η.toFun ≤ E →
            ENNReal.ofReal (s⁻¹ * (3 : ℝ) ^ ((1 - β) * (j : ℝ))) *
                pairingHolderSeminormOn Q (1 - β) (HilbertVec.ofVec ∘ F) ≤ ENNReal.ofReal B →
            ∃ η' w' : H1Function V, η'.grad = η.grad ∧ w'.grad = w.grad ∧
              ContinuousOn η'.toFun (closure V) ∧ ContinuousOn w'.toFun (closure V) ∧
              IsDivFormWeakSolutionOn A V η' 0 ∧ IsDivFormWeakSolutionOn A V w' F ∧
              holderPairNorm m β s V η'.toFun 0 + holderPairNorm m β s V w'.toFun F ≤
                ENNReal.ofReal (C * (3 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ)) * (E + B)) := by
  obtain ⟨Ce, hCe, HE⟩ := localBlock_homogeneousChildEnergy d
  obtain ⟨Cf, hCf, HF⟩ := localBlock_goodForcedCorrection d
  obtain ⟨γ₀, C, hg₀, hg₁, hC, HH⟩ := localBlock_goodFineHolder d cstar Creg hcs hreg
  refine ⟨γ₀, C * (Ce + Cf + 27), hg₀, hg₁, by positivity, ?_⟩
  intro γ hγ hsmall P hP ν m l s β y V
  let U := openCube y ((3 : ℝ) ^ (m + 2))
  have hs : 0 < s := (effectiveDiffusivity P hP m ν).2
  have hCreg : 1 ≤ Creg := by
    obtain ⟨_, _, _, _, _, hh, _⟩ := hreg
    exact hh
  have hβ : 0 < β := mul_pos (zero_lt_one.trans_le hCreg) (Real.sqrt_pos.mpr hγ)
  filter_upwards [HH hγ hsmall hP ν m y] with ω hh
  intro hω k hk z b δ E B hE hB hβ₁ hl hgood j Q A η w F hη hw hF hηVal hFSize
  obtain ⟨hL, hD⟩ := localBlock_goodChild_fineTests hP hγ ν ⟨ω, hω⟩ Creg δ 40 m k hk z hgood l hl
  have hmeet := (localBlock_mem_fineNeighbors m k z l).mp hl
  have hU : U ⊆ Q := localBlock_fineNeighbor_window_subset m k hk z y hmeet
  let hDom := Resolvent.killed_openCube_domain y ((3 : ℝ) ^ (m + 2))
  let ηU := η.restrict hDom.isOpen hU
  let wU := w.toH1Function.restrict hDom.isOpen hU
  have hηU := isDivFormWeakSolutionOn_restrict hDom.isOpen hU hη
  have hwU := isDivFormWeakSolutionOn_restrict hDom.isOpen hU hw
  let D := (3 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ))
  have hD₁ : 1 ≤ D := by
    have hkR : (0 : ℝ) ≤ k := by exact_mod_cast (show 0 ≤ k by omega)
    exact Real.one_le_rpow (by norm_num) (mul_nonneg (by positivity) hkR)
  have hD₀ : 0 ≤ D := zero_le_one.trans hD₁
  have hηE := (HE hP hγ ν ⟨ω, hω⟩ m k hk z b Creg δ hgood η hη y hmeet).trans
    (mul_le_mul_of_nonneg_left hηVal (mul_nonneg hCe.le hD₀))
  have hwE : blockNormalizedEnergy ν.1 s U w.grad ≤ D * (Cf * B) := by
    have h₁ := (HF hP hγ ν ⟨ω, hω⟩ m k hk z b Creg δ β B hβ hβ₁ hB hgood F w hw hF hFSize).1
    exact (localBlock_childEnergyRestriction m k z y ν.1 s hU w.toH1Function).trans
      (mul_le_mul_of_nonneg_left h₁ hD₀)
  have hFSize' := localBlock_rescaleHolderLoad_le m j (by dsimp only [j]; omega)
    hβ.le (by linarith only [hβ₁]) hs F hU
  have hFSize'' := hFSize'.trans (mul_le_mul_right hFSize 27)
  have h27 : (27 : ℝ≥0∞) * ENNReal.ofReal B = ENNReal.ofReal (27 * B) := by
    conv_lhs => lhs; rw [← ENNReal.ofReal_ofNat]
    rw [← ENNReal.ofReal_mul (by norm_num)]
  rw [h27] at hFSize''
  have hZero : pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ (0 : Vec d → Vec d)) = 0 := by
    unfold pairingHolderSeminormOn
    simp
  have hCont : ContinuousOn (0 : Vec d → Vec d) (closure U) := continuous_zero.continuousOn
  obtain ⟨η', hη', hCη, hWη, hNormη⟩ := hh hω hL hD b 0 ηU (Ce * D * E) 0
    (by positivity) le_rfl hηU hCont hηE (by rw [hZero, mul_zero]; exact bot_le)
  obtain ⟨w', hw', hCw, hWw, hNormw⟩ := hh hω hL hD b F wU (D * (Cf * B)) (27 * B)
    (by positivity) (by positivity) hwU (hF.mono (closure_mono hU)) hwE hFSize''
  refine ⟨η', w', hη', hw', hCη, hCw, hWη, hWw, ?_⟩
  refine (add_le_add hNormη hNormw).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hCD : C * (27 * B) ≤ C * D * (27 * B) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hD₁) hC.le
  nlinarith only [hCD, mul_nonneg (mul_nonneg (mul_nonneg hC.le hD₀) hCe.le) hB,
    mul_nonneg (mul_nonneg (mul_nonneg hC.le hD₀) hCf.le) hE,
    mul_nonneg (mul_nonneg (mul_nonneg hC.le hD₀) hE) (by norm_num : (0 : ℝ) ≤ 27)]

end SpontaneousStochasticity.LocalBlock
