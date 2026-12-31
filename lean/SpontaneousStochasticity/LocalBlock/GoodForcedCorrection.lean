module

public import SpontaneousStochasticity.LocalBlock.ForcedCutoffCellError
public import SpontaneousStochasticity.LocalBlock.ChildGood
public import SpontaneousStochasticity.Interfaces.Energy
import SpontaneousStochasticity.LocalBlock.SignedViscous
import Homogenization.Deterministic.MultiscaleQuantitiesBasic.Foundation.GeometricOne
import Homogenization.Deterministic.MultiscaleQuantitiesBasic.Response

/-! # The good-cell bounds for the forced Dirichlet correction -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization CoarseObservables
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Pairing
open scoped ENNReal

private theorem localBlock_legacyLower_nonneg {d : ℕ} (Q : TriadicCube d) (a : CoeffField d) :
    0 ≤ (Homogenization.lambdaSq Q (1 / 4) (.finite 2) a)⁻¹ := by
  apply inv_nonneg.mpr
  unfold Homogenization.lambdaSq Homogenization.lambdaSqFinite
  refine Real.rpow_nonneg (tsum_nonneg fun n => mul_nonneg (geometricWeight_nonneg n (by norm_num)) ?_) _
  exact Real.rpow_nonneg (maxDescendantSigmaStarInvNormAtScale_nonneg Q
    (sub_le_self Q.scale (Int.natCast_nonneg n)) a) _

/-- Under the raw child ellipticity test, the scaled Hölder load bounds
the energy and value of its zero-trace Dirichlet correction. This is the
signed version of the bound following line 520. -/
theorem localBlock_goodForcedCorrection (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
    ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (hγ : 0 < γ) (ν : {v : ℝ // 0 < v}) (ω : OmegaReg d γ)
      (m k : ℤ) (hk : 2 ≤ k) (z : Vec d) (b : Bool) (Creg δ β B : ℝ),
      let σ := effectiveDiffusivity P hP m ν
      let j := m + k + 2
      let Q := openCube z ((3 : ℝ) ^ j)
      let A : CoeffField d := fun y => ν.1 • (1 : Mat d) +
        (if b then -1 else (1 : ℝ)) • cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ω) y
      0 < β → β ≤ 1 / 4 → 0 ≤ B →
      ω.1 ∈ localBlock_childGood hP ν Creg δ 40 m k hk z →
      ∀ (F : Vec d → Vec d) (w : H10Function Q),
        IsDivFormWeakSolutionOn A Q w.toH1Function F → ContinuousOn F (closure Q) →
        ENNReal.ofReal (σ.1⁻¹ * (3 : ℝ) ^ ((1 - β) * (j : ℝ))) *
            pairingHolderSeminormOn Q (1 - β) (HilbertVec.ofVec ∘ F) ≤ ENNReal.ofReal B →
        Interfaces.Common.blockNormalizedEnergy ν.1 σ.1 Q w.grad ≤ C * B ∧
          (3 : ℝ) ^ (-(m + k)) * normalizedL2On Q w.toH1Function.toFun ≤ C * B := by
  obtain ⟨C, hC, hforc⟩ := localBlock_forcedCellError d
  let D := (d : ℝ) * (800 * Real.exp 4) * 40
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hD : 0 < D := by dsimp only [D]; positivity
  let C₀ := C * (Real.sqrt D + D)
  refine ⟨C₀, by dsimp only [C₀]; positivity, ?_⟩
  intro γ cstar P hP hγ ν ω m k hk z b Creg δ β B σ j Q A hβ hβ₁ hB hgood F w hw hF hLoad
  let : CompactSpace (closure Q) := isCompact_iff_compactSpace.1
    (CutoffRegularity.localDepth_isCompact_closure j z)
  have hE : ω.1 ∈ localBlock_goodEllipticitySet Q j z le_rfl m ν σ 40 := hgood.1.2
  obtain ⟨hs, Λ, hA⟩ := localBlock_signedCutoff_elliptic hγ ν ω m j z b
  let L := σ.1 * (lambdaSq (originCube d j) (1 / 4) (.finite 2) (fun x => A (x + z)))⁻¹
  have hL₀ : 0 ≤ L := mul_nonneg σ.2.le (localBlock_legacyLower_nonneg _ _)
  have hL : L ≤ D := localBlock_cutoff_legacyLower_le hP hγ ν ω m j z b 40 hE
  let K := pairingHolderSeminormOn Q (1 - β) (HilbertVec.ofVec ∘ F)
  let a := σ.1⁻¹ * (3 : ℝ) ^ ((1 - β) * (j : ℝ))
  have ha : 0 < a := by dsimp only [a]; have := σ.2; positivity
  have hK : K < ⊤ := by
    by_contra! h
    change ENNReal.ofReal a * K ≤ ENNReal.ofReal B at hLoad
    rw [top_unique h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne'] at hLoad
    exact ENNReal.ofReal_lt_top.not_ge hLoad
  have hB' : a * K.toReal ≤ B := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLoad
    change (ENNReal.ofReal a * K).toReal ≤ _ at hh
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hB] at hh
  obtain ⟨hgrad, hval⟩ :=
    hforc z j A ν.1 σ.1 ν.1 Λ β ν.2 σ.2 hβ hβ₁ hA (fun x _ => hs x) F w hw hF hK hL₀
  have hBs : 0 ≤ a * K.toReal := mul_nonneg ha.le ENNReal.toReal_nonneg
  have hj : j - 2 = m + k := by dsimp only [j]; omega
  rw [hj] at hval
  rw [show (fun x => euclideanNorm (w.grad x)) = (fun x => ‖HilbertVec.ofVec (w.grad x)‖) from
    funext fun x => euclideanNorm_eq_norm_ofVec _] at hgrad
  refine ⟨hgrad.trans ?_, hval.trans ?_⟩
  · have hh := mul_le_mul (Real.sqrt_le_sqrt hL) hB' hBs (Real.sqrt_nonneg D)
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hh hC.le).trans ?_
    dsimp only [C₀]
    nlinarith only [mul_nonneg (mul_nonneg hC.le hD.le) hB]
  · have hh := mul_le_mul hL hB' hBs hD.le
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hh hC.le).trans ?_
    dsimp only [C₀]
    nlinarith only [mul_nonneg (mul_nonneg hC.le (Real.sqrt_nonneg D)) hB]

end SpontaneousStochasticity.LocalBlock
