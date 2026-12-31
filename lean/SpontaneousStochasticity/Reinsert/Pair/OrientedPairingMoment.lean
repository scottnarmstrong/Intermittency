module

public import SpontaneousStochasticity.Reinsert.Pair.LocalPairingMoment
import SpontaneousStochasticity.Reinsert.Pair.OrientedPairGradients

/-! # The expected pairing with coefficients evaluated on oriented samples -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Grad Pairing PairingScaling Gauge
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open scoped ENNReal InnerProductSpace

/-- Use the local pairing bound for the forward equation on the sample
and the adjoint equation on its whole-shell negation. -/
theorem reinsertion_oriented_pairing_bound {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (hg : 0 < γ) (Creg : ℝ) (hβ₀ : 0 ≤ Creg * Real.sqrt γ) (hβ : Creg * Real.sqrt γ < 1 / 2)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (χ : Vec d → ℝ) (hc : ContDiff ℝ 1 χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ openCube (0 : Vec d) ((3 : ℝ) ^ m))
    (hχm : volumeAverage (openCube (0 : Vec d) ((3 : ℝ) ^ m)) χ = 1 / 2)
    (B : ℝ) (hB : 0 ≤ B) (hχB : pairingTestSize m χ ≤ ENNReal.ofReal B)
    (X Y : ShellGradientL2 P) :
    let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
    let V := openCube (0 : Vec d) ((3 : ℝ) ^ (m + 1))
    let σ := (effectiveDiffusivity P hP m ν : ℝ)
    let β := Creg * Real.sqrt γ
    let a (ω : OmegaReg d γ) y := coefficientCutoff ν.1 m (cutoffSampleOfOmegaReg hg ω) y
    ∀ (u v : OmegaReg d γ → H1Function V) (F G : OmegaReg d γ → Vec d → Vec d),
    (∀ᵐ ω ∂μ, ((u ω).grad =ᵐ[volumeMeasureOn V] fun x => (shellRealization X ω.1 x).toVec) ∧
      ContinuousOn (u ω).toFun (closure V) ∧ ContinuousOn (F ω) (closure V) ∧
      IsDivFormWeakSolutionOn (a ω) V (u ω) (F ω)) →
    (∀ᵐ ω ∂μ, ((v ω).grad =ᵐ[volumeMeasureOn V] fun x => (shellRealization Y ω.1 x).toVec) ∧
      ContinuousOn (v ω).toFun (closure V) ∧ ContinuousOn (G ω) (closure V) ∧
      IsDivFormWeakSolutionOn (a (negateOmegaReg ω)) V (v ω) (G ω)) →
    let N (ω : OmegaReg d γ) := holderPairNorm m β σ V (u ω).toFun (F ω)
    let M (ω : OmegaReg d γ) := holderPairNorm m β σ V (v ω).toFun (G ω)
    let p := ENNReal.ofReal (8 / 3)
    MemLp N p μ → MemLp M p μ →
      ENNReal.ofReal |ν.1 * ⟪X, Y⟫_ℝ| ≤ ENNReal.ofReal (2 * B * σ) *
        localPairingFourthMoment hP Creg m ν * (eLpNorm N p μ * eLpNorm M p μ) := by
  intro μ V σ β a u v F G hu hv N M p hN hM
  have hh : ∀ᵐ ω ∂μ, ContinuousOn (u ω).toFun (closure V) ∧ ContinuousOn (v ω).toFun (closure V) ∧
      ContinuousOn (F ω) (closure V) ∧ ContinuousOn (G ω) (closure V) ∧
      IsDivFormWeakSolutionOn (fun y => ν.1 • (1 : Mat d) + cutoff m (cutoffSampleOfOmegaReg hg ω) y)
        V (u ω) (F ω) ∧
      IsDivFormWeakSolutionOn (fun y => ν.1 • (1 : Mat d) + -cutoff m (cutoffSampleOfOmegaReg hg ω) y)
        V (v ω) (G ω) := by
    filter_upwards [hu, hv] with ω ⟨_, huC, hFC, hU⟩ ⟨_, hvC, hGC, hV⟩
    have huA (x : Vec d) : a ω x = ν.1 • (1 : Mat d) + cutoff m (cutoffSampleOfOmegaReg hg ω) x :=
      reinsertion_pairing_cutoff_orientation hg ν.1 m false ω x
    have hvA (x : Vec d) : a (negateOmegaReg ω) x =
        ν.1 • (1 : Mat d) + -cutoff m (cutoffSampleOfOmegaReg hg ω) x :=
      reinsertion_pairing_cutoff_orientation hg ν.1 m true ω x
    exact ⟨huC, hvC, hFC, hGC, (funext huA) ▸ hU, (funext hvA) ▸ hV⟩
  exact reinsertion_stationary_pairing_bound hP Creg hβ₀ hβ ν m χ hc hχc hχs hχm B hB hχB
    X Y u v F G (hu.mono fun _ hw => hw.1) (hv.mono fun _ hw => hw.1) hh hN hM

/-- Apply the probability norm bounds in the two factors, with a
nonnegative common scale for their product. -/
theorem reinsertion_pairing_product_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} {N M : Ω → ℝ≥0∞} {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {r : ℝ≥0∞} {y : ℝ}
    (hN : eLpNorm N p μ ≤ ENNReal.ofReal B)
    (hM : eLpNorm M p μ ≤ ENNReal.ofReal C)
    (hy : ENNReal.ofReal |y| ≤ ENNReal.ofReal A * r * (eLpNorm N p μ * eLpNorm M p μ)) :
    ENNReal.ofReal |y| ≤ ENNReal.ofReal (A * B * C) * r := by
  refine hy.trans ((mul_le_mul_right (mul_le_mul' hN hM) _).trans_eq ?_)
  calc
    _ = (ENNReal.ofReal A * (ENNReal.ofReal B * ENNReal.ofReal C)) * r := by ac_rfl
    _ = _ := by rw [← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul hA, ← mul_assoc]


end SpontaneousStochasticity.Reinsert
