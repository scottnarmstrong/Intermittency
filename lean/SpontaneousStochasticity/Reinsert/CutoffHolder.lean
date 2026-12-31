module

public import SpontaneousStochasticity.Interfaces.Perturb
import SpontaneousStochasticity.Perturb.InterfaceProof
import Algsuperdiff.Section3.Provider.Stream.ShellDerivativeControl

/-! # The unperturbed cutoff Hölder estimate for a forced correction -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces.Perturb
open Algsuperdiff.Frozen.Assumptions (ShellField)
open Algsuperdiff.Section4.Support Algsuperdiff.Section3.Provider.Stream
open scoped ENNReal Matrix.Norms.Elementwise

private theorem reinsertion_zero_perturbation_size {d : ℕ} (m : ℤ)
    (U : Set (Vec d)) (s : ℝ) :
    skewPerturbationDerivativeSize m U s (0 : CoeffField d) = 0 := by
  have hzero : ShellField.matrixDerivativeNorm (0 : ShellField.MatrixDerivative d) = 0 := by
    simpa only [smul_zero, zero_mul] using
      (matrixDerivativeNorm_smul_of_nonneg (c := 0) le_rfl (0 : ShellField.MatrixDerivative d))
  simp [skewPerturbationDerivativeSize, Pi.zero_def, hzero]

/-- At the zero perturbation, the prefactor in the forced cutoff estimate
reduces to a constant times the translated depth factor. This is the
Hölder readout on the parent and child in sections/05-contraction.tex:339,346. -/
theorem exists_reinsertion_cutoff_holder_estimate (d : ℕ) [NeZero d] (cstar : ℝ)
    (hcstar : 0 < cstar) (Creg : ℝ)
    (hreg : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ Creg * Real.sqrt γ₀ ≤ 1 / 4 ∧ 0 < C ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (m : ℤ) (ν : {v : ℝ // 0 < v}) (z : Vec d),
        let s := (effectiveDiffusivity P hP m ν : ℝ)
        let β := Creg * Real.sqrt γ
        let U := openCube z ((3 : ℝ) ^ (m + 2))
        let V := openCube z ((3 : ℝ) ^ (m + 1))
        ∀ᵐ ω ∂P.toMeasure,
          let Y := skewPerturbationDepth hP ν Creg m (ShellField.translateSequence z ω)
          let Z := (3 : ℝ) ^ (β * (Y.toNat : ℝ))
          ∀ (sign : Bool) (g : Vec d → Vec d) (u : H1Function U),
            ContinuousOn g (closure U) →
            Pairing.pairingHolderSeminormOn (closure U) (1 - β) (HilbertVec.ofVec ∘ g) < ∞ →
            IsDivFormWeakSolutionOn
              (fun x => ν.1 • (1 : Mat d) + (if sign then (1 : ℝ) else -1) •
                Blocks.retainedShellSum m ∅ ∅ ω x) U u g →
            ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict V] u.toFun ∧
              ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) *
                Pairing.pairingHolderSeminormOn V (1 - β) v ≤
              ENNReal.ofReal (C * Z) *
                (ENNReal.ofReal ((3 : ℝ) ^ (-m) * Classical.normalizedCubeOscillation U u.toFun) +
                 ENNReal.ofReal (s⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ))) *
                   Pairing.pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ g)) := by
  obtain ⟨γ₀, C, hγ₀, h32, hβ, hC, HC⟩ :=
    SpontaneousStochasticity.Perturb.perturbedHolderStmt_holds d cstar hcstar Creg hreg
  refine ⟨γ₀, C, hγ₀, h32, hβ, hC, ?_⟩
  intro γ hγ hsmall P hP m ν z s β U V
  filter_upwards [HC γ hγ hsmall P hP m ν z] with ω ⟨_, _, hsolve⟩
  intro Y Z sign g u hgc hG hweak
  have hc : ContDiffOn ℝ 1 (0 : CoeffField d) (closure U) := contDiffOn_const
  have hD : fderivWithin ℝ (0 : CoeffField d) (closure U) = 0 := by
    change fderivWithin ℝ (Function.const (Vec d) (0 : Mat d)) (closure U) = 0
    exact fderivWithin_const _
  have hlip : LipschitzOnWith 0 (fderivWithin ℝ (0 : CoeffField d) (closure U)) (closure U) := by
    rw [hD]
    exact (LipschitzWith.const (0 : Vec d →L[ℝ] Mat d)).lipschitzOnWith
  have hs : ∀ x ∈ closure U, ((0 : CoeffField d) x).transpose = -(0 : CoeffField d) x := by
    simp
  have he := hsolve sign 0 g u hc ⟨0, hlip⟩ hs hgc hG (by simpa only [Pi.zero_apply, add_zero] using hweak)
  simpa only [reinsertion_zero_perturbation_size, mul_zero, add_zero, Real.one_rpow, mul_one, U, V, s, β, Y, Z] using he

end SpontaneousStochasticity.Reinsert
