module

public import SpontaneousStochasticity.PairingScaling.Normalize
public import SpontaneousStochasticity.Interfaces.Compare
public import SpontaneousStochasticity.Blocks.RetainedSums
public import Algsuperdiff.Section4.Support.Dirichlet
import SpontaneousStochasticity.Dirmean.HolderRepresentative
import SpontaneousStochasticity.Dirmean.LocalPairing
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.Blocks.FieldSymmetry
import SpontaneousStochasticity.Pairing.Law
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-! # The two signed local pairing orders with divergence loads -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Pairing PairingScaling
open Interfaces.Compare Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

private theorem omission_loaded_pair_representative {d : ℕ} {V : Set (Vec d)}
    (hV : IsOpen V) (m : ℤ) {β s : ℝ} (hβ : β < 1)
    (w : H1Function V) {u : Vec d → ℝ} (hu : u =ᵐ[volumeMeasureOn V] w.toFun)
    (F : Vec d → Vec d) (hN : holderPairNorm m β s V u F < ⊤) :
    ∃ v : H1Function V, v.grad = w.grad ∧ ContinuousOn v.toFun (closure V) ∧
      holderPairNorm m β s V v.toFun F = holderPairNorm m β s V u F := by
  have hn : holderPairNorm m β s V u 0 < ⊤ := by
    refine lt_of_le_of_lt ?_ hN
    rw [Dirmean.dirichlet_holderPairNorm_zero, holderPairNorm]
    exact le_add_of_nonneg_right zero_le
  obtain ⟨v, hvg, hvC, hvN⟩ := Dirmean.exists_dirichlet_continuous_representative hV m hβ w hu hn
  refine ⟨v, hvg, hvC, ?_⟩
  rw [Dirmean.dirichlet_holderPairNorm_zero, Dirmean.dirichlet_holderPairNorm_zero] at hvN
  unfold holderPairNorm
  rw [hvN]

/-- The normalized pair norm bounds the signed cutoff pairing for either
order of the two equations. The H¹ witnesses used for the test keep
the given weak gradients and use the continuous representatives just
on the testing window. -/
theorem omission_abs_local_loaded_pairing {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (Creg : ℝ) (hβ₀ : 0 ≤ Creg * Real.sqrt γ) (hβ : Creg * Real.sqrt γ < 1 / 2)
    (ν : Set.Ioi (0 : ℝ)) (m : ℤ) (z : Vec d) (ω : OmegaReg d γ) :
    let U := openCube z ((3 : ℝ) ^ (m + 2))
    let V := openCube z ((3 : ℝ) ^ (m + 1))
    let Q := openCube z ((3 : ℝ) ^ m)
    let s := (effectiveDiffusivity P hP m ν : ℝ)
    let β := Creg * Real.sqrt γ
    let A := fun x => ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω.1 x
    ∀ (adjoint : Bool) (u v : H1Function U) (F G : Vec d → Vec d),
      IsDivFormWeakSolutionOn (fun x => comparisonOrient adjoint (A x)) U u F →
      IsDivFormWeakSolutionOn (fun x => comparisonOrient (!adjoint) (A x)) U v G →
      ContinuousOn F (closure V) → ContinuousOn G (closure V) →
      ∀ (φ a b : Vec d → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      pairingTestSize m φ < ⊤ → a =ᵐ[volumeMeasureOn V] u.toFun → b =ᵐ[volumeMeasureOn V] v.toFun →
      holderPairNorm m β s V a F < ⊤ → holderPairNorm m β s V b G < ⊤ →
      ENNReal.ofReal |ν.1 * (volume Q).toReal⁻¹ *
        ∫ x in Q, φ x * vecDot (u.grad x) (v.grad x)| ≤
        pairingTestSize m φ * ENNReal.ofReal s * holderPairNorm m β s V a F *
          holderPairNorm m β s V b G * localPairingRandomScore hP Creg m ν z ω.1 := by
  intro U V Q s β A adj u v F G hu hv hFC hGC φ a b hs hc ht htest ha hb haN hbN
  have hV := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ (m + 1))
  have hVU : V ⊆ U := Dirmean.dirichlet_openCube_mono z (by omega)
  let u' := u.restrict hV.isOpen hVU
  let v' := v.restrict hV.isOpen hVU
  have hβ' := hβ.trans (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨p, hp, hpC, hpN⟩ := omission_loaded_pair_representative hV.isOpen m hβ' u' ha F haN
  obtain ⟨q, hq, hqC, hqN⟩ := omission_loaded_pair_representative hV.isOpen m hβ' v' hb G hbN
  have hγ : 0 < γ := by obtain ⟨h, _, _, _, _, _⟩ := hP; exact h.gamma_pos
  let κ := Algsuperdiff.Section3.Cutoff.cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ω)
  have he (x : Vec d) : Blocks.retainedShellSum m ∅ ∅ ω.1 x = κ x :=
    Blocks.retainedShellSum_eq_abk_cutoff hγ ω m x
  have heA : A = fun x => ν.1 • (1 : Mat d) + κ x := by
    funext x
    exact congrArg (fun M => ν.1 • (1 : Mat d) + M) (he x)
  have heAt : (fun x => (A x).transpose) = fun x => ν.1 • (1 : Mat d) + -κ x := by
    funext x
    change (ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω.1 x).transpose = _
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      Blocks.retainedShellSum_skew m ∅ ∅ ω.1 x, he]
  have hpw : IsDivFormWeakSolutionOn (fun x => comparisonOrient adj (A x)) V p F := by
    intro w
    have hh := isDivFormWeakSolutionOn_restrict hV.isOpen hVU hu w
    simpa only [hp] using hh
  have hqw : IsDivFormWeakSolutionOn (fun x => comparisonOrient (!adj) (A x)) V q G := by
    intro w
    have hh := isDivFormWeakSolutionOn_restrict hV.isOpen hVU hv w
    simpa only [hq] using hh
  have hscore := localPairingRandomScore_lt_top hP Creg hβ₀ hβ m ν z ω.1
  have hs₀ : 0 ≤ s := (effectiveDiffusivity P hP m ν).2.le
  have hr : |ν.1 * (volume Q).toReal⁻¹ * ∫ x in Q, φ x * vecDot (p.grad x) (q.grad x)| ≤
      (pairingTestSize m φ).toReal * s * (holderPairNorm m β s V p.toFun F).toReal *
        (holderPairNorm m β s V q.toFun G).toReal *
        (localPairingRandomScore hP Creg m ν z ω.1).toReal := by
    cases adj
    · change IsDivFormWeakSolutionOn A V p F at hpw
      change IsDivFormWeakSolutionOn (fun x => (A x).transpose) V q G at hqw
      exact abs_cutoff_pairing_le hP Creg hβ₀ hβ ν m z ω p q F G φ hpC hqC hFC hGC
        (heA ▸ hpw) (heAt ▸ hqw) hs hc ht (hpN ▸ haN) (hqN ▸ hbN)
    · change IsDivFormWeakSolutionOn (fun x => (A x).transpose) V p F at hpw
      change IsDivFormWeakSolutionOn A V q G at hqw
      have hh := abs_cutoff_pairing_le hP Creg hβ₀ hβ ν m z ω q p G F φ hqC hpC hGC hFC
        (heA ▸ hqw) (heAt ▸ hpw) hs hc ht (hqN ▸ hbN) (hpN ▸ haN)
      rw [mul_right_comm _ (holderPairNorm m β s V q.toFun G).toReal,
        show (fun x => φ x * vecDot (q.grad x) (p.grad x)) =
          (fun x => φ x * vecDot (p.grad x) (q.grad x)) by
          funext x; rw [vecDot_comm]] at hh
      exact hh
  rw [hp, hq, hpN, hqN] at hr
  have hh := ENNReal.ofReal_le_ofReal hr
  rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal htest.ne, ENNReal.ofReal_toReal haN.ne,
    ENNReal.ofReal_toReal hbN.ne, ENNReal.ofReal_toReal hscore.ne] at hh

end SpontaneousStochasticity.Omit
