module

public import SpontaneousStochasticity.LocalBlock.FinePairNorm
public import SpontaneousStochasticity.LocalBlock.WindowEquation
public import SpontaneousStochasticity.PairingScaling.Normalize
import SpontaneousStochasticity.Perturb.SmoothLoad
import Algsuperdiff.Assumptions.ShellField.J2Observable
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # The pointwise pairing bound on a fine window -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Interfaces.Blocksetup Pairing PairingScaling
open scoped ENNReal Matrix.Norms.Elementwise

private theorem localBlock_contDiff_increment {d : ℕ} (ω : ShellSequence d) (m n : ℤ) :
    ContDiff ℝ 2 (fun x => finiteShellIncrement ω m n x) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro l
  simp only [finiteShellIncrement_apply_entry]
  exact ContDiff.sum fun k _ => contDiff_pi.mp (contDiff_pi.mp ((ω k).contDiff_two) i) l

private theorem localBlock_loadContinuous {d : ℕ} {U : Set (Vec d)}
    {u : Vec d → ℝ} {F : Vec d → Vec d} (hu : ContinuousOn u (closure U))
    (hF : ContinuousOn F (closure U)) (H : CoeffField d) (hH : ContDiff ℝ 2 H) :
    ContinuousOn (fun x => F x + (u x - volumeAverage U u) • blockColumnDivergence H x)
      (closure U) := by
  apply hF.add
  apply (hu.sub continuousOn_const).smul
  apply Continuous.continuousOn
  apply continuous_pi
  intro j
  refine continuous_finsetSum _ (fun i _ => ?_)
  exact ((contDiff_pi.mp (contDiff_pi.mp hH i) j).continuous_fderiv (by norm_num)).clm_apply
    continuous_const

/-- Each fine test in the localization is bounded by the local score
times its test size and the two recentered pair norms. -/
theorem localBlock_finePairing (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (_hγ : 0 < γ) (ν : {v : ℝ // 0 < v}) (Creg : ℝ) (m h : ℤ) (_hh : 0 ≤ h)
      (zt z : Vec d) (ω : OmegaReg d γ),
      let β := Creg * Real.sqrt γ
      let U := openCube z ((3 : ℝ) ^ (m + 1))
      let V := openCube zt ((3 : ℝ) ^ (m + h + 1))
      let Q := openCube z ((3 : ℝ) ^ m)
      let s := (effectiveDiffusivity P hP m ν).1
      let st := (effectiveDiffusivity P hP (m + h) ν).1
      let K := pairingLocalCutoffField (m + h) zt ω.1
      let H : CoeffField d := fun x => finiteShellIncrement ω.1 m (m + h) x
      0 ≤ β → β ≤ 1 / 4 → β + γ ≤ 1 →
      (3 : ℝ) ^ (β * (h : ℝ)) ≤ 2 →
      st ≤ 5 / 3 * (3 : ℝ) ^ (γ * (h : ℝ)) * s →
      U ⊆ V →
      ∀ u v : H1Function V, ∀ F G : Vec d → Vec d,
      IsLocalPairingSolution (m + h) β ν st K u F →
      IsLocalPairingSolution (m + h) β ν st (pairingAdjoint K) v G →
      ∀ φ : Vec d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      let S := (localPairingRandomScore hP Creg m ν z ω.1).toReal
      let M (H : CoeffField d) := 3 + ENNReal.ofReal C * forcingHolderGauge m s U H
      |ν.1 * (volume Q).toReal⁻¹ * ∫ x in Q, φ x * vecDot (u.grad x) (v.grad x)| ≤
        (pairingTestSize m φ).toReal * s * (M H).toReal * (M (-H)).toReal * S := by
  obtain ⟨C, hC, hnorm⟩ := localBlock_finePairNorm d
  refine ⟨C, hC, ?_⟩
  intro γ cstar P hP hγ ν Creg m h hh zt z ω β U V Q s st K H hβ₀ hβ₁ hβγ hscale hcomp hUV u v F G hu hv φ hφ hc hQ S M
  have hs : 0 < s := (effectiveDiffusivity P hP m ν).2
  have hst : 0 < st := (effectiveDiffusivity P hP (m + h) ν).2
  have hβ : β < 1 / 2 := hβ₁.trans_lt (by norm_num)
  let hU := (Resolvent.killed_openCube_domain z ((3 : ℝ) ^ (m + 1))).isOpen
  let uU := u.restrict hU hUV
  let vU := v.restrict hU hUV
  let F' := fun x => F x + (u.toFun x - volumeAverage U u.toFun) • blockColumnDivergence H x
  let G' := fun x => G x + (v.toFun x - volumeAverage U v.toFun) • blockColumnDivergence (-H) x
  have hH : ContDiff ℝ 2 H := localBlock_contDiff_increment ω.1 m (m + h)
  have hk (x : Vec d) : (H x).transpose = -H x :=
    finiteShellIncrement_skew ω.1 m (m + h) x
  have hkn (x : Vec d) : ((-H) x).transpose = -(-H) x := by
    change (-H x).transpose = -(-H x)
    rw [Matrix.transpose_neg, hk]
  have hCu := hu.1.mono (closure_mono hUV)
  have hCv := hv.1.mono (closure_mono hUV)
  have hCF := localBlock_loadContinuous hCu (hu.2.1.mono (closure_mono hUV)) H hH
  have hCG := localBlock_loadContinuous hCv (hv.2.1.mono (closure_mono hUV)) (-H) hH.neg
  have he := localBlock_windowEquation hγ ω ν.1 m h hh zt z (m + 1) false u F hu.2.1 hUV hu.2.2.2
  have he' := localBlock_windowEquation hγ ω ν.1 m h hh zt z (m + 1) true v G hv.2.1 hUV hv.2.2.2
  have heU : IsDivFormWeakSolutionOn
      (fun x => ν.1 • (1 : Mat d) + cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ω) x)
        U uU F' := by
    simpa only [Bool.false_eq_true, ite_false, one_smul, H, F'] using he
  have heV : IsDivFormWeakSolutionOn
      (fun x => ν.1 • (1 : Mat d) + -cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ω) x)
        U vU G' := by
    simpa only [ite_true, neg_one_smul, Pi.neg_def, H, G'] using he'
  have huN : holderPairNorm m β s U uU.toFun F' ≤ M H := by
    exact hnorm m h hh β γ s st hβ₀ hβ₁ hβγ hs hst hscale hcomp z V hUV H
      hH.contDiffOn (fun x _ => hk x) u.toFun F hu.2.2.1
  have hvN : holderPairNorm m β s U vU.toFun G' ≤ M (-H) := by
    exact hnorm m h hh β γ s st hβ₀ hβ₁ hβγ hs hst hscale hcomp z V hUV (-H)
      hH.neg.contDiffOn (fun x _ => hkn x) v.toFun G hv.2.2.1
  have hfin (B : CoeffField d) (hB : ContDiff ℝ 2 B) : M B < ⊤ := by
    have hg : forcingHolderGauge m s U B < ⊤ := by
      unfold forcingHolderGauge
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
      · apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        exact (Perturb.perturb_memLp_top_of_continuousOn_closure hU.measurableSet
          (Resolvent.killed_openCube_domain z _).isBoundedDomain.isBounded.isCompact_closure
          ((ShellField.matrixDerivativeNorm_continuous.comp
            (hB.continuous_fderiv (by norm_num))).continuousOn)).eLpNorm_lt_top
      · apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        exact (Perturb.perturb_memLp_top_of_continuousOn_closure hU.measurableSet
          (Resolvent.killed_openCube_domain z _).isBoundedDomain.isBounded.isCompact_closure
          ((ShellField.matrixSecondDerivativeNorm_continuous.comp
            ((hB.fderiv_right (m := 1) (by norm_num)).continuous_fderiv
              (by norm_num))).continuousOn)).eLpNorm_lt_top
    exact ENNReal.add_lt_top.mpr ⟨by norm_num, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg⟩
  have hpair := abs_cutoff_pairing_le hP Creg hβ₀ hβ ν m z ω uU vU F' G' φ hCu hCv hCF hCG
    heU heV hφ hc hQ (huN.trans_lt (hfin H hH)) (hvN.trans_lt (hfin (-H) hH.neg))
  exact hpair.trans (by
    gcongr
    · exact (hfin H hH).ne
    · exact (hfin (-H) hH.neg).ne)

end SpontaneousStochasticity.LocalBlock
