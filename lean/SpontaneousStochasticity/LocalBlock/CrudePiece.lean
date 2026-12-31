module

public import SpontaneousStochasticity.LocalBlock.FinePairing
public import SpontaneousStochasticity.Interfaces.Dirmean
public import Algsuperdiff.Section3.Cutoff.Finite
import all SpontaneousStochasticity.LocalBlock.CrudeLocalization
import all SpontaneousStochasticity.PairingScaling.Normalize
import SpontaneousStochasticity.LocalBlock.TestProduct

/-! # Each fine summand under a bounded upper-shell gauge -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Interfaces.Dirmean Interfaces.Blocksetup Pairing PairingScaling
open scoped ENNReal

/-- The window estimate after multiplying a child test by one fine
partition bump. -/
theorem localBlock_crudePiece_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (_hγ : 0 < γ) (ν : {v : ℝ // 0 < v}) (ω : OmegaReg d γ)
      (Creg : ℝ) (m h : ℤ) (_hh : 0 ≤ h) (y : Vec d)
      (Cχ : ℝ) (χ t : Vec d → ℝ) (_hχ : isDirichletCellBump m Cχ χ)
      (_ht : ContDiff ℝ 1 t) (_htc : HasCompactSupport t),
      let a := (3 : ℝ) ^ m
      let U := openCube y ((3 : ℝ) ^ (m + 1))
      let V := openCube (0 : Vec d) ((3 : ℝ) ^ (m + h + 1))
      let β := Creg * Real.sqrt γ
      let s := (effectiveDiffusivity P hP m ν).1
      let st := (effectiveDiffusivity P hP (m + h) ν).1
      let K := pairingLocalCutoffField (m + h) 0 ω.1
      let H : CoeffField d := finiteShellIncrement ω.1 m (m + h)
      U ⊆ V →
      0 ≤ β → β ≤ 1 / 4 → β + γ ≤ 1 →
      (3 : ℝ) ^ (β * (h : ℝ)) ≤ 2 →
      st ≤ 5 / 3 * (3 : ℝ) ^ (γ * (h : ℝ)) * s →
      ∀ B : ℝ, 0 ≤ B →
      (3 + ENNReal.ofReal C * forcingHolderGauge m s U H).toReal ≤ B →
      (3 + ENNReal.ofReal C * forcingHolderGauge m s U (-H)).toReal ≤ B →
      ∀ (u v : H1Function V) (F G : Vec d → Vec d),
        IsLocalPairingSolution (m + h) β ν st K u F →
        IsLocalPairingSolution (m + h) β ν st (pairingAdjoint K) v G →
        |ν.1 * (volume (openCube y a)).toReal⁻¹ *
            ∫ x in openCube y a, (χ (x - y) * t x) * vecDot (u.grad x) (v.grad x)| ≤
          (max Cχ 0 * (pairingTestSize m t).toReal * s * B ^ 2) *
            (localPairingRandomScore hP Creg m ν y ω.1).toReal := by
  obtain ⟨C, hC, HC⟩ := localBlock_finePairing d
  refine ⟨C, hC, ?_⟩
  intro γ cstar P hP hγ ν ω Creg m h hh y Cχ χ t hχ ht htc
    a U V β s st K H hUV hβ hβ₁ hβγ hscale hcomp B hB h₁ h₂ u v F G hu hv
  let χl (x : Vec d) := χ (x - y)
  let t' := χl * t
  have hχd : ContDiff ℝ 1 χl :=
    (hχ.1.of_le (by simp)).comp (contDiff_id.sub contDiff_const)
  have ht' : ContDiff ℝ 1 t' := hχd.mul ht
  have hct' : HasCompactSupport t' := HasCompactSupport.mul_left htc
  have hsupp : tsupport t' ⊆ openCube y a :=
    (tsupport_mul_subset_left (f := χl) (g := t)).trans (localBlock_translateBump_support m Cχ χ hχ y)
  have hpair := HC hP hγ ν Creg m h hh 0 y ω hβ hβ₁ hβγ hscale hcomp hUV u v F G hu hv
    t' ht' hct' hsupp
  have hχs : pairingTestSize m χl ≤ ENNReal.ofReal Cχ := by
    rw [show χl = (fun x => χ (x - y)) from rfl, localBlock_pairingTestSize_translate m χ
      (hχ.1.of_le (by simp))]
    simpa only [pairingTestSize, euclideanNorm_eq_norm_ofVec] using hχ.2.2.2.2.2
  have htest := (localBlock_pairingTestSize_mul m _ _ hχd ht).trans (mul_le_mul' hχs le_rfl)
  have hTr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (pairingTestSize_lt_top m ht htc).ne) htest
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal'] at hTr
  have hs : 0 < s := (effectiveDiffusivity P hP m ν).2
  have hSize : (pairingTestSize m t').toReal * s ≤
      max Cχ 0 * (pairingTestSize m t).toReal * s := mul_le_mul_of_nonneg_right hTr hs.le
  calc
    _ ≤ (pairingTestSize m t').toReal * s *
          (3 + ENNReal.ofReal C * forcingHolderGauge m s U H).toReal *
          (3 + ENNReal.ofReal C * forcingHolderGauge m s U (-H)).toReal *
          (localPairingRandomScore hP Creg m ν y ω.1).toReal := hpair
    _ ≤ (max Cχ 0 * (pairingTestSize m t).toReal * s * B * B) *
          (localPairingRandomScore hP Creg m ν y ω.1).toReal :=
      mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hSize h₁ (by positivity) (by positivity))
        h₂ ENNReal.toReal_nonneg (by positivity)) ENNReal.toReal_nonneg
    _ = _ := by ring

end SpontaneousStochasticity.LocalBlock
