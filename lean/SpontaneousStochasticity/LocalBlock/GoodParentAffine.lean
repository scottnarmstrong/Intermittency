module

public import SpontaneousStochasticity.LocalBlock.ParentTaylor
public import SpontaneousStochasticity.LocalBlock.ParentGood
public import SpontaneousStochasticity.LocalBlock.WindowEquation
import SpontaneousStochasticity.LocalBlock.ParentComparison
import SpontaneousStochasticity.LocalBlock.ParentOscillation
import SpontaneousStochasticity.LocalBlock.WindowLoad
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # The common affine approximation on a good parent -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Interfaces.Blocksetup Pairing
open scoped ENNReal

/-- On the regularity carrier and the two good events, the admissible
top witness has one bounded slope per parent and one intercept per child.
Both orientations use the same domain and derivative test. -/
theorem localBlock_goodParentAffine (d : ℕ) (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C' C ε : ℝ, 0 < C' ∧ 0 < C ∧ 0 < ε ∧
    ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (_hγ : 0 < γ) (ν : {v : ℝ // 0 < v}) (ω : OmegaReg d γ)
      (m h k k1 k2 : ℤ) (hk : 2 ≤ k) (_hk1 : 0 ≤ k1) (_hk2 : 3 ≤ k2)
      (_hh : 4 * (k + k1 + k2) ≤ h) (z₀ z : Vec d) (b : Bool) (Creg δ : ℝ)
      (Z : Finset (Vec d)),
      let j := m + k
      let n1 := j + k1
      let n2 := n1 + k2
      let U := openCube z ((3 : ℝ) ^ (n2 + 3))
      let V := openCube z₀ ((3 : ℝ) ^ (m + h + 1))
      let β := Creg * Real.sqrt γ
      let σ := (effectiveDiffusivity P hP m ν).1
      let st := (effectiveDiffusivity P hP (m + h) ν).1
      let K := pairingLocalCutoffField (m + h) z₀ ω.1
      let K := if b then pairingAdjoint K else K
      0 < β → β + γ ≤ 1 / 4 → 0 ≤ δ → δ ≤ 1 →
      (3 : ℝ) ^ (β * (h : ℝ)) ≤ 2 →
      st ≤ 5 / 3 * (3 : ℝ) ^ (γ * (h : ℝ)) * σ →
      δ + (3 : ℝ) ^ (-(h : ℝ) / 2) ≤ ε →
      Blocks.blockDerivativeSize (n2 + 3) z (Blocks.normalizedUpperBlock P hP ν m h 0 ω.1) ≤ δ →
      ω.1 ∈ localBlock_parentGood hP ν Creg δ 40 m k hk n2 z Z →
      U ⊆ V →
      ∀ (u : H1Function V) (F : Vec d → Vec d),
        IsLocalPairingSolution (m + h) β ν st K u F →
        ∃ p : Vec d, vecNorm p ≤ C' ∧ ∀ y : Vec d,
          let Q' := openCube y ((3 : ℝ) ^ (j + 2))
          Q' ⊆ openCube z ((3 : ℝ) ^ (n1 + 2)) →
          ∃ c : ℝ, (3 : ℝ) ^ (-j) * normalizedL2On Q' (fun x => u.toFun x - vecDot p x - c) ≤
            C' * (3 : ℝ) ^ (-k2) + C * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((k1 + k2 : ℤ) : ℝ)) *
              (δ + (3 : ℝ) ^ (-(h : ℝ) / 2)) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨CL, hCL, hload⟩ := localBlock_windowLoad d
  obtain ⟨CH, hCH, hcomp⟩ := localBlock_parentComparison d hd
  obtain ⟨CS, CT, hCS, hCT, htaylor⟩ := localBlock_parentTaylor d
  let C' := max CS CT
  let C := (CH + 1) * (CL + 1)
  refine ⟨C', C, CL⁻¹, hCS.trans_le (le_max_left _ _), by dsimp only [C]; positivity,
    inv_pos.mpr hCL, ?_⟩
  intro γ cstar P hP hγ ν ω m h k k1 k2 hk hk1 hk2 hh z₀ z b Creg δ Z j n1 n2 U V β σ st K₀ K
    hβ hβγ hδ hδ₁ hscale hst hsmall hUpper hgood hUV u F hu
  let ℓ := k + k1 + k2
  have hn : m + ℓ = n2 := by dsimp only [ℓ, n2, n1, j]; omega
  have hβ₁ : β ≤ 1 / 4 := by linarith only [hγ, hβγ]
  let B := δ + (3 : ℝ) ^ (-(h : ℝ) / 2)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hB₁ : CL * B ≤ 1 :=
    (mul_le_mul_of_nonneg_left hsmall hCL.le).trans_eq (mul_inv_cancel₀ hCL.ne')
  let H : CoeffField d := fun x => (if b then -1 else (1 : ℝ)) • finiteShellIncrement ω.1 m (m + h) x
  let g := fun x => F x + (u.toFun x - volumeAverage U u.toFun) • blockColumnDivergence H x
  have hU₀ : openCube z ((3 : ℝ) ^ ((m + ℓ) + 3)) ⊆ V := by rwa [hn]
  have hUp : Blocks.blockDerivativeSize (m + ℓ + 3) z
      (Blocks.normalizedUpperBlock P hP ν m h 0 ω.1) ≤ δ := by rwa [hn]
  have hLg := hload hP ν β m h ℓ z V ω.1 b δ (by dsimp only [ℓ]; omega) hh hβ.le hβ₁ hβγ hδ
    hscale hst hUp hU₀ u.toFun F hu.1 hu.2.1 hu.2.2.1
  simp only [hn] at hLg
  let hDom := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ (n2 + 3))
  let : IsFiniteMeasure (volume.restrict U) := hDom.isFiniteMeasure_restrict_volume
  let w := u.restrict hDom.isOpen hUV
  have hw := localBlock_windowEquation hγ ω ν.1 m h (by omega) z₀ z (n2 + 3) b u F
      hu.2.1 hUV hu.2.2.2
  have hInt : IntegrableOn u.toFun U :=
    (u.memL2.mono_measure (Measure.restrict_mono_set _ hUV)).integrable (by norm_num)
  have hosc := localBlock_parentOscillation (m := m) (h := h) (n := n2)
    (by dsimp only [n2, n1, j]; omega) hβ.le hβ₁ hscale z V u.toFun F hu.2.2.1 hUV hInt
  let : CompactSpace (closure U) := isCompact_iff_compactSpace.1
    (CutoffRegularity.localDepth_isCompact_closure (n2 + 3) z)
  have hgE : ω.1 ∈ localBlock_goodEllipticitySet U (n2 + 3) z le_rfl m ν
      (effectiveDiffusivity P hP m ν) 40 := hgood.1.2
  have hgD : ω.1 ∈ localBlock_goodDefectSet U (n2 + 1) z (localBlock_parent_inner_window z n2)
      m ν (effectiveDiffusivity P hP m ν) δ := hgood.1.1
  obtain ⟨v, hv, hVosc, hvError⟩ := hcomp hP hγ ν ω m n2 z b β δ (CL * B)
    hβ hβ₁ hδ hδ₁ (mul_nonneg hCL.le hB) hB₁ hgE hgD w g hw hosc hLg.1 hLg.2
  let Q := openCube z ((3 : ℝ) ^ (n2 + 1))
  let uQ := u.restrict (Resolvent.killed_openCube_domain z ((3 : ℝ) ^ (n2 + 1))).isOpen
    ((localBlock_parent_inner_window z n2).trans hUV)
  obtain ⟨p, hp, hpTaylor⟩ := htaylor j k1 k2 (by omega) z (volumeAverage U u.toFun)
    (CH * (δ + CL * B)) uQ v hv hVosc hvError
  refine ⟨p, hp.trans (le_max_left _ _), ?_⟩
  intro y Q' hQ'
  obtain ⟨c, hc⟩ := hpTaylor y hQ'
  refine ⟨c, hc.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) ?_)⟩
  have hcoef : CH * (δ + CL * B) ≤ C * B := by
    dsimp only [C]
    have hδB : δ ≤ B := le_add_of_nonneg_right (by positivity)
    have hh := mul_le_mul_of_nonneg_left hδB hCH
    nlinarith only [hh, mul_nonneg hCL.le hB, hB]
  calc
    _ ≤ (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((k1 + k2 : ℤ) : ℝ)) * (C * B) :=
      mul_le_mul_of_nonneg_left hcoef (by positivity)
    _ = _ := by ring

end SpontaneousStochasticity.LocalBlock
