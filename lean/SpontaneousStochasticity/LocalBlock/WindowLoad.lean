module

public import SpontaneousStochasticity.LocalBlock.GoodLoad
public import SpontaneousStochasticity.Blocks.Fields
import all SpontaneousStochasticity.LocalBlock.FinePairing
import SpontaneousStochasticity.LocalBlock.GaugeComparison

/-! # The load on a good upper-band window -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Section3.Cutoff
open Interfaces.Blocksetup Pairing
open scoped ENNReal Matrix.Norms.Elementwise

private theorem localBlock_signedUpperGauge_le {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (m h j : ℤ) (z : Vec d) (ω : ShellSequence d) (b : Bool) :
    let σ := (effectiveDiffusivity P hP m ν).1
    let H : CoeffField d := fun x => (if b then -1 else (1 : ℝ)) • finiteShellIncrement ω m (m + h) x
    forcingHolderGauge j σ (openCube z ((3 : ℝ) ^ j)) H ≤
      ENNReal.ofReal (Blocks.blockDerivativeSize j z (Blocks.normalizedUpperBlock P hP ν m h 0 ω)) := by
  intro σ H
  let I : CoeffField d := fun x => finiteShellIncrement ω m (m + h) x
  let U := openCube z ((3 : ℝ) ^ j)
  have hI : ContDiff ℝ 2 I := localBlock_contDiff_increment ω m (m + h)
  have hN : σ⁻¹ • I = Blocks.normalizedUpperBlock P hP ν m h 0 ω := by
    unfold Blocks.normalizedUpperBlock I σ
    rw [add_zero]
    rfl
  have hh := localBlock_forcingGauge_le_derivativeSize I hI j j le_rfl z
    (effectiveDiffusivity P hP m ν).2
  rw [hN] at hh
  have eq : forcingHolderGauge j σ U H = forcingHolderGauge j σ U I := by
    cases b
    · have hH : H = (1 : ℝ) • I := rfl
      rw [hH, one_smul]
    · have hH : H = (-1 : ℝ) • I := rfl
      rw [hH, neg_one_smul, localBlock_forcingGauge_neg]
  exact eq.le.trans hh

/-- The good upper derivative test gives the small Hölder load on the
physical window used by the recentered lower-cutoff equation. Both signs
use the same upper event. -/
theorem localBlock_windowLoad (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (ν : {v : ℝ // 0 < v}) (β : ℝ) (m h ℓ : ℤ)
      (z : Vec d) (V : Set (Vec d)) (ω : ShellSequence d) (b : Bool) (δ : ℝ),
      let n := m + ℓ
      let U := openCube z ((3 : ℝ) ^ (n + 3))
      let σ := (effectiveDiffusivity P hP m ν).1
      let st := (effectiveDiffusivity P hP (m + h) ν).1
      0 ≤ ℓ → 4 * ℓ ≤ h → 0 ≤ β → β ≤ 1 / 4 → β + γ ≤ 1 / 4 → 0 ≤ δ →
      (3 : ℝ) ^ (β * (h : ℝ)) ≤ 2 →
      st ≤ 5 / 3 * (3 : ℝ) ^ (γ * (h : ℝ)) * σ →
      Blocks.blockDerivativeSize (n + 3) z (Blocks.normalizedUpperBlock P hP ν m h 0 ω) ≤ δ →
      U ⊆ V → ∀ (u : Vec d → ℝ) (F : Vec d → Vec d),
        ContinuousOn u (closure V) → ContinuousOn F (closure V) →
        holderPairNorm (m + h) β st V u F ≤ 1 →
        let H : CoeffField d := fun x => (if b then -1 else (1 : ℝ)) • finiteShellIncrement ω m (m + h) x
        let g := fun x => F x + (u x - volumeAverage U u) • blockColumnDivergence H x
        ContinuousOn g (closure U) ∧
        ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (n : ℝ))) *
            pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ g) ≤
          ENNReal.ofReal (C * (δ + (3 : ℝ) ^ (-(h : ℝ) / 2))) := by
  obtain ⟨C, hC, hL⟩ := localBlock_goodLoadHolder d
  refine ⟨C, hC, ?_⟩
  intro γ cstar P hP ν β m h ℓ z V ω b δ n U σ st hℓ hh hβ hβ₁
    hβγ hδ hscale hst hupper hUV u F hu hF htop H g
  have hH : ContDiff ℝ 2 H :=
    (localBlock_contDiff_increment ω m (m + h)).const_smul (if b then -1 else (1 : ℝ))
  have hskew (x : Vec d) : (H x).transpose = -H x := by
    change ((if b then -1 else (1 : ℝ)) • (finiteShellIncrement ω m (m + h)) x).transpose = _
    rw [Matrix.transpose_smul, finiteShellIncrement_skew, smul_neg]
  have hG := (localBlock_signedUpperGauge_le hP ν m h (n + 3) z ω b).trans
    (ENNReal.ofReal_le_ofReal hupper)
  refine ⟨localBlock_loadContinuous (hu.mono (closure_mono hUV)) (hF.mono (closure_mono hUV)) H hH, ?_⟩
  exact hL m h ℓ hℓ hh β γ σ st δ hβ hβ₁ hβγ (effectiveDiffusivity P hP m ν).2
    (effectiveDiffusivity P hP (m + h) ν).2 hδ hscale hst z V hUV H
    hH.contDiffOn (fun x _ => hskew x) hG u F htop

end SpontaneousStochasticity.LocalBlock
