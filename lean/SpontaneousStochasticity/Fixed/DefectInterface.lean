module

public import SpontaneousStochasticity.Interfaces.Defect
import SpontaneousStochasticity.Defect.FixedCutoffDecay
import SpontaneousStochasticity.Defect.ClassTranspose
import SpontaneousStochasticity.Grad.AnnealedAdjoint

/-! # The finite-range defect theorem at shared interface parameters -/

public section

namespace SpontaneousStochasticity.Fixed

open Homogenization MeasureTheory Grad Filter
open scoped ENNReal Topology

/-- The geometric defect envelope eventually lies below any positive threshold. -/
theorem fixed_defect_threshold (α C δ : ℝ) (hα : 0 < α) (hδ : 0 < δ) :
    ∃ k : ℕ, ∀ n : ℕ, k ≤ n → C * (3 : ℝ) ^ (-α * (n : ℝ)) ≤ δ := by
  let q := (3 : ℝ) ^ (-α)
  have hq₀ : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).const_mul C
  have he (n : ℕ) : q ^ n = (3 : ℝ) ^ (-α * (n : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  simp only [he, mul_zero] at ht
  exact eventually_atTop.1 ((ht.eventually_lt_const hδ).mono fun n hn => hn.le)

/-- The defect theorem and its transposed version at shared parameters. -/
theorem fixed_fcDefectStmt_holds : Interfaces.Defect.fcDefectStmt := by
  intro d _ A ι hA hι
  obtain ⟨c, α, C, hc, hc', hα, hα', hC, Cp, hp, nδ, H⟩ :=
    Defect.fixedCutoff_defect_decay_and_tail (d := d) hA hι
  refine ⟨c, α, C, Cp, fun δ => (nδ δ : ℤ), ⟨hc, hc'⟩, ⟨hα, hα'⟩, hC, hp, ?_⟩
  intro γ cstar P hP κ ν r
  have hDecay {f : ShellSequence d → Vec d → Mat d} (p : ℝ) (hp : 1 ≤ p) :
      Interfaces.Defect.fcDefectDecayAt P f ν r A ι c α C p (Cp p) := by
    intro hf hκ _ n hn z
    have Hn := H hP hκ ν hf n hn z
    exact ⟨Hn.1, (Hn.2.1 p hp).1, (Hn.2.1 p hp).2⟩
  have hTail {f : ShellSequence d → Vec d → Mat d} (δ : ℝ) (hδ : 0 < δ) :
      Interfaces.Defect.fcDefectTailAt P f ν r A ι c α C δ (nδ δ : ℤ) := by
    intro hf hκ _ n hn hNn z
    have Hn := H hP hκ ν hf n hn z
    exact Hn.2.2.1 δ hδ hNn
  refine ⟨fun p hp => ⟨hDecay p hp, hDecay p hp⟩, fun δ hδ => ⟨hTail δ hδ, hTail δ hδ⟩, ?_⟩
  intro hclass
  refine ⟨Defect.finiteCutoff_class_neg.mpr hclass, ?_⟩
  intro hκ hs ht n hn z ω
  let s : {v : ℝ // 0 < v} := ⟨shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ), hs⟩
  let st : {v : ℝ // 0 < v} :=
    ⟨shellEffectiveConductivity (shellSkewCoeffLaw P ν (stationarySkewField_neg hκ)), ht⟩
  have he : st = s := Subtype.ext (congrArg shellEffectiveConductivity (shellSkewCoeffLaw_neg_eq ν hκ))
  change Interfaces.Defect.fixedCutoffDefect (Defect.finiteRangeCoeffFamily hκ ν) s n z ω =
    Interfaces.Defect.fixedCutoffDefect (Defect.finiteRangeCoeffFamily (stationarySkewField_neg hκ) ν)
      st n z ω
  rw [he]
  exact ((H hP hκ ν hclass n hn z).2.2.2.1 ω).2.symm

end SpontaneousStochasticity.Fixed
