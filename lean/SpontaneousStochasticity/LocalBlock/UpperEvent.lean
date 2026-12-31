module

public import SpontaneousStochasticity.LocalBlock.UpperMoments
public import SpontaneousStochasticity.LocalBlock.DerivativeCover
import Algsuperdiff.Assumptions.ShellField.Basic
import all SpontaneousStochasticity.Blocks.DerivativeMoments
import Algsuperdiff.Section3.Provider.Stream.LargeCubeW1Inf
import Algsuperdiff.Section3.Cutoff.Limit

/-! # The common upper-shell event and its Gaussian failure bound -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff Algsuperdiff.Section3.Provider.Stream
open scoped ENNReal Matrix.Norms.Elementwise

private theorem localBlock_normalizedUpperBlock_contDiff {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (m h : ℤ) (ω : ShellSequence d) :
    ContDiff ℝ 2 (Blocks.normalizedUpperBlock P hP ν m h 0 ω) := by
  unfold Blocks.normalizedUpperBlock
  apply ContDiff.const_smul
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [finiteShellIncrement_apply_entry]
  exact ContDiff.sum fun k _ => contDiff_pi.mp (contDiff_pi.mp ((ω k).contDiff_two) i) j

private theorem localBlock_gaussAbsorb {γ A L n : ℝ} (hγ : 0 < γ) (hA : 0 < A)
    (hL : 0 < L) (hn : 0 < n)
    (hsmall : γ ≤ (A / (2 * L)) ^ 2)
    (hcard : Real.log n * Real.sqrt γ ≤ L) :
    n * Real.exp 1 * Real.exp (-A / γ) ≤ Real.exp 1 * Real.exp (-A / (2 * γ)) := by
  have hs : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have hroot : Real.sqrt γ ≤ A / (2 * L) := by
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ A / (2 * L))] using Real.sqrt_le_sqrt hsmall
  have hk : L * Real.sqrt γ ≤ A / 2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * L)).mp hroot
    linarith only [hh]
  have hγL : Real.log n * γ ≤ A / 2 := by
    rw [← Real.mul_self_sqrt hγ.le, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hcard hs.le).trans hk
  have hlog : Real.log n - A / γ ≤ -A / (2 * γ) := by
    apply (le_of_mul_le_mul_right _ hγ)
    have hh : (-A / (2 * γ)) * γ = -A / 2 := by field_simp
    rw [sub_mul, div_mul_cancel₀ _ hγ.ne', hh]
    linarith only [hγL]
  calc
    _ = Real.exp 1 * Real.exp (Real.log n - A / γ) := by
      rw [sub_eq_add_neg, ← neg_div, Real.exp_add, Real.exp_log hn]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlog) (Real.exp_pos _).le

/-- The good upper-shell event intersects the fine and parent tests at
the same threshold. A cover by the fine windows suffices for the tail of
the parent tests, because the scale ratios are fixed before γ. -/
theorem localBlock_upperEvent (d : ℕ) (cstar L p δ D : ℝ)
    (hcs : 0 < cstar) (hL : 0 < L) (hp : 1 ≤ p) (hδ : 0 < δ) (hD : 1 ≤ D) :
    ∃ γ₀ C c : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < C ∧ 0 < c ∧
      ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
      ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m h : ℤ), 0 < h → (h : ℝ) ≤ γ⁻¹ →
      ∀ (S : Finset (Vec d)) (hS : 2 ≤ S.card),
      Real.log (S.card : ℝ) * Real.sqrt γ ≤ L →
      ∀ (T : Finset (ℤ × Vec d)),
      (∀ a ∈ T, (3 : ℝ) ^ (a.1 - (m + 1)) + (3 : ℝ) ^ (2 * (a.1 - (m + 1))) ≤ D) →
      (∀ a ∈ T, ∀ x ∈ openCube a.2 ((3 : ℝ) ^ a.1),
        ∃ y ∈ S, x ∈ openCube y ((3 : ℝ) ^ (m + 1))) →
      let G (j : ℤ) (z : Vec d) (ω : ShellSequence d) :=
        Blocks.blockDerivativeSize j z (Blocks.normalizedUpperBlock P hP ν m h 0 ω)
      let X := fun ω => S.sup' (Finset.card_pos.mp (by omega)) (fun z => G (m + 1) z ω)
      let E := {ω | (∀ z ∈ S, G (m + 1) z ω ≤ δ) ∧ ∀ a ∈ T, G a.1 a.2 ω ≤ δ}
      @MeasurableSet _ (Shell.upperSigma m) E ∧
      @Measurable _ ℝ (Shell.upperSigma m) _ X ∧
      eLpNorm X (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal C ∧
      (∀ ω ∈ E, X ω ≤ δ) ∧ P.toMeasure.real Eᶜ ≤ Real.exp 1 * Real.exp (-c / γ) := by
  obtain ⟨g₀, C, K, hg₀, h32, hC, hK, hmax⟩ :=
    localBlock_upperMaximum d cstar L p hcs hL hp
  have hDp : 0 < D := zero_lt_one.trans_le hD
  let A := (δ / D) ^ 2 / K
  let g := min g₀ ((A / (2 * L)) ^ 2)
  have hA : 0 < A := by dsimp [A]; positivity
  have hg : 0 < g := lt_min hg₀ (sq_pos_of_pos (by positivity))
  refine ⟨g, C, A / 2, hg, (min_le_left _ _).trans h32, hC, half_pos hA, ?_⟩
  intro γ hγ hsmall P hP ν m h hh hcap S hSc hcard T hRatio hCover G X E
  let : MeasurableSpace (ShellSequence d) := Shell.upperSigma m
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hXm, hXn, hXt⟩ := hmax hγ (hsmall.trans (min_le_left _ _)) hP ν m h hh hcap S hSc hcard
  have hE : MeasurableSet E := by
    have he : E = (⋂ z ∈ S, {ω | G (m + 1) z ω ≤ δ}) ∩
        ⋂ a ∈ T, {ω | G a.1 a.2 ω ≤ δ} := by
      ext ω
      simp [E]
    rw [he]
    exact (S.measurableSet_biInter fun z _ =>
      measurableSet_le (localBlock_upperGauge_measurable P hP ν m h (m + 1) z)
        measurable_const).inter (T.measurableSet_biInter fun a _ =>
      measurableSet_le (localBlock_upperGauge_measurable P hP ν m h a.1 a.2)
        measurable_const)
  have hEδ (ω : ShellSequence d) (hω : ω ∈ E) : X ω ≤ δ :=
    (Finset.sup'_le_iff hS (f := fun z => G (m + 1) z ω)).2 hω.1
  refine ⟨hE, hXm, hXn, hEδ, ?_⟩
  have ht : 0 < δ / D := div_pos hδ hDp
  have hs : Eᶜ ⊆ {ω | δ / D < X ω} := by
    intro ω hω
    change δ / D < X ω
    apply lt_of_not_ge
    intro hh'
    apply hω
    have hXδ : X ω ≤ δ := hh'.trans (div_le_self hδ.le hD)
    have hfine (z : Vec d) (hz : z ∈ S) : G (m + 1) z ω ≤ X ω :=
      Finset.le_sup' (fun y => G (m + 1) y ω) hz
    have hX₀ : 0 ≤ X ω := by
      obtain ⟨z, hz⟩ := hS
      exact (Blocks.blockDerivativeSize_nonneg (m + 1) z _).trans (hfine z hz)
    refine ⟨fun z hz => (hfine z hz).trans hXδ, fun a ha => ?_⟩
    have hG := localBlock_coverDerivativeSize _
      (localBlock_normalizedUpperBlock_contDiff hP ν m h ω) (m + 1) a.1 a.2 S
      hfine (hCover a ha)
    calc
      _ ≤ D * X ω := hG.trans (mul_le_mul_of_nonneg_right (hRatio a ha) hX₀)
      _ ≤ δ := (mul_le_mul_of_nonneg_left hh' hDp.le).trans_eq (by field_simp)
  have hcard₀ : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  refine (measureReal_mono hs).trans ((hXt (δ / D) ht).trans ?_)
  rw [show -((δ / D) ^ 2 / (K * γ)) = -A / γ by dsimp [A]; ring]
  rw [show -(A / 2) / γ = -A / (2 * γ) by ring]
  exact localBlock_gaussAbsorb hγ hA hL hcard₀ (hsmall.trans (min_le_right _ _)) hcard

end SpontaneousStochasticity.LocalBlock
