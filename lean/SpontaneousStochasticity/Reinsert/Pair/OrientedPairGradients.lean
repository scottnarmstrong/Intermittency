module

public import SpontaneousStochasticity.Diffstat.Gradients
public import SpontaneousStochasticity.Reinsert.Close.BlockPotentials
import SpontaneousStochasticity.Reinsert.Close.FirstMollifiedSymmetry
import SpontaneousStochasticity.Reinsert.Close.RegularFirstLoads
import SpontaneousStochasticity.Reinsert.Pair.EvenGradientRealization
import SpontaneousStochasticity.Shell.Actions

/-! # The common carriers for the oriented pairing gradients -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Grad Diffstat Gauge
open Algsuperdiff.Section3.Cutoff
open scoped ENNReal

/-- On the regular shell law, the adjoint cutoff equation is obtained
by negating all shells. -/
theorem reinsertion_pairing_cutoff_orientation {d : ℕ} {γ : ℝ} (hg : 0 < γ)
    (ν : ℝ) (m : ℤ) (adjoint : Bool) (ω : OmegaReg d γ) (x : Vec d) :
    let T := if adjoint then negateOmegaReg else id
    coefficientCutoff ν m (cutoffSampleOfOmegaReg hg (T ω)) x =
      ν • (1 : Mat d) + (if adjoint then -cutoff m (cutoffSampleOfOmegaReg hg ω) x
        else cutoff m (cutoffSampleOfOmegaReg hg ω) x) := by
  intro T
  rw [coefficientCutoff_apply]
  cases adjoint
  · rfl
  · simp only [T, ite_true]
    rw [cutoff_negate_omegaReg]

private theorem reinsertion_oriented_realization {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (m h h₀ : ℤ) (hh₀ : 0 ≤ h₀) (h₀h : h₀ ≤ h)
    (e : Vec d) (F Ft : Option Bool → ShellGradientL2 P)
    (hF : ∀ s, IsShellStationaryGradient P
      (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0) e (F s))
    (hFt : ∀ s, IsShellStationaryGradient P
      (fun ω => (ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0).transpose) e (Ft s))
    (adjoint : Bool) :
    let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
    let T := if adjoint then negateOmegaReg else id
    let U := if adjoint then Ft else F
    ∀ᵐ ω ∂μ, ∀ s : Option Bool, ∀ᵐ x ∂volume,
      shellRealization (U s) ω.1 x = shellRealization (F s) (T ω).1 x := by
  intro μ T U
  cases adjoint
  · exact Filter.Eventually.of_forall fun _ _ => Filter.Eventually.of_forall fun _ => rfl
  · have hT := reinsertion_regular_orientation_preserving P hP false
    refine ae_all_iff.2 fun s => ?_
    have he := reinsertion_adjoint_corrector_eq hP ν m h h₀ hh₀ h₀h s e (F s) (Ft s) (hF s) (hFt s)
    filter_upwards [hT.quasiMeasurePreserving.ae (ae_ae_shellRealization_congr hP he)] with ω hw
    filter_upwards [hw] with x hx
    simpa only [shellRealization, Function.comp_apply, ← Shell.translate_negate, T, U, ite_true, Bool.false_eq_true, ite_false, id_eq, negateOmegaReg] using hx

/-- In either orientation, the full, signed-difference, and even gradients
in sample (L^2) realize the corresponding local gradient formulas
on a common event. -/
theorem reinsertion_pairing_gradient_carriers {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (m h h₀ : ℤ) (hh₀ : 0 ≤ h₀) (h₀h : h₀ ≤ h)
    (e : Vec d) (F Ft : Option Bool → ShellGradientL2 P)
    (hF : ∀ s, IsShellStationaryGradient P
      (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0) e (F s))
    (hFt : ∀ s, IsShellStationaryGradient P
      (fun ω => (ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0).transpose) e (Ft s))
    (adjoint : Bool) :
    let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
    let T := if adjoint then negateOmegaReg else id
    let U := if adjoint then Ft else F
    let D (s : Bool) := U (some s) - U none
    let E := (1 / 2 : ℝ) • (D false + D true)
    let g (s : Bool) (ω : OmegaReg d γ) x := (shellRealization (F (some s)) (T ω).1 x).toVec -
      (shellRealization (F none) (T ω).1 x).toVec
    (∀ᵐ ω ∂μ, ∀ᵐ x ∂volume,
      (shellRealization (stationaryFullGradient P e (U none)) ω.1 x).toVec =
        e + (shellRealization (F none) (T ω).1 x).toVec) ∧
    (∀ᵐ ω ∂μ, ∀ s : Bool, ∀ᵐ x ∂volume, (shellRealization (D s) ω.1 x).toVec = g s ω x) ∧
    ∀ᵐ ω ∂μ, ∀ᵐ x ∂volume,
      (shellRealization E ω.1 x).toVec = (1 / 2 : ℝ) • (g false ω x + g true ω x) := by
  intro μ T U D E g
  have hT := reinsertion_regular_orientation_preserving P hP false
  have ho := reinsertion_oriented_realization hP ν m h h₀ hh₀ h₀h e F Ft hF hFt adjoint
  have hfull := hT.quasiMeasurePreserving.ae (ae_ae_shellRealization_congr hP
    (ae_stationaryFullGradient_apply e (U none)))
  have hD (s : Bool) := hT.quasiMeasurePreserving.ae (ae_ae_shellRealization_congr hP
    (Lp.coeFn_sub (U (some s)) (U none)))
  have hD' : ∀ᵐ ω ∂μ, ∀ s : Bool, ∀ᵐ x ∂volume,
      (shellRealization (D s) ω.1 x).toVec = g s ω x := by
    refine ae_all_iff.2 fun s => ?_
    filter_upwards [ho, hD s] with ω hoω hdω
    filter_upwards [hoω (some s), hoω none, hdω] with x hp h₀ hx
    change shellRealization (D s) ω.1 x =
      shellRealization (U (some s)) ω.1 x - shellRealization (U none) ω.1 x at hx
    rw [hx, hp, h₀]
    rfl
  refine ⟨?_, hD', ?_⟩
  · filter_upwards [ho, hfull] with ω hoω hfω
    filter_upwards [hoω none, hfω] with x hx hfx
    change shellRealization (stationaryFullGradient P e (U none)) ω.1 x =
      HilbertVec.ofVec e + shellRealization (U none) ω.1 x at hfx
    rw [hfx, hx]
    rfl
  · filter_upwards [hD', hT.quasiMeasurePreserving.ae
      (reinsertion_half_gradient_realization hP (D false) (D true))] with ω hw he
    filter_upwards [hw false, hw true, he] with x hf ht hx
    change shellRealization E ω.1 x =
      (1 / 2 : ℝ) • (shellRealization (D false) ω.1 x + shellRealization (D true) ω.1 x) at hx
    rw [hx]
    change (1 / 2 : ℝ) • ((shellRealization (D false) ω.1 x).toVec +
      (shellRealization (D true) ω.1 x).toVec) = _
    rw [hf, ht]

end SpontaneousStochasticity.Reinsert
