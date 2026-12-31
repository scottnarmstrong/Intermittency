module

public import SpontaneousStochasticity.Reinsert.Close.FirstFluxIdentity
public import SpontaneousStochasticity.Radial.Mollifier
import SpontaneousStochasticity.Reinsert.Close.Negation
import SpontaneousStochasticity.Grad.StationaryEnergy
import SpontaneousStochasticity.Grad.AdjointField
import SpontaneousStochasticity.Shell.Actions

/-! # Translates and adjoints of the mollified correction -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Grad Blocks Radial Algsuperdiff.Frozen.Assumptions
open scoped ENNReal Matrix.Norms.Elementwise

/-- Translating the observation center is pullback by the shell shift. -/
theorem reinsertion_mollified_translate {d : ℕ} (ζ : Vec d → ℝ) (m : ℤ)
    (f : ShellSequence d → HilbertVec d) (z : Vec d) (ω : ShellSequence d) :
    (∫ y, radialMollifier ζ m (z - y) • shellRealization f ω y) =
      ∫ y, radialMollifier ζ m (-y) • shellRealization f (ShellField.translateSequence z ω) y := by
  have he (y : Vec d) : ShellField.translateSequence y (ShellField.translateSequence z ω) =
      ShellField.translateSequence (y + z) ω := by
    funext j
    apply ShellField.ext
    intro x
    simp only [ShellField.translateSequence_apply, ShellField.translate_apply, add_assoc]
  rw [← integral_add_right_eq_self (fun y => radialMollifier ζ m (z - y) • shellRealization f ω y) z]
  have hsub (y : Vec d) : z - (y + z) = -y := by abel
  simp only [hsub, shellRealization, he]

/-- At every center the first-order mollified moment equals its value
at the origin, for any difference of stationary corrections. -/
theorem reinsertion_mollified_translate_moment {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ζ : Vec d → ℝ) (m : ℤ) (F F₀ : ShellGradientL2 P) (p : ℝ≥0∞) (z : Vec d) :
    let W (z : Vec d) (ω : ShellSequence d) := ∫ y, radialMollifier ζ m (z - y) •
      (shellRealization F ω y - shellRealization F₀ ω y)
    MemLp (W 0) p P.toMeasure →
    MemLp (W z) p P.toMeasure ∧ eLpNorm (W z) p P.toMeasure = eLpNorm (W 0) p P.toMeasure := by
  intro W hW
  let T := ShellField.translateSequence z
  have hT := Ergodic.shellLaw_measurePreserving_translate hP z
  have he : W z = W 0 ∘ T := by
    funext ω
    simpa only [W, Function.comp_apply, zero_sub, shellRealization, T] using
      reinsertion_mollified_translate ζ m (fun ω => F ω - F₀ ω) z ω
  rw [he]
  exact ⟨hW.comp_measurePreserving hT, eLpNorm_comp_measurePreserving hW.aestronglyMeasurable hT⟩

/-- The adjoint of each block corrector is obtained by simultaneous
shell sign reversal on the full law. -/
theorem reinsertion_adjoint_corrector_eq {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (m h h₀ : ℤ) (h₀n : 0 ≤ h₀) (h₀h : h₀ ≤ h)
    (s : Option Bool) (e : Vec d) (F Ft : ShellGradientL2 P)
    (hF : IsShellStationaryGradient P
      (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0) e F)
    (ht : IsShellStationaryGradient P
      (fun ω => (ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0).transpose) e Ft) :
    (⇑Ft : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] F ∘ ShellField.negateSequence := by
  let κ := reinsertionBlockSkew (d := d) m h h₀ s
  have hκ := reinsertion_block_skew_class hP m h h₀ h₀n h₀h s
  have hneg ω : κ (ShellField.negateSequence ω) 0 = -κ ω 0 :=
    reinsertion_retained_negate (m + h) _ _ ω 0
  have hA (ω : ShellSequence d) : (ν.1 • (1 : Mat d) + κ ω 0).transpose = ν.1 • (1 : Mat d) + -κ ω 0 := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hκ.2.2.1]
  have hta : IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + -κ ω 0) e Ft := by
    change IsShellStationaryGradient P (fun ω => (ν.1 • (1 : Mat d) + κ ω 0).transpose) e Ft at ht
    simpa only [hA] using ht
  have hG := reinsertion_negation_stationary_gradient hP
    (fun ω => ν.1 • (1 : Mat d) + κ ω 0) e F hF
  let T := ShellField.negateSequence (d := d)
  let hT := Shell.measurePreserving_negate hP
  change IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + κ (T ω) 0) e
    (Lp.compMeasurePreserving T hT F) at hG
  simp only [T, hneg] at hG
  have hκ' : IsStationarySkewField P (fun ω x => -κ ω x) _ := stationarySkewField_neg hκ
  have he : Ft = Lp.compMeasurePreserving T hT F :=
    shell_stationary_gradient_unique hP hκ' ν.1 ν.2 e hta hG
  rw [he]
  exact Lp.coeFn_compMeasurePreserving F hT

/-- If two stationary observables are carried to their adjoints by
simultaneous sign reversal, their mollified differences have the same
moments. Representative changes are taken on the product law before
integration. -/
theorem reinsertion_mollified_reflect_moment {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ζ : Vec d → ℝ) (m : ℤ) (p : ℝ≥0∞) (z : Vec d)
    (F F₀ Ft F₀t : ShellGradientL2 P)
    (ht : (⇑Ft : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] F ∘ ShellField.negateSequence)
    (h₀t : (⇑F₀t : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] F₀ ∘ ShellField.negateSequence) :
    let W (X Y : ShellGradientL2 P) (ω : ShellSequence d) := ∫ y, radialMollifier ζ m (z - y) •
      (shellRealization X ω y - shellRealization Y ω y)
    MemLp (W F F₀) p P.toMeasure →
    MemLp (W Ft F₀t) p P.toMeasure ∧
      eLpNorm (W Ft F₀t) p P.toMeasure = eLpNorm (W F F₀) p P.toMeasure := by
  intro W hW
  let T := ShellField.negateSequence (d := d)
  have hT := Shell.measurePreserving_negate hP
  have h := ae_ae_shellRealization_congr hP (ht.sub h₀t)
  have he : W Ft F₀t =ᵐ[P.toMeasure] W F F₀ ∘ T := by
    filter_upwards [h] with ω hw
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    apply congrArg (radialMollifier ζ m (z - x) • ·)
    simpa only [shellRealization, Function.comp_apply, Pi.sub_apply, Shell.translate_negate, T] using hx
  exact ⟨(hW.comp_measurePreserving hT).ae_eq he.symm,
    (eLpNorm_congr_ae he).trans (eLpNorm_comp_measurePreserving hW.aestronglyMeasurable hT)⟩

end SpontaneousStochasticity.Reinsert
