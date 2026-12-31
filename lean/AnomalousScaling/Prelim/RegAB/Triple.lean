module

public import AnomalousScaling.Prelim.RegAB.PathEstimate
public import AnomalousScaling.Prelim.RegAB.Representative
import AnomalousScaling.Prelim.RegAB.Localized

/-!
# Regularity triples

AZ sections/07-root.tex:49 takes `ε₀`, `δ_cnt` and `C_X` to be "the constants of Lemma
l.pre.regularity". `IsRegularityTriple` says that three numbers are such constants, i.e. that the
localized regularity estimate of `exists_regularity_localized` holds at them.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions (ShellField)
open Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Homogenization.Book.Ch02 (vecNorm)
open scoped ENNReal

namespace AnomalousScaling.Prelim

/-- The localized regularity estimate of `exists_regularity_localized` at the given constants. -/
@[expose] def RegularityLocalizedHolds (d : ℕ) [NeZero d] (cstar γ₀ ε₀ ϑ t₀ h₀ CX C : ℝ) : Prop :=
  ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
  ∀ (h : ℝ), h₀ ≤ h → ∀ T : Finset ℤ,
    (∀ s ∈ T, ∀ t ∈ T, s < t → h ≤ (t : ℝ) - s) →
  ∀ {l₁ m : ℤ}, l₁ ≤ m →
  ∀ (R : Mat d), R ∈ Matrix.orthogonalGroup (Fin d) ℝ → ∀ (z : Vec d) (Z : Set (Vec d)),
  {x : Vec d | ‖x - z‖ < 2 / 3 * (3 : ℝ) ^ l₁} ⊆ Z →
  ∀ (ω : ℤ → ShellField d),
  let W := rotCube R z (l₁ + 1)
  let H₀ := Metric.ball z (14 / 27 * (3 : ℝ) ^ l₁)
  let H := matVecMul R '' H₀
  let σbar : ℤ → ℝ := fun k ↦ Annealed.sigmaBar M k
  let X := badScaleCount M.nu σbar T R ω l₁ m Z ϑ (regularityThreshold T l₁ h ε₀)
  ∀ (K : Vec d → Mat d), IsSkewW2Infty W K →
  (K = 0 ∨ skewSize (σbar m) m W K ≤ ENNReal.ofReal t₀) →
  ∀ (g : Vec d → Vec d), MemVectorL2 W g →
  ∀ (u : H1Function W),
    IsDivFormWeakSolutionOn (fun y ↦ coeffField M.nu m ω y + K y) W u g →
  ∀ (Cδ : ℝ), 1 ≤ Cδ →
  let N := normalizedSize σbar Cδ (l₁ + 1) W u.toFun g
  let Mloc := (if X = ∞ then ∞ else ENNReal.ofReal (Real.exp (CX * (X.toReal + 1)))) * N
  (∀ x ∈ H₀, ∀ l ≤ l₁, ENNReal.ofReal (cubeOscillation (rotCube R x l) l u.toFun) ≤
    ENNReal.ofReal (C * (3 : ℝ) ^ (((l₁ : ℝ) - l) / 16)) * Mloc) ∧
  (Mloc ≠ ∞ → ∃ v : Vec d → ℝ, ContinuousOn v H ∧ v =ᵐ[volume.restrict H] u.toFun ∧
    (∀ x ∈ H, ∀ y ∈ H, |v x - v y| ≤
      C * Mloc.toReal * (3 : ℝ) ^ ((l₁ : ℝ) / 8) * vecNorm (x - y) ^ (7 / 8 : ℝ)) ∧
    ∀ x ∈ H, |v x - volumeAverage (rotCube R z l₁) u.toFun| ≤ C * Mloc.toReal * (3 : ℝ) ^ l₁)

/-- AZ 07:49: ε₀, δ_cnt, C_X are "the constants of Lemma l.pre.regularity": constants for
which the localized regularity estimate holds. -/
@[expose] def IsRegularityTriple (d : ℕ) [NeZero d] (cstar ε₀ δcnt CX : ℝ) : Prop :=
  ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 4), ∃ t₀ h₀ C : ℝ,
    t₀ ∈ Set.Ioc 0 1 ∧ 8 ≤ h₀ ∧ 1 ≤ C ∧ RegularityLocalizedHolds d cstar γ₀ ε₀ δcnt t₀ h₀ CX C

/-- Lemma l.pre.regularity provides a regularity triple. -/
theorem exists_isRegularityTriple (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar) :
    ∃ ε₀ δcnt CX : ℝ, ε₀ ∈ Set.Ioc 0 (1 / 4) ∧ δcnt ∈ Set.Ioc 0 1 ∧ 1 ≤ CX ∧
      IsRegularityTriple d cstar ε₀ δcnt CX := by
  obtain ⟨γ₀, hγ₀, ε₀, ϑ, t₀, h₀, CX, C, hε, hϑ, ht, hh₀, hCX, hC, H⟩ :=
    exists_regularity_localized d hd hcstar
  exact ⟨ε₀, ϑ, CX, hε, hϑ, hCX, γ₀, hγ₀, t₀, h₀, C, ht, hh₀, hC, H⟩

/-- A regularity triple remains one when `C_X` is increased. -/
theorem IsRegularityTriple.mono_CX {d : ℕ} [NeZero d] {cstar ε₀ δcnt CX CX' : ℝ}
    (h : IsRegularityTriple d cstar ε₀ δcnt CX) (hle : CX ≤ CX') :
    IsRegularityTriple d cstar ε₀ δcnt CX' := by
  obtain ⟨γ₀, hγ₀, t₀, h₀, C, ht, hh₀, hC, H⟩ := h
  refine ⟨γ₀, hγ₀, t₀, h₀, C, ht, hh₀, hC, ?_⟩
  intro γ M hM hγ h hh T hgap l₁ m hlm R hR z Z hZ ω W H₀ H' σbar X K hK hsize g hg u hu Cδ hCδ
    N Mloc
  obtain ⟨hosc, hrep⟩ :=
    H γ M hM hγ h hh T hgap hlm R hR z Z hZ ω K hK hsize g hg u hu Cδ hCδ
  have hle' : (if X = ∞ then ∞ else ENNReal.ofReal (Real.exp (CX * (X.toReal + 1)))) * N ≤
      Mloc := by
    refine mul_le_mul' ?_ le_rfl
    split_ifs
    · exact le_rfl
    · exact ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hle (by positivity)))
  refine ⟨fun x hx l hl ↦ (hosc x hx l hl).trans (mul_le_mul' le_rfl hle'), fun hf ↦ ?_⟩
  obtain ⟨v, hcont, hae, hv, hsup⟩ := hrep (ne_top_of_le_ne_top hf hle')
  have hr := ENNReal.toReal_mono hf hle'
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  refine ⟨v, hcont, hae, fun x hx y hy ↦ (hv x hx y hy).trans ?_,
    fun x hx ↦ (hsup x hx).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hC0) (by positivity))
      (Real.rpow_nonneg (Homogenization.Book.Ch02.vecNorm_nonneg _) _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hC0) (by positivity)

end AnomalousScaling.Prelim
