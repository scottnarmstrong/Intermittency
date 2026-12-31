module

public import AnomalousScaling.FirstOrder.OneShell5.ConditionExpansion
public import AnomalousScaling.FirstOrder.OneShell5.CopyLaw
public import AnomalousScaling.FirstOrder.OneShell5.Conditional
import AnomalousScaling.Root.Algebra.Calculus

/-!
# The conditional remainder majorant

Combine the good-event polynomial and the exceptional-event bound after
conditioning in the two-copy experiment. The resulting root expansion
lives on the original shell space, as required in AZ 13:427.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- Majorize the conditional fourth moment of the remainder using the
conditional eighth moment of the good-event polynomial and the
conditional fourth moment of the exceptional-event majorant. -/
theorem exists_oneShell_remainder_majorant {d : ℕ} [NeZero d] {W : Type*}
    [MeasurableSpace W] (M : ABKModel d) (ρ : Measure W) [IsProbabilityMeasure ρ]
    (CX δcnt ε₀ : ℝ) (h : ℕ) (T : Finset ℤ) (V : Window d)
    {cV : ℤ} (hcV : V.scale ≤ cV) (s₀ rs : ℝ)
    {ι κ : Type*} [Countable ι] [Countable κ]
    {X U B R : (ℤ → ShellField d) × W → ℝ≥0∞}
    (EU : CopyExpansion M ρ M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι U)
    (EB : CopyExpansion M ρ M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs κ B)
    {D aStar : ℕ} (hU : ∀ i, (EU.index i).Admissible D aStar)
    (hB : ∀ j, (EB.index j).Admissible D aStar)
    (hX : Measurable[copySigma M ρ] X) (hUm : Measurable[copySigma M ρ] U)
    (hBm : Measurable[copySigma M ρ] B) (hRm : Measurable R)
    (hind : @Indep _ (MeasurableSpace.comap Prod.fst (sigmaLE M cV Set.univ))
      (MeasurableSpace.comap X inferInstance) (copySigma M ρ) (copyLaw M ρ))
    (a : ℝ≥0∞) (E : Set ((ℤ → ShellField d) × W))
    (hE : MeasurableSet[copySigma M ρ] E)
    (hR : R ≤ᵐ[copyLaw M ρ] fun z ↦ E.indicator (fun w ↦ a * (X w * U w)) z + B z)
    (profile : ℕ → ℝ≥0∞) :
    ∃ (Y : (ℤ → ShellField d) → ℝ≥0∞)
      (F : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs (ι ⊕ κ) Y),
      (∀ j, (F.index j).Admissible D aStar) ∧
      (@foCondNorm _ (completedSigma M) (sigmaLE M cV Set.univ) (completedLaw M) 4
        (fun ω ↦ (∫⁻ w, R (ω, w) ^ (4 : ℝ) ∂ρ) ^ (1 / 4 : ℝ)) ≤ᵐ[completedLaw M] Y) ∧
      ∀ q : ℝ, 8 ≤ q →
        F.norm CX profile (ENNReal.ofReal q) ≤
          (a * eLpNorm X 8 (copyLaw M ρ)) * EU.norm CX profile (ENNReal.ofReal q) +
            EB.norm CX profile (ENNReal.ofReal q) := by
  obtain ⟨YU, FU, hFU, hdomU, hnU⟩ :=
    exists_oneShell_conditional_majorant M ρ CX δcnt ε₀ h T V hcV s₀ rs EU
      (show (1 : ℝ) ≤ 8 by norm_num) profile
  obtain ⟨YB, FB, hFB, hdomB, hnB⟩ :=
    exists_oneShell_conditional_majorant M ρ CX δcnt ε₀ h T V hcV s₀ rs EB
      (show (1 : ℝ) ≤ 4 by norm_num) profile
  let g := a * eLpNorm X 8 (copyLaw M ρ)
  let Y := fun ω ↦ g * YU ω + YB ω
  let F := (FU.mulOutside (Z := fun _ ↦ g) measurable_const).add FB
  refine ⟨Y, F, ?_, ?_, ?_⟩
  · refine Expansion.admissible_add _ _ (fun i ↦ ?_) (fun j ↦ ?_)
    · change (FU.index i).Admissible D aStar
      rw [hFU]
      exact hU i
    · rw [hFB]
      exact hB j
  · apply oneShell_copy_condNorm_le M ρ cV hRm
    let m₀ := copySigma M ρ
    let G := MeasurableSpace.comap (Prod.fst : (ℤ → ShellField d) × W → ℤ → ShellField d)
      (sigmaLE M cV Set.univ)
    have hfst := measurePreserving_copyLaw M ρ
      (measurePreserving_fst (μ := M.P.toMeasure) (ν := ρ))
    have hm : @Measurable _ _ m₀ (completedSigma M) Prod.fst :=
      @MeasurePreserving.measurable _ _ m₀ (completedSigma M) _ _ _ hfst
    have hG : G ≤ m₀ := by
      rintro s ⟨A, hA, rfl⟩
      exact hm (sigmaLE_le_completedSigma M cV _ A hA)
    let R₀ := E.indicator (fun w ↦ a * (X w * U w))
    have hR₀ : Measurable[m₀] R₀ := ((hX.mul hUm).const_mul a).indicator hE
    have hg := oneShell_condNorm_product_le hG hX hUm hind a E
    have hsum := @foCondNorm_add_le _ m₀ (copyLaw M ρ) G _ hG 4 (by norm_num) R₀ B hR₀ hBm
    filter_upwards [@foCondNorm_mono _ m₀ (copyLaw M ρ) G 4 (by norm_num) _ _ hR,
      hsum, hg, hdomU, hdomB] with z h₁ h₂ h₃ h₄ h₅
    refine h₁.trans (h₂.trans (add_le_add (h₃.trans ?_) h₅))
    exact (mul_le_mul_right (mul_le_mul_right h₄ _) _).trans_eq (mul_assoc _ _ _).symm
  · intro q hq
    have hq₁ : 1 ≤ q := (by norm_num : (1 : ℝ) ≤ 8).trans hq
    have hn₁ := hnU q hq₁
    have hn₂ := hnB q hq₁
    rw [max_eq_left hq] at hn₁
    rw [max_eq_left ((by norm_num : (4 : ℝ) ≤ 8).trans hq)] at hn₂
    change F.norm CX profile (ENNReal.ofReal q) ≤ _
    rw [Expansion.norm_add]
    exact add_le_add ((FU.norm_mulOutside_const_le (outsideSigma_le_completedSigma M V) g
      CX profile _).trans (mul_le_mul_right hn₁ g)) hn₂

end AnomalousScaling.FirstOrder
