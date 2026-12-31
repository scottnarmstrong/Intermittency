module

public import AnomalousScaling.FirstOrder.OneShell5.Collapse
public import AnomalousScaling.FirstOrder.OneShell5.ConditionRemainder
public import AnomalousScaling.FirstOrder.OneShell5.ExpansionMoment
public import AnomalousScaling.FirstOrder.OneShell5.SlopeCopies
import Algsuperdiff.Section3.Provider.Homogenization.InitialJLBoundIntegrability

/-!
# Assembly of the two-copy estimates

All terms of (e.fo.reduction) are on the single-copy space after taking
a fourth mean in the second copy. The ordinary and root-expansion bounds
have the same right-hand side.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization.Book.Ch02 (matrixOperatorNorm)
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- Assemble the fourth-moment estimates from the pathwise decomposition
and the expansions of the two terms in its remainder. -/
theorem oneShell_assemble_remainder {d : ℕ} [NeZero d] (M : ABKModel d)
    {n L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (k : ℤ)
    (CX δcnt ε₀ : ℝ) (h : ℕ) (T : Finset ℤ) (V : Window d) (hV : V.scale ≤ L') (s₀ rs : ℝ)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {c X U B : (ℤ → ShellField d) × ShellField d × ShellField d → ℝ≥0∞}
    {E : Set ((ℤ → ShellField d) × ShellField d × ShellField d)} (hE : MeasurableSet E)
    (hc : Measurable c) (hX : Measurable X) (hU : Measurable U) (a : ℝ≥0∞) :
    let ν := Measure.map (fun ω : ℤ → ShellField d ↦ ω k) M.P.toMeasure
    let P := M.P.toMeasure.prod (ν.prod ν)
    let μ := copyLaw M (ν.prod ν)
    let mΩ := copySigma M (ν.prod ν)
    let G := MeasurableSpace.comap Prod.fst (sigmaLE M L' Set.univ)
    let S := oneShellSlopeSize M hs i k
    let R := fun z ↦ E.indicator (fun w ↦ a * (X w * U w)) z + Eᶜ.indicator S z
    (∀ᵐ z ∂P, z ∈ E → ENNReal.ofReal (matrixOperatorNorm
      (coarseSlope M hs i z.1 - resampledSlope M hs i k z.1 z.2.1)) ≤ c z + a * (X z * U z)) →
    (Eᶜ.indicator S ≤ᵐ[μ] B) → Measurable[mΩ] B →
    @Indep _ G (MeasurableSpace.comap X inferInstance) mΩ μ →
    ∀ (EU : CopyExpansion M (ν.prod ν) M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V L' s₀ rs ι U)
      (EB : CopyExpansion M (ν.prod ν) M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V L' s₀ rs κ B)
      {D aStar : ℕ},
      (∀ j, (EU.index j).Admissible D aStar) → (∀ j, (EB.index j).Admissible D aStar) →
      ∀ (rad : ℕ → ℝ≥0∞) (q : ℝ), 16 ≤ q →
      (∀ j, eLpNorm (fun z ↦ ((EU.power 1).index j).eval
          (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V L')
          (rootError M.nu M.gamma (sigmaBar M) V L' s₀ rs) z.1) 8 μ ≤
          ((EU.power 1).index j).profile CX rad) →
      (∀ j, eLpNorm (fun z ↦ (EB.index j).eval
          (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V L')
          (rootError M.nu M.gamma (sigmaBar M) V L' s₀ rs) z.1) 8 μ ≤
          (EB.index j).profile CX rad) →
      let b := a * eLpNorm X 8 μ * EU.norm CX rad (ENNReal.ofReal q) +
        EB.norm CX rad (ENNReal.ofReal q)
      let μ₁ := @Measure.prod _ _ (completedSigma M) inferInstance (completedLaw M) ν
      let m₁ := (completedSigma M).prod (inferInstance : MeasurableSpace (ShellField d))
      @Measurable _ _ m₁ _ (oneShellSecondMean ν c) ∧
        @Measurable _ _ m₁ _ (oneShellSecondMean ν R) ∧
        ((fun z ↦ ENNReal.ofReal (matrixOperatorNorm (coarseSlope M hs i z.1 -
          resampledSlope M hs i k z.1 z.2))) ≤ᵐ[μ₁] fun z ↦
            oneShellSecondMean ν c z + oneShellSecondMean ν R z) ∧
        @eLpNorm _ _ _ _ m₁ (oneShellSecondMean ν R) 4 μ₁ ≤ b ∧
        ∃ (Y : (ℤ → ShellField d) → ℝ≥0∞)
          (F : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V L' s₀ rs (ι ⊕ κ) Y),
          (∀ j, (F.index j).Admissible D aStar) ∧
          (@foCondNorm _ (completedSigma M) (sigmaLE M L' Set.univ) (completedLaw M) 4
              (fun ω ↦ (∫⁻ u, oneShellSecondMean ν R (ω, u) ^ (4 : ℝ) ∂ν) ^ (1 / 4 : ℝ))
            ≤ᵐ[completedLaw M] Y) ∧
          F.norm CX rad (ENNReal.ofReal q) ≤ b := by
  intro ν P μ mΩ G S R hgood hbad hBm hind EU EB D aStar hu hb rad q hq hUn hBn b μ₁ m₁
  let : MeasurableSpace ((ℤ → ShellField d) × ShellField d × ShellField d) :=
    MeasurableSpace.pi.prod (Prod.instMeasurableSpace)
  have hmk : Measurable fun ω : ℤ → ShellField d ↦ ω k := measurable_pi_apply k
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hmk.aemeasurable).2 inferInstance
  obtain ⟨hSm, hSeq⟩ := oneShell_slopeSize_ae M hs i k
  have hRm : Measurable R := (((hX.mul hU).const_mul a).indicator hE).add (hSm.indicator hE.compl)
  have hraw : (inferInstance : MeasurableSpace ((ℤ → ShellField d) × ShellField d × ShellField d)) ≤ mΩ :=
    fun _ h ↦ MeasurableSet.nullMeasurableSet h
  have hR : R ≤ᵐ[μ] fun z ↦ E.indicator (fun w ↦ a * (X w * U w)) z + B z :=
    hbad.mono fun _ hz ↦ add_le_add_right hz _
  have hsplit : ∀ᵐ z ∂P, ENNReal.ofReal (matrixOperatorNorm (coarseSlope M hs i z.1 -
      resampledSlope M hs i k z.1 z.2.1)) ≤ c z + R z := by
    filter_upwards [hgood, hSeq] with z hgoodz hSz
    by_cases hz : z ∈ E
    · simpa only [R, Set.indicator_of_mem hz, Set.indicator_of_notMem
        (show z ∉ Eᶜ from fun h' ↦ h' hz), add_zero] using hgoodz hz
    · change S z = ENNReal.ofReal (matrixOperatorNorm (coarseSlope M hs i z.1) +
        matrixOperatorNorm (resampledSlope M hs i k z.1 z.2.1)) at hSz
      rw [show R z = S z by simp only [R, Set.indicator_of_notMem hz,
        Set.indicator_of_mem (show z ∈ Eᶜ from hz), zero_add], hSz]
      exact (ENNReal.ofReal_le_ofReal (Algsuperdiff.Section3.Provider.Homogenization.Internal.matrixOperatorNorm_sub_le_add' _ _)).trans
        (le_add_of_nonneg_left zero_le)
  have hMean {f : (ℤ → ShellField d) × ShellField d × ShellField d → ℝ≥0∞} (hf : Measurable f) :
      @Measurable _ _ m₁ _ (oneShellSecondMean ν f) := by
    have hm := @measurable_oneShellSecondMean (ℤ → ShellField d) (ShellField d) (ShellField d)
      MeasurableSpace.pi inferInstance inferInstance ν _ f hf
    have hle : (MeasurableSpace.pi.prod (inferInstance : MeasurableSpace (ShellField d))) ≤ m₁ :=
      sup_le_sup (MeasurableSpace.comap_mono (pi_le_completedSigma M)) le_rfl
    exact hm.mono hle le_rfl
  refine ⟨hMean hc, hMean hRm, oneShell_second_mean_split M ν ν hc hRm hsplit, ?_, ?_⟩
  · rw [oneShell_second_mean_eLpNorm M ν ν hRm, ← oneShell_eLpNorm_copyLaw M (ν.prod ν) hRm]
    have hm (J : PureIndex RootAtom) : Measurable[mΩ] fun z ↦ J.eval
        (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V L')
        (rootError M.nu M.gamma (sigmaBar M) V L' s₀ rs) z.1 := by
      have hf := measurePreserving_copyLaw M (ν.prod ν) (measurePreserving_fst (μ := M.P.toMeasure))
      have h := (measurable_pureFactor M M.nu_pos M.gamma (fun l ↦ (Annealed.sigmaBar M l).2)
        CX δcnt ε₀ h T V hV s₀ rs J).mono (sigmaLE_le_completedSigma M L' _) le_rfl
      exact h.comp (@MeasurePreserving.measurable _ _ mΩ (completedSigma M) _ _ _ hf)
    have hbound := oneShell_eLpNorm_remainder_expansions (copyOutside_le_copySigma M _ V)
      (hraw E hE) a (hX.mono hraw le_rfl) (hU.mono hraw le_rfl) hBm (hRm.mono hraw le_rfl)
      hR EU EB CX rad (fun j ↦ hm ((EU.power 1).index j)) (fun j ↦ hm (EB.index j)) hUn hBn
    exact hbound.trans (add_le_add (mul_le_mul_right (EU.norm_mono CX rad
      (by simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hq)) _)
      (EB.norm_mono CX rad (by simpa only [ENNReal.ofReal_ofNat] using
        ENNReal.ofReal_le_ofReal ((by norm_num : (8 : ℝ) ≤ 16).trans hq))))
  · obtain ⟨Y, F, hF, hdom, hn⟩ := exists_oneShell_remainder_majorant M (ν.prod ν)
      CX δcnt ε₀ h T V hV s₀ rs EU EB hu hb (hX.mono hraw le_rfl) (hU.mono hraw le_rfl)
      hBm hRm hind a E (hraw E hE) hR rad
    have he (ω : ℤ → ShellField d) :
        (∫⁻ u, oneShellSecondMean ν R (ω, u) ^ (4 : ℝ) ∂ν) ^ (1 / 4 : ℝ) =
          (∫⁻ w, R (ω, w) ^ (4 : ℝ) ∂ν.prod ν) ^ (1 / 4 : ℝ) := by
      rw [oneShell_second_mean_iterated ν ν]
      congr 1
      exact (lintegral_prod _ ((hRm.comp measurable_prodMk_left).pow_const (4 : ℝ)).aemeasurable).symm
    refine ⟨Y, F, hF, ?_, hn q ((by norm_num : (8 : ℝ) ≤ 16).trans hq)⟩
    simpa only [he] using hdom

end AnomalousScaling.FirstOrder
