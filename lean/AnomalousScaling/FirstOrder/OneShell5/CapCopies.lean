module

public import AnomalousScaling.FirstOrder.OneShell5.Cap
public import AnomalousScaling.FirstOrder.OneShell5.Resample
public import AnomalousScaling.FirstOrder.OneShell4.SampleData
public import AnomalousScaling.Frozen.Defs.resampledSlope
import Algsuperdiff.Section3.Cutoff.Control

/-!
# The cap after resampling

Both slopes have the same deterministic exponential prefactor in (e.fo.cap).
The two random factors are evaluated in the original and the resampled
configuration under the joint law.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization.Book.Ch02 (matrixOperatorNorm)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- The factor `Φ₀` multiplying the exponential in (e.fo.cap). -/
@[expose] noncomputable def oneShellCapFactor {d : ℕ} [NeZero d] (M : ABKModel d)
    {n L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
    (t σ : ℝ) (ω : ℤ → ShellField d) : ℝ :=
  (1 + foError t σ (latticePt n 0) m (coeffField M.nu m ω).toFun) ^ 2 +
    (1 + foError t σ (latticePt n i.1.1) L (coeffField M.nu L ω).toFun) ^ 2 *
      (1 + matrixOperatorNorm (blockFresh M hs i ω))

/-- The sum of the two slope norms satisfies the cap on the two-copy space.
Only the first copy enters the second slope. -/
theorem fo_oneShell_cap_copies (d : ℕ) [NeZero d] (hd : 2 ≤ d) (j : ℕ) :
    ∃ E₀ : ℝ, 0 ≤ E₀ ∧ ∀ {s : ℝ}, 0 < s → s ≤ 1 / 2 → ∀ (M : ABKModel d) (h : ℕ), 1 ≤ h →
      ∀ (n L' L m : ℤ), m - L' = (j + 1 : ℤ) * h →
        ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (σ : ℝ), 0 < σ →
        ∀ k : ℤ,
          let ν := Measure.map (fun ω : ℤ → ShellField d ↦ ω k) M.P.toMeasure
          ∀ᵐ z ∂M.P.toMeasure.prod (ν.prod ν),
            matrixOperatorNorm (coarseSlope M hs i z.1) +
                matrixOperatorNorm (resampledSlope M hs i k z.1 z.2.1) ≤
              Real.exp (E₀ * h) * (oneShellCapFactor M hs i (s / 8) σ z.1 +
                oneShellCapFactor M hs i (s / 8) σ (Function.update z.1 k z.2.1)) := by
  obtain ⟨E₀, hE₀, H⟩ := fo_oneShell_cap d hd j
  refine ⟨E₀, hE₀, ?_⟩
  intro s hs hs₂ M h hh n L' L m hm hs' i σ hσ k ν
  let Ω := ℤ → ShellField d
  let P := M.P.toMeasure
  have hmk : Measurable fun ω : Ω ↦ ω k := measurable_pi_apply k
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hmk.aemeasurable).2 inferInstance
  have hproj : MeasurePreserving (Prod.fst : Ω × ShellField d × ShellField d → Ω)
      (P.prod (ν.prod ν)) P := measurePreserving_fst
  have hu : MeasurePreserving (fun z : Ω × ShellField d × ShellField d ↦ Function.update z.1 k z.2.1)
      (P.prod (ν.prod ν)) P :=
    (oneShell_update_measurePreserving M k).comp ((MeasurePreserving.id P).prod measurePreserving_fst)
  have hc : ∀ᵐ ω ∂P, matrixOperatorNorm (coarseSlope M hs' i ω) ≤
      Real.exp (E₀ * h) * oneShellCapFactor M hs' i (s / 8) σ ω := by
    filter_upwards [H hs hs₂ M h hh n L' L m hm hs' i σ hσ, Cutoff.ae_lowerTailGood M] with ω hw ht
    simpa only [oneShellCapFactor, oneShell_band_osaT_eq M hs' i ht] using hw
  filter_upwards [hproj.quasiMeasurePreserving.ae hc, hu.quasiMeasurePreserving.ae hc] with z h₁ h₂
  rw [mul_add]
  exact add_le_add h₁ h₂

end AnomalousScaling.FirstOrder
