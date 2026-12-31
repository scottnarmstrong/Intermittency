module

public import SpontaneousStochasticity.Reinsert.Close.LocalInputs
import SpontaneousStochasticity.Reinsert.Close.ShellDivergence
import Mathlib.MeasureTheory.Integral.Prod

/-! # A jointly measurable representative of the signed correction load -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces.Blocksetup Algsuperdiff.Section3.Cutoff
open scoped ENNReal

/-- The signed load agrees pointwise on the cube, on one regular event,
with a jointly measurable function of sample and position. -/
theorem exists_reinsertion_first_load_version {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {U : Set (Vec d)} (hU : IsOpen U) [IsFiniteMeasure (volumeMeasureOn U)]
    (T : Ω → ShellSequence d) (hT : Measurable T) (m h h₀ : ℤ)
    (u v : Ω → H1Function U)
    (hu : @AEMeasurable _ _ (borel _) _ (fun ω => (u ω).toScalarL2) μ)
    (hv : @AEMeasurable _ _ (borel _) _ (fun ω => (v ω).toScalarL2) μ)
    (huc : ∀ᵐ ω ∂μ, ContinuousOn (u ω).toFun U)
    (hvc : ∀ᵐ ω ∂μ, ContinuousOn (v ω).toFun U)
    (reverse : Bool) :
    let K : Ω → CoeffField d := fun ω => finiteShellIncrement (T ω) m (m + h₀)
    let B : Ω → CoeffField d := fun ω => finiteShellIncrement (T ω) (m + h₀) (m + h)
    let F := fun ω => reinsertionFirstLoad U reverse (K ω) (B ω) (u ω).toFun (v ω).toFun
    ∃ G : Ω → Vec d → Vec d, Measurable (Function.uncurry G) ∧
      ∀ᵐ ω ∂μ, Set.EqOn (G ω) (F ω) U ∧ ContinuousOn (F ω) U := by
  intro K B F
  have hdiv (a b : ℤ) :
      Measurable (Function.uncurry (fun ω =>
        blockColumnDivergence (finiteShellIncrement (T ω) a b : CoeffField d))) := by
    have hpair : Measurable (fun p : Ω × Vec d => (T p.1, p.2)) :=
      (hT.comp measurable_fst).prodMk measurable_snd
    have hb := reinsertion_finite_band_divergence_measurable (d := d) a b
    have hh := hb.comp hpair
    have he : Function.uncurry (fun ω =>
        blockColumnDivergence (finiteShellIncrement (T ω) a b : CoeffField d)) =
        (Function.uncurry (fun ω : ShellSequence d =>
          blockColumnDivergence (finiteShellIncrement ω a b : CoeffField d))) ∘
          (fun p : Ω × Vec d => (T p.1, p.2)) := rfl
    rw [← he] at hh
    exact hh
  obtain ⟨K', hKm, hKe⟩ := exists_reinsertion_centered_load_version hU K u hu huc
    (hdiv m (m + h₀)) (fun ω => (reinsertion_finite_band_divergence_continuous (T ω) m (m + h₀)).continuousOn)
  obtain ⟨B', hBm, hBe⟩ := exists_reinsertion_centered_load_version hU B v hv hvc
    (hdiv (m + h₀) (m + h))
    (fun ω => (reinsertion_finite_band_divergence_continuous (T ω) (m + h₀) (m + h)).continuousOn)
  cases reverse
  · refine ⟨K' + B', hKm.add hBm, ?_⟩
    filter_upwards [hKe, hBe] with ω ha hb
    exact ⟨fun x hx => congrArg₂ (· + ·) (ha.1 hx) (hb.1 hx), ha.2.add hb.2⟩
  · refine ⟨-K' + B', hKm.neg.add hBm, ?_⟩
    filter_upwards [hKe, hBe] with ω ha hb
    exact ⟨fun x hx => congrArg₂ (· + ·) (congrArg Neg.neg (ha.1 hx)) (hb.1 hx), ha.2.neg.add hb.2⟩

end SpontaneousStochasticity.Reinsert
