module

public import MatrixChaos.Common.Law.Convergence
public import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # Laws pass to limits in probability

`IdentDistrib.of_tendstoInMeasure` is the general form; the `TendstoInL2` lemmas are the ones to
use for random matrices. -/

public section

open MeasureTheory ProbabilityTheory Filter

namespace MatrixChaos

variable {Ω Ω' ι : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {l : Filter ι} [l.NeBot]
  [l.IsCountablyGenerated]

/-- If `X n` and `Y n` have the same law for every `n`, then so do their limits in probability. -/
theorem IdentDistrib.of_tendstoInMeasure {E : Type*} [PseudoEMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {X : ι → Ω → E} {Y : ι → Ω' → E} {Xlim : Ω → E} {Ylim : Ω' → E}
    (h : ∀ n, IdentDistrib (X n) (Y n) P P') (hX : TendstoInMeasure P X l Xlim)
    (hY : TendstoInMeasure P' Y l Ylim) (hXlim : AEMeasurable Xlim P)
    (hYlim : AEMeasurable Ylim P') : IdentDistrib Xlim Ylim P P' where
  aemeasurable_fst := hXlim
  aemeasurable_snd := hYlim
  map_eq := by
    have h1 := hX.tendstoInDistribution fun n => (h n).aemeasurable_fst
    have h2 := hY.tendstoInDistribution fun n => (h n).aemeasurable_snd
    have h3 : TendstoInDistribution X l Ylim (fun _ => P) P' :=
      ⟨h1.forall_aemeasurable, hYlim, h2.tendsto.congr fun n => Subtype.ext (h n).map_eq.symm⟩
    exact tendstoInDistribution_unique X h1 h3

variable {d : ℕ}

/-- If the random matrices `A n` and `A' n` have the same law for every `n`, then so do their `L²`
limits. -/
theorem TendstoInL2.identDistrib {A : ι → Ω → Matrix (Fin d) (Fin d) ℝ}
    {A' : ι → Ω' → Matrix (Fin d) (Fin d) ℝ} {L : Ω → Matrix (Fin d) (Fin d) ℝ}
    {L' : Ω' → Matrix (Fin d) (Fin d) ℝ} (hA : TendstoInL2 P A l L) (hA' : TendstoInL2 P' A' l L')
    (h : ∀ n, IdentDistrib (A n) (A' n) P P') : IdentDistrib L L' P P' :=
  IdentDistrib.of_tendstoInMeasure (E := Fin d → Fin d → ℝ) h hA.tendstoInMeasure
    hA'.tendstoInMeasure hA.aemeasurable hA'.aemeasurable

/-- The same for finitely many random matrices jointly (finite-dimensional distributions). -/
theorem TendstoInL2.identDistrib_pi {κ : Type*} [Finite κ]
    {A : κ → ι → Ω → Matrix (Fin d) (Fin d) ℝ} {A' : κ → ι → Ω' → Matrix (Fin d) (Fin d) ℝ}
    {L : κ → Ω → Matrix (Fin d) (Fin d) ℝ} {L' : κ → Ω' → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ k, TendstoInL2 P (A k) l (L k)) (hA' : ∀ k, TendstoInL2 P' (A' k) l (L' k))
    (h : ∀ n, IdentDistrib (fun ω k => A k n ω) (fun ω k => A' k n ω) P P') :
    IdentDistrib (fun ω k => L k ω) (fun ω k => L' k ω) P P' := by
  cases nonempty_fintype κ
  exact IdentDistrib.of_tendstoInMeasure (E := κ → Fin d → Fin d → ℝ)
    (X := fun n ω k => Matrix.of.symm (A k n ω)) (Y := fun n ω k => Matrix.of.symm (A' k n ω))
    (Xlim := fun ω k => Matrix.of.symm (L k ω)) (Ylim := fun ω k => Matrix.of.symm (L' k ω)) h
    (tendstoInMeasure_pi (E := fun _ : κ => Fin d → Fin d → ℝ) fun k => (hA k).tendstoInMeasure)
    (tendstoInMeasure_pi (E := fun _ : κ => Fin d → Fin d → ℝ) fun k => (hA' k).tendstoInMeasure)
    (.of_eval fun k => (hA k).aemeasurable) (.of_eval fun k => (hA' k).aemeasurable)

end MatrixChaos
