module

public import MatrixChaos.Common.Law.Distribution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Laws pass to `L²` limits -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace MatrixChaos

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- If `X n` has the law `μ` for every `n` and `X n → L` in `L²`, then `L` has the law `μ`. -/
theorem hasLaw_of_tendsto_eLpNorm_two {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G]
    [BorelSpace G] {X : ℕ → Ω → G} {L : Ω → G} {μ : Measure G} [IsProbabilityMeasure μ]
    (hX : ∀ n, HasLaw (X n) μ P) (hL : AEMeasurable L P)
    (h : Tendsto (fun n => eLpNorm (fun ω => X n ω - L ω) 2 P) atTop (𝓝 0)) : HasLaw L μ P := by
  have hid : IdentDistrib L id P μ := IdentDistrib.of_tendstoInMeasure (X := X) (Y := fun _ => id)
    (fun n => ⟨(hX n).aemeasurable, aemeasurable_id, by rw [Measure.map_id]; exact (hX n).map_eq⟩)
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero h) (fun ε hε => by simp [hε.ne']) hL aemeasurable_id
  exact ⟨hL, hid.map_eq.trans Measure.map_id⟩

end MatrixChaos
