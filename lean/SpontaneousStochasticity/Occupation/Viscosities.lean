module

public import SpontaneousStochasticity.Interfaces.Event
import SpontaneousStochasticity.Event.Hull
import SpontaneousStochasticity.Event.Occupation

/-! # A common depth-attaining viscosity sequence on each cube -/

public section

namespace SpontaneousStochasticity.Occupation

open Filter Set
open Interfaces.Event
open scoped ENNReal Topology

/-- At every sample of the occupation event and for each cube, one subsequence
attains the finite depth lower limit, carries the corresponding Hölder events,
and tends to zero through positive viscosities. The choice precedes the tests. -/
theorem occupation_viscosities_of_mem {d : ℕ} (gamma : ℝ)
    {Asel : Set (ShellSequence d)} {X : ℕ+ → ℕ+ → ShellSequence d → ℕ}
    {E : ℕ+ → ℕ+ → Set (ShellSequence d)} {j : ShellSequence d}
    (hj : j ∈ omegaOcc gamma Asel X E) (M : ℕ+) :
    ∃ k : ℕ, (k : ℕ∞) = occupationDepthLiminf X M j ∧
      ∃ l : ℕ → ℕ+, StrictMono l ∧
        (∀ n, X M (l n) j = k ∧ j ∈ E M (l n)) ∧
        Tendsto (fun n => Cellprob.cellDyadicViscosity (l n).val) atTop
          (comap Subtype.val (𝓝[>] (0 : ℝ))) := by
  let B := ⋂ m : ℕ+, {j | occupationDepthLiminf X m j < ⊤} ∩ ⋂ l : ℕ+, E m l
  have hB : j ∈ B := Event.event_symmetryHull_subset gamma B hj.2
  have hM := mem_iInter.mp hB M
  obtain ⟨k, hk, l, hl, hdepth⟩ :=
    Event.event_occupationDepth_subsequence X M j hM.1
  refine ⟨k, hk, l, hl, fun n => ⟨hdepth n, mem_iInter.mp hM.2 (l n)⟩, ?_⟩
  have hmono : StrictMono (fun n => (l n).val) := fun _ _ h => hl h
  have hidx := hmono.tendsto_atTop
  have hzero : Tendsto (fun n => ((2 : ℝ) ^ (l n).val)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).comp hidx)
  exact tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr
    ⟨hzero, Eventually.of_forall fun n => (Cellprob.cellDyadicViscosity (l n).val).2⟩)

end SpontaneousStochasticity.Occupation
