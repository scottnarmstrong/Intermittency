module

public import SpontaneousStochasticity.Twoform.Variation
import SpontaneousStochasticity.Twoform.Bounds

/-! # Strong convergence and the operator comparison for the two loads -/

public section

namespace SpontaneousStochasticity.Twoform

open Homogenization MeasureTheory Resolvent Filter
open Interfaces.Twoform Interfaces.Occupation Interfaces.Oplimit Interfaces.Closed
open scoped Topology

private theorem twoform_positive_of_strong_limit
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} {l : Filter ι} [l.NeBot]
    (T : ι → H →L[ℝ] H) (B : H →L[ℝ] H)
    (hT : ∀ i, (T i).IsPositive) (hlim : ∀ x, Tendsto (fun i => T i x) l (𝓝 (B x))) :
    B.IsPositive := by
  apply (ContinuousLinearMap.isPositive_iff _).2
  constructor
  · intro x y
    exact tendsto_nhds_unique (((hlim x).inner tendsto_const_nhds).congr fun i =>
      (hT i).inner_left_eq_inner_right x y) (tendsto_const_nhds.inner (hlim y))
  · intro x
    exact ge_of_tendsto' ((hlim x).inner tendsto_const_nhds)
      (fun i => (hT i).inner_nonneg_left x)

/-- The rate interface uses the two supplied strong limits on the common
current event. Viscous positivity passes in the strong limit. -/
theorem loadsRateStmt_cond : loadsRateStmt := by
  intro d _ gamma hg cells Aop Astar Adiss j hj reverse M lam hlam
  dsimp only
  intro Rpos R S hpos hR hS
  let sample := if reverse then killedNegateSample j else j
  let H := ScalarL2 (triadicCube d M : Set (Vec d))
  let hQ := twoform_triadic_domain (d := d) M
  let K := twoform_streamMultiplier (Q := triadicCube d M) hg sample hQ
  let B := twoLoadOperator lam R S
  let Bpos (nu : {r : ℝ // 0 < r}) := twoLoadOperator lam (Rpos nu) (Rpos nu).adjoint
  let l := comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))
  have hs : R.adjoint = S := twoform_adjoint_of_strong_limits hg sample 0 ((3 : ℝ) ^ M.val)
    ⟨lam, hlam⟩ R S hR hS
  have hr (f : H) : Tendsto (fun nu => Rpos nu f) l (𝓝 (R f)) :=
    (hR f).congr fun nu => (hpos nu f).symm
  have hrev (f : H) : Tendsto (fun nu => (Rpos nu).adjoint f) l (𝓝 (S f)) :=
    (hS f).congr fun nu => (twoform_viscous_adjoint_apply hg sample M lam hlam nu
      (Rpos nu) (hpos nu) f).symm
  have hlim (F : LoadPair (triadicCube d M : Set (Vec d))) :
      Tendsto (fun nu => Bpos nu F) l (𝓝 (B F)) :=
    twoform_operator_tendsto lam Rpos (fun nu => (Rpos nu).adjoint) R S hr hrev F
  have hP (nu : {r : ℝ // 0 < r}) : (Bpos nu).IsPositive := by
    have he := twoform_viscous_operator_eq_comp_adjoint hg sample M lam hlam nu (Rpos nu) (hpos nu)
    change Bpos nu = twoform_energyOperator hQ K nu lam hlam at he
    rw [he]
    exact twoform_energyOperator_positive hQ K nu lam hlam
  let : l.NeBot := twoform_viscosity_neBot
  refine ⟨twoform_positive_of_strong_limit (l := l) Bpos B hP hlim, hlim, fun nu => ⟨?_, ?_⟩⟩
  · exact twoform_operator_norm_sub_le lam (Rpos nu) R (Rpos nu).adjoint S
  · rw [← hs]
    have hn : ‖(Rpos nu).adjoint - R.adjoint‖ = ‖Rpos nu - R‖ := by
      rw [← map_sub (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := H) (F := H)), LinearIsometryEquiv.norm_map]
    rw [hn, two_mul]

end SpontaneousStochasticity.Twoform
