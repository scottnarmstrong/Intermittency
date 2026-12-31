module

public import SpontaneousStochasticity.Closed.ViscosityMesh
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import SpontaneousStochasticity.Closed.MeshChain

/-!
# Chaining on a physical viscosity interval

The affine correspondence with the unit interval transfers the dyadic
mesh chain to an interval [a/2,a] of positive viscosities.
-/

public section

namespace SpontaneousStochasticity.Closed

open Set
open scoped ENNReal

/-- Adjacent mesh increments control the oscillation over the physical
viscosity interval. -/
theorem closed_interval_chain {X : Type*} [EMetricSpace X]
    (U : Ioi (0 : ℝ) → X) (hU : Continuous U) (D : ℕ → ℝ≥0∞)
    (a : ℝ) (ha : 0 < a)
    (hD : ∀ r (i : Fin (2 ^ r)),
      edist (U (closedMeshViscosity a ha r i))
        (U (closedMeshViscosity a ha r (i.1 + 1))) ≤ D r)
    (mu nu : Ioi (0 : ℝ)) (hmu : (mu : ℝ) ∈ Icc (a / 2) a)
    (hnu : (nu : ℝ) ∈ Icc (a / 2) a) :
    edist (U mu) (U nu) ≤ 2 * ∑' r, D r := by
  let t (x : ℝ) : Ioi (0 : ℝ) :=
    if hx : 0 ≤ x then
      ⟨a / 2 * (1 + x), show 0 < a / 2 * (1 + x) by positivity⟩ else ⟨a, ha⟩
  have ht : ContinuousOn t (Icc 0 1) := by
    apply continuousOn_iff_continuous_domRestrict.2
    have hc : Continuous (fun x : Icc (0 : ℝ) 1 => a / 2 * (1 + x.1)) :=
      continuous_const.mul (continuous_const.add continuous_subtype_val)
    have hpos (x : Icc (0 : ℝ) 1) : a / 2 * (1 + x.1) ∈ Ioi (0 : ℝ) := by
      have hx := x.2.1
      show 0 < a / 2 * (1 + x.1)
      positivity
    apply (hc.subtype_mk hpos).congr
    intro x
    change (⟨a / 2 * (1 + x.1), hpos x⟩ : Ioi (0 : ℝ)) = t x.1
    rw [show t x.1 = ⟨a / 2 * (1 + x.1), hpos x⟩ from dite_eq_left x.2.1]
  have hmesh (r i : ℕ) : t ((i : ℝ) / (2 : ℝ) ^ r) = closedMeshViscosity a ha r i := by
    dsimp only [t]
    rw [dite_eq_left (show 0 ≤ (i : ℝ) / (2 : ℝ) ^ r by positivity)]
    rfl
  let s (nu : Ioi (0 : ℝ)) := ((nu : ℝ) - a / 2) / (a / 2)
  have hs (nu : Ioi (0 : ℝ)) (h : (nu : ℝ) ∈ Icc (a / 2) a) : s nu ∈ Icc 0 1 :=
    ⟨div_nonneg (sub_nonneg.mpr h.1) (half_pos ha).le,
      (div_le_one (half_pos ha)).2 (by linarith only [h.2])⟩
  have he (nu : Ioi (0 : ℝ)) (h : (nu : ℝ) ∈ Icc (a / 2) a) : t (s nu) = nu := by
    dsimp only [t]
    rw [dite_eq_left (hs nu h).1]
    apply Subtype.ext
    change a / 2 * (1 + (((nu : ℝ) - a / 2) / (a / 2))) = nu
    rw [mul_add, mul_one, mul_div_cancel₀ _ (half_pos ha).ne']
    ring
  have hc := closed_mesh_chain (U ∘ t) (hU.comp_continuousOn ht) D
    (fun r i hi => by
      simp only [Function.comp_apply, hmesh]
      exact hD r ⟨i, hi⟩) (hs mu hmu) (hs nu hnu)
  simpa only [Function.comp_apply, he mu hmu, he nu hnu] using hc

end SpontaneousStochasticity.Closed
