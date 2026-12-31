module

public import Mathlib.Topology.Order.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Viscosity meshes on dyadic intervals

At each level the mesh endpoints cover the closed interval starting at a/2.
Adjacent points differ by the interval length divided by the mesh size.
-/

public section

namespace SpontaneousStochasticity.Closed

open Set

/-- The positive viscosity at mesh index i of level r. -/
@[expose] noncomputable def closedMeshViscosity (a : ℝ) (ha : 0 < a) (r i : ℕ) :
    Ioi (0 : ℝ) :=
  ⟨a / 2 * (1 + (i : ℝ) / (2 : ℝ) ^ r), show 0 < _ by positivity⟩

/-- Mesh points with admissible indices belong to the dyadic interval. -/
theorem closedMeshViscosity_mem (a : ℝ) (ha : 0 < a) (r i : ℕ) (hi : i ≤ 2 ^ r) :
    (closedMeshViscosity a ha r i : ℝ) ∈ Icc (a / 2) a := by
  have hp : (0 : ℝ) < 2 ^ r := by positivity
  have hcast : (i : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast hi
  change a / 2 ≤ a / 2 * (1 + (i : ℝ) / (2 : ℝ) ^ r) ∧
    a / 2 * (1 + (i : ℝ) / (2 : ℝ) ^ r) ≤ a
  constructor
  · have h : 0 ≤ (i : ℝ) / (2 : ℝ) ^ r := by positivity
    nlinarith only [ha, h]
  · have h : (i : ℝ) / (2 : ℝ) ^ r ≤ 1 := (div_le_one hp).2 hcast
    nlinarith only [ha, h]

/-- Every mesh level is monotone in its index. -/
theorem closedMeshViscosity_mono (a : ℝ) (ha : 0 < a) (r : ℕ) :
    Monotone (fun i => (closedMeshViscosity a ha r i : ℝ)) := by
  intro i j hij
  change a / 2 * (1 + (i : ℝ) / (2 : ℝ) ^ r) ≤ a / 2 * (1 + (j : ℝ) / (2 : ℝ) ^ r)
  gcongr

/-- The scaled viscosity increment of adjacent mesh points. -/
theorem closedMeshViscosity_step (a : ℝ) (ha : 0 < a) (r i : ℕ) :
    |(closedMeshViscosity a ha r (i + 1) : ℝ) - closedMeshViscosity a ha r i| /
        (4 * (a / 2)) = (1 / 4) * (2 : ℝ) ^ (-(r : ℝ)) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (closedMeshViscosity_mono a ha r i.le_succ))]
  change (a / 2 * (1 + ((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ r) -
    a / 2 * (1 + (i : ℝ) / (2 : ℝ) ^ r)) / (4 * (a / 2)) = _
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  push_cast
  field_simp [ha.ne']; ring

end SpontaneousStochasticity.Closed
