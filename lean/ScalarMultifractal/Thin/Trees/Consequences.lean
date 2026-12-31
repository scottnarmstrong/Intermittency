module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.cube_isDomain
public import MatrixChaos.Frozen.Defs.exactLevelSet
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.Defs.partitionExponent
public import QuenchedIntermittency.Frozen.Defs.lowerLogRate
public import ScalarMultifractal.Frozen.Defs.maxCellExponent
public import ScalarMultifractal.Frozen.cubeCells_measurableSet
import AnomalousScaling.Model.Core.Facts
import MatrixChaos.Common.Dimension.Hausdorff
import ScalarMultifractal.Thin.Trees.Cells
import ScalarMultifractal.Thin.Trees.Dimension
import ScalarMultifractal.Thin.Trees.Local
import ScalarMultifractal.Thin.Trees.Rates

/-! # The consequences of one tree (Lemma 9.11), deterministic

Source: `sections/09-thin.tex:124-131`. A finite measure on `closure □_0` with a homogeneous tree of
cells in `A_*`, on which the masses of the cells of scale `r - gM` are comparable to `3^{-αgM}` and the
masses of their enlargements to the masses of the cells, satisfies (a), (b) and (c) of Lemma 9.11 with
`d - γχ ≤ log B/(M log 3)`. -/

public section

open MeasureTheory Filter Topology Homogenization
open AnomalousScaling MatrixChaos QuenchedIntermittency
open scoped ENNReal NNReal

namespace ScalarMultifractal.Thin.Trees

variable {d : ℕ}

/-- **Consequences of a tree.** -/
theorem consequences_of_tree (ν : Measure (Vec d)) [IsFiniteMeasure ν]
    (hν : ν (closure (cube (0 : Vec d) 0))ᶜ = 0)
    (hV : cube (latticePt (-2) (0 : Fin d → ℤ)) (-2) ⊆ cube 0 0) {α δ : ℝ} {M B b : ℕ} {K Ctr : ℝ}
    (hM : 1 ≤ M) (hB : 1 ≤ B) (hK : 1 ≤ K) (hCtr : 1 ≤ Ctr)
    (hδ : (d : ℝ) - δ ≤ Real.log B / (M * Real.log 3)) {r : ℤ} {zR : Fin d → ℤ}
    {Tr : ℕ → Finset (Fin d → ℤ)} (hR : closure (cube (latticePt r zR) r) ⊆ cube 0 (-2))
    (hpos : 0 < ν (cube (latticePt r zR) r)) (h0 : Tr 0 = {zR})
    (hnode : ∀ g : ℕ, ∀ y ∈ Tr g, cube (latticePt (r - g * M) y) (r - g * M) ⊆ cube (latticePt r zR) r)
    (hchild : ∀ g : ℕ, ∀ y ∈ Tr g, {y' | y' ∈ Tr (g + 1) ∧
      cube (latticePt (r - (g + 1) * M) y') (r - (g + 1) * M) ⊆
        cube (latticePt (r - g * M) y) (r - g * M)}.ncard = B)
    (hpar : ∀ g : ℕ, ∀ y' ∈ Tr (g + 1), ∃ y ∈ Tr g,
      cube (latticePt (r - (g + 1) * M) y') (r - (g + 1) * M) ⊆ cube (latticePt (r - g * M) y) (r - g * M))
    (hmass : ∀ g : ℕ, ∀ y ∈ Tr g,
      ENNReal.ofReal (Ctr⁻¹ * (3 : ℝ) ^ (-(α * g * M))) * ν (cube (latticePt r zR) r) ≤
        ν (cube (latticePt (r - g * M) y) (r - g * M)) ∧
      ν (cube (latticePt (r - g * M) y) (r - g * M)) ≤
        ENNReal.ofReal (Ctr * (3 : ℝ) ^ (-(α * g * M))) * ν (cube (latticePt r zR) r) ∧
      ν (cube (latticePt (r - g * M) y) (r - g * M + b + 2)) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (d * (b + 2)) * K) * ν (cube (latticePt (r - g * M) y) (r - g * M))) :
    ((d - δ : ℝ) : EReal) ≤
        hausdorffDim (exactLevelSet ν α (cube 0 (-2)) (cube_isDomain 0 (-2)).1) ∧
      (∀ q : ℝ, ∀ hq : q ≠ 0,
        limsup (fun N : ℕ ↦ partitionExponent ν q
            (cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega)) (N + 2) (by omega) hq
            (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop ≤
          ((q * α - d + δ : ℝ) : EReal)) ∧
      ((α : ℝ) : EReal) ≤
        liminf (fun N : ℕ ↦ maxCellExponent ν hν 0 (-2) hV (N + 2) (by omega) (by omega)) atTop ∧
      ∀ A : ℝ, A < α →
        ((-δ : ℝ) : EReal) ≤ lowerLogRate (fun k : ℕ ↦
          (∑ Q ∈ cubeCells 0 (-2) (-((k : ℤ) + 2)) (by omega),
              ({Q' | ν Q' < ENNReal.ofReal ((3 : ℝ) ^ (-(A * ((k : ℝ) + 2))))} :
                Set (Set (Vec d))).indicator (fun _ ↦ (1 : ℝ≥0∞)) Q) /
            ((cubeCells (d := d) 0 (-2) (-((k : ℤ) + 2)) (by omega)).card : ℝ≥0∞)) := by
  set m := (ν (cube (latticePt r zR) r)).toReal with hm
  have hm0 : 0 < m := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hme : ν (cube (latticePt r zR) r) = ENNReal.ofReal m := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hp (g : ℕ) : (3 : ℝ) ^ (-(α * g * M)) = 3 ^ (-(α * r)) * ((3 : ℝ) ^ (r - g * M)) ^ α := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring
  have hlow (g : ℕ) (y : Fin d → ℤ) (hy : y ∈ Tr g) :
      ENNReal.ofReal ((Ctr⁻¹ * 3 ^ (-(α * r)) * m) * ((3 : ℝ) ^ (r - g * M)) ^ α) ≤
        ν (cube (latticePt (r - g * M) y) (r - g * M)) := by
    refine (le_of_eq ?_).trans (hmass g y hy).1
    rw [hme, ← ENNReal.ofReal_mul (by positivity), hp]
    congr 1
    ring
  have hup (g : ℕ) (y : Fin d → ℤ) (hy : y ∈ Tr g) :
      ν (cube (latticePt (r - g * M) y) (r - g * M + b + 2)) ≤
        ENNReal.ofReal ((3 ^ (d * (b + 2)) * K * (Ctr * 3 ^ (-(α * r)) * m)) *
          ((3 : ℝ) ^ (r - g * M)) ^ α) := by
    refine ((hmass g y hy).2.2.trans (mul_le_mul' le_rfl (hmass g y hy).2.1)).trans (le_of_eq ?_)
    rw [hme, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hp]
    congr 1
    ring
  obtain ⟨a, c, C, ha, hc, hC, hsel⟩ := exists_selected_cells hM hB h0 hR hnode hchild hpar
    (by positivity) (by positivity) hlow hup
  refine ⟨?_, fun q hq ↦ ?_, le_liminf_maxCellExponent hν hV ha hC hsel, fun A hA ↦ ?_⟩
  · exact (EReal.coe_le_coe_iff.2 hδ).trans ((le_hausdorffDim_treeSet hM hB h0 hchild hpar).trans
      (hausdorffDim_mono (treeSet_subset_exactLevelSet hM h0 hR (by positivity) hlow hup)))
  · exact (limsup_partitionExponent_le ha hc hC hsel hq).trans (EReal.coe_le_coe_iff.2 (by linarith))
  · exact (EReal.coe_le_coe_iff.2 (by linarith)).trans (le_lowerLogRate_small ha hC hsel hA)

end ScalarMultifractal.Thin.Trees
