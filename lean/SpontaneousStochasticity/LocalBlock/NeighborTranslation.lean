module

public import SpontaneousStochasticity.LocalBlock.CellNeighbors
import SpontaneousStochasticity.CoarseObservables.LocalCutoff
import Mathlib.Algebra.Group.Equiv.Basic

/-! # Translation of the fine test lattice inside each child -/

public section

namespace SpontaneousStochasticity.LocalBlock

open Homogenization CoarseObservables

/-- Adding an integer vector to the fine lattice index shifts the
physical center by the corresponding lattice vector. -/
theorem localBlock_fineCenter_add {d : ℕ} (b : ℝ) (l v : Fin d → ℤ) :
    (b • (fun i => ((l + v) i : ℝ)) : Vec d) =
      (b • (fun i => (l i : ℝ)) : Vec d) + b • (fun i => (v i : ℝ)) := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Int.cast_add, mul_add]

/-- The selected fine test indices are translated exactly by a
lattice translation of the child. -/
theorem localBlock_fineNeighbors_translate {d : ℕ} (m k : ℤ)
    (z : Vec d) (v : Fin d → ℤ) :
    localBlock_fineNeighbors m k (z + (3 : ℝ) ^ (m - 1) • fun i => (v i : ℝ)) =
      (localBlock_fineNeighbors m k z).map (Equiv.addRight v).toEmbedding := by
  let b := (3 : ℝ) ^ (m - 1)
  let w : Vec d := b • fun i => (v i : ℝ)
  let y (l : Fin d → ℤ) : Vec d := b • fun i => (l i : ℝ)
  apply Finset.ext
  intro l
  let l₀ := l - v
  have he : l₀ + v = l := sub_add_cancel l v
  have hy : y l = y l₀ + w := by
    change y l = y l₀ + y v
    exact (congrArg y he.symm).trans (localBlock_fineCenter_add b l₀ v)
  have hm : l ∈ (localBlock_fineNeighbors m k z).map (Equiv.addRight v).toEmbedding ↔
      l₀ ∈ localBlock_fineNeighbors m k z := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨i, hi, hI⟩
      change i + v = l at hI
      have hh : i = l₀ := add_right_cancel (hI.trans he.symm)
      exact hh ▸ hi
    · intro hi
      exact ⟨l₀, hi, he⟩
  rw [hm, localBlock_mem_fineNeighbors, localBlock_mem_fineNeighbors]
  change (openCube (y l) ((3 : ℝ) ^ m) ∩ openCube (z + w) ((3 : ℝ) ^ (m + k))).Nonempty ↔
    (openCube (y l₀) ((3 : ℝ) ^ m) ∩ openCube z ((3 : ℝ) ^ (m + k))).Nonempty
  rw [hy, ← localCutoff_translate_openCube, ← localCutoff_translate_openCube,
    ← Set.image_inter (add_left_injective w), Set.image_nonempty]

end SpontaneousStochasticity.LocalBlock
