module

public import QuenchedIntermittency.Frozen.Defs.Flat_instNormedSpaceRealQiHolderSpace
public import QuenchedIntermittency.Frozen.Defs.Flat_qiholder_val

/-! # `Flat.qiholder_toBCF`

Source: *Quenched intermittency*, `sections/07-flat.tex:19-30`. -/

public noncomputable section

open Filter Topology
open scoped BoundedContinuousFunction

namespace QuenchedIntermittency.Flat

variable {K : Type*} [MetricSpace K] {α : ℝ}

/-- The underlying bounded continuous function, as a continuous linear map `C^{0,α} → C_b`. -/
@[expose] def qiholder_toBCF : qiHolderSpace K α →L[ℝ] (K →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (qiholder_val u).fst
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun u ↦ by
      rw [one_mul]
      change ‖(qiholder_val u).fst‖ ≤ ‖qiholder_val u‖
      rw [WithLp.prod_norm_eq_of_L1]
      exact le_add_of_nonneg_right (norm_nonneg _)

end QuenchedIntermittency.Flat
