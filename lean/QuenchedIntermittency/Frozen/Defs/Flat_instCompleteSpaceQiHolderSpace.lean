module

public import QuenchedIntermittency.Frozen.Defs.Flat_instNormedAddCommGroupQiHolderSpace

/-! # `Flat.instCompleteSpaceQiHolderSpace`

Source: *Quenched intermittency*, `sections/07-flat.tex:19-30`. -/

public noncomputable section

open Filter Topology
open scoped BoundedContinuousFunction

namespace QuenchedIntermittency.Flat

variable {K : Type*} [MetricSpace K] {α : ℝ}

instance instCompleteSpaceQiHolderSpace : CompleteSpace (qiHolderSpace K α) := by
  have h : IsClosed (qiholder_graph K α :
      Set (WithLp 1 ((K →ᵇ ℝ) × (qiholder_Pairs K →ᵇ ℝ)))) := by
    have e : (qiholder_graph K α : Set (WithLp 1 ((K →ᵇ ℝ) × (qiholder_Pairs K →ᵇ ℝ)))) =
        ⋂ p : qiholder_Pairs K,
          {w | w.snd p = (w.fst p.1.1 - w.fst p.1.2) / dist p.1.1 p.1.2 ^ α} := by
      ext w; simp [qiholder_graph]
    rw [e]
    have c := WithLp.prod_continuous_ofLp 1 (K →ᵇ ℝ) (qiholder_Pairs K →ᵇ ℝ)
    have c1 (x : K) : Continuous fun w : WithLp 1 ((K →ᵇ ℝ) × (qiholder_Pairs K →ᵇ ℝ)) ↦
        w.fst x := (continuous_eval_const x).comp (continuous_fst.comp c)
    exact isClosed_iInter fun p ↦ isClosed_eq
      ((continuous_eval_const p).comp (continuous_snd.comp c))
      (((c1 _).sub (c1 _)).div_const _)
  have : CompleteSpace (qiholder_graph K α) := h.completeSpace_coe
  exact this

end QuenchedIntermittency.Flat
