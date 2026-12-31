module

public import IntermittentField.Frozen.Defs.cubeFaceGrad
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Exponents.Projections.Face
import IntermittentField.Inviscid.Cells.Diff

/-!
# Mean gradients under locally uniform convergence

`sections/14-forced.tex:37`, the last claim of Lemma 13.1(a): if continuous functions converge
locally uniformly, then their mean gradients `(∇u)_Q`, in the face form `cubeFaceGrad`, converge for
every cube `Q`.
-/

public section

open MeasureTheory Homogenization Filter AnomalousScaling IntermittentField
open scoped Topology

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- `(∇v_i)_Q → (∇θ)_Q` for every cube `Q` if `v_i → θ` locally uniformly and the functions are
continuous. -/
theorem tendsto_cubeFaceGrad {ι : Type*} {l : Filter ι} {v : ι → Vec d → ℝ} {θ : Vec d → ℝ}
    (hv : ∀ᶠ i in l, Continuous (v i)) (hθ : Continuous θ) (h : TendstoLocallyUniformly v θ l)
    (c : Vec d) (n : ℤ) : Tendsto (fun i ↦ cubeFaceGrad c n (v i)) l (𝓝 (cubeFaceGrad c n θ)) := by
  have hface (a : Fin d) (s : ℝ) :
      Tendsto (fun i ↦ cubeFaceAvg c n a s (v i)) l (𝓝 (cubeFaceAvg c n a s θ)) := by
    have hb := (TwoLevel.isBox_cube c n).isBounded
    have hK : IsCompact ((fun x ↦ Function.update x a s) '' closure (cube c n)) :=
      hb.isCompact_closure.image (by fun_prop)
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [hv, Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformly_iff_forall_isCompact.1 h) _ hK) (ε / 2) (half_pos hε)] with i hi hu
    rw [Real.dist_eq, ← cubeFaceAvg_sub hi hθ]
    refine (ivcells_abs_volumeAverage_le hb (half_pos hε).le fun x hx ↦ ?_).trans_lt
      (half_lt_self hε)
    rw [← Real.dist_eq, dist_comm]
    exact (hu _ ⟨x, subset_closure hx, rfl⟩).le
  exact tendsto_pi_nhds.2 fun a ↦ ((hface a _).sub (hface a _)).const_mul _

end ScalarMultifractal.Forced
