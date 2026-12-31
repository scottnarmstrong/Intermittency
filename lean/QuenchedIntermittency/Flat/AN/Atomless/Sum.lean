module

public import QuenchedIntermittency.Frozen.Defs.restrictShell
public import AnomalousScaling.Exports.ShellPolish

/-! # Restriction of a finite combination of shells

`restrictShell` (the triple `(j, ∂j, ∂²j)` on `D̄`) of a shell which coincides on the unit ball with a
finite linear combination `∑_{i ∈ A} w_i φ_i` of shells is the same combination of the restrictions:
the stored derivatives are derivatives of the values, hence determined on a neighbourhood
(Proposition 3.6(c), `sections/07-flat.tex:98–100`). -/

public section

open Filter Topology Homogenization Algsuperdiff.Frozen.Assumptions
open scoped Matrix.Norms.Elementwise

namespace QuenchedIntermittency

variable {d : ℕ} {ι : Type*}

private theorem shell_deriv_sum (A : Finset ι) (w : ι → ℝ) (φ : ι → ShellField d) (j : ShellField d)
    (h : ∀ x ∈ Metric.ball (0 : Vec d) 1, j x = ∑ i ∈ A, w i • φ i x) :
    ∀ x ∈ Metric.ball (0 : Vec d) 1,
      ShellField.deriv j x = ∑ i ∈ A, w i • ShellField.deriv (φ i) x := by
  intro x hx
  have hs : HasFDerivAt (fun y => ∑ i ∈ A, w i • φ i y) (∑ i ∈ A, w i • ShellField.deriv (φ i) x) x :=
    HasFDerivAt.fun_sum fun i _ => ((φ i).hasFDerivAt x).const_smul (w i)
  have hev : (fun y => ∑ i ∈ A, w i • φ i y) =ᶠ[𝓝 x] j := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy using (h y hy).symm
  exact (j.deriv_unique (hs.congr_of_eventuallyEq hev.symm)).symm

private theorem shell_secondDeriv_sum (A : Finset ι) (w : ι → ℝ) (φ : ι → ShellField d)
    (j : ShellField d) (h : ∀ x ∈ Metric.ball (0 : Vec d) 1, j x = ∑ i ∈ A, w i • φ i x) :
    ∀ x ∈ Metric.ball (0 : Vec d) 1, ∀ u v : Vec d,
      ShellField.secondDeriv j x u v = ∑ i ∈ A, w i • ShellField.secondDeriv (φ i) x u v := by
  intro x hx u v
  let ev := ContinuousLinearMap.apply ℝ (Mat d) v
  have hg : ∀ i ∈ A, HasFDerivAt (fun y => w i • ShellField.deriv (φ i) y v)
      (w i • ev.comp (ShellField.secondDeriv (φ i) x)) x := fun i _ =>
    (ev.hasFDerivAt.comp x ((φ i).deriv_hasFDerivAt x)).const_smul (w i)
  have hs := HasFDerivAt.fun_sum hg
  have hev : (fun y => ∑ i ∈ A, w i • ShellField.deriv (φ i) y v) =ᶠ[𝓝 x]
      fun y => ShellField.deriv j y v := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    rw [shell_deriv_sum A w φ j h y hy]; simp
  have hu := (ev.hasFDerivAt.comp x (j.deriv_hasFDerivAt x)).unique (hs.congr_of_eventuallyEq hev.symm)
  have := congrArg (fun L => L u) hu
  simp only [sum_apply, smul_apply] at this
  exact this

/-- A shell equal to `∑_{i ∈ A} w_i φ_i` on the unit ball has the restriction `∑_{i ∈ A} w_i φ_i|_{D̄}`. -/
theorem qiatomless_restrictShell_sum (A : Finset ι) (w : ι → ℝ) (φ : ι → ShellField d)
    (j : ShellField d) (h : ∀ x ∈ Metric.ball (0 : Vec d) 1, j x = ∑ i ∈ A, w i • φ i x) :
    restrictShell j = ∑ i ∈ A, w i • restrictShell (φ i) := by
  have hb : ∀ x : Metric.closedBall (0 : Vec d) (1 / 2), (x : Vec d) ∈ Metric.ball (0 : Vec d) 1 :=
    fun x => by
      have := x.2
      rw [mem_closedBall_zero_iff] at this
      rw [mem_ball_zero_iff]; linarith
  apply Subtype.ext
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul]
  refine Prod.ext (ContinuousMap.ext fun x => ?_) (Prod.ext (ContinuousMap.ext fun x => ?_)
    (ContinuousMap.ext fun x => ?_))
  · simp only [Prod.fst_sum, Prod.smul_fst, ContinuousMap.sum_apply, ContinuousMap.smul_apply]
    change matEntries d (j x) = _
    rw [h _ (hb x), map_sum]
    exact Finset.sum_congr rfl fun i _ => rfl
  · simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, ContinuousMap.sum_apply,
      ContinuousMap.smul_apply]
    change derivEntries d (ShellField.deriv j x) = _
    rw [shell_deriv_sum A w φ j h _ (hb x), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    rfl
  · simp only [Prod.snd_sum, Prod.smul_snd, ContinuousMap.sum_apply,
      ContinuousMap.smul_apply]
    funext l m
    simp only [Finset.sum_apply, Pi.smul_apply]
    change derivEntries d (ShellField.secondDeriv j x (Pi.single m 1)) l = _
    have := shell_secondDeriv_sum A w φ j h _ (hb x) (Pi.single m 1) (Pi.single l 1)
    change matEntries d (ShellField.secondDeriv j x (Pi.single m 1) (Pi.single l 1)) = _
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    rfl

end QuenchedIntermittency
