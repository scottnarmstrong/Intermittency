module

public import AnomalousScaling.Frozen.Defs.cube
import SpontaneousStochasticity.Rigidity.Interior

/-!
# A continuous function with zero distributional gradient is constant on connected components

`sections/07-inviscid.tex:240-242` (the last sentence of the proof of Lemma 7.4). On every small open cube inside `V`
SS's cube Poincaré inequality (`rigidity_ae_const_of_zero_gradient`) makes `u` almost everywhere constant, hence
constant by continuity; a locally constant function is constant on connected components.
-/

public section

open MeasureTheory Homogenization Set
open SpontaneousStochasticity

namespace IntermittentField

variable {d : ℕ}

/-- **Zero distributional gradient on `V`** (`∫ u ∂_iφ = 0` for `φ ∈ C_c^∞(V)`) and continuity of `u` on the
open set `V` make `u` constant on each connected component of `V` (07:240-242). -/
theorem ivbal_const_of_weak_gradient [NeZero d] {V : Set (Vec d)} (hV : IsOpen V) {u : Vec d → ℝ}
    (hu : ContinuousOn u V)
    (h : ∀ (i : Fin d) (φ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∫ x, u x * fderiv ℝ φ x (basisVec i) = 0) :
    ∀ x ∈ V, ∀ y ∈ connectedComponentIn V x, u y = u x := by
  have hcube : ∀ x : Vec d, ∀ r : ℝ, 0 < r → openCube x r = Metric.ball x (r / 2) := fun x r hr ↦ by
    rw [ball_pi x (by positivity)]
    ext y; simp [openCube, Real.ball_eq_Ioo, Set.mem_pi]
  -- local constancy
  have hloc : ∀ x ∈ V, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x (r / 2), y ∈ V ∧ u y = u x := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV x hx
    obtain ⟨U, hUb⟩ : ∃ U, U = Metric.ball x (ε / 2) := ⟨_, rfl⟩
    have hUc : openCube x ε = U := (hcube x ε hε).trans hUb.symm
    have hUV : U ⊆ V := hUb ▸ (Metric.ball_subset_ball (by linarith)).trans hball
    have hcl : closure U ⊆ V := fun y hy ↦ hball (by
      rw [hUb] at hy
      exact Metric.closedBall_subset_ball (by linarith) (Metric.closure_ball_subset_closedBall hy))
    have hcpt : IsCompact (closure U) := by
      rw [hUb]; exact (isCompact_closedBall x (ε / 2)).of_isClosed_subset isClosed_closure
        (Metric.closure_ball_subset_closedBall)
    obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn (hu.mono hcl)
    have hfin : IsFiniteMeasure (volume.restrict U) :=
      ⟨by rw [Measure.restrict_apply_univ, hUb]; exact measure_ball_lt_top⟩
    have hmem : MemL2On U u := MemLp.of_bound (C := C)
      ((hu.mono (hUV)).aestronglyMeasurable (hUb ▸ Metric.isOpen_ball).measurableSet)
      ((ae_restrict_iff' (hUb ▸ Metric.isOpen_ball).measurableSet).2
        (.of_forall fun y hy ↦ hC y (subset_closure hy)))
    have hgrad : HasWeakGradientOn U u (fun _ ↦ 0) := fun i φ hφ hc hs ↦ by
      have hz : ∀ y ∉ U, u y * fderiv ℝ φ y (basisVec i) = 0 := fun y hy ↦ by
        have : fderiv ℝ φ y = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fderiv ℝ φ)
            fun hy' ↦ hy (hs (tsupport_fderiv_subset ℝ hy'))
        simp [this]
      simp only [Pi.zero_apply, zero_mul, integral_zero, neg_zero]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
      exact h i φ hφ hc (hs.trans hUV)
    obtain ⟨c, hc⟩ := Rigidity.rigidity_ae_const_of_zero_gradient (z := x) (r := ε) u (hUc ▸ hmem)
      (hUc ▸ hgrad)
    rw [hUc] at hc
    have hopen : IsOpen U := hUb ▸ Metric.isOpen_ball
    have heq := Measure.eqOn_open_of_ae_eq hc hopen (hu.mono hUV) continuousOn_const
    have hxU : x ∈ U := hUb ▸ Metric.mem_ball_self (by linarith)
    exact ⟨ε, hε, fun y hy ↦ ⟨hUV (hUb ▸ hy), by rw [heq (hUb ▸ hy), heq hxU]⟩⟩
  intro x hx y hy
  have hopen : ∀ (P : ℝ → Prop), (∀ z ∈ V, ∀ w ∈ V, u w = u z → (P (u z) ↔ P (u w))) → IsOpen {z ∈ V | P (u z)} := by
    intro P hP
    refine Metric.isOpen_iff.2 fun z hz ↦ ?_
    obtain ⟨r, hr, hb⟩ := hloc z hz.1
    exact ⟨r / 2, by positivity, fun w hw ↦ ⟨(hb w hw).1, ((hP z hz.1 w (hb w hw).1 (hb w hw).2).1 hz.2)⟩⟩
  have h1 := hopen (· = u x) (fun z _ w _ hw ↦ by simp [hw])
  have h2 := hopen (· ≠ u x) (fun z _ w _ hw ↦ by simp [hw])
  have hsub := (isPreconnected_connectedComponentIn (F := V) (x := x)).subset_left_of_subset_union h1 h2
    (Set.disjoint_left.2 fun z hz hz' ↦ hz'.2 hz.2)
    (fun z hz ↦ by
      by_cases h : u z = u x
      · exact Or.inl ⟨connectedComponentIn_subset V x hz, h⟩
      · exact Or.inr ⟨connectedComponentIn_subset V x hz, h⟩)
    ⟨x, mem_connectedComponentIn hx, hx, rfl⟩
  exact (hsub hy).2

end IntermittentField
