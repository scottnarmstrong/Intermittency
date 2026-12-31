module

public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev
import Homogenization.Sobolev.Foundations.CoerciveH10

/-! Realization of zero-trace Sobolev graph elements on arbitrary open domains.
The graph realization in CoarseGraining is stated for convex domains. Its
smooth diagonal approximation only uses openness, as made explicit here. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form Filter
open scoped ENNReal Topology

namespace AZCondensed.Model

variable {d : ℕ} {U : Set (Vec d)}

private theorem realize_edist_value (u v : H1Function U) :
    edist u.toScalarL2 v.toScalarL2 =
      eLpNorm (fun x ↦ u x - v x) 2 (volumeMeasureOn U) := by
  rw [Lp.edist_def]
  apply eLpNorm_congr_ae
  filter_upwards [u.coeFn_toScalarL2, v.coeFn_toScalarL2] with x hu hv
  simp only [Pi.sub_apply, hu, hv]

private theorem realize_edist_coord (u v : H1Function U) (i : Fin d) :
    edist (u.gradCoordToScalarL2 i) (v.gradCoordToScalarL2 i) =
      eLpNorm (fun x ↦ u.grad x i - v.grad x i) 2 (volumeMeasureOn U) := by
  rw [Lp.edist_def]
  apply eLpNorm_congr_ae
  filter_upwards [u.coeFn_gradCoordToScalarL2 i, v.coeFn_gradCoordToScalarL2 i] with x hu hv
  simp only [Pi.sub_apply, hu, hv]

private theorem realize_edist_coord_le (u v : H1Function U) (i : Fin d) :
    edist (u.gradCoordToScalarL2 i) (v.gradCoordToScalarL2 i) ≤
      edist u.gradToHilbertVectorL2 v.gradToHilbertVectorL2 := by
  rw [realize_edist_coord, Lp.edist_def]
  apply eLpNorm_mono_ae ((u.grad_memL2 i).aestronglyMeasurable.sub (v.grad_memL2 i).aestronglyMeasurable)
  filter_upwards [u.coeFn_gradToHilbertVectorL2, v.coeFn_gradToHilbertVectorL2] with x hu hv
  rw [Pi.sub_apply]
  change ‖u.grad x i - v.grad x i‖ ≤ ‖u.gradToHilbertVectorL2 x - v.gradToHilbertVectorL2 x‖
  rw [hu, hv]
  change ‖u.grad x i - v.grad x i‖ ≤ ‖HilbertVec.ofVec (u.grad x) - HilbertVec.ofVec (v.grad x)‖
  change ‖u.grad x i - v.grad x i‖ ≤ ‖HilbertVec.ofVecL d (u.grad x) - HilbertVec.ofVecL d (v.grad x)‖
  rw [← map_sub]
  exact (norm_le_pi_norm (u.grad x - v.grad x) i).trans (HilbertVec.norm_le_norm_ofVec _)

/-- The value and gradient of a zero-trace Sobolev element have an `H10Function`
representative on any open set. -/
theorem exists_h10Function_of_isOpen (hU : IsOpen U) (w : ZeroTraceSobolev U) :
    ∃ u : H10Function U, u.toH1Function.toScalarL2 = ZeroTraceSobolev.toL2 w ∧
      u.toH1Function.gradToHilbertVectorL2 = ZeroTraceSobolev.gradient w := by
  let z := (ZeroTraceSobolev.toL2 w, ZeroTraceSobolev.gradient w)
  have hz : z ∈ h10GraphClosedSubmodule U := ClosedSubmodule.mem_comap.mp w.2
  have hzH : z ∈ h1GraphClosedSubmodule (U := U) := h10GraphClosedSubmodule_le_h1GraphClosedSubmodule hz
  let v := toH1FunctionOfMemH1Graph z hzH
  have hv := toH1FunctionOfMemH1Graph_toScalarL2 z hzH
  have hg := toH1FunctionOfMemH1Graph_gradToHilbertVectorL2 z hzH
  have hcl : z ∈ closure (h10GraphSubmodule U : Set (ScalarL2 U × HilbertVectorL2 U)) := by
    have hz' : z ∈ (h10GraphSubmodule U).topologicalClosure := hz
    simpa [Submodule.topologicalClosure_coe] using! hz'
  obtain ⟨p, hp, ht⟩ := mem_closure_iff_seq_limit.mp hcl
  choose a ha hb using hp
  have hval : Tendsto (fun n ↦ (a n).toH1Function.toScalarL2) atTop (𝓝 v.toScalarL2) := by
    rw [hv]
    exact ht.fst_nhds.congr fun n ↦ (ha n).symm
  have hgrad : Tendsto (fun n ↦ (a n).toH1Function.gradToHilbertVectorL2) atTop (𝓝 v.gradToHilbertVectorL2) := by
    rw [hg]
    exact ht.snd_nhds.congr fun n ↦ (hb n).symm
  have hvlim : Tendsto (fun n ↦ edist (a n).toH1Function.toScalarL2 v.toScalarL2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, edist_self] using (continuous_id.edist (continuous_const (y := v.toScalarL2))).continuousAt.tendsto.comp hval
  have hglim : Tendsto (fun n ↦ edist (a n).toH1Function.gradToHilbertVectorL2 v.gradToHilbertVectorL2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, edist_self] using (continuous_id.edist (continuous_const (y := v.gradToHilbertVectorL2))).continuousAt.tendsto.comp hgrad
  have hcoord (i : Fin d) : Tendsto (fun n ↦ edist ((a n).toH1Function.gradCoordToScalarL2 i)
      (v.gradCoordToScalarL2 i)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0 : ENNReal)))
      hglim
      (fun _ ↦ zero_le) (fun n ↦ realize_edist_coord_le (a n).toH1Function v i)
  let ε (n : ℕ) := ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hε (n : ℕ) : 0 < ε n := ENNReal.ofReal_pos.mpr (by positivity)
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hchoose (n : ℕ) : ∃ k : ℕ,
      eLpNorm (fun x ↦ (a n).approx k x - (a n).toH1Function x) 2 (volumeMeasureOn U) ≤ ε n ∧
      ∀ i : Fin d, eLpNorm (fun x ↦ (fderiv ℝ ((a n).approx k) x) (basisVec i) -
        (a n).toH1Function.grad x i) 2 (volumeMeasureOn U) ≤ ε n := by
    have hv' := (a n).tendsto_approx.eventually (gt_mem_nhds (hε n))
    have hg' := eventually_all.2 fun i : Fin d ↦
      ((a n).tendsto_approx_grad i).eventually (gt_mem_nhds (hε n))
    obtain ⟨k, hk, hk'⟩ := (hv'.and hg').exists
    exact ⟨k, hk.le, fun i ↦ (hk' i).le⟩
  choose k hvalk hgradk using hchoose
  let b (n : ℕ) := H10Function.approxH1 hU (a n) (k n)
  have hlimV : Tendsto (fun n ↦ edist (b n).toScalarL2 v.toScalarL2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0 : ENNReal)))
      (h := fun n ↦ ε n + edist (a n).toH1Function.toScalarL2 v.toScalarL2)
      (by simpa only [zero_add] using hεlim.add hvlim)
      (fun _ ↦ zero_le)
    intro n
    refine (edist_triangle _ (a n).toH1Function.toScalarL2 _).trans (add_le_add ?_ le_rfl)
    rw [realize_edist_value]
    exact hvalk n
  have hlimG (i : Fin d) : Tendsto (fun n ↦ edist ((b n).gradCoordToScalarL2 i)
      (v.gradCoordToScalarL2 i)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0 : ENNReal)))
      (h := fun n ↦ ε n + edist ((a n).toH1Function.gradCoordToScalarL2 i) (v.gradCoordToScalarL2 i))
      (by simpa only [zero_add] using hεlim.add (hcoord i)) (fun _ ↦ zero_le)
    intro n
    refine (edist_triangle _ ((a n).toH1Function.gradCoordToScalarL2 i) _).trans (add_le_add ?_ le_rfl)
    rw [realize_edist_coord]
    exact hgradk n i
  refine ⟨{ toH1Function := v
            approx := fun n ↦ (a n).approx (k n)
            approx_smooth := fun n ↦ (a n).approx_smooth (k n)
            approx_hasCompactSupport := fun n ↦ (a n).approx_hasCompactSupport (k n)
            approx_support_subset := fun n ↦ (a n).approx_support_subset (k n)
            tendsto_approx := ?_
            tendsto_approx_grad := fun i ↦ ?_ }, hv, hg⟩
  · exact hlimV.congr fun n ↦ realize_edist_value (b n) v
  · exact (hlimG i).congr fun n ↦ realize_edist_coord (b n) v i

end AZCondensed.Model
