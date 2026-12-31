module

public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
import Mathlib.Probability.IdentDistribIndep

/-! # Transfer of ordered tree products between independent edge families -/

public section

open MeasureTheory ProbabilityTheory

namespace MatrixChaos.Tree

variable {d m : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} (T : RootedMetricTree m)
  {Ξ : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Ξ' : Sym2 T.V → Ω' → Matrix (Fin d) (Fin d) ℝ}

/-- The law of all vertex products is determined by the marginal laws of the independent edges. -/
theorem identDistrib_edgeProduct [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hΞ : iIndepFun (fun E : T.G.edgeSet => Ξ E) P)
    (hΞ' : iIndepFun (fun E : T.G.edgeSet => Ξ' E) P')
    (hlaw : ∀ E : T.G.edgeSet, IdentDistrib (Ξ E) (Ξ' E) P P') :
    IdentDistrib (fun ω v => T.edgeProduct (fun E => Ξ E ω) v)
      (fun ω v => T.edgeProduct (fun E => Ξ' E ω) v) P P' := by
  classical
  let : Finite T.V := T.finite
  let f (z : T.G.edgeSet → Matrix (Fin d) (Fin d) ℝ) (v : T.V) :=
    ((T.path v).edges.reverse.attach.map fun E =>
      z ⟨E.val, (T.path v).edges_subset_edgeSet (List.mem_reverse.mp E.2)⟩).prod
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hf : Measurable f := Measurable.of_eval fun v => by
    let l := (T.path v).edges.reverse.attach.map fun E =>
      fun z : T.G.edgeSet → Matrix (Fin d) (Fin d) ℝ =>
        z ⟨E.val, (T.path v).edges_subset_edgeSet (List.mem_reverse.mp E.2)⟩
    have hprod := List.measurable_fun_prod l (fun g hg => by
      obtain ⟨E, _, rfl⟩ := List.mem_map.mp hg
      exact measurable_pi_apply _)
    simpa only [f, l, List.map_map, Function.comp_def] using hprod
  have h := (IdentDistrib.pi hlaw hΞ hΞ').comp hf
  have hex (A : Sym2 T.V → Matrix (Fin d) (Fin d) ℝ) (v : T.V) :
      f (fun E => A E) v = T.edgeProduct A v := by
    unfold f RootedMetricTree.edgeProduct
    congr 1
    exact List.attach_map_val
  convert h using 1
  · funext ω v
    exact (hex (fun E => Ξ E ω) v).symm
  · funext ω v
    exact (hex (fun E => Ξ' E ω) v).symm

end MatrixChaos.Tree
