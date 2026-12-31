module

public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.leftBrownian
public import Mathlib.MeasureTheory.Constructions.Pi
import MatrixChaos.Tree.Comb.Paths
import MatrixChaos.Tree.Law.Covariance
import MatrixChaos.Tree.Law.PathProduct
import MatrixChaos.Common.Gaussian.Law
import MatrixChaos.Common.Law.Distribution
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # The joint law of the marked path products -/

public section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped NNReal

namespace MatrixChaos.Tree

universe u

variable {m d : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {σS2 σΩ2 : ℝ} {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  (T : RootedMetricTree m) [Fintype (Sym2 T.V)] {β : ℝ}

private noncomputable def markedDriver (T : RootedMetricTree m)
    (G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (β : ℝ)
    (p : Fin m × ℝ≥0) : (Sym2 T.V → Ω) → Matrix (Fin d) (Fin d) ℝ :=
  pathDriver G (fun E => (T.len E).toNNReal) β 0 (T.path (T.mark p.1)).edges p.2

private theorem markedDriver_crossMoment (hG : IsSlBrownian P G σS2 σΩ2)
    (p q : Fin m × ℝ≥0) (i j k l : Fin d) :
    ∫ ω, markedDriver T G β p ω i j * markedDriver T G β q ω k l
      ∂(Measure.pi fun _ : Sym2 T.V => P) =
      min (T.branchHeight p.1 q.1) (min (p.2 : ℝ) q.2) *
        (β ^ 2 * isoTensor d σS2 σΩ2 i j k l) := by
  obtain ⟨cs, xs, ys, hp, hq, hc, hcx, hcy, hxy, hheight⟩ := exists_branchSplit T p.1 q.1
  let len (E : Sym2 T.V) := (T.len E).toNNReal
  have hc' := pathDriver_covariance (len := len) (β := β) hG hc hcx hcy hxy 0 p.2 q.2 i j k l
  rw [← hp, ← hq] at hc'
  rw [covariance_eq_sub (pathDriver_entry_memLp hG 0 _ _ i j)
    (pathDriver_entry_memLp hG 0 _ _ k l), pathDriver_centred hG, zero_mul,
    sub_zero, tsub_zero, NNReal.coe_min, NNReal.coe_min, hheight] at hc'
  exact hc'

private theorem markedDriver_gaussian (hG : IsSlBrownian P G σS2 σΩ2)
    {I : Type*} [Fintype I] (u : I → Fin m × ℝ≥0) :
    HasGaussianLaw (fun ω i => markedDriver T G β (u i) ω)
      (Measure.pi fun _ : Sym2 T.V => P) := by
  let L : (Finset.univ (α := I) → Fin d → Fin d → ℝ) →L[ℝ] (I → Fin d → Fin d → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj ⟨i, Finset.mem_univ _⟩
  let f (i : I) := ((T.path (T.mark (u i).1)).edges, (u i).2)
  have hg := (pathDriver_gaussian hG (fun E => (T.len E).toNNReal) β).comp_right f
  exact (hg.hasGaussianLaw Finset.univ).map L

variable (T' : RootedMetricTree m) [Fintype (Sym2 T'.V)]

private theorem identDistrib_markedDriver (hG : IsSlBrownian P G σS2 σΩ2)
    (hb : T.branchHeight = T'.branchHeight) {I : Type*} [Fintype I] (u : I → Fin m × ℝ≥0) :
    IdentDistrib (fun ω i => markedDriver T G β (u i) ω)
      (fun ω i => markedDriver T' G β (u i) ω)
      (Measure.pi fun _ : Sym2 T.V => P) (Measure.pi fun _ : Sym2 T'.V => P) := by
  refine Gaussian.identDistrib_pi_of_cov (markedDriver_gaussian T hG u)
    (markedDriver_gaussian T' hG u)
    (fun i a b => pathDriver_centred hG 0 (u i).2 _ a b)
    (fun i a b => pathDriver_centred hG 0 (u i).2 _ a b) ?_
  intro i j a b k l
  rw [markedDriver_crossMoment T hG, markedDriver_crossMoment T' hG, hb]

private theorem identDistrib_markedEulerProd (hG : IsSlBrownian P G σS2 σΩ2)
    (hb : T.branchHeight = T'.branchHeight) (π : Fin m → List ℝ≥0) :
    IdentDistrib (fun ω i => eulerProd (fun t => markedDriver T G β (i, t)) (π i) ω)
      (fun ω i => eulerProd (fun t => markedDriver T' G β (i, t)) (π i) ω)
      (Measure.pi fun _ : Sym2 T.V => P) (Measure.pi fun _ : Sym2 T'.V => P) := by
  let ps (i : Fin m) := ((π i).zip (π i).tail).reverse
  let I := Σ i : Fin m, Fin (ps i).length × Bool
  let u (j : I) := (j.1, if j.2.2 then ((ps j.1).get j.2.1).2 else ((ps j.1).get j.2.1).1)
  let f (z : I → Matrix (Fin d) (Fin d) ℝ) (i : Fin m) :=
    (List.ofFn fun j : Fin (ps i).length => 1 + (z ⟨i, j, true⟩ - z ⟨i, j, false⟩)).prod
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have hf : Measurable f := Measurable.of_eval fun i => by
    let l := List.ofFn fun j : Fin (ps i).length =>
      fun z : I → Matrix (Fin d) (Fin d) ℝ => 1 + (z ⟨i, j, true⟩ - z ⟨i, j, false⟩)
    have hprod := List.measurable_fun_prod l (fun g hg => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg
      exact ((measurable_pi_apply (⟨i, j, true⟩ : I)).sub
        (measurable_pi_apply (⟨i, j, false⟩ : I))).const_add 1)
    simpa only [f, l, List.map_ofFn, Function.comp_def] using hprod
  have he {S : Type u} (B : Fin m × ℝ≥0 → S → Matrix (Fin d) (Fin d) ℝ) (ω : S) (i : Fin m) :
      f (fun j => B (u j) ω) i = eulerProd (fun t => B (i, t)) (π i) ω := by
    simp only [f, u, Bool.false_eq_true, ite_false, ite_true, List.get_eq_getElem]
    unfold eulerProd
    exact congrArg List.prod (List.ofFn_getElem_eq_map (ps i)
      (fun p => (1 : Matrix (Fin d) (Fin d) ℝ) + (B (i, p.2) ω - B (i, p.1) ω)))
  convert (identDistrib_markedDriver (β := β) T T' hG hb u).comp hf using 1
  · funext ω i
    exact (he (markedDriver T G β) ω i).symm
  · funext ω i
    exact (he (markedDriver T' G β) ω i).symm

/-- Left Brownian values on independent edge coordinates give identical marked-product laws on
trees with equal marked heights and branch heights. -/
theorem identDistrib_markedLeftProducts (hG : IsSlBrownian P G σS2 σΩ2)
    (hh : T.height = T'.height) (hb : T.branchHeight = T'.branchHeight) :
    IdentDistrib
      (fun ω i => T.edgeProduct (fun E => leftBrownian hG β (T.len E).toNNReal (ω E)) (T.mark i))
      (fun ω i => T'.edgeProduct (fun E => leftBrownian hG β (T'.len E).toNNReal (ω E)) (T'.mark i))
      (Measure.pi fun _ : Sym2 T.V => P) (Measure.pi fun _ : Sym2 T'.V => P) := by
  let π (i : Fin m) (n : ℕ) := pathDyadic (T.height i).toNNReal n
  have hlim (S : RootedMetricTree m) [Fintype (Sym2 S.V)] (hs : S.height = T.height) (i : Fin m) :
      TendstoInL2 (Measure.pi fun _ : Sym2 S.V => P)
        (fun n => eulerProd (fun t => markedDriver S G β (i, t)) (π i n)) atTop
        (fun ω => S.edgeProduct (fun E => leftBrownian hG β (S.len E).toNNReal (ω E)) (S.mark i)) := by
    have hlen : pathLength (fun E => (S.len E).toNNReal) (S.path (S.mark i)).edges =
        (T.height i).toNNReal := by
      rw [← hs, ← pathLength_height S i, Real.toNNReal_coe]
    simpa only [markedDriver, π, RootedMetricTree.edgeProduct, ← hlen] using
      (tendstoInL2_pathProduct (len := fun E => (S.len E).toNNReal) (β := β) hG
        (S.path_isPath (S.mark i)).edges_nodup)
  exact TendstoInL2.identDistrib_pi (hlim T rfl) (hlim T' hh.symm)
    (fun n => identDistrib_markedEulerProd T T' hG hb (fun i => π i n))

end MatrixChaos.Tree
