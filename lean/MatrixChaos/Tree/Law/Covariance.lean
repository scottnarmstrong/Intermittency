module

public import MatrixChaos.Tree.Law.Driver
import MatrixChaos.Brownian.Api.Basic
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Tactic.Ring

/-! # Covariance of two drivers on the same tree

Only identical edges contribute to the cross moment. Their clocks run along the common
initial segment, so the sum of their common elapsed times is the minimum of the two sampling
times and the branch height.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos.Tree

variable {E Ω : Type*} [Fintype E] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {d : ℕ} {σS2 σΩ2 : ℝ} {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {len : E → ℝ≥0} {β : ℝ}

/-- Sampling one coordinate of the product space preserves the law of the random variable. -/
theorem identDistrib_edgeEval {A : Type*} [MeasurableSpace A] {f : Ω → A}
    (hf : AEMeasurable f P) (e : E) :
    IdentDistrib (fun ω : E → Ω => f (ω e)) f (Measure.pi fun _ : E => P) P := by
  let h := measurePreserving_eval (fun _ : E => P) e
  have he : IdentDistrib (fun ω : E → Ω => ω e) id (Measure.pi fun _ : E => P) P :=
    ⟨h.measurable.aemeasurable, aemeasurable_id, h.map_eq.trans Measure.map_id.symm⟩
  exact he.comp_of_aemeasurable (by rwa [h.map_eq])

private def value (G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (β : ℝ)
    (e : E) (t : ℝ≥0) (i j : Fin d) (ω : E → Ω) : ℝ := β * G t (ω e) i j

private theorem value_memLp (hG : IsSlBrownian P G σS2 σΩ2) (e : E)
    (t : ℝ≥0) (i j : Fin d) : MemLp (value G β e t i j) 2 (Measure.pi fun _ : E => P) :=
  ((((hG.cov t).1 i j).1).comp_measurePreserving (measurePreserving_eval _ e)).const_mul β

private theorem value_centred (hG : IsSlBrownian P G σS2 σΩ2) (e : E)
    (t : ℝ≥0) (i j : Fin d) : ∫ ω, value G β e t i j ω ∂(Measure.pi fun _ : E => P) = 0 := by
  have h := (identDistrib_edgeEval ((hG.cov t).1 i j).1.aemeasurable e).integral_eq
  change (∫ ω, β * G t (ω e) i j ∂(Measure.pi fun _ : E => P)) = 0
  rw [integral_const_mul, h, ((hG.cov t).1 i j).2, mul_zero]

private theorem value_cov_same (hG : IsSlBrownian P G σS2 σΩ2) (e : E)
    (s t : ℝ≥0) (i j k l : Fin d) :
    cov[value G β e s i j, value G β e t k l; (Measure.pi fun _ : E => P)] =
      (min s t : ℝ≥0) * (β ^ 2 * isoTensor d σS2 σΩ2 i j k l) := by
  rw [covariance_eq_sub (value_memLp hG e s i j) (value_memLp hG e t k l),
    value_centred hG, zero_mul, sub_zero]
  have hAE := (((hG.cov s).1 i j).1.integrable_mul ((hG.cov t).1 k l).1).aemeasurable
  have h : (∫ ω, G s (ω e) i j * G t (ω e) k l ∂(Measure.pi fun _ : E => P)) =
      ∫ ω, G s ω i j * G t ω k l ∂P := (identDistrib_edgeEval hAE e).integral_eq
  change (∫ ω, (β * G s (ω e) i j) * (β * G t (ω e) k l) ∂(Measure.pi fun _ : E => P)) = _
  calc
    _ = β ^ 2 * ∫ ω, G s (ω e) i j * G t (ω e) k l ∂(Measure.pi fun _ : E => P) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun _ => by ring)
    _ = _ := by
      rw [h, hG.integral_mul_apply s t i j k l]
      ring

private theorem value_cov_ne (hG : IsSlBrownian P G σS2 σΩ2) {e f : E} (h : e ≠ f)
    (s t : ℝ≥0) (i j k l : Fin d) : cov[value G β e s i j, value G β f t k l; (Measure.pi fun _ : E => P)] = 0 := by
  have hind := (iIndepFun_pi (X := fun _ : E => id)
    (μ := fun _ : E => P) (fun _ => aemeasurable_id)).indepFun h
  have hm (r : ℝ≥0) (a b : Fin d) : Measurable (fun ω => β * G r ω a b) :=
    ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp (hG.measurable r))).const_mul β
  exact (hind.comp (hm s i j) (hm t k l)).covariance_eq_zero
    (value_memLp hG e s i j) (value_memLp hG f t k l)

theorem pathDriver_entry_memLp (hG : IsSlBrownian P G σS2 σΩ2) (a s : ℝ≥0)
    (xs : List E) (i j : Fin d) :
    MemLp (fun ω => pathDriver G len β a xs s ω i j) 2 (Measure.pi fun _ : E => P) := by
  induction xs generalizing a with
  | nil => simpa only [pathDriver_nil, Matrix.zero_apply] using (memLp_const (0 : ℝ))
  | cons e xs ih =>
    simp only [pathDriver_cons, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (value_memLp hG e _ i j).add (ih _)

theorem pathDriver_centred (hG : IsSlBrownian P G σS2 σΩ2) (a s : ℝ≥0)
    (xs : List E) (i j : Fin d) :
    ∫ ω, pathDriver G len β a xs s ω i j ∂(Measure.pi fun _ : E => P) = 0 := by
  induction xs generalizing a with
  | nil => simp only [pathDriver_nil, Matrix.zero_apply, integral_zero]
  | cons e xs ih =>
    simp only [pathDriver_cons, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    change (∫ ω, value G β e (edgeClock len (e, a) s) i j ω +
      pathDriver G len β (a + len e) xs s ω i j ∂(Measure.pi fun _ : E => P)) = 0
    rw [integral_add ((value_memLp hG e _ i j).integrable (by simp))
      ((pathDriver_entry_memLp hG _ _ xs i j).integrable (by simp)),
      value_centred hG, ih, add_zero]

private theorem value_cov_path (hG : IsSlBrownian P G σS2 σΩ2)
    {e : E} {ys : List E} (he : e ∉ ys) (b s t : ℝ≥0) (i j k l : Fin d) :
    cov[value G β e s i j, fun ω => pathDriver G len β b ys t ω k l; (Measure.pi fun _ : E => P)] = 0 := by
  induction ys generalizing b with
  | nil =>
    simp only [pathDriver_nil, Matrix.zero_apply]
    change cov[value G β e s i j, 0; (Measure.pi fun _ : E => P)] = 0
    exact covariance_zero_right
  | cons f ys ih =>
    have hef : e ≠ f := fun h => he (List.mem_cons.mpr (.inl h))
    have hes : e ∉ ys := fun h => he (List.mem_cons.mpr (.inr h))
    simp only [pathDriver_cons, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    change cov[value G β e s i j, value G β f (edgeClock len (f, b) t) k l +
      (fun ω => pathDriver G len β (b + len f) ys t ω k l); (Measure.pi fun _ : E => P)] = 0
    rw [covariance_add_right (value_memLp hG e s i j) (value_memLp hG f _ k l)
      (pathDriver_entry_memLp hG _ _ ys k l), value_cov_ne hG hef, ih hes, zero_add]

private theorem path_cov_disjoint (hG : IsSlBrownian P G σS2 σΩ2) {xs ys : List E}
    (hxy : xs.Disjoint ys) (a b s t : ℝ≥0) (i j k l : Fin d) :
    cov[(fun ω => pathDriver G len β a xs s ω i j),
      (fun ω => pathDriver G len β b ys t ω k l); (Measure.pi fun _ : E => P)] = 0 := by
  induction xs generalizing a with
  | nil =>
    simp only [pathDriver_nil, Matrix.zero_apply]
    change cov[0, (fun ω => pathDriver G len β b ys t ω k l); (Measure.pi fun _ : E => P)] = 0
    exact covariance_zero_left
  | cons e xs ih =>
    have he : e ∉ ys := fun h => hxy (List.mem_cons_self ..) h
    have hh : xs.Disjoint ys := fun _ hx hy => hxy (List.mem_cons_of_mem _ hx) hy
    simp only [pathDriver_cons, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    change cov[value G β e (edgeClock len (e, a) s) i j +
      (fun ω => pathDriver G len β (a + len e) xs s ω i j),
      (fun ω => pathDriver G len β b ys t ω k l); (Measure.pi fun _ : E => P)] = 0
    rw [covariance_add_left (value_memLp hG e _ i j) (pathDriver_entry_memLp hG _ _ xs i j)
      (pathDriver_entry_memLp hG _ _ ys k l), value_cov_path hG he, ih hh, zero_add]

/-- Covariance along paths with a common prefix and disjoint remaining edges. -/
theorem pathDriver_covariance (hG : IsSlBrownian P G σS2 σΩ2) {cs xs ys : List E}
    (hc : cs.Nodup) (hcx : cs.Disjoint xs) (hcy : cs.Disjoint ys) (hxy : xs.Disjoint ys)
    (a s t : ℝ≥0) (i j k l : Fin d) :
    cov[(fun ω => pathDriver G len β a (cs ++ xs) s ω i j),
      (fun ω => pathDriver G len β a (cs ++ ys) t ω k l); (Measure.pi fun _ : E => P)] =
      (min (pathLength len cs) (min s t - a) : ℝ≥0) *
        (β ^ 2 * isoTensor d σS2 σΩ2 i j k l) := by
  rw [← sum_edgeClock]
  induction cs generalizing a with
  | nil => simpa only [List.nil_append, timedEdges, List.map_nil, List.sum_nil, NNReal.coe_zero,
      zero_mul] using (path_cov_disjoint hG hxy a a s t i j k l)
  | cons e cs ih =>
    have hc' := List.nodup_cons.mp hc
    have hl : e ∉ cs ++ xs := fun h =>
      (List.mem_append.mp h).elim hc'.1 (hcx (List.mem_cons_self ..))
    have hr : e ∉ cs ++ ys := fun h =>
      (List.mem_append.mp h).elim hc'.1 (hcy (List.mem_cons_self ..))
    have hcx' : cs.Disjoint xs := fun _ hx hy => hcx (List.mem_cons_of_mem _ hx) hy
    have hcy' : cs.Disjoint ys := fun _ hx hy => hcy (List.mem_cons_of_mem _ hx) hy
    let V := value G β e (edgeClock len (e, a) s) i j
    let W := value G β e (edgeClock len (e, a) t) k l
    let X (ω : E → Ω) := pathDriver G len β (a + len e) (cs ++ xs) s ω i j
    let Y (ω : E → Ω) := pathDriver G len β (a + len e) (cs ++ ys) t ω k l
    change cov[V + X, W + Y; (Measure.pi fun _ : E => P)] = _
    have hV : MemLp V 2 (Measure.pi fun _ : E => P) := value_memLp hG e _ i j
    have hW : MemLp W 2 (Measure.pi fun _ : E => P) := value_memLp hG e _ k l
    have hX : MemLp X 2 (Measure.pi fun _ : E => P) := pathDriver_entry_memLp hG _ _ _ i j
    have hY : MemLp Y 2 (Measure.pi fun _ : E => P) := pathDriver_entry_memLp hG _ _ _ k l
    have hc₁ : cov[V, Y; (Measure.pi fun _ : E => P)] = 0 := value_cov_path hG hr _ _ _ _ _ _ _
    have hc₂ : cov[X, W; (Measure.pi fun _ : E => P)] = 0 := (covariance_comm X W).trans
      (value_cov_path hG hl _ _ _ _ _ _ _)
    rw [covariance_add_left hV hX (hW.add hY), covariance_add_right hV hW hY,
      covariance_add_right hX hW hY, hc₁, hc₂, add_zero, zero_add]
    change cov[value G β e (edgeClock len (e, a) s) i j,
      value G β e (edgeClock len (e, a) t) k l; (Measure.pi fun _ : E => P)] +
      cov[(fun ω => pathDriver G len β (a + len e) (cs ++ xs) s ω i j),
        (fun ω => pathDriver G len β (a + len e) (cs ++ ys) t ω k l); (Measure.pi fun _ : E => P)] = _
    rw [value_cov_same hG, edgeClock_min, ih hc'.2 hcx' hcy']
    simp only [timedEdges, List.map_cons, List.sum_cons, NNReal.coe_add, add_mul]

end MatrixChaos.Tree
