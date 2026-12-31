module

public import LagrangianIntermittency.Paths.Rotation.Law.Marginal
public import SpontaneousStochasticity.Viscous.Tests.Restart

/-!
# Finite-dimensional distributions of the rotated diffusion (*Lagrangian intermittency*, Lemma 7.2, 07:13–21)

Two strong Markov path families `L'`, `L` whose one-time marginals are related by
`(L' y).map (eval t) = (L (R y)).map (Rᵗ ∘ eval t)` have the same finite-dimensional
distributions up to the rotation `Rᵗ`: by induction on the number of gaps of the product of
observations, peeling the first gap, restarting at the deterministic first time (SS's
`integral_viscous_restart_before_exit` at `U = univ`), applying the marginal identity and the
induction hypothesis at `Rᵗ z`, and restarting back.

Adapted from the SpontaneousStochasticity library: `Viscous/Tests/Gaps.lean`
(`pathTestTime_cons_zero`, `pathTestTime_cons_succ`).
-/

public section

open MeasureTheory Homogenization MarkovProcess MarkovProcess.Semigroup ProbabilityTheory
  SpontaneousStochasticity SpontaneousStochasticity.Viscous Pathtest Set AnomalousScaling
open scoped BoundedContinuousFunction NNReal ENNReal

namespace LagrangianIntermittency.Paths

variable {d k : ℕ}

/-- The first observation time of `(t, s)` is `t`. -/
theorem lirotB2_pathTestTime_cons_zero (t : ℝ) (s : Fin k → ℝ) :
    pathTestTime (Fin.cons t s : Fin (k + 1) → ℝ) 0 = t.toNNReal := by
  rw [pathTestTime, Finset.sum_filter, Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero]

/-- The later observation times of `(t, s)` are `t` plus those of `s`. -/
theorem lirotB2_pathTestTime_cons_succ {t : ℝ} (ht : 0 ≤ t) {s : Fin k → ℝ} (hs : s ∈ Ici 0)
    (i : Fin k) :
    pathTestTime (Fin.cons t s : Fin (k + 1) → ℝ) i.succ = t.toNNReal + pathTestTime s i := by
  unfold pathTestTime
  rw [Finset.sum_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.zero_le, ite_true, Fin.succ_le_succ_iff]
  rw [← Finset.sum_filter, Real.toNNReal_add ht (Finset.sum_nonneg fun j _ ↦ hs j)]

/-- The product of observations splits at the first gap. -/
theorem lirotB2_pathTestProduct_cons (f : Fin (k + 1) → Vec d →ᵇ ℝ) {t : ℝ} (ht : 0 ≤ t)
    {s : Fin k → ℝ} (hs : s ∈ Ici 0) (w : ContinuousPath (Vec d)) :
    pathTestProduct f w (Fin.cons t s : Fin (k + 1) → ℝ) =
      f 0 (w t.toNNReal) *
        pathTestProduct (fun i => f i.succ) (ContinuousPath.shift t.toNNReal w) s := by
  simp only [pathTestProduct, Fin.prod_univ_succ, ContinuousPath.coordinateProcess,
    lirotB2_pathTestTime_cons_zero, lirotB2_pathTestTime_cons_succ ht hs,
    ContinuousPath.shift_apply]

/-- A kernel integral of a measurable path functional is measurable in the starting point. -/
theorem lirotB2_measurable_integral {L : Vec d → PathLaw d} (hL : Measurable L)
    {F : ContinuousPath (Vec d) → ℝ} (hF : Measurable F) :
    Measurable (fun x => ∫ v, F v ∂(L x).toMeasure) := by
  let κ : Kernel (Vec d) (ContinuousPath (Vec d)) :=
    ⟨fun y ↦ (L y).toMeasure, measurable_subtype_coe.comp hL⟩
  let : IsMarkovKernel κ := ⟨fun y ↦ (L y).prop⟩
  exact (hF.stronglyMeasurable.integral_kernel (κ := κ)).measurable

/-- The restart at a deterministic time, with the whole space as the open set. -/
theorem lirotB2_restart {L : Vec d → PathLaw d} {K : SubMarkovKernelSemigroup (Vec d)}
    (hM : IsStrongMarkovPathFamily L K) (x : Vec d) (t : NNReal)
    {F : ContinuousPath (Vec d) → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ w, ‖F w‖ ≤ C)
    (g : Vec d →ᵇ ℝ) :
    ∫ w, g (w t) * F (ContinuousPath.shift t w) ∂(L x).toMeasure =
      ∫ w, g (w t) * (∫ v, F v ∂(L (w t)).toMeasure) ∂(L x).toMeasure := by
  have hexit (w : ContinuousPath (Vec d)) : (t : ℝ≥0∞) < ContinuousPath.exitTime univ w := by
    rw [(ContinuousPath.exitTime_eq_top_iff _ _).mpr fun _ => mem_univ _]
    exact ENNReal.coe_lt_top
  simpa only [hexit, ite_true] using integral_viscous_restart_before_exit hM isOpen_univ x t hF hC
    g.continuous.measurable (fun y => g.norm_coe_le_norm y)

/-- **Finite-dimensional distributions.**  If the one-time marginals of `L' y` and `L (R y)` agree
up to `Rᵗ`, then so do the expectations of every product of observations at every nonnegative
vector of time gaps. -/
theorem lirotB2_fdd {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {L L' : Vec d → PathLaw d} {K K' : SubMarkovKernelSemigroup (Vec d)}
    (hM : IsStrongMarkovPathFamily L K) (hM' : IsStrongMarkovPathFamily L' K')
    (hmarg : ∀ (y : Vec d) (t : NNReal), (L' y).toMeasure.map (ContinuousPath.eval t) =
      (L (matVecMul R y)).toMeasure.map (fun w => matVecMul (matTranspose R) (w t))) :
    ∀ (k : ℕ) (f : Fin k → Vec d →ᵇ ℝ) (s : Fin k → ℝ), s ∈ Ici 0 → ∀ y : Vec d,
      ∫ w, pathTestProduct f w s ∂(L' y).toMeasure =
        ∫ w, pathTestProduct (rotData R f) w s ∂(L (matVecMul R y)).toMeasure := by
  intro k
  induction k with
  | zero => intro f s _ y; simp [pathTestProduct]
  | succ k ih =>
    intro f s hs y
    obtain ⟨t, s', rfl⟩ : ∃ t s', s = (Fin.cons t s' : Fin (k + 1) → ℝ) :=
      ⟨s 0, Fin.tail s, (Fin.cons_self_tail s).symm⟩
    have ht : 0 ≤ t := by simpa using hs 0
    have hs' : s' ∈ Ici 0 := fun i => by simpa using hs i.succ
    have hmeas (g : Fin k → Vec d →ᵇ ℝ) : Measurable (fun w => pathTestProduct g w s') :=
      ((continuous_pathTestProduct g).comp (continuous_id.prodMk continuous_const)).measurable
    have hnorm (g : Fin k → Vec d →ᵇ ℝ) (w : ContinuousPath (Vec d)) :
        ‖pathTestProduct g w s'‖ ≤ ∏ i, ‖g i‖ := norm_pathTestProduct_le g w s'
    let ψ : Vec d → ℝ := fun u =>
      ∫ v, pathTestProduct (rotData R (fun i => f i.succ)) v s' ∂(L u).toMeasure
    have hψ : Measurable ψ := lirotB2_measurable_integral hM.1 (hmeas _)
    have hcR : Continuous (matVecMul R : Vec d → Vec d) :=
      (Matrix.mulVecLin R).continuous_of_finiteDimensional
    calc ∫ w, pathTestProduct f w (Fin.cons t s' : Fin (k + 1) → ℝ) ∂(L' y).toMeasure
        = ∫ w, f 0 (w t.toNNReal) * pathTestProduct (fun i => f i.succ)
            (ContinuousPath.shift t.toNNReal w) s' ∂(L' y).toMeasure := by
          simp only [lirotB2_pathTestProduct_cons f ht hs']
      _ = ∫ w, f 0 (w t.toNNReal) * (∫ v, pathTestProduct (fun i => f i.succ) v s'
            ∂(L' (w t.toNNReal)).toMeasure) ∂(L' y).toMeasure :=
          lirotB2_restart hM' y t.toNNReal (hmeas _) (hnorm _) (f 0)
      _ = ∫ w, (fun z => f 0 z * ψ (matVecMul R z)) (w t.toNNReal) ∂(L' y).toMeasure := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
          simp only [ψ]
          rw [ih (fun i => f i.succ) s' hs' (w t.toNNReal)]
      _ = ∫ w, (fun z => f 0 z * ψ (matVecMul R z))
            (matVecMul (matTranspose R) (w t.toNNReal)) ∂(L (matVecMul R y)).toMeasure :=
          lirotB2_integral_eval (hmarg y t.toNNReal)
            ((f 0).continuous.measurable.mul (hψ.comp hcR.measurable))
      _ = ∫ w, rotData R f 0 (w t.toNNReal) * (∫ v, pathTestProduct
            (rotData R (fun i => f i.succ)) v s' ∂(L (w t.toNNReal)).toMeasure)
            ∂(L (matVecMul R y)).toMeasure := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
          simp only [ψ, matVecMul_matVecMul_transpose hR]
          rfl
      _ = ∫ w, rotData R f 0 (w t.toNNReal) * pathTestProduct (rotData R (fun i => f i.succ))
            (ContinuousPath.shift t.toNNReal w) s' ∂(L (matVecMul R y)).toMeasure :=
          (lirotB2_restart hM _ t.toNNReal (hmeas _) (hnorm _) (rotData R f 0)).symm
      _ = _ := by
          simp only [lirotB2_pathTestProduct_cons (rotData R f) ht hs']
          rfl

end LagrangianIntermittency.Paths
