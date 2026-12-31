module

public import LagrangianIntermittency.Frozen.Defs.windowOf
public import LagrangianIntermittency.Laws.Joint.Law
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import LagrangianIntermittency.Frozen.windowOf_apply
import LagrangianIntermittency.PathLaw.Triple.Start
import Mathlib.Topology.ContinuousMap.Compact

/-!
# From the triple to the quintuple (Theorem 3.18, Step 4, 11:73)

"Continuous mapping and Slutsky's lemma": the continuous map
`(B, Y, f) ↦ (B, Y, f, Bξ·f, (2s|Bξ|²)_s)`, its value on the limit of `(𝔹_Q, 𝕐_Q, X̃)`, and the
bound of the probability that two windows are far apart by the expectation in `e.L.affine`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency.PathLaw

variable {d : ℕ}

/-- The map `(B, Y, f) ↦ (B, Y, f, Bξ·f, (2s|Bξ|²)_s)`. -/
@[expose] noncomputable def lllaw_map (ξ : Vec d) (t₀ : ℝ)
    (q : Mat d × Mat d × C(Set.Icc (0 : ℝ) t₀, Vec d)) :
    Mat d × Mat d × C(Set.Icc (0 : ℝ) t₀, Vec d) × C(Set.Icc (0 : ℝ) t₀, ℝ) ×
      C(Set.Icc (0 : ℝ) t₀, ℝ) :=
  (q.1, q.2.1, q.2.2,
    ⟨fun s ↦ vecDot (matVecMul q.1 ξ) (q.2.2 s), by unfold vecDot; fun_prop⟩,
    ⟨fun s ↦ 2 * (s : ℝ) * vecNormSq (matVecMul q.1 ξ), by fun_prop⟩)

/-- The map is continuous. -/
theorem lllaw_continuous_map (ξ : Vec d) (t₀ : ℝ) : Continuous (lllaw_map ξ t₀) := by
  have hB : ∀ i : Fin d, Continuous fun q : Mat d × Mat d × C(Set.Icc (0 : ℝ) t₀, Vec d) ↦
      matVecMul q.1 ξ i := fun i ↦ continuous_finsetSum _ fun j _ ↦
    (continuous_fst.matrix_elem i j).mul continuous_const
  refine continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_snd.snd.prodMk
    (Continuous.prodMk ?_ ?_)))
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous fun p : (Mat d × Mat d × C(Set.Icc (0 : ℝ) t₀, Vec d)) × Set.Icc (0 : ℝ) t₀ ↦
      ∑ i, matVecMul p.1.1 ξ i * p.1.2.2 p.2 i
    refine continuous_finsetSum _ fun i _ ↦ ((hB i).comp continuous_fst).mul
      ((continuous_apply i).comp ?_)
    exact continuous_eval.comp (continuous_fst.snd.snd.prodMk continuous_snd)
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous fun p : (Mat d × Mat d × C(Set.Icc (0 : ℝ) t₀, Vec d)) × Set.Icc (0 : ℝ) t₀ ↦
      2 * (p.2 : ℝ) * ∑ i, matVecMul p.1.1 ξ i * matVecMul p.1.1 ξ i
    exact (continuous_const.mul (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_finsetSum _ fun i _ ↦
        ((hB i).comp continuous_fst).mul ((hB i).comp continuous_fst))

/-- The value of the map on `(B, Y, W)`: the limit of `e.L.law`. -/
theorem lllaw_map_window (ξ : Vec d) (t₀ : ℝ) (B Y : Mat d) (w : ContinuousPath (Vec d)) :
    lllaw_map ξ t₀ (B, Y, windowOf 0 t₀ 1 fun t ↦ w t) =
      (B, Y, windowOf 0 t₀ 1 fun t ↦ w t,
        windowOf 0 t₀ 1 (fun t ↦ vecDot (matVecMul B ξ) (w t)),
        windowOf 0 t₀ 1 (fun t ↦ 2 * (t : ℝ) * vecNormSq (matVecMul B ξ))) := by
  have ht : Continuous fun s : Set.Icc (0 : ℝ) t₀ ↦ ((s : ℝ) * 1).toNNReal :=
    continuous_real_toNNReal.comp (continuous_subtype_val.mul continuous_const)
  have h0 : Continuous fun s : Set.Icc (0 : ℝ) t₀ ↦ w ((s : ℝ) * 1).toNNReal :=
    (map_continuous w).comp ht
  have h1 : Continuous fun s : Set.Icc (0 : ℝ) t₀ ↦
      vecDot (matVecMul B ξ) (w ((s : ℝ) * 1).toNNReal) := by
    unfold vecDot
    fun_prop
  have h2 : Continuous fun s : Set.Icc (0 : ℝ) t₀ ↦
      2 * (((s : ℝ) * 1).toNNReal : ℝ) * vecNormSq (matVecMul B ξ) :=
    (continuous_const.mul (NNReal.continuous_coe.comp ht)).mul continuous_const
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)))
  · refine ContinuousMap.ext fun s ↦ ?_
    rw [windowOf_apply h1]
    exact congrArg (vecDot (matVecMul B ξ)) (windowOf_apply h0 s)
  · refine ContinuousMap.ext fun s ↦ ?_
    rw [windowOf_apply h2, mul_one, Real.coe_toNNReal _ s.2.1]
    rfl

open scoped Classical in
/-- Two windows which differ by `δ` on the window are more than `ε` apart only if
`sup_s |δ_s| > ε`: the probability is at most the expectation in `e.L.affine`. -/
theorem lllaw_measure_dist_le (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m : ℤ) {t₀ : ℝ}
    {g h : (ℤ → ShellField d) × ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) t₀, ℝ)}
    (hg : AEMeasurable g (Laws.lljoint_law M hd hγ m))
    (hh : AEMeasurable h (Laws.lljoint_law M hd hγ m))
    (δ : (ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ → ℝ)
    (hδ : ∀ᵐ p ∂(Laws.lljoint_law M hd hγ m), ∀ s : Set.Icc (0 : ℝ) t₀,
      g p s - h p s = δ p.1 p.2 s) {ε : ℝ} (hε : 0 ≤ ε) :
    Laws.lljoint_law M hd hγ m {p | ε < dist (g p) (h p)} ≤
      lagExpect M hd hγ m fun ω w ↦
        if ENNReal.ofReal ε < ⨆ s ∈ Set.Icc (0 : ℝ) t₀, ENNReal.ofReal |δ ω w s| then 1 else 0 := by
  set S := {p | ε < dist (g p) (h p)} with hS
  have hSm : NullMeasurableSet S (Laws.lljoint_law M hd hγ m) :=
    nullMeasurableSet_lt aemeasurable_const
      (continuous_dist.measurable.comp_aemeasurable (hg.prodMk hh))
  rw [← lintegral_indicator_one₀ hSm, ← llpath1_lagExpect_eq M hM hc hd hγ m
    (G := fun ω w ↦ S.indicator 1 (ω, w)) (aemeasurable_const.indicator₀ hSm)]
  refine Laws.lljoint_lagExpect_le_of_ae M hM hc hd hγ m (hδ.mono fun p hp ↦ ?_)
  refine Set.indicator_apply_le' (fun hpS ↦ ?_) fun _ ↦ zero_le
  have hbig : ENNReal.ofReal ε <
      ⨆ s ∈ Set.Icc (0 : ℝ) t₀, ENNReal.ofReal |δ p.1 p.2 s| := by
    refine lt_of_not_ge fun hle ↦ not_le.2 hpS ((ContinuousMap.dist_le hε).2 fun s ↦ ?_)
    rw [Real.dist_eq, hp s]
    refine (ENNReal.ofReal_le_ofReal_iff hε).1 (le_trans ?_ hle)
    exact le_iSup₂ (f := fun s _ ↦ ENNReal.ofReal |δ p.1 p.2 s|) (s : ℝ) s.2
  exact (ite_eq_left hbig).ge

end LagrangianIntermittency.PathLaw
