module

public import MatrixChaos.Tree.Law.PathEuler
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.chat
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Tree.Law.PathProduct
import MatrixChaos.Common.Euler.L2.Limit
import MatrixChaos.Tree.Law.Covariance
import MatrixChaos.Tree.Limit.Density
import MatrixChaos.Common.Law.Convergence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # The reference tree driver at a common horizon -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal

namespace MatrixChaos.Tree

variable {E Ω : Type*} [Fintype E] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {d : ℕ} {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {len : E → ℝ≥0} {es : List E}

omit [Fintype E] [MeasurableSpace Ω] [IsProbabilityMeasure P] in
private theorem pathDriver_eq_of_end_le {a t u : ℝ≥0} (ht : a + pathLength len es ≤ t)
    (hu : a + pathLength len es ≤ u) (ω : E → Ω) :
    pathDriver G len 1 a es t ω = pathDriver G len 1 a es u ω := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih =>
    rw [pathLength_cons, ← add_assoc] at ht hu
    have hl : a + len e ≤ a + len e + pathLength len es := by simp
    rw [pathDriver_cons, pathDriver_cons, ih ht hu, edgeClock, edgeClock]
    have ht' : len e ≤ t - a := le_tsub_of_add_le_left (hl.trans ht)
    have hu' : len e ≤ u - a := le_tsub_of_add_le_left (hl.trans hu)
    rw [min_eq_left ht', min_eq_left hu']

omit [Fintype E] [MeasurableSpace Ω] [IsProbabilityMeasure P] in
private theorem pathDriver_clip (t : ℝ≥0) :
    pathDriver G len 1 0 es t =
      pathDriver G len 1 0 es (min t (pathLength len es)) := by
  rcases le_total t (pathLength len es) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    funext ω
    exact pathDriver_eq_of_end_le (by simpa only [zero_add] using h) (by simp) ω

/-- A path driver keeps its last value beyond the end of the path. Its covariance density
on a common time interval is the edge covariance until the path ends. -/
theorem pathDriver_isEulerDriver_stopped (hG : IsSlBrownian P G (1 / 2) (1 / 2)) (he : es.Nodup) (Λ : ℝ≥0) :
    IsEulerDriver (Measure.pi fun _ : E => P) Λ (⨆ i, ⨆ j, ⨆ k, ⨆ l, |chat d i j k l|)
      (pathDriver G len 1 0 es)
      (fun r i j k l => if r < (pathLength len es : ℝ) then chat d i j k l else 0) := by
  let s := pathLength len es
  let B := pathDriver G len 1 0 es
  let Q := Measure.pi fun _ : E => P
  have hbase := pathDriver_isEulerDriver (β := 1) (len := len) hG he
  have hb : IsEulerDriver Q s (⨆ i, ⨆ j, ⨆ k, ⨆ l, |chat d i j k l|) B
      (fun _ => chat d) := by
    simpa only [s, B, Q, chat, one_pow, one_mul] using hbase
  let u (t : Set.Iic Λ) : Set.Iic s := ⟨min t.1 s, min_le_right _ _⟩
  have hu : Monotone u := fun _ _ hab => min_le_min_right _ hab
  refine ⟨hb.measurable, fun ω => (pathDriver_continuous hG len 1 0 es ω).continuousOn,
    hb.zero, ?_, ?_, fun t _ => pathDriver_centred hG 0 t es, ?_, ?_, ?_⟩
  · have hg : IsGaussianProcess (E := Fin d → Fin d → ℝ) (fun τ : Set.Iic s => B τ) Q :=
      hb.gaussian
    have hEq : (fun t : Set.Iic Λ => B t) = (fun t : Set.Iic Λ => B (u t)) :=
      funext fun _ => pathDriver_clip _
    rw [hEq]
    exact hg.comp_right u
  · change HasIndepIncrements (fun t : Set.Iic Λ => B t) Q
    have hEq : (fun t : Set.Iic Λ => B t) = (fun t : Set.Iic Λ => B (u t)) :=
      funext fun _ => pathDriver_clip _
    rw [hEq]
    exact fun n t ht => hb.indepIncrements n (u ∘ t) (hu.comp ht)
  · intro i j k l
    exact measurable_const.indicator measurableSet_Iio
  · intro r hr i j k l
    by_cases h : r < (s : ℝ)
    · rw [ite_eq_left h]
      exact hb.sig_bound r ⟨hr.1, h.le⟩ i j k l
    · rw [ite_eq_right h, abs_zero]
      exact (abs_nonneg (chat d i j k l)).trans (hb.sig_bound 0 ⟨by simp, by positivity⟩ i j k l)
  · intro t _ i j k l
    rw [pathDriver_clip (es := es) (len := len) t]
    rw [hb.cov (min t s) (min_le_right _ _) i j k l, intervalIntegral.integral_const,
      integral_covDensity_step t.coe_nonneg s.coe_nonneg, NNReal.coe_min, sub_zero, smul_eq_mul]

/-- The dyadic path grids include the zero interval and have vanishing mesh. -/
theorem pathDyadic_partitions (t : ℝ≥0) :
    (∀ n, IsPartition t (pathDyadic t n)) ∧
    Tendsto (fun n => (mesh (pathDyadic t n) : ℝ)) atTop (𝓝 0) := by
  by_cases h : t = 0
  · subst t
    simp only [pathDyadic, ite_true, mesh_singleton, NNReal.coe_zero]
    exact ⟨fun _ => ⟨rfl, rfl, List.pairwise_singleton _ _⟩, tendsto_const_nhds⟩
  · simp only [pathDyadic, ite_eq_right h]
    exact ⟨fun n => isPartition_uniformPartition (pos_of_ne_zero h) (N := 2 ^ n) (by positivity),
      EulerL2.tendsto_mesh_uniformPartition
        (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)) t⟩

/-- The path product is the Euler limit on any interval ending after the path is fully traversed. -/
theorem tendstoInL2_pathProduct_at (hG : IsSlBrownian P G (1 / 2) (1 / 2)) (he : es.Nodup)
    {Λ : ℝ≥0} (hs : pathLength len es ≤ Λ) {πs : ℕ → List ℝ≥0}
    (hπ : ∀ n, IsPartition Λ (πs n))
    (hm : Tendsto (fun n => (mesh (πs n) : ℝ)) atTop (𝓝 0)) :
    TendstoInL2 (Measure.pi fun _ : E => P)
      (fun n => eulerProd (pathDriver G len 1 0 es) (πs n)) atTop
      (fun ω => (es.reverse.map fun e => leftBrownian hG 1 (len e) (ω e)).prod) := by
  let s := pathLength len es
  let B := pathDriver G len 1 0 es
  let Q := Measure.pi fun _ : E => P
  let F (ω : E → Ω) := (es.reverse.map fun e => leftBrownian hG 1 (len e) (ω e)).prod
  have hp (t : ℝ≥0) := (pathDyadic_partitions t).1
  have ht (t : ℝ≥0) := (pathDyadic_partitions t).2
  let ρ (n : ℕ) := pathDyadic s n ++ (pathDyadic (Λ - s) n).tail.map (s + ·)
  have hρ (n : ℕ) : IsPartition Λ (ρ n) := by
    simpa only [ρ, add_tsub_cancel_of_le (show s ≤ Λ from hs)] using (hp s n).append (hp (Λ - s) n)
  have hρm : Tendsto (fun n => (mesh (ρ n) : ℝ)) atTop (𝓝 0) := by
    simpa only [ρ, (hp s _).mesh_append (hp (Λ - s) _), NNReal.coe_max, max_self] using
      (ht s).max (ht (Λ - s))
  obtain ⟨L, _, hL⟩ := (pathDriver_isEulerDriver_stopped (len := len) hG he Λ).exists_limit
  have hprod (n : ℕ) (ω : E → Ω) : eulerProd B (ρ n) ω = eulerProd B (pathDyadic s n) ω := by
    rw [eulerProd_append B (hp s n).2.1 (hp (Λ - s) n).1]
    have hz (t : ℝ≥0) : B (s + t) ω - B s ω = 0 := by
      rw [show B (s + t) ω = B s ω from
        pathDriver_eq_of_end_le (by simpa only [zero_add] using le_self_add (a := s) (b := t))
          (by simp [s]) ω, sub_self]
    simp only [eulerProd, hz, sub_zero, add_zero, List.prod_map_one, one_mul]
  have hLF : L =ᵐ[Q] F := by
    have h₁ := hL atTop ρ (.of_forall hρ) hρm
    change TendstoInL2 Q (fun n => eulerProd B (ρ n)) atTop L at h₁
    rw [show (fun n => eulerProd B (ρ n)) = (fun n => eulerProd B (pathDyadic s n)) from
      funext fun n => funext (hprod n)] at h₁
    exact h₁.ae_eq (tendstoInL2_pathProduct (β := 1) hG he)
  have h₂ := hL atTop πs (.of_forall hπ) hm
  refine ⟨fun i j => (h₂.1 i j).ae_eq (hLF.mono fun _ h => congrArg (fun M => M i j) h),
    fun i j => (h₂.2 i j).congr fun n => eLpNorm_congr_ae ?_⟩
  filter_upwards [hLF] with ω hω
  rw [hω]

variable {m : ℕ} (T : RootedMetricTree m) [Fintype (Sym2 T.V)]

/-- The covariance between paths at two times is determined by the clock of their common prefix. -/
theorem integral_pathDriver_mul_pathDriver (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (i j : Fin m) (s t : ℝ≥0) (a b c e : Fin d) :
    (∫ ω, pathDriver G (fun E => (T.len E).toNNReal) 1 0 (T.path (T.mark i)).edges s ω a b *
      pathDriver G (fun E => (T.len E).toNNReal) 1 0 (T.path (T.mark j)).edges t ω c e
      ∂(Measure.pi fun _ : Sym2 T.V => P)) =
        min (min (s : ℝ) t) (T.branchHeight i j) * chat d a b c e := by
  obtain ⟨cs, xs, ys, hp, hq, hc, hcx, hcy, hxy, hheight⟩ := exists_branchSplit T i j
  let len (E : Sym2 T.V) := (T.len E).toNNReal
  have h := pathDriver_covariance (len := len) (β := 1) hG hc hcx hcy hxy 0 s t a b c e
  rw [← hp, ← hq] at h
  rw [covariance_eq_sub (pathDriver_entry_memLp hG 0 _ _ a b)
    (pathDriver_entry_memLp hG 0 _ _ c e), pathDriver_centred hG, zero_mul,
    sub_zero, tsub_zero, NNReal.coe_min, NNReal.coe_min, hheight, one_pow, one_mul,
    min_comm (T.branchHeight i j)] at h
  exact h

/-- Collecting the reference path drivers into one finite family preserves Gaussianity. -/
theorem isGaussianProcess_markedPathDrivers (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (Λ : ℝ≥0) :
    IsGaussianProcess (E := Fin m → Fin d → Fin d → ℝ)
      (fun (t : Set.Iic Λ) ω i =>
        pathDriver G (fun E => (T.len E).toNNReal) 1 0 (T.path (T.mark i)).edges t ω)
      (Measure.pi fun _ : Sym2 T.V => P) := by
  classical
  constructor
  intro S
  let u (p : S × Fin m) := ((T.path (T.mark p.2)).edges, ((p.1 : Set.Iic Λ) : ℝ≥0))
  let J : Finset (S × Fin m) := Finset.univ
  let L : (J → Fin d → Fin d → ℝ) →L[ℝ] (S → Fin m → Fin d → Fin d → ℝ) :=
    ContinuousLinearMap.pi fun t =>
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj ⟨(t, i), Finset.mem_univ _⟩
  exact (((pathDriver_gaussian hG (fun E => (T.len E).toNNReal) 1).comp_right u).hasGaussianLaw J).map L

end MatrixChaos.Tree
