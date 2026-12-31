module

public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK1
import MatrixChaos.Frozen.exists_isContinuousVersion_leftBrownian
import MatrixChaos.Frozen.sepChaos_eq_leftBrownian
import MatrixChaos.Frozen.sepChaos_spec
import MatrixChaos.Separable.Version.Martingale
import MatrixChaos.Separable.Version.Maximal
import MatrixChaos.Separable.Version.PathLimit
import MatrixChaos.Separable.Version.SpatialMoment
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-! The jointly measurable version of the separable chaos. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

private theorem submartingale_sq {f : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} (hf : Martingale f ℱ P)
    (h₂ : ∀ t, MemLp (f t) 2 P) :
    Submartingale (fun t ω => f t ω ^ 2) ℱ P := by
  have hint (t : ℝ≥0) : Integrable (fun ω => f t ω ^ 2) P := by
    simp only [pow_two]
    exact (h₂ t).integrable_mul (h₂ t)
  refine ⟨fun t => ?_, ?_, hint⟩
  · simp only [pow_two]
    exact (hf.stronglyMeasurable t).mul (hf.stronglyMeasurable t)
  intro s t hst
  have hJ := (Even.convexOn_pow (𝕜 := ℝ) (n := 2) (by decide)).map_condExp_le_univ
    (ℱ.le s) (continuous_id.pow 2).lowerSemicontinuous (hf.integrable t) (hint t)
  filter_upwards [hf.condExp_ae_eq hst, hJ] with ω he hj
  change (P[f t | ℱ s] ω) ^ 2 ≤ P[(fun ω => f t ω ^ 2) | ℱ s] ω at hj
  rw [he] at hj
  exact hj

omit [IsProbabilityMeasure P] in
private theorem submartingale_sum {ι : Type*} {f : ι → ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} (hf : ∀ i, Submartingale (f i) ℱ P)
    (s : Finset ι) : Submartingale (fun t ω => ∑ i ∈ s, f i t ω) ℱ P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (martingale_zero (E := ℝ) ℱ P).submartingale
  | insert i s hi hs =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add hs

private theorem sum_sq_submartingale (hX : IsSepNoise P X σS2 σΩ2 k₀) (hk₀1 : k₀ 0 = 1)
    (β : ℝ) {x y : EuclideanSpace ℝ (Fin d)}
    {U V : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hU : IsContinuousVersion P U (fun t => sepChaos hX β t x))
    (hV : IsContinuousVersion P V (fun t => sepChaos hX β t y)) :
    Submartingale (fun t ω => ∑ i, ∑ j, (U t ω i j - V t ω i j) ^ 2)
      (augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))) P := by
  refine submartingale_sum (fun i => submartingale_sum (fun j => ?_) Finset.univ) Finset.univ
  have hm := (Separable.sepChaos_entry_martingale hX hk₀1 β x hU.1 hU.2.2 i j).sub
    (Separable.sepChaos_entry_martingale hX hk₀1 β y hV.1 hV.2.2 i j)
  apply submartingale_sq hm
  intro t
  have hu := (sepChaos_spec hX β t x).1.1 i j
  have hv := (sepChaos_spec hX β t y).1.1 i j
  refine (hu.sub hv).ae_eq ?_
  filter_upwards [hU.2.2 t, hV.2.2 t] with ω hu' hv'
  simp only [Pi.sub_apply, hu', hv']

private theorem small_path_tail (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ)
    (Y : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hY : ∀ x, IsContinuousVersion P (Y x) (fun t => sepChaos hX β t x))
    (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε) (r : ℝ≥0) (hr : 0 < r) :
    ∃ δ > 0, ∀ x y, dist x y < δ →
      P {ω | ∃ t ≤ T, ε < dist (Matrix.of.symm (Y x t ω)) (Matrix.of.symm (Y y t ω))} ≤
        (r : ℝ≥0∞) := by
  obtain ⟨δ, hδ, hbound⟩ := Separable.sepChaos_small_spatial_moment hd hS hΩ hne hk₀ hk₀1 hX β T
    (show 0 < ε ^ 2 * (r : ℝ) from mul_pos (sq_pos_of_pos hε) hr)
  refine ⟨δ, hδ, fun x y hxy => ?_⟩
  let f (t : ℝ≥0) (ω : Ω) := ∑ i, ∑ j, (Y x t ω i j - Y y t ω i j) ^ 2
  let q : ℝ≥0 := ⟨ε ^ 2, sq_nonneg _⟩
  have hf : 0 ≤ f := fun t ω => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc (ω : Ω) : Continuous fun t => f t ω := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    have e : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ => A i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact ((e.comp ((hY x).2.1 ω)).sub (e.comp ((hY y).2.1 ω))).pow 2
  have hterminal : ∫ ω, f T ω ∂P ≤ ε ^ 2 * (r : ℝ) := by
    let D (i j : Fin d) (ω : Ω) :=
      (sepChaos hX β T x ω i j - sepChaos hX β T y ω i j) ^ 2
    have he : f T =ᵐ[P] fun ω => ∑ i, ∑ j, D i j ω := by
      filter_upwards [(hY x).2.2 T, (hY y).2.2 T] with ω hx hy
      simp only [f, D, hx, hy]
    have hi (i j : Fin d) : Integrable (D i j) P := by
      dsimp only [D]
      simp only [pow_two]
      have h := ((sepChaos_spec hX β T x).1.1 i j).sub ((sepChaos_spec hX β T y).1.1 i j)
      exact h.integrable_mul h
    rw [integral_congr_ae he, integral_finsetSum _ (f := fun i ω => ∑ j, D i j ω)
      (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
    simp_rw [integral_finsetSum _ (f := D _) (fun j _ => hi _ j)]
    exact (hbound x y hxy).le
  have hcross :
      {ω | ∃ t ≤ T, ε < dist (Matrix.of.symm (Y x t ω)) (Matrix.of.symm (Y y t ω))} ⊆
        {ω | ∃ t ≤ T, (q : ℝ) < f t ω} := by
    rintro ω ⟨t, ht, hdxy⟩
    refine ⟨t, ht, ?_⟩
    apply lt_of_not_ge
    intro hle
    apply hdxy.not_ge
    rw [dist_pi_le_iff hε.le]
    intro i
    rw [dist_pi_le_iff hε.le]
    intro j
    have hj : (Y x t ω i j - Y y t ω i j) ^ 2 ≤ f t ω :=
      (Finset.single_le_sum (fun k _ => sq_nonneg (Y x t ω i k - Y y t ω i k))
        (Finset.mem_univ j)).trans (Finset.single_le_sum
          (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg (Y x t ω k l - Y y t ω k l))
          (Finset.mem_univ i))
    have hj' : |Y x t ω i j - Y y t ω i j| ^ 2 ≤ ε ^ 2 := by
      rw [sq_abs]
      exact hj.trans hle
    change |Y x t ω i j - Y y t ω i j| ≤ ε
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) hε.le (by decide : 2 ≠ 0)).mp hj'
  have hq : (q : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (ne_of_gt (show 0 < q from sq_pos_of_pos hε))
  apply (ENNReal.mul_le_mul_iff_right hq ENNReal.coe_ne_top).mp
  calc
    _ ≤ (q : ℝ≥0∞) * P {ω | ∃ t ≤ T, (q : ℝ) < f t ω} :=
      mul_le_mul_right (measure_mono hcross) _
    _ ≤ ENNReal.ofReal (∫ ω, f T ω ∂P) :=
      Separable.sepVersion_maximal_tail (sum_sq_submartingale hX hk₀1 β (hY x) (hY y)) hf hc T q
    _ ≤ ENNReal.ofReal (ε ^ 2 * (r : ℝ)) := ENNReal.ofReal_le_ofReal hterminal
    _ = _ := by
      rw [← ENNReal.coe_mul]
      exact ENNReal.ofReal_coe_nnreal (p := q * r)

/-- Proposition 4.3(i), second sentence: the field has a jointly measurable version. -/
theorem exists_isJointVersion_sepChaos (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) :
    ∃ E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
      Measurable (fun p : Ω × ℝ≥0 × EuclideanSpace ℝ (Fin d) => E' p.2.1 p.1 p.2.2) ∧
      IsJointVersion hX β E' := by
  have hex (x : EuclideanSpace ℝ (Fin d)) :
      ∃ Y, IsContinuousVersion P Y (fun t => sepChaos hX β t x) := by
    obtain ⟨hG, he⟩ := sepChaos_eq_leftBrownian hd hS hΩ hne hk₀ hk₀1 hX β x
    obtain ⟨Y, hY⟩ := exists_isContinuousVersion_leftBrownian hG β
    refine ⟨Y, hY.1, hY.2.1, fun t => ?_⟩
    change Y t =ᵐ[P] sepChaos hX β t x
    rw [he t]
    exact hY.2.2 t
  choose Y hY using hex
  let F (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) : C(ℝ≥0, Fin d → Fin d → ℝ) :=
    ⟨fun t => Matrix.of.symm (Y x t ω), (hY x).2.1 ω⟩
  have hm (x : EuclideanSpace ℝ (Fin d)) : Measurable (F x) := by
    refine (ContinuousMap.measurable_iff_eval (g := F x)).2 ?_
    intro t
    exact (hY x).1 t
  obtain ⟨V, hVm, hV⟩ := Separable.exists_measurable_path_version (P := P)
    (E := Fin d → Fin d → ℝ) F hm
    (Matrix.of.symm (1 : Matrix (Fin d) (Fin d) ℝ))
    (small_path_tail hd hS hΩ hne hk₀ hk₀1 hX β Y hY)
  let E' (t : ℝ≥0) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := Matrix.of (V (ω, x) t)
  have hev : Measurable (fun p : C(ℝ≥0, Fin d → Fin d → ℝ) × ℝ≥0 => p.1 p.2) :=
    continuous_eval.measurable
  have he : Measurable (fun p : Ω × ℝ≥0 × EuclideanSpace ℝ (Fin d) => E' p.2.1 p.1 p.2.2) :=
    (Matrix.measurable_of _ _ _).comp
      (hev.comp
        ((hVm.comp (measurable_fst.prodMk measurable_snd.snd)).prodMk measurable_snd.fst))
  refine ⟨E', he, fun t => he.comp (measurable_fst.prodMk
    (measurable_const.prodMk measurable_snd)), fun t x => ?_⟩
  filter_upwards [hV x, (hY x).2.2 t] with ω hω hYω
  exact (congrArg (fun p : C(ℝ≥0, Fin d → Fin d → ℝ) => Matrix.of (p t)) hω).trans hYω

end MatrixChaos.Provider
