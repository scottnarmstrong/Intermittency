module

public import MatrixChaos.Composition.Kunita.Forward.Partition
public import MatrixChaos.Composition.Instance.Driver
public import MatrixChaos.Frozen.Defs.IsCompFlow
import MatrixChaos.Composition.Forward.Limit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Euler positions along a grid are close to the flow, uniformly in the intermediate time

For an `IsCompFlow` `φ`, the `j`-th Euler position `Y_j(x)` of the `N`-step grid of `[s, t]` is
within `C √((t - s)/N + η²)` of `φ_{s,t_j}(x)` in `L²`, uniformly in `j ≤ N`, where `η` bounds the
oscillation of `√g` at the scale `(t - s)/N`; so the error tends to zero uniformly in `j` along the
dyadic grids (`sections/07-pf-composition.tex:3`; the rate theorem
`flowDriver_eLpNorm_sub_limit_le`, applied to the partition of `[s, t_j]`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {g : ℝ≥0 → ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- **The rate, at a grid time.** -/
theorem compFlow_exists_position_error_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) {s t : ℝ≥0}
    (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N j : ℕ}, j ≤ N → ∀ η : ℝ,
      (∀ u ≤ t, ∀ v ≤ t, dist u v ≤ ((t - s : ℝ≥0) : ℝ) / N → |Real.sqrt (g u) - Real.sqrt (g v)| ≤ η) →
      eLpNorm (fun ω => flowEuler (fun u ω y => -W u ω y) (fun u _ => Real.sqrt (g u))
        (kunitaPartition s t N j) ω x - φ s (kunitaGrid s t N j) ω x) 2 P ≤
        ENNReal.ofReal (C * Real.sqrt (((t - s : ℝ≥0) : ℝ) / N + η ^ 2)) := by
  have hκ : Continuous fun u => Real.sqrt (g u) := Real.continuous_sqrt.comp hg
  have hb (a a' : ℝ≥0) (haa' : a ≤ a') :
      ∃ τ ∈ Set.Icc a a', (fun (u : ℝ≥0) (_ : ℝ≥0) => Real.sqrt (g u)) a a' = Real.sqrt (g τ) :=
    ⟨a, ⟨le_rfl, haa'⟩, rfl⟩
  obtain ⟨C, hC0, hC⟩ := flowDriver_eLpNorm_sub_limit_le (hW.isFlowDriver_forward hd hQ s t) hκ hb
    (q := 2) le_rfl
  refine ⟨C, hC0, fun {N j} hj η hη => ?_⟩
  have ht' : kunitaGrid s t N j ≤ t := kunitaGrid_le hst hj
  have hst' : s ≤ kunitaGrid s t N j := le_kunitaGrid j
  have hν (n : ℕ) : IsFlowPartition s (kunitaGrid s t N j) (gridOn s (kunitaGrid s t N j) (n + 1)) :=
    isFlowPartition_gridOn hst' n.succ_pos
  have hlim := tendsto_flowEuler_forward_of_dyadic hd hQ hW hg hst' x
    (hφ.tendsto_euler s _ hst' x).2 atTop (fun n => gridOn s (kunitaGrid s t N j) (n + 1))
    (.of_forall hν) (tendsto_mesh_gridOn (tendsto_add_atTop_nat 1) s _)
  have hmesh : ((mesh (kunitaPartition s t N j) : ℝ≥0) : ℝ) ≤ ((t - s : ℝ≥0) : ℝ) / N := by
    have := mesh_kunitaPartition_le (a := s) (b := t) (N := N) (j := j)
    exact_mod_cast this.trans_eq (by norm_cast)
  refine (hC s _ le_rfl ht' x (fun ω => φ s _ ω x) (hφ.measurable s _ x).aestronglyMeasurable atTop
    (fun n => gridOn s (kunitaGrid s t N j) (n + 1)) (.of_forall hν)
    (tendsto_mesh_gridOn (tendsto_add_atTop_nat 1) s _) (by exact_mod_cast hlim)
    (kunitaPartition s t N j) isFlowPartition_kunitaPartition η
    (fun u hu v hv huv => hη u hu v hv (huv.trans hmesh))).trans ?_
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by linarith)) hC0)

/-- **The positions converge uniformly in the intermediate time.** -/
theorem compFlow_tendsto_position_uniform (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) {s t : ℝ≥0}
    (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ j ≤ 2 ^ n,
      eLpNorm (fun ω => flowEuler (fun u ω y => -W u ω y) (fun u _ => Real.sqrt (g u))
        (kunitaPartition s t (2 ^ n) j) ω x - φ s (kunitaGrid s t (2 ^ n) j) ω x) 2 P ≤
        ENNReal.ofReal ε := by
  obtain ⟨C, hC0, hC⟩ := compFlow_exists_position_error_le hd hQ hW hg hφ hst x
  set e : ℝ := ε / (2 * (C + 1)) with he
  have he0 : 0 < e := by positivity
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc (0 : ℝ≥0) t)
    (Real.continuous_sqrt.comp hg).continuousOn
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.uniformContinuousOn_iff_le.1 hu e he0
  have hpow : Tendsto (fun n : ℕ => (2 ^ n : ℕ)) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hδ : Tendsto (fun n : ℕ => ((t - s : ℝ≥0) : ℝ) / ((2 ^ n : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).comp hpow
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hδ.eventually_le_const hρ).and
    (hδ.eventually_le_const (show (0 : ℝ) < e ^ 2 by positivity)))
  refine ⟨n₀, fun n hn j hj => (hC hj e fun u hu' v hv' huv => ?_).trans ?_⟩
  · exact hρ' u ⟨zero_le, hu'⟩ v ⟨zero_le, hv'⟩ (huv.trans (hn₀ n hn).1)
  · refine ENNReal.ofReal_le_ofReal ?_
    have h1 : Real.sqrt (((t - s : ℝ≥0) : ℝ) / ((2 ^ n : ℕ) : ℝ) + e ^ 2) ≤ 2 * e := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [(hn₀ n hn).2]
    calc C * Real.sqrt _ ≤ C * (2 * e) := mul_le_mul_of_nonneg_left h1 hC0
      _ = ε * (C / (C + 1)) := by rw [he]; field_simp
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (by linarith) (by positivity)) hε.le
      _ = ε := mul_one ε

end MatrixChaos
