module

public import MatrixChaos.Composition.Kunita.Back.Grid
public import MatrixChaos.Composition.Instance.Driver
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compInvFlow
import MatrixChaos.Composition.L2.Limit
import MatrixChaos.Frozen.tendsto_compEulerBack

/-! # The backward Euler positions along a grid are close to `Y`, uniformly in the intermediate time

For an `IsCompFlow` `φ`, the Euler position after `j` reversed steps of the `N`-step grid of `[s, t]`
(the composition `Ψ_{N-j} ∘ ⋯ ∘ Ψ_{N-1}` of `compEulerBack`) is within `C √((t - s)/N + η²)` of
`Y_{u_{N-j}, t}(x)` in `L²`, uniformly in `j ≤ N`, where `η` bounds the oscillation of `√g` at the
scale `(t - s)/N`; so the error tends to zero uniformly in `j` along the dyadic grids
(`sections/07-pf-composition.tex:3`; the rate theorem `flowDriver_eLpNorm_sub_limit_le` for the
reversed noise, and `tendsto_compEulerBack`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {g : ℝ≥0 → ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- **The rate, at a grid time, in `L^q`** (`q ≥ 2`; the constant depends on `q`). -/
theorem compFlow_exists_back_position_error_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) {s t : ℝ≥0}
    (hst : s ≤ t) {q : ℕ} (hq : 2 ≤ q) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N j : ℕ}, 0 < N → j ≤ N → ∀ η : ℝ,
      (∀ u ≤ t, ∀ v ≤ t, dist u v ≤ ((t - s : ℝ≥0) : ℝ) / N →
        |Real.sqrt (g (t - u)) - Real.sqrt (g (t - v))| ≤ η) →
      eLpNorm (fun ω => flowEuler (revNoise W t) (fun _ v => Real.sqrt (g (t - v)))
        (kunitaPartition 0 (t - s) N j) ω x -
          compInvFlow φ (kunitaGrid s t N (N - j)) t ω x) q P ≤
        ENNReal.ofReal (C * Real.sqrt (((t - s : ℝ≥0) : ℝ) / N + η ^ 2)) := by
  have hκ : Continuous fun v : ℝ≥0 => Real.sqrt (g (t - v)) :=
    Real.continuous_sqrt.comp (hg.comp (continuous_const.sub continuous_id))
  have hb (a a' : ℝ≥0) (haa' : a ≤ a') :
      ∃ τ ∈ Set.Icc a a', (fun (_ : ℝ≥0) (v : ℝ≥0) => Real.sqrt (g (t - v))) a a' =
        Real.sqrt (g (t - τ)) := ⟨a', ⟨haa', le_rfl⟩, rfl⟩
  obtain ⟨C, hC0, hC⟩ := flowDriver_eLpNorm_sub_limit_le (hW.isFlowDriver_rev hd hQ t) hκ hb hq
  refine ⟨C, hC0, fun {N j} hN hj η hη => ?_⟩
  have hvj : kunitaGrid 0 (t - s) N j ≤ t :=
    (kunitaGrid_le zero_le hj).trans tsub_le_self
  have hs' := kunitaBack_sub_grid hst hN hj
  have hπ := isFlowPartition_kunitaPartition (a := 0) (b := t - s) (N := N) (j := j)
  have hmesh : ((mesh (kunitaPartition 0 (t - s) N j) : ℝ≥0) : ℝ) ≤ ((t - s : ℝ≥0) : ℝ) / N := by
    have := mesh_kunitaPartition_le (a := 0) (b := t - s) (N := N) (j := j)
    exact_mod_cast this.trans_eq (by norm_cast; simp)
  have hts : kunitaGrid s t N (N - j) ≤ t := hs' ▸ tsub_le_self
  have hss' : t - kunitaGrid s t N (N - j) = kunitaGrid 0 (t - s) N j := by
    rw [← hs', tsub_tsub_cancel_of_le hvj]
  obtain ⟨⟨-, hlim⟩, -⟩ := tendsto_compEulerBack hd hQ hW hg hφ hts x
  have hpow : Tendsto (fun n : ℕ => (2 : ℕ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hρ (n : ℕ) : IsFlowPartition 0 (kunitaGrid 0 (t - s) N j)
      (gridOn 0 (kunitaGrid 0 (t - s) N j) (2 ^ n)) := isFlowPartition_gridOn zero_le (by positivity)
  have hlim' : Tendsto (fun n : ℕ => eLpNorm (fun ω => flowEuler (revNoise W t)
      (fun _ v => Real.sqrt (g (t - v))) (gridOn 0 (kunitaGrid 0 (t - s) N j) (2 ^ n)) ω x -
        compInvFlow φ (kunitaGrid s t N (N - j)) t ω x) 2 P) atTop (𝓝 0) := by
    rw [← hss']
    refine hlim.congr fun n => ?_
    rw [compEulerBack_eq_flowEuler W g hts _ (by positivity)]
  -- the `L^q` limit `L` of the reversed Euler schemes is the true position (the `L²` limit)
  obtain ⟨L, hLm, hL⟩ := flowDriver_exists_limit (hW.isFlowDriver_rev hd hQ t) hκ hb (s := 0)
    (t := kunitaGrid 0 (t - s) N j) le_rfl zero_le hvj x
  have hLq (p : ℕ) (hp : 2 ≤ p) := (hL p hp).2 atTop _ (.of_forall hρ) (tendsto_mesh_gridOn hpow 0 _)
  have hLY : ∀ᵐ ω ∂P, L ω = compInvFlow φ (kunitaGrid s t N (N - j)) t ω x := by
    have h2 := (hLq 2 le_rfl).add hlim'
    rw [add_zero] at h2
    set Y : Ω → EuclideanSpace ℝ (Fin d) := fun ω => compInvFlow φ (kunitaGrid s t N (N - j)) t ω x
    have key (E : Ω → EuclideanSpace ℝ (Fin d)) : eLpNorm (fun ω => L ω - Y ω) 2 P ≤
        eLpNorm (fun ω => E ω - L ω) 2 P + eLpNorm (fun ω => E ω - Y ω) 2 P := by
      have h12 : (1 : ℝ≥0∞) ≤ 2 := one_le_two
      calc _ = eLpNorm ((fun ω => E ω - Y ω) - fun ω => E ω - L ω) 2 P := by
            congr 1; funext ω; simp
        _ ≤ eLpNorm (fun ω => E ω - Y ω) 2 P + eLpNorm (fun ω => E ω - L ω) 2 P :=
            eLpNorm_sub_le h12
        _ = _ := add_comm _ _
    have hz : eLpNorm (fun ω => L ω - Y ω) 2 P ≤ 0 :=
      ge_of_tendsto' (by simpa using h2) fun n => key _
    filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).1 (le_antisymm hz bot_le)] with ω hω
    exact sub_eq_zero.1 hω
  have hEq : eLpNorm (fun ω => flowEuler (revNoise W t) (fun _ v => Real.sqrt (g (t - v)))
        (kunitaPartition 0 (t - s) N j) ω x -
          compInvFlow φ (kunitaGrid s t N (N - j)) t ω x) q P =
      eLpNorm (fun ω => flowEuler (revNoise W t) (fun _ v => Real.sqrt (g (t - v)))
        (kunitaPartition 0 (t - s) N j) ω x - L ω) q P :=
    eLpNorm_congr_ae (hLY.mono fun ω h => by simp [h])
  rw [hEq]
  refine (hC 0 _ zero_le hvj x L hLm.aestronglyMeasurable atTop _ (.of_forall hρ)
    (tendsto_mesh_gridOn hpow 0 _) (hLq q hq) _ hπ η
    (fun u hu v hv huv => hη u hu v hv (huv.trans hmesh))).trans ?_
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by linarith)) hC0)

/-- **The backward Euler positions converge uniformly in the intermediate time, in `L^q`.** -/
theorem compFlow_tendsto_back_position_uniform_lp (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) {s t : ℝ≥0}
    (hst : s ≤ t) {q : ℕ} (hq : 2 ≤ q) (x : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ j ≤ 2 ^ n,
      eLpNorm (fun ω => flowEuler (revNoise W t) (fun _ v => Real.sqrt (g (t - v)))
        (kunitaPartition 0 (t - s) (2 ^ n) j) ω x -
          compInvFlow φ (kunitaGrid s t (2 ^ n) (2 ^ n - j)) t ω x) q P ≤ ENNReal.ofReal ε := by
  obtain ⟨C, hC0, hC⟩ := compFlow_exists_back_position_error_le hd hQ hW hg hφ hst hq x
  set e : ℝ := ε / (2 * (C + 1)) with he
  have he0 : 0 < e := by positivity
  have hκ : Continuous fun v : ℝ≥0 => Real.sqrt (g (t - v)) :=
    Real.continuous_sqrt.comp (hg.comp (continuous_const.sub continuous_id))
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc (0 : ℝ≥0) t) hκ.continuousOn
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.uniformContinuousOn_iff_le.1 hu e he0
  have hpow : Tendsto (fun n : ℕ => (2 ^ n : ℕ)) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hδ : Tendsto (fun n : ℕ => ((t - s : ℝ≥0) : ℝ) / ((2 ^ n : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).comp hpow
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hδ.eventually_le_const hρ).and
    (hδ.eventually_le_const (show (0 : ℝ) < e ^ 2 by positivity)))
  refine ⟨n₀, fun n hn j hj => (hC (by positivity) hj e fun u hu' v hv' huv => ?_).trans ?_⟩
  · exact hρ' u ⟨zero_le, hu'⟩ v ⟨zero_le, hv'⟩ (huv.trans (hn₀ n hn).1)
  · refine ENNReal.ofReal_le_ofReal ?_
    have h1 : Real.sqrt (((t - s : ℝ≥0) : ℝ) / ((2 ^ n : ℕ) : ℝ) + e ^ 2) ≤ 2 * e := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [(hn₀ n hn).2]
    calc C * Real.sqrt _ ≤ C * (2 * e) := mul_le_mul_of_nonneg_left h1 hC0
      _ = ε * (C / (C + 1)) := by rw [he]; field_simp
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (by linarith) (by positivity)) hε.le
      _ = ε := mul_one ε

/-- **The backward Euler positions converge uniformly in the intermediate time.** -/
theorem compFlow_tendsto_back_position_uniform (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) {s t : ℝ≥0}
    (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ j ≤ 2 ^ n,
      eLpNorm (fun ω => flowEuler (revNoise W t) (fun _ v => Real.sqrt (g (t - v)))
        (kunitaPartition 0 (t - s) (2 ^ n) j) ω x -
          compInvFlow φ (kunitaGrid s t (2 ^ n) (2 ^ n - j)) t ω x) 2 P ≤ ENNReal.ofReal ε := by
  simpa only [Nat.cast_ofNat] using compFlow_tendsto_back_position_uniform_lp hd hQ hW hg hφ hst
    le_rfl x hε

end MatrixChaos
