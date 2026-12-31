module

public import MatrixChaos.Composition.BackInv.Assembly.Lip
public import MatrixChaos.Composition.BackInv.Assembly.Net
public import MatrixChaos.Frozen.Defs.IsCompFlow

/-! # `φ_{s,t}(ψ̄_{s,t}(y)) = y` almost surely

`φ^N(ψ^N y) → y` in `L¹` (`exists_integral_norm_comp_back_sub_le`), `ψ^N y → F y` in `L²`, and
`φ^N → φ` in `L²` at each fixed point. A point `F y` is replaced by a point `D_i` of a dense
sequence (a net at scale `2⁻ʲ`, with an exceptional set of probability `≤ 2⁻ʲ`), where
`φ^N(D_i) → φ(D_i)`; `φ^N` is Lipschitz on the ball of radius `‖ψ^N y‖ + 2` with a random constant
whose square is bounded in `L¹` uniformly in `N` (`exists_lipschitz_majorant`). A series of
lower integrals `∑ ∫⁻ U_j < ∞` along a diagonal subsequence of dyadic grids gives `U_j → 0` almost
surely, and the continuity of `φ_{s,t}` finishes.
-/

public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {g : ℝ≥0 → ℝ} {s t : ℝ≥0}

/-- **hK.** If `F ω` is a version of the backward flow whose dyadic Euler compositions converge to
`F ω y` in `L²`, then `φ_{s,t}(F y) = y` almost surely, for every flow `φ`. -/
theorem IsCompFlow.comp_backFlow_ae [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) (hg : Continuous g)
    {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ : IsCompFlow P W g φ) (hst : s ≤ t)
    {F : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hFm : ∀ y, Measurable fun ω => F ω y)
    (hF : ∀ y, Tendsto (fun n : ℕ =>
      eLpNorm (fun ω => compEulerBack W g s t (2 ^ n) ω y - F ω y) 2 P) atTop (𝓝 0))
    (y : EuclideanSpace ℝ (Fin d)) : ∀ᵐ ω ∂P, φ s t ω (F ω y) = y := by
  classical
  let D : ℕ → EuclideanSpace ℝ (Fin d) := TopologicalSpace.denseSeq _
  have hD : DenseRange D := TopologicalSpace.denseRange_denseSeq _
  have hN : ∀ n : ℕ, 0 < 2 ^ n := fun n => pow_pos two_pos n
  let B : Ω → EuclideanSpace ℝ (Fin d) := fun ω => F ω y
  let Bn : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω => compEulerBack W g s t (2 ^ n) ω y
  let Φ : ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun n ω => compEulerFlow W g s t (2 ^ n) ω
  have hBm : Measurable B := hFm y
  have hBnm : ∀ n, Measurable (Bn n) := fun n => measurable_compEulerBack_apply hW hst (hN n) y
  have hΦm : ∀ n (Z : Ω → EuclideanSpace ℝ (Fin d)), Measurable Z →
      Measurable fun ω => Φ n ω (Z ω) := fun n Z hZ => measurable_compEulerFlow_apply hW _ hZ
  obtain ⟨M, hM, hMH⟩ := exists_lipschitz_majorant hd hQ hW hg hst y
  choose H hHm hHb hHi using fun n : ℕ => hMH (2 ^ n) (hN n)
  obtain ⟨C1, hC10, hC1⟩ := exists_integral_norm_comp_back_sub_le hd hQ hW hg hst
  let A : ℕ → ℝ≥0∞ := fun j => ((2 : ℝ≥0∞) ^ j)⁻¹
  have hA0 : ∀ j, 0 < A j := fun j => by simp [A]
  have hAt : ∀ j, A j ≠ ∞ := fun j => by simp [A]
  have hA1 : ∀ j, A j ≤ 1 := fun j => by
    simpa [A] using ENNReal.inv_le_inv.2 (one_le_pow₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hAr : ∀ j, A j = ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := fun j => by
    rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp [A, ENNReal.inv_pow]
  have hAA : ∀ j, (A j)⁻¹ * A j ^ 2 = A j := fun j => by
    rw [sq, ← mul_assoc, ENNReal.inv_mul_cancel (hA0 j).ne' (hAt j), one_mul]
  choose K hK using fun j : ℕ => exists_measure_net_le (P := P) hBm D hD
    (a := (1 / 2 : ℝ) ^ j) (by positivity) (hA0 j)
  -- eventual bounds along the dyadic grids
  have hV : ∀ j, ∀ᶠ n : ℕ in atTop, ∫⁻ ω, ‖Φ n ω (Bn n ω) - y‖ₑ ∂P ≤ A j := by
    intro j
    have h1 : Tendsto (fun n : ℕ => ((t - s : ℝ≥0) : ℝ) / 2 ^ n) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num)).const_mul ((t - s : ℝ≥0) : ℝ)
      simpa [div_eq_mul_inv, ← inv_pow] using this
    have h2 := ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0).comp h1
    have hT := h2.const_mul (C1 * (1 + ‖y‖ ^ (4 * (d + 3))))
    rw [Real.zero_rpow (by norm_num), mul_zero] at hT
    filter_upwards [hT.eventually (gt_mem_nhds (show (0 : ℝ) < (1 / 2) ^ j by positivity))]
      with n hn
    obtain ⟨hi, hb⟩ := hC1 (2 ^ n) (hN n) y
    rw [hAr j]
    calc ∫⁻ ω, ‖Φ n ω (Bn n ω) - y‖ₑ ∂P
        = ENNReal.ofReal (∫ ω, ‖Φ n ω (Bn n ω) - y‖ ∂P) := by
          rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => norm_nonneg _)]
          exact lintegral_congr fun ω => (ofReal_norm _).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hb.trans (by simpa using hn.le))
  have hΔ : ∀ j, ∀ᶠ n : ℕ in atTop, ∫⁻ ω, ‖Bn n ω - B ω‖ₑ ^ 2 ∂P ≤ A j ^ 2 := fun j =>
    eventually_lintegral_enorm_sq_le (f := fun n ω => Bn n ω - B ω)
      (fun n => ((hBnm n).sub hBm).aestronglyMeasurable) (hF y)
      (pos_iff_ne_zero.2 (pow_ne_zero 2 (hA0 j).ne'))
  have hS : ∀ j, ∀ᶠ n : ℕ in atTop, ∑ i ∈ Finset.range (K j + 1),
      ∫⁻ ω, ‖Φ n ω (D i) - φ s t ω (D i)‖ₑ ∂P ≤ A j := by
    intro j
    have hε : 0 < A j * (((K j + 1 : ℕ)) : ℝ≥0∞)⁻¹ :=
      pos_iff_ne_zero.2 (mul_ne_zero (hA0 j).ne' (by simp))
    have := (Filter.eventually_all_finset (Finset.range (K j + 1))).2 fun i _ =>
      eventually_lintegral_enorm_le (f := fun n ω => Φ n ω (D i) - φ s t ω (D i))
        (fun n => ((hΦm n (fun _ => D i) measurable_const).sub
          (hφ.measurable s t (D i))).aestronglyMeasurable)
        (hφ.tendsto_euler s t hst (D i)).2 hε
    filter_upwards [this] with n hn
    calc _ ≤ ∑ _i ∈ Finset.range (K j + 1), A j * (((K j + 1 : ℕ)) : ℝ≥0∞)⁻¹ :=
          Finset.sum_le_sum hn
      _ = A j := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm, mul_assoc,
            ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  obtain ⟨ν, -, hν⟩ := Filter.extraction_forall_of_eventually
    (fun j => (hV j).and ((hΔ j).and (hS j)))
  -- the dominating series
  let I : ℕ → Set Ω := fun j => {ω | ∀ i ≤ K j, (1 / 2 : ℝ) ^ j ≤ ‖B ω - D i‖}
  have hIm : ∀ j, MeasurableSet (I j) := fun j => by
    have : I j = ⋂ i ∈ Finset.range (K j + 1), {ω | (1 / 2 : ℝ) ^ j ≤ ‖B ω - D i‖} := by
      ext ω; simp [I]
    rw [this]
    exact Finset.measurableSet_biInter _ fun i _ => measurableSet_le measurable_const
      (hBm.sub_const _).norm
  let Vj : ℕ → Ω → ℝ≥0∞ := fun j ω => ‖Φ (ν j) ω (Bn (ν j) ω) - y‖ₑ
  let Sj : ℕ → Ω → ℝ≥0∞ := fun j ω =>
    ∑ i ∈ Finset.range (K j + 1), ‖Φ (ν j) ω (D i) - φ s t ω (D i)‖ₑ
  let Dj : ℕ → Ω → ℝ≥0∞ := fun j ω => ‖Bn (ν j) ω - B ω‖ₑ ^ 2
  let Lj : ℕ → Ω → ℝ≥0∞ := fun j ω => A j * H (ν j) ω + (A j)⁻¹ * (2 * (A j ^ 2 + Dj j ω))
  let Ij : ℕ → Ω → ℝ≥0∞ := fun j => (I j).indicator 1
  let U : ℕ → Ω → ℝ≥0∞ := fun j ω => (Vj j ω + Sj j ω + Lj j ω) + (Ij j ω + Dj j ω)
  have hVm : ∀ j, Measurable (Vj j) := fun j =>
    ((hΦm _ _ (hBnm _)).sub_const y).enorm
  have hSm : ∀ j, Measurable (Sj j) := fun j =>
    Finset.measurable_sum _ fun i _ =>
      ((hΦm _ _ measurable_const).sub (hφ.measurable s t (D i))).enorm
  have hDm : ∀ j, Measurable (Dj j) := fun j => (((hBnm _).sub hBm).enorm).pow_const 2
  have hLm : ∀ j, Measurable (Lj j) := fun j =>
    ((hHm _).const_mul _).add (((measurable_const.add (hDm j))).const_mul 2 |>.const_mul _)
  have hIm' : ∀ j, Measurable (Ij j) := fun j => measurable_one.indicator (hIm j)
  have hUm : ∀ j, Measurable (U j) := fun j => ((hVm j).add (hSm j) |>.add (hLm j)).add
    ((hIm' j).add (hDm j))
  have hUi : ∀ j, ∫⁻ ω, U j ω ∂P ≤ ((2 : ℝ≥0∞) ^ j)⁻¹ * (8 + M) := by
    intro j
    obtain ⟨h1, h2, h3⟩ := hν j
    have hI : ∫⁻ ω, Ij j ω ∂P ≤ A j := by
      simp only [Ij]
      rw [lintegral_indicator_one (hIm j)]; exact hK j
    have hDi : ∫⁻ ω, Dj j ω ∂P ≤ A j ^ 2 := h2
    have hAinv : (A j)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (hA0 j).ne'
    have hL : ∫⁻ ω, Lj j ω ∂P ≤ A j * M + 4 * A j := by
      simp only [Lj]
      rw [lintegral_add_left ((hHm _).const_mul _), lintegral_const_mul _ (hHm _),
        lintegral_const_mul' _ _ hAinv, lintegral_const_mul' _ _ (by simp),
        lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      calc _ ≤ A j * M + (A j)⁻¹ * (2 * (A j ^ 2 + A j ^ 2)) := by
            gcongr
            exact (hHi _).trans le_rfl
        _ = A j * M + 4 * ((A j)⁻¹ * A j ^ 2) := by ring
        _ = _ := by rw [hAA]
    have hS' : ∫⁻ ω, Sj j ω ∂P ≤ A j := by
      simp only [Sj]
      rw [lintegral_finsetSum (f := fun i ω => ‖Φ (ν j) ω (D i) - φ s t ω (D i)‖ₑ) _ fun i _ =>
        ((hΦm _ _ measurable_const).sub (hφ.measurable s t (D i))).enorm]
      exact h3
    have hA2 : A j ^ 2 ≤ A j := by
      calc A j ^ 2 = A j * A j := sq _
        _ ≤ A j * 1 := mul_le_mul' le_rfl (hA1 j)
        _ = A j := mul_one _
    have hU : ∫⁻ ω, U j ω ∂P = ∫⁻ ω, Vj j ω ∂P + ∫⁻ ω, Sj j ω ∂P + ∫⁻ ω, Lj j ω ∂P +
        (∫⁻ ω, Ij j ω ∂P + ∫⁻ ω, Dj j ω ∂P) := by
      simp only [U]
      rw [lintegral_add_left (f := fun ω => Vj j ω + Sj j ω + Lj j ω)
          (((hVm j).add (hSm j)).add (hLm j)),
        lintegral_add_left (f := fun ω => Vj j ω + Sj j ω) ((hVm j).add (hSm j)),
        lintegral_add_left (hVm j), lintegral_add_left (hIm' j)]
    rw [hU]
    calc _ ≤ A j + A j + (A j * M + 4 * A j) + (A j + A j) :=
          add_le_add (add_le_add (add_le_add h1 hS') hL) (add_le_add hI (hDi.trans hA2))
      _ = ((2 : ℝ≥0∞) ^ j)⁻¹ * (8 + M) := by simp only [A]; ring
  have hae := ae_tendsto_zero_of_lintegral_le hUm (c := 8 + M)
    (ENNReal.add_ne_top.2 ⟨by simp, hM⟩) hUi
  filter_upwards [hae] with ω hω
  by_contra hne
  set ε : ℝ := ‖φ s t ω (B ω) - y‖ with hε
  have hε0 : 0 < ε := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.1
    ((hφ.diffeo s t hst ω).1.continuous.continuousAt (x := B ω)) (ε / 2) (by positivity)
  have e1 : ∀ᶠ j in atTop, U j ω < ENNReal.ofReal (ε / 2) :=
    hω.eventually (gt_mem_nhds (by simpa using hε0))
  have e2 : ∀ᶠ j in atTop, U j ω < 1 := hω.eventually (gt_mem_nhds zero_lt_one)
  have e3 : ∀ᶠ j : ℕ in atTop, (1 / 2 : ℝ) ^ j < δ :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
      ).eventually (gt_mem_nhds hδ0)
  obtain ⟨j, hj1, hj2, hj3⟩ := (e1.and (e2.and e3)).exists
  have hUj : Vj j ω + Sj j ω + Lj j ω ≤ U j ω := le_self_add
  have hUI : Ij j ω ≤ U j ω := (le_self_add : Ij j ω ≤ Ij j ω + Dj j ω).trans le_add_self
  have hUD : Dj j ω ≤ U j ω := (le_add_self : Dj j ω ≤ Ij j ω + Dj j ω).trans le_add_self
  -- the net point
  have hnI : ω ∉ I j := fun hmem => by
    have : Ij j ω = 1 := Set.indicator_of_mem hmem _
    exact hj2.not_ge (this ▸ hUI)
  simp only [I, Set.mem_ofPred_eq, not_forall, not_le] at hnI
  obtain ⟨i, hiK, hiB⟩ := hnI
  have hΔ1 : ‖Bn (ν j) ω - B ω‖ < 1 := by
    by_contra hge
    push Not at hge
    have h1 : (1 : ℝ≥0∞) ≤ ‖Bn (ν j) ω - B ω‖ₑ := by
      rw [← ofReal_norm]; exact ENNReal.one_le_ofReal.2 hge
    exact hj2.not_ge ((one_le_pow_of_one_le' h1 2 : (1 : ℝ≥0∞) ≤ Dj j ω).trans hUD)
  have hxB : D i ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (‖Bn (ν j) ω‖ + 2) := by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖D i‖ ≤ ‖D i - B ω‖ + ‖B ω - Bn (ν j) ω‖ + ‖Bn (ν j) ω‖ := by
      calc ‖D i‖ = ‖(D i - B ω) + (B ω - Bn (ν j) ω) + Bn (ν j) ω‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    have h2 : ‖D i - B ω‖ < 1 := by
      rw [norm_sub_rev]
      exact hiB.trans_le (pow_le_one₀ (by norm_num) (by norm_num))
    have h3 : ‖B ω - Bn (ν j) ω‖ < 1 := by rw [norm_sub_rev]; exact hΔ1
    linarith
  have hxn : Bn (ν j) ω ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (‖Bn (ν j) ω‖ + 2) := by
    rw [mem_closedBall_zero_iff]; linarith
  have hlip := enorm_sub_sq_le_of_iSup_fderiv (differentiable_compEulerFlow hW (2 ^ ν j) ω)
    (hHb (ν j) ω) hxB hxn
  have hu : ‖D i - Bn (ν j) ω‖ₑ ≤ A j + ‖Bn (ν j) ω - B ω‖ₑ := by
    calc ‖D i - Bn (ν j) ω‖ₑ = edist (D i) (Bn (ν j) ω) := (edist_eq_enorm_sub _ _).symm
      _ ≤ edist (D i) (B ω) + edist (B ω) (Bn (ν j) ω) := edist_triangle _ _ _
      _ ≤ _ := by
        refine add_le_add ?_ (((edist_comm _ _).trans (edist_eq_enorm_sub _ _)).le)
        rw [edist_eq_enorm_sub, ← ofReal_norm, hAr j]
        exact ENNReal.ofReal_le_ofReal (by rw [norm_sub_rev]; exact hiB.le)
  have hu2 : ‖D i - Bn (ν j) ω‖ₑ ^ 2 ≤ 2 * (A j ^ 2 + Dj j ω) := by
    have h := ENNReal.rpow_add_le_mul_rpow_add_rpow (A j) ‖Bn (ν j) ω - B ω‖ₑ
      (p := 2) (by norm_num)
    simp only [ENNReal.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at h
    exact (pow_le_pow_left' hu 2).trans h
  have hX : ‖Φ (ν j) ω (D i) - Φ (ν j) ω (Bn (ν j) ω)‖ₑ ≤ Lj j ω := by
    refine (enorm_le_mul_add_inv_mul_of_sq_le (hA0 j).ne' (hAt j) hlip).trans ?_
    exact add_le_add le_rfl (mul_le_mul' le_rfl hu2)
  have hSi : ‖Φ (ν j) ω (D i) - φ s t ω (D i)‖ₑ ≤ Sj j ω :=
    Finset.single_le_sum (f := fun i => ‖Φ (ν j) ω (D i) - φ s t ω (D i)‖ₑ)
      (fun _ _ => bot_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hiK))
  have htri : ‖φ s t ω (B ω) - y‖ₑ ≤
      ‖φ s t ω (B ω) - φ s t ω (D i)‖ₑ + (Vj j ω + Sj j ω + Lj j ω) := by
    have h4 := edist_triangle4 (φ s t ω (D i)) (Φ (ν j) ω (D i)) (Φ (ν j) ω (Bn (ν j) ω)) y
    have h5 : edist (Φ (ν j) ω (Bn (ν j) ω)) y = Vj j ω := edist_eq_enorm_sub _ _
    calc ‖φ s t ω (B ω) - y‖ₑ = edist (φ s t ω (B ω)) y := (edist_eq_enorm_sub _ _).symm
      _ ≤ edist (φ s t ω (B ω)) (φ s t ω (D i)) + edist (φ s t ω (D i)) y :=
          edist_triangle _ _ _
      _ ≤ edist (φ s t ω (B ω)) (φ s t ω (D i)) + (edist (φ s t ω (D i)) (Φ (ν j) ω (D i)) +
          edist (Φ (ν j) ω (D i)) (Φ (ν j) ω (Bn (ν j) ω)) + edist (Φ (ν j) ω (Bn (ν j) ω)) y) :=
          add_le_add le_rfl h4
      _ ≤ _ := by
          rw [h5, edist_comm (φ s t ω (D i)), edist_eq_enorm_sub, edist_eq_enorm_sub,
            edist_eq_enorm_sub]
          exact add_le_add le_rfl (by
            calc _ ≤ Sj j ω + Lj j ω + Vj j ω := add_le_add (add_le_add hSi hX) le_rfl
              _ = _ := by ring)
  have hT1 : ‖φ s t ω (B ω) - φ s t ω (D i)‖ₑ < ENNReal.ofReal (ε / 2) := by
    have hd : dist (D i) (B ω) < δ := by
      rw [dist_eq_norm, norm_sub_rev]; exact hiB.trans hj3
    have := hδ hd
    rw [dist_eq_norm, norm_sub_rev] at this
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 this
  have hlt : ‖φ s t ω (B ω) - y‖ₑ < ENNReal.ofReal ε := by
    calc _ ≤ _ := htri
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
          ENNReal.add_lt_add hT1 (lt_of_le_of_lt hUj hj1)
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  rw [← ofReal_norm] at hlt
  exact lt_irrefl _ hlt

end MatrixChaos
