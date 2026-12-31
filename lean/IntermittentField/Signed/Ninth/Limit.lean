module

public import IntermittentField.Signed.Ninth.Tail
import IntermittentField.Signed.Dual.Calculus
import MatrixChaos.Common.Sobolev.Basic.Dual

/-!
# The limit functional from `L^p`-Cauchy families (07:290-296)

`sections/07-inviscid.tex:290-296`. Let `L ν ω` be linear functionals on matrix tests with
`ω ↦ ‖L ν ω - L μ ω‖_{H^{-s}}` a.e.-measurable and `E‖L ν - L μ‖^p_{H^{-s}} → 0` as `ν, μ ↓ 0`, for every
`s > s₀` and `p ≥ 1`. Along `ν_k ↓ 0` with `E‖L ν_k - L ν_{k+1}‖_{H^{-s_k}} ≤ 2^{-k}` (`s_k ↓ s₀`), the
increments are almost surely summable in `H^{-s_0 - 1}`; `cnlim_T` is the pointwise limit, linear for every
`ω`; `‖L ν - T‖_{H^{-s}}` is almost surely the `liminf` of `‖L ν - L ν_k‖_{H^{-s}}` (lower semicontinuity and
the tail estimate), and Fatou's lemma gives `E‖L ν - T‖^p_{H^{-s}} → 0`.
-/

public section

open MeasureTheory Filter Topology MatrixChaos
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- **The limit functional** of an `L^p`-Cauchy family of random linear functionals. -/
theorem cnlim_construct {P : Measure Ω} (L : {v : ℝ // 0 < v} → Ω → CnTest d → ℝ)
    (hlin : ∀ ν ω, IsLinearMap ℝ (L ν ω)) {s₀ : ℝ}
    (hmeas : ∀ (ν μ : {v : ℝ // 0 < v}) (s : ℝ), s₀ < s →
      AEMeasurable (fun ω ↦ sobolevNegNorm s (fun Φ ↦ L ν ω Φ - L μ ω Φ)) P)
    (hcau : ∀ s : ℝ, s₀ < s → ∀ p : ℝ, 1 ≤ p → ∀ ε : ℝ≥0∞, 0 < ε → ∃ ν₀ : ℝ, 0 < ν₀ ∧
      ∀ ν μ : {v : ℝ // 0 < v}, ν.1 ≤ ν₀ → μ.1 ≤ ν₀ →
        ∫⁻ ω, sobolevNegNorm s (fun Φ ↦ L ν ω Φ - L μ ω Φ) ^ p ∂P ≤ ε) :
    ∃ T : Ω → CnTest d → ℝ, (∀ ω, IsLinearMap ℝ (T ω)) ∧ ∀ s : ℝ, s₀ < s →
      (∀ ν : {v : ℝ // 0 < v}, AEMeasurable (fun ω ↦ sobolevNegNorm s (fun Φ ↦ L ν ω Φ - T ω Φ)) P) ∧
      ∀ p : ℝ, 1 ≤ p → Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        ∫⁻ ω, sobolevNegNorm s (fun Φ ↦ L ν ω Φ - T ω Φ) ^ p ∂P) (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  classical
  set sj : ℕ → ℝ := fun j ↦ s₀ + 1 / ((j : ℝ) + 1) with hsj
  have hsj0 : ∀ j, s₀ < sj j := fun j ↦ by
    have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    simp only [hsj]
    linarith
  have hsjle : ∀ j k, j ≤ k → sj k ≤ sj j := fun j k hjk ↦ by
    simp only [hsj]
    have : 1 / ((k : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hjk 1)
    linarith
  -- the sequence of viscosities
  choose c hc0 hc using fun k : ℕ ↦ hcau (sj k) (hsj0 k) 1 le_rfl (((1 : ℝ≥0∞) / 2) ^ k)
    (ENNReal.pow_pos (by simp) k)
  obtain ⟨c', hc'0, hc'c, hc'a, hc'1⟩ := cnlim_antitone_pos c hc0
  let νs : ℕ → {v : ℝ // 0 < v} := fun k ↦ ⟨c' k, hc'0 k⟩
  let f : ℕ → Ω → CnTest d → ℝ := fun k ω ↦ L (νs k) ω
  have hf : ∀ k ω, IsLinearMap ℝ (f k ω) := fun k ω ↦ hlin _ ω
  let D : ℕ → ℝ → Ω → ℝ≥0∞ := fun k s ω ↦ sobolevNegNorm s (fun Ψ ↦ f k ω Ψ - f (k + 1) ω Ψ)
  have hDm : ∀ k s, s₀ < s → AEMeasurable (D k s) P := fun k s hs ↦ hmeas (νs k) (νs (k + 1)) s hs
  have hDint : ∀ k, ∫⁻ ω, D k (sj k) ω ∂P ≤ ((1 : ℝ≥0∞) / 2) ^ k := fun k ↦ by
    have := hc k (νs k) (νs (k + 1)) (hc'c k) ((hc'a (Nat.le_succ k)).trans (hc'c k))
    simpa using this
  -- almost sure summability of the increments
  have hgeo : ∑' n : ℕ, ((1 : ℝ≥0∞) / 2) ^ n = 2 := by
    rw [ENNReal.tsum_geometric]
    simp only [one_div]
    rw [ENNReal.one_sub_inv_two, inv_inv]
  have hsum : ∀ j, ∀ᵐ ω ∂P, ∑' n, D (n + j) (sj j) ω ≠ ⊤ := fun j ↦ by
    have hle : ∫⁻ ω, ∑' n, D (n + j) (sj j) ω ∂P ≤ 2 := by
      rw [lintegral_tsum fun n ↦ hDm (n + j) (sj j) (hsj0 j)]
      refine le_trans (ENNReal.tsum_le_tsum fun n ↦ ?_) hgeo.le
      refine (lintegral_mono fun ω ↦ ?_).trans ((hDint (n + j)).trans ?_)
      · exact sobolevNegNorm_mono (hsjle j (n + j) (Nat.le_add_left j n)) _
      · exact pow_le_pow_right_of_le_one' (by simp) (Nat.le_add_right n j)
    exact (ae_lt_top' (AEMeasurable.tsum fun n ↦ hDm (n + j) (sj j) (hsj0 j))
      (ne_top_of_le_ne_top (by norm_num) hle)).mono fun ω h ↦ h.ne
  have hae : ∀ᵐ ω ∂P, ∀ j, ∑' n, D (n + j) (sj j) ω ≠ ⊤ := ae_all_iff.2 hsum
  -- the limit functional
  have hT : ∀ᵐ ω ∂P, ∀ Φ, Tendsto (fun k ↦ f k ω Φ) atTop (𝓝 (cnlim_T f ω Φ)) := by
    filter_upwards [hae] with ω hω
    exact cnlim_T_tendsto (cnlim_exists_tendsto (fun k ↦ hf k ω) (sj 0)
      (by simpa only [D, Nat.add_zero] using hω 0))
  refine ⟨cnlim_T f, cnlim_T_isLinearMap hf, fun s hs ↦ ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.2 hs)
  have hjs : sj j ≤ s := by simp only [hsj]; linarith
  have hZ : ∀ (ν : {v : ℝ // 0 < v}) (m : ℕ), AEMeasurable
      (fun ω ↦ sobolevNegNorm s (fun Φ ↦ L ν ω Φ - f m ω Φ)) P := fun ν m ↦ hmeas ν (νs m) s hs
  have key : ∀ ν : {v : ℝ // 0 < v}, ∀ᵐ ω ∂P, sobolevNegNorm s (fun Φ ↦ L ν ω Φ - cnlim_T f ω Φ) =
      liminf (fun m ↦ sobolevNegNorm s (fun Φ ↦ L ν ω Φ - f m ω Φ)) atTop := fun ν ↦ by
    filter_upwards [hT, hae] with ω hTω hω
    refine le_antisymm (sgdual_le_liminf (s := s) (l := atTop)
      (L := fun m Φ ↦ L ν ω Φ - f m ω Φ) (L₀ := fun Φ ↦ L ν ω Φ - cnlim_T f ω Φ)
      fun Φ ↦ tendsto_const_nhds.sub (hTω Φ)) ?_
    have h0 : Tendsto (fun i ↦ ∑' k, D (k + i + j) (sj j) ω) atTop (𝓝 0) :=
      ENNReal.tendsto_sum_nat_add (fun n ↦ D (n + j) (sj j) ω) (hω j)
    have h1 : Tendsto (fun m ↦ ∑' k, D (m + k) (sj j) ω) atTop (𝓝 0) := by
      refine (tendsto_add_atTop_iff_nat j).1 (h0.congr fun i ↦ tsum_congr fun k ↦ ?_)
      exact congrArg (fun n ↦ D n (sj j) ω) (by omega)
    have h2 := (tendsto_const_nhds (x := sobolevNegNorm s (fun Φ ↦ L ν ω Φ - cnlim_T f ω Φ))).add h1
    rw [add_zero] at h2
    rw [← h2.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun m ↦ ?_)
    refine (cnlim_comp_le (f := fun k ↦ f k ω) (fun k ↦ hf k ω) (g := L ν ω) s hTω m).trans ?_
    gcongr with k
    exact sobolevNegNorm_mono hjs _
  refine ⟨fun ν ↦ (AEMeasurable.liminf (hZ ν)).congr ((key ν).mono fun ω h ↦ h.symm), fun p hp ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨ν₀, hν₀, hb⟩ := hcau s hs p hp ε hε
  filter_upwards [tendsto_comap.eventually (Ioc_mem_nhdsGT hν₀)] with ν hν
  have h1 : ∀ᵐ ω ∂P, sobolevNegNorm s (fun Φ ↦ L ν ω Φ - cnlim_T f ω Φ) ^ p ≤
      liminf (fun m ↦ sobolevNegNorm s (fun Φ ↦ L ν ω Φ - f m ω Φ) ^ p) atTop := by
    filter_upwards [key ν] with ω h
    rw [h]
    exact (((ENNReal.monotone_rpow_of_nonneg hp0.le).map_liminf_of_continuousAt (F := atTop)
      (fun m ↦ sobolevNegNorm s (fun Φ ↦ L ν ω Φ - f m ω Φ))
      (ENNReal.continuous_rpow_const.continuousAt)).le)
  refine (lintegral_mono_ae h1).trans ((lintegral_liminf_le' fun m ↦ (hZ ν m).pow_const p).trans ?_)
  refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hν₀
  filter_upwards [eventually_ge_atTop M] with m hm
  refine hb ν (νs m) hν.2 ((hc'1 m).trans ((one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hm 1)).trans hM.le))

end IntermittentField
