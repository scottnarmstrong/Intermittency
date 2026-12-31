module

public import LagrangianIntermittency.Frozen.Defs.lagExpect
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.latticePt
import LagrangianIntermittency.Frozen.exit_estimate
import LagrangianIntermittency.Exit.Threshold.Basic
import LagrangianIntermittency.PathLaw.Moments.Time
import LagrangianIntermittency.PathMoments.Parameters.Threshold
import IntermittentField.Inviscid.Cell.Cover

/-! # Lemma 14.1(b), first part: the path stays in `□_{m−2}`

`sections/11-law.tex:49`: along a sequence of shell models with `γ_N → 0` and `m_N − n_N → ∞`, the
joint probability of `{T(□_{m−2}) ≤ t₀ τ_n}` tends to zero.

The proof is that of the paper: `k` scales above `n` the time `t₀ τ_n` is below `τ_{n+k}`; with
`l = n + ⌊(m−n)/4⌋`, the starting points at sup-norm distance at least `3^l` from the boundary of
`□_{m−2}` lie in `z + □̄_{l−1}` with `z ∈ 3^{l−1}ℤ^d` and `z + □_l ⊆ □_{m−2}`, and
Proposition 4.5(b) applies when `C_ex Ξ_l(z) ≤ 9^{l−n−k}`; the tail (e.exit.threshold) of `Ξ_l(z)`
does not depend on `z`, and the boundary layer has relative volume at most `2d 3^{l−m+2}`. -/

open MeasureTheory ProbabilityTheory Homogenization Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathLaw

variable {d : ℕ}

/-- The index of a lattice point `3^n k` closest to `x` (in each coordinate). -/
private noncomputable def lllaw2_idx (n : ℤ) (x : Vec d) : Fin d → ℤ :=
  fun i ↦ round (x i / (3 : ℝ) ^ n)

private theorem lllaw2_measurable_idx (n : ℤ) : Measurable (lllaw2_idx (d := d) n) := by
  refine Measurable.of_eval fun i ↦ ?_
  simp only [lllaw2_idx, round_eq]
  have h : Measurable fun x : Vec d ↦ x i / (3 : ℝ) ^ n + 1 / 2 := by fun_prop
  exact Int.measurable_floor.comp h

/-- The bad event `s < F(z(x), ω)`, with `z(x) ∈ 3^n ℤ^d` a closest lattice point to `x`, is
measurable. -/
private theorem lllaw2_measurableSet_bad {Ω : Type*} [MeasurableSpace Ω] {F : Vec d → Ω → ℝ}
    (hF : ∀ z, Measurable (F z)) (n : ℤ) (s : ℝ) :
    MeasurableSet {p : Ω × Vec d | s < F (latticePt n (lllaw2_idx n p.2)) p.1} := by
  have h1 : Measurable fun q : (Fin d → ℤ) × Ω ↦ F (latticePt n q.1) q.2 :=
    measurable_from_prod_countable_right fun i ↦ hF (latticePt n i)
  have h2 : Measurable fun p : Ω × Vec d ↦ (lllaw2_idx n p.2, p.1) :=
    ((lllaw2_measurable_idx n).comp measurable_snd).prodMk measurable_fst
  have h3 := measurableSet_lt (measurable_const (a := s)) (h1.comp h2)
  exact h3

/-- A point deep inside `(−R/2, R/2)^d` lies in the closed cube of side `3^{l−1}` about a point `z`
of `3^{l−1}ℤ^d`, and the cube of side `3^l` about `z` stays in `(−R/2, R/2)^d`. -/
private theorem lllaw2_cell (l : ℤ) {R : ℝ} {x : Vec d}
    (hx : x ∈ openCube (0 : Vec d) (R - 2 * (3 : ℝ) ^ l)) :
    x ∈ closure (openCube (latticePt (l - 1) (lllaw2_idx (l - 1) x)) ((3 : ℝ) ^ (l - 1))) ∧
      openCube (latticePt (l - 1) (lllaw2_idx (l - 1) x)) ((3 : ℝ) ^ l) ⊆
        openCube (0 : Vec d) R := by
  have hs : 0 < (3 : ℝ) ^ (l - 1) := zpow_pos (by norm_num) _
  have hr : (3 : ℝ) ^ l = 3 * (3 : ℝ) ^ (l - 1) := by
    rw [zpow_sub_one₀ (by norm_num)]
    ring
  have h (i : Fin d) : |x i - latticePt (l - 1) (lllaw2_idx (l - 1) x) i| ≤
      (3 : ℝ) ^ (l - 1) / 2 := by
    have e : x i - latticePt (l - 1) (lllaw2_idx (l - 1) x) i = (3 : ℝ) ^ (l - 1) *
        (x i / (3 : ℝ) ^ (l - 1) - round (x i / (3 : ℝ) ^ (l - 1))) := by
      rw [mul_sub, mul_div_cancel₀ _ hs.ne']
      rfl
    rw [e, abs_mul, abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left (abs_sub_round _) hs.le).trans_eq (by ring)
  obtain ⟨z, hz⟩ : ∃ z : Vec d, z = latticePt (l - 1) (lllaw2_idx (l - 1) x) := ⟨_, rfl⟩
  rw [← hz] at h ⊢
  refine ⟨?_, fun y hy i _ ↦ ?_⟩
  · rw [Classical.closure_openCube_eq_supClosedBall _ hs, Metric.mem_closedBall,
      dist_pi_le_iff (by positivity)]
    exact fun i ↦ by rw [Real.dist_eq]; exact h i
  · have h1 := abs_le.1 (h i)
    have h2 := hx i (mem_univ i)
    have h3 := hy i (mem_univ i)
    simp only [mem_Ioo, Pi.zero_apply] at h2 h3 ⊢
    exact ⟨by linarith, by linarith⟩

/-- The boundary layer of width `r` of `(−R/2, R/2)^d` has relative volume at most `2dr/R`. -/
private theorem lllaw2_volume_layer {r R : ℝ} (hr : 0 < r) (hR : 2 * r < R) :
    (volume (openCube (0 : Vec d) R))⁻¹ *
        volume (openCube (0 : Vec d) R \ openCube (0 : Vec d) (R - 2 * r)) ≤
      ENNReal.ofReal (2 * d * (r / R)) := by
  have hR0 : 0 < R := by linarith
  have hsub : openCube (0 : Vec d) (R - 2 * r) ⊆ openCube (0 : Vec d) R := by
    refine Set.pi_mono fun i _ ↦ Ioo_subset_Ioo ?_ ?_ <;> simp only [Pi.zero_apply] <;> linarith
  have hm : MeasurableSet (openCube (0 : Vec d) (R - 2 * r)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hV := Classical.volume_openCube_side (0 : Vec d) hR0
  have hRd : 0 < R ^ d := pow_pos hR0 d
  have hI' := Classical.volume_openCube_side (0 : Vec d) (show 0 < R - 2 * r by linarith)
  rw [measure_sdiff hsub hm.nullMeasurableSet (hI' ▸ ENNReal.ofReal_ne_top), hV, hI',
    ← ENNReal.ofReal_sub _ (pow_nonneg (by linarith) d), ← ENNReal.ofReal_inv_of_pos hRd,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hRd.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hx : r / R ≤ 1 / 2 := by
    rw [div_le_iff₀ hR0]; linarith
  have hx0 : 0 ≤ r / R := (div_pos hr hR0).le
  have hb := one_add_mul_le_pow (a := -(2 * (r / R))) (by linarith) d
  have e : (R - 2 * r) ^ d = R ^ d * (1 + -(2 * (r / R))) ^ d := by
    rw [← mul_pow]
    congr 1
    field_simp
    ring
  rw [e, inv_mul_le_iff₀ hRd]
  nlinarith [mul_le_mul_of_nonneg_left hb hRd.le]

/-- The averaged estimate: if for almost every sample the probability of `E` from `x ∈ □` is bounded
by the indicator of the boundary layer, a constant `c` and the indicator of a bad event of
`(ω, x)` whose probability in `ω` is at most `b` for every `x`, then `⨍ ℙ(E) ≤ layer + c + b`. -/
private theorem lllaw2_average_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U B : Set (Vec d)} (hB : MeasurableSet B) (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) {f : Ω → Vec d → ℝ≥0∞} {bad : Set (Ω × Vec d)} (hbad : MeasurableSet bad)
    {c b a : ℝ≥0∞}
    (hf : ∀ᵐ ω ∂μ, ∀ x ∈ U, f ω x ≤
      B.indicator 1 x + c + bad.indicator 1 (ω, x))
    (hbd : ∀ x, μ {ω | (ω, x) ∈ bad} ≤ b) (ha : (volume U)⁻¹ * volume (U ∩ B) ≤ a)
    (hUm : MeasurableSet U) :
    ∫⁻ ω, (volume U)⁻¹ * (∫⁻ x in U, f ω x) ∂μ ≤ a + c + b := by
  have hVi : (volume U)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hU0
  have hg : Measurable fun p : Ω × Vec d ↦ bad.indicator (1 : Ω × Vec d → ℝ≥0∞) p :=
    measurable_one.indicator hbad
  have h1 : ∀ᵐ ω ∂μ, (volume U)⁻¹ * ∫⁻ x in U, f ω x ≤
      (a + c) + (volume U)⁻¹ * ∫⁻ x in U, bad.indicator 1 (ω, x) := by
    filter_upwards [hf] with ω hω
    have hle : ∫⁻ x in U, f ω x ≤
        volume (U ∩ B) + c * volume U + ∫⁻ x in U, bad.indicator 1 (ω, x) := by
      refine (setLIntegral_mono' hUm hω).trans_eq ?_
      rw [lintegral_add_left ((measurable_one.indicator hB).add_const c),
        lintegral_add_left (measurable_one.indicator hB), lintegral_indicator_one hB,
        Measure.restrict_apply hB, inter_comm, setLIntegral_const]
    refine (mul_le_mul_right hle _).trans ?_
    rw [mul_add, mul_add, mul_left_comm _ c, ENNReal.inv_mul_cancel hU0 hUt, mul_one]
    exact add_le_add_left (add_le_add_left ha c) _
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ hVi]
  refine add_le_add_right ?_ _
  rw [lintegral_lintegral_swap (f := fun ω x ↦ bad.indicator (1 : Ω × Vec d → ℝ≥0∞) (ω, x))
    hg.aemeasurable]
  have h2 : ∀ x, ∫⁻ ω, bad.indicator (1 : Ω × Vec d → ℝ≥0∞) (ω, x) ∂μ ≤ b := fun x ↦ by
    have hs : MeasurableSet {ω | (ω, x) ∈ bad} := hbad.preimage (measurable_id.prodMk
      (measurable_const (a := x)))
    have e : (fun ω ↦ bad.indicator (1 : Ω × Vec d → ℝ≥0∞) (ω, x)) =
        {ω | (ω, x) ∈ bad}.indicator 1 := by
      funext ω
      by_cases h : (ω, x) ∈ bad <;> simp [h]
    rw [e, lintegral_indicator_one hs]
    exact hbd x
  refine (mul_le_mul_right (lintegral_mono h2) _).trans_eq ?_
  rw [setLIntegral_const, mul_left_comm, ENNReal.inv_mul_cancel hU0 hUt, mul_one]

public section

/-- **Lemma 14.1(b), the exit** (`sections/11-law.tex:49`): along a sequence of rotation invariant
shell models with `γ_N → 0` and `m_N − n_N → ∞`, the joint probability that the path leaves
`□_{m−2}` before the time `t₀ τ_n` tends to zero. -/
theorem lllaw2_exit (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop) (t₀ : ℝ) :
    Tendsto (fun N ↦ lagExpect (M N) hd (hγ N) (m N) fun _ w ↦
      if ContinuousPath.exitTime (cube 0 (m N - 2)) w ≤
          ENNReal.ofReal (t₀ * diffusiveTime (M N) (n N)) then 1 else 0) atTop (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = max t₀ 1 := ⟨_, rfl⟩
  have hT0 : 0 < T := hT ▸ lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨Cex, cex, hCex, hcex, -, HE⟩ := exit_estimate d hd
  obtain ⟨C, ε₀, γ₁, Creg, CA, hC, -, -, hγ₁, -, H⟩ := HE cstar hcstar
  obtain ⟨k, -, γ₂, hγ₂, HT⟩ := lllaw1_exists_time_shift d hd cstar hcstar T
  obtain ⟨J, hJ⟩ : ∃ J : ℕ → ℕ, J = fun N ↦ ((m N - n N) / 4 - k).toNat := ⟨_, rfl⟩
  have hJtop : Tendsto J atTop atTop := by
    refine tendsto_atTop.2 fun j ↦ ?_
    filter_upwards [hmn.eventually_ge_atTop (4 * ((j : ℤ) + k))] with N hN
    simp only [hJ]
    omega
  -- the three error terms
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ,
      a = fun N ↦ 2 * d * (3 : ℝ) ^ (n N + (m N - n N) / 4 - (m N - 2)) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, c = fun N ↦ Real.exp (-(cex * (9 : ℝ) ^ J N)) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, s = fun N ↦ (9 : ℝ) ^ J N / Cex := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, b = fun N ↦
    2 * Real.exp (-(s N / (C * γ N * |Real.log (γ N)| ^ 6))) := ⟨_, rfl⟩
  have h9 : Tendsto (fun N ↦ (9 : ℝ) ^ J N) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp hJtop
  have hsT : Tendsto s atTop atTop := by
    rw [hs]
    exact h9.atTop_div_const (by linarith)
  have ha0 : Tendsto a atTop (𝓝 0) := by
    rw [ha]
    have h1 : Tendsto (fun N ↦ n N + (m N - n N) / 4 - (m N - 2)) atTop atBot := by
      refine tendsto_atBot.2 fun z ↦ ?_
      filter_upwards [hmn.eventually_ge_atTop (2 * (2 - z) + 4), hmn.eventually_ge_atTop 0]
        with N hN hN0
      omega
    have h2 : Tendsto (fun z : ℤ ↦ (3 : ℝ) ^ z) atBot (𝓝 0) :=
      ((tendsto_rpow_atBot_of_base_gt_one 3 (by norm_num)).comp
        (tendsto_intCast_atBot_iff.2 tendsto_id)).congr fun z ↦ Real.rpow_intCast 3 z
    have h3 := (h2.comp h1).const_mul (2 * (d : ℝ))
    rw [mul_zero] at h3
    exact h3
  have hc0 : Tendsto c atTop (𝓝 0) := by
    rw [hc]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (h9.const_mul_atTop hcex)
  have hlog : ∀ᶠ N in atTop, C * γ N * |Real.log (γ N)| ^ 6 ≤ 1 := by
    obtain ⟨γT, hγT, -, HγT⟩ := PathMoments.ljmpar_exists_threshold (κ := 3 / 4) (csharp := 1)
      (γthr := 1) (Creg := 1) (cloc := 1) (by norm_num) one_pos one_pos one_pos one_pos
      0 0 0 0 C 1 1 0
    filter_upwards [hγ0.eventually (ge_mem_nhds hγT)] with N hN
    have h := HγT (γ N) (hγ N).1 hN
    simp only at h
    obtain ⟨-, -, h4, -, -, -, -, -, -, -, -, -, h13⟩ := h
    have h0 : 0 ≤ C * γ N * |Real.log (γ N)| ^ 6 :=
      mul_nonneg (mul_nonneg (by linarith) (hγ N).1.le) (pow_nonneg (abs_nonneg _) 6)
    nlinarith [mul_le_mul_of_nonneg_left h4 h0]
  have hlogpos : ∀ N, 0 < C * γ N * |Real.log (γ N)| ^ 6 := fun N ↦ by
    have : Real.log (γ N) ≠ 0 :=
      (Real.log_neg (hγ N).1 ((hγ N).2.trans_lt (by norm_num))).ne
    exact mul_pos (mul_pos (by linarith) (hγ N).1) (pow_pos (abs_pos.2 this) 6)
  have hb0 : Tendsto b atTop (𝓝 0) := by
    rw [hb]
    have h1 : Tendsto (fun N ↦ s N / (C * γ N * |Real.log (γ N)| ^ 6)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hsT
      filter_upwards [hlog, hsT.eventually_ge_atTop 0] with N h2 h3
      exact le_div_self h3 (hlogpos N) h2
    have h3 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul 2
    rw [mul_zero] at h3
    exact h3
  have hsum : Tendsto (fun N ↦ ENNReal.ofReal (a N) + ENNReal.ofReal (c N) + ENNReal.ofReal (b N))
      atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, add_zero] using
      ((ENNReal.tendsto_ofReal ha0).add (ENNReal.tendsto_ofReal hc0)).add
        (ENNReal.tendsto_ofReal hb0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hγ0.eventually (ge_mem_nhds (lt_min hγ₁ hγ₂)),
    hmn.eventually_ge_atTop (4 * (k : ℤ) + 8), hsT.eventually_ge_atTop 3] with N hN1 hN2 hN3
  have hNγ₁ : γ N ≤ γ₁ := hN1.trans (min_le_left _ _)
  have hNγ₂ : γ N ≤ γ₂ := hN1.trans (min_le_right _ _)
  obtain ⟨l, hl⟩ : ∃ l : ℤ, l = n N + (m N - n N) / 4 := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = J N := ⟨_, rfl⟩
  have hjl : (j : ℤ) = l - (n N + k) := by
    simp only [hj, hJ, hl]
    omega
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = T * diffusiveTime (M N) (n N) := ⟨_, rfl⟩
  have hτ : 0 < diffusiveTime (M N) (n N) :=
    div_pos (zpow_pos (by norm_num) _) (Annealed.sigmaBar (M N) _).2
  have ht0 : 0 < t := ht ▸ mul_pos hT0 hτ
  have htk : t ≤ diffusiveTime (M N) (n N + k) := ht ▸
    HT (γ N) (hγ N).1 hNγ₂ (M N) (hM N) (hRot N) (n N)
  have h9j : (3 : ℝ) ^ (2 * (l - (n N + k))) = (9 : ℝ) ^ j := by
    rw [← hjl, zpow_mul, zpow_natCast]
    norm_num
  obtain ⟨HΞ, Hexit⟩ := H (γ N) (hγ N) hNγ₁ (M N) (hM N) (hRot N)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (3 : ℝ) ^ l := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (3 : ℝ) ^ (m N - 2) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ zpow_pos (by norm_num) _
  have h2r : 2 * r < R := by
    have h1 : (3 : ℝ) ^ (l + 1) ≤ R := hR ▸ zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_add₀ (by norm_num), zpow_one, ← hr] at h1
    linarith
  have hU : cube (0 : Vec d) (m N - 2) = openCube 0 R := hR ▸ ivcell_cube_eq_openCube 0 _
  have hUm : MeasurableSet (openCube (0 : Vec d) R) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  obtain ⟨B, hB⟩ : ∃ B : Set (Vec d), B = (openCube (0 : Vec d) (R - 2 * r))ᶜ := ⟨_, rfl⟩
  obtain ⟨bad, hbad⟩ : ∃ bad : Set ((ℤ → ShellField d) × Vec d), bad = {p | s N <
      exitThreshold (M N) Creg CA ε₀ l
        (latticePt (l - 1) (lllaw2_idx (l - 1) p.2)) p.1} := ⟨_, rfl⟩
  have hBm : MeasurableSet B := hB ▸ (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).compl
  have hbadm : MeasurableSet bad := by
    rw [hbad]
    exact lllaw2_measurableSet_bad
      (fun z ↦ Exit.ljxi_measurable_exitThreshold (M N) Creg CA ε₀ l z) (l - 1) (s N)
  have hae : ∀ᵐ ω ∂(M N).P.toMeasure, ∀ i : Fin d → ℤ,
      ∀ t : ℝ, 0 < t → t ≤ diffusiveTime (M N) (n N + k) →
        Cex * exitThreshold (M N) Creg CA ε₀ l (latticePt (l - 1) i) ω * t ≤
          (3 : ℝ) ^ (2 * (l - (n N + k))) * diffusiveTime (M N) (n N + k) →
        ∀ x ∈ closure (cube (latticePt (l - 1) i) (l - 1)),
          (cutoffDiffusion hd (hγ N) ⟨(M N).nu, (M N).nu_pos⟩ (m N) ω x).toMeasure
              {p | ContinuousPath.exitTime (cube (latticePt (l - 1) i) l) p ≤ ENNReal.ofReal t} ≤
            ENNReal.ofReal (Real.exp (-(cex *
              ((3 : ℝ) ^ (2 * (l - (n N + k))) * diffusiveTime (M N) (n N + k) / t)))) := by
    refine ae_all_iff.2 fun i ↦ ?_
    filter_upwards [Hexit (m N) (n N + k) (by omega) l (by omega) (latticePt (l - 1) i)] with ω hω
    exact hω ω (mem_insert _ _)
  unfold lagExpect startAverage
  rw [hU]
  refine lllaw2_average_le (B := B) (bad := bad) hBm ?_ ?_ hbadm ?_ ?_ ?_ hUm
  · have hR0 : 0 < R := hR ▸ zpow_pos (by norm_num) _
    rw [Classical.volume_openCube_side _ hR0]
    exact (ENNReal.ofReal_pos.2 (pow_pos hR0 _)).ne'
  · have hR0 : 0 < R := hR ▸ zpow_pos (by norm_num) _
    rw [Classical.volume_openCube_side _ hR0]
    exact ENNReal.ofReal_ne_top
  · filter_upwards [hae] with ω hω x _
    have := (cutoffDiffusion hd (hγ N) ⟨(M N).nu, (M N).nu_pos⟩ (m N) ω x).2
    obtain ⟨L, hL⟩ : ∃ L,
        L = (cutoffDiffusion hd (hγ N) ⟨(M N).nu, (M N).nu_pos⟩ (m N) ω x).toMeasure :=
      ⟨_, rfl⟩
    rw [← hL]
    have : IsProbabilityMeasure L := hL ▸ this
    have h1 : ∫⁻ w, (if ContinuousPath.exitTime (openCube 0 R) w ≤
        ENNReal.ofReal (t₀ * diffusiveTime (M N) (n N)) then 1 else 0) ∂L ≤ 1 := by
      refine (lintegral_mono (g := fun _ ↦ 1) fun w ↦ ?_).trans_eq (by simp)
      split_ifs <;> simp
    by_cases hxB : x ∈ B
    · refine h1.trans ?_
      rw [indicator_of_mem hxB, Pi.one_apply, add_assoc]
      exact le_self_add
    by_cases hxb : (ω, x) ∈ bad
    · refine h1.trans ?_
      rw [indicator_of_mem hxb, Pi.one_apply]
      exact le_add_self
    have hxI : x ∈ openCube (0 : Vec d) (R - 2 * r) := by
      rw [hB] at hxB
      exact not_not.1 hxB
    rw [hr] at hxI
    obtain ⟨hcl, hsubU⟩ := lllaw2_cell l hxI
    obtain ⟨z, hz⟩ : ∃ z : Vec d, z = latticePt (l - 1) (lllaw2_idx (l - 1) x) := ⟨_, rfl⟩
    rw [← hz] at hcl hsubU
    have hΞs : exitThreshold (M N) Creg CA ε₀ l z ω ≤ s N := by
      rw [hz]
      rw [hbad] at hxb
      exact not_lt.1 hxb
    have hcond : Cex * exitThreshold (M N) Creg CA ε₀ l z ω * t ≤
        (3 : ℝ) ^ (2 * (l - (n N + k))) * diffusiveTime (M N) (n N + k) := by
      have h2 : Cex * exitThreshold (M N) Creg CA ε₀ l z ω ≤ (9 : ℝ) ^ j := by
        rw [hs] at hΞs
        have := (le_div_iff₀ (show 0 < Cex by linarith)).1 hΞs
        rw [← hj] at this
        linarith
      rw [h9j]
      exact mul_le_mul h2 htk ht0.le (by positivity)
    have hex := hω (lllaw2_idx (l - 1) x) t ht0 htk (hz ▸ hcond) x (by
      rw [← hz, ivcell_cube_eq_openCube]; exact hcl)
    rw [← hz, ← hL] at hex
    have hmono : ∫⁻ w, (if ContinuousPath.exitTime (openCube 0 R) w ≤
        ENNReal.ofReal (t₀ * diffusiveTime (M N) (n N)) then 1 else 0) ∂L ≤
        L {p | ContinuousPath.exitTime (cube z l) p ≤ ENNReal.ofReal t} := by
      have hVo : IsOpen (cube z l) := (cube_isDomain z l).1
      have hm : MeasurableSet
          {p | ContinuousPath.exitTime (cube z l) p ≤ ENNReal.ofReal t} :=
        measurableSet_le (ContinuousPath.measurable_exitTime _ hVo) measurable_const
      rw [← lintegral_indicator_one hm]
      refine lintegral_mono fun w ↦ ?_
      split_ifs with h
      · have hV : cube z l ⊆ openCube (0 : Vec d) R := by
          rw [ivcell_cube_eq_openCube]; exact hsubU
        rw [indicator_of_mem, Pi.one_apply]
        exact (ContinuousPath.exitTime_mono hV w).trans (h.trans (ENNReal.ofReal_le_ofReal
          (ht ▸ hT ▸ mul_le_mul_of_nonneg_right (le_max_left _ _) hτ.le)))
      · exact zero_le
    have hfin : L {p | ContinuousPath.exitTime (cube z l) p ≤ ENNReal.ofReal t} ≤
        ENNReal.ofReal (c N) := by
      simp only [hc, ← hj]
      refine hex.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_left ?_ hcex.le))))
      rw [h9j, le_div_iff₀ ht0]
      exact mul_le_mul_of_nonneg_left htk (by positivity)
    refine (hmono.trans hfin).trans ?_
    rw [indicator_of_notMem hxB, indicator_of_notMem hxb, zero_add, add_zero]
  · intro x
    rw [hbad]
    refine ((HΞ l (latticePt (l - 1) (lllaw2_idx (l - 1) x))).2.2.2.1 (s N) hN3).trans_eq ?_
    simp only [hb]
  · have h1 : openCube (0 : Vec d) R ∩ B =
        openCube (0 : Vec d) R \ openCube (0 : Vec d) (R - 2 * r) := by
      rw [hB]
      rfl
    rw [h1]
    refine (lllaw2_volume_layer hr0 h2r).trans_eq ?_
    simp only [ha, hr, hR, hl]
    rw [← zpow_sub₀ (by norm_num)]

end

end LagrangianIntermittency.PathLaw
