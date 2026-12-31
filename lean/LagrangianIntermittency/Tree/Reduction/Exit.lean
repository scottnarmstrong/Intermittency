module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import LagrangianIntermittency.Tree.Reduction.Defs
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import IntermittentField.Genealogy.Descent.Strip
import AnomalousScaling.TwoLevel.Defs.Box
import LagrangianIntermittency.Frozen.exit_estimate
import LagrangianIntermittency.Invariance.Parameters.Asymptotics
import LagrangianIntermittency.Invariance.Parameters.Ratio
import LagrangianIntermittency.Paths.Measurable.Kernel

/-! # Lemma 16.2, Step 1: exit times

`sections/13-tree.tex:45-49`. The bound `e.tree.exit` on `𝔼 𝖯^x_ω[T(z + □_i) ≤ τ_{i−k}]` from
Proposition 4.5(b) and `e.exit.threshold`, and `ℙ[T° ≤ t_r + τ_n] → 0`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Tree

noncomputable section

variable {d r : ℕ}

/-- The exit time is monotone in the domain, as an inclusion of events. -/
theorem lltree2_exitTime_le_of_subset {U V : Set (Vec d)} (h : U ⊆ V) (c : ℝ≥0∞) :
    {w : ContinuousPath (Vec d) | ContinuousPath.exitTime V w ≤ c} ⊆
      {w | ContinuousPath.exitTime U w ≤ c} := fun w hw ↦ by
  refine le_trans ?_ (show ContinuousPath.exitTime V w ≤ c from hw)
  refine (ContinuousPath.le_exitTime_iff _ _ _).2 fun s hs ↦ ?_
  exact ContinuousPath.exitTime_le_of_notMem U w s fun hU ↦ hs (h hU)

/-- The probability under `𝖯^x_ω` of a measurable set of paths is measurable in `(ω, x)`. -/
theorem lltree2_measurable_law_apply (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) {S : Set (ContinuousPath (Vec d))} (hS : MeasurableSet S) :
    Measurable fun p : (ℤ → ShellField d) × Vec d ↦
      (cutoffDiffusion hd hγ ν m p.1 p.2).toMeasure S :=
  (Measure.measurable_coe hS).comp (Paths.measurable_cutoffDiffusion_omegaReg hd hγ ν m)

/-- **`e.tree.exit`** (`13:45-49`). There are `γ₀`, `k₀` and `ε_k → 0` such that for `γ ≤ γ₀`,
`k ≥ k₀`, `i − k ≤ m − 2` and `x ∈ z + □̄_{i−1}`,
`𝔼 𝖯^x_ω[T(z + □_i) ≤ τ_{i−k}] ≤ ε_k`. -/
theorem lltree2_exit (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ ∃ k₀ : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (m i : ℤ) (k : ℕ), k₀ ≤ k → i - k + 2 ≤ m → ∀ z x : Vec d, x ∈ closure (cube z (i - 1)) →
      ∫⁻ ω, (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure
          {w | ContinuousPath.exitTime (cube z i) w ≤
            ENNReal.ofReal (diffusiveTime M (i - k))} ∂M.P.toMeasure ≤
        ENNReal.ofReal (ε k) := by
  obtain ⟨Cex, cex, hCex, hcex, -, h⟩ := exit_estimate d hd
  obtain ⟨C, ε₀, γ₁, Creg, CA, hC, -, -, hγ₁, hγ₁32, H⟩ := h cstar hcstar
  have hsmall : ∀ᶠ γ : ℝ in 𝓝[>] 0, C * γ * |Real.log γ| ^ 6 ≤ 1 := by
    have h := (Invariance.ltpar_tendsto_rpow_mul_log (a := 1) (b := 6) one_pos
      (by norm_num)).const_mul C
    rw [mul_zero] at h
    filter_upwards [h.eventually_le_const one_pos] with γ hγ
    rw [Real.rpow_one, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hγ
    rw [mul_assoc]
    exact hγ
  obtain ⟨δ, hδ, hδs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hsmall
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (3 * Cex) (by norm_num : (1 : ℝ) < 9)
  have h9 : Tendsto (fun k : ℕ ↦ (9 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  refine ⟨min γ₁ δ, lt_min hγ₁ hδ, (min_le_left _ _).trans hγ₁32, k₀,
    fun k ↦ Real.exp (-(cex * 9 ^ k)) + 2 * Real.exp (-(9 ^ k / Cex)), ?_, ?_⟩
  · have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (h9.const_mul_atTop hcex)
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (h9.atTop_div_const (lt_of_lt_of_le one_pos hCex))).const_mul 2
    simpa using h1.add h2
  intro γ hγ hγγ M hM hR m i k hk him z x hx
  obtain ⟨hΞ, hest⟩ := H γ hγ (hγγ.trans (min_le_left _ _)) M hM hR
  have hCex0 : 0 < Cex := lt_of_lt_of_le one_pos hCex
  set Ξ : (ℤ → ShellField d) → ℝ := exitThreshold M Creg CA ε₀ i z with hΞdef
  set A : Set (ℤ → ShellField d) := {ω | (9 : ℝ) ^ k / Cex < Ξ ω} with hA
  have h9k : 3 * Cex ≤ (9 : ℝ) ^ k := hk₀.le.trans (pow_le_pow_right₀ (by norm_num) hk)
  have hs3 : 3 ≤ (9 : ℝ) ^ k / Cex := by rwa [le_div_iff₀ hCex0]
  have htail : M.P.toMeasure A ≤ ENNReal.ofReal (2 * Real.exp (-(9 ^ k / Cex))) := by
    refine ((hΞ i z).2.2.2.1 _ hs3).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) zero_le_two
    have hsm : C * γ * |Real.log γ| ^ 6 ≤ 1 := hδs ⟨hγ.1, hγγ.trans (min_le_right _ _)⟩
    have hlog : 0 < |Real.log γ| :=
      abs_pos.2 (Real.log_neg hγ.1 (hγ.2.trans_lt (by norm_num))).ne
    have hpos : 0 < C * γ * |Real.log γ| ^ 6 :=
      mul_pos (mul_pos (lt_of_lt_of_le one_pos hC) hγ.1) (pow_pos hlog 6)
    rw [le_div_iff₀ hpos]
    exact mul_le_of_le_one_right (div_nonneg (by positivity) hCex0.le) hsm
  have hae : ∀ᵐ ω ∂M.P.toMeasure,
      (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure
          {w | ContinuousPath.exitTime (cube z i) w ≤ ENNReal.ofReal (diffusiveTime M (i - k))} ≤
        ENNReal.ofReal (Real.exp (-(cex * 9 ^ k))) +
          (toMeasurable M.P.toMeasure A).indicator 1 ω := by
    filter_upwards [hest m (i - k) him i (by omega) z] with ω hω
    by_cases hω' : ω ∈ toMeasurable M.P.toMeasure A
    · have := (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).2
      rw [Set.indicator_of_mem hω']
      exact prob_le_one.trans le_add_self
    have hΞle : Cex * Ξ ω ≤ 9 ^ k := by
      have : Ξ ω ≤ 9 ^ k / Cex := not_lt.1 fun h ↦ hω' (subset_toMeasurable _ _ h)
      rwa [le_div_iff₀' hCex0] at this
    have e9 : (3 : ℝ) ^ (2 * (i - (i - (k : ℤ)))) = 9 ^ k := by
      rw [sub_sub_cancel, zpow_mul, zpow_natCast]
      norm_num
    have hτ := lltree2_diffusiveTime_pos M (i - k)
    have key := hω ω (Set.mem_insert _ _) (diffusiveTime M (i - k)) hτ le_rfl
      (by rw [e9]; exact mul_le_mul_of_nonneg_right hΞle hτ.le) x hx
    rw [e9, mul_div_assoc, div_self hτ.ne', mul_one] at key
    exact key.trans le_self_add
  refine (lintegral_mono_ae hae).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    ENNReal.ofReal_add (Real.exp_nonneg _) (by positivity)]
  refine add_le_add le_rfl ((lintegral_indicator_one_le _).trans ?_)
  rw [measure_toMeasurable]
  exact htail

/-- The measure, under the uniform law of `□_{m-2}`, of the points at sup distance less than
`3^i / 2` from the boundary. -/
private theorem lltree2_boundary {k i : ℤ} (h : i ≤ k) :
    (volume[|cube (0 : Vec d) k]) (Set.univ.pi fun _ : Fin d ↦
        Set.Ioo (-(((3 : ℝ) ^ k - 3 ^ i) / 2)) (((3 : ℝ) ^ k - 3 ^ i) / 2))ᶜ ≤
      ENNReal.ofReal (1 - (1 - (3 : ℝ) ^ (i - k)) ^ d) := by
  have := lltree2_isProbabilityMeasure_cond (d := d) k
  have h3 : (0 : ℝ) < 3 ^ k := zpow_pos (by norm_num) _
  have hle : (3 : ℝ) ^ i ≤ 3 ^ k := zpow_le_zpow_right₀ (by norm_num) h
  set a : ℝ := ((3 : ℝ) ^ k - 3 ^ i) / 2 with ha
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  set B : Set (Vec d) := Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-a) a with hB
  have hBm : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hBV : B ⊆ cube (0 : Vec d) k := by
    rw [gndesc_strip_cube, hB]
    refine Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Ioo ?_ ?_ <;>
      linarith [zpow_pos (by norm_num : (0 : ℝ) < 3) i]
  have hq : (3 : ℝ) ^ (i - k) ≤ 1 := by
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), div_le_one h3]
    exact hle
  have hBvol : volume B = ENNReal.ofReal ((3 ^ k - 3 ^ i) ^ d) := by
    rw [hB, volume_pi_pi]
    simp only [Real.volume_Ioo, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by linarith), show a - -a = (3 : ℝ) ^ k - 3 ^ i by rw [ha]; ring]
  have hV : volume (cube (0 : Vec d) k) = ENNReal.ofReal (((3 : ℝ) ^ k) ^ d) := by
    rw [← ofReal_measureReal (volume_cube_lt_top 0 k).ne,
      show volume.real (cube (0 : Vec d) k) = ((3 : ℝ) ^ k) ^ d from
        TwoLevel.chain_volume_cube 0 k]
  have hP : (volume[|cube (0 : Vec d) k]) B = ENNReal.ofReal ((1 - (3 : ℝ) ^ (i - k)) ^ d) := by
    rw [cond_apply (measurableSet_cube _ _), Set.inter_eq_self_of_subset_right hBV, hBvol, hV,
      mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos (pow_pos h3 d), ← div_pow,
      sub_div, div_self h3.ne', ← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
  rw [prob_compl_eq_one_sub hBm, hP, ENNReal.ofReal_sub _ (pow_nonneg (sub_nonneg.2 hq) _),
    ENNReal.ofReal_one]

/-- The time `τ_{s}` is dominated by a later one, `τ_s ≤ 2 τ_{s'}` for `s ≤ s'`, and the last time
is `t_r + τ_n ≤ τ_{s_* + k₀}` for `4 r (1 + α₊) ≤ 3^{k₀}`. -/
private theorem lltree2_times {M : ABKModel d} {γ αp : ℝ} (hγ : γ ≤ 1 / 4)
    (hup : ∀ l' l : ℤ, l' ≤ l → (Annealed.sigmaBar M l : ℝ) ≤
      2 * (3 : ℝ) ^ (γ * ((l : ℝ) - l')) * (Annealed.sigmaBar M l' : ℝ))
    {n S : ℤ} {s : Fin (r - 1) → ℤ} {α : Fin (r - 1) → ℝ} (hnS : n ≤ S) (hsS : ∀ l, s l ≤ S)
    (hα : ∀ l, α l ∈ Set.Icc 0 αp) (hr : 1 ≤ r) (hαp : 0 ≤ αp) {k₀ : ℕ}
    (hk₀ : 4 * (r : ℝ) * (1 + αp) ≤ 3 ^ k₀) :
    treeEnd M n s α + diffusiveTime M n ≤ diffusiveTime M (S + k₀) := by
  have hup' := Invariance.ltpar_tau_up (σ := fun l ↦ (Annealed.sigmaBar M l : ℝ))
    (τ := diffusiveTime M) (fun l ↦ (Annealed.sigmaBar M l).2) (fun l ↦ rfl) hup hγ
  have hτ := lltree2_diffusiveTime_pos M
  have hle : ∀ a, a ≤ S → diffusiveTime M a ≤ 2 * diffusiveTime M S := by
    intro a ha
    have h := hup' a (S - a).toNat
    have e : a + ((S - a).toNat : ℤ) = S := by omega
    rw [e] at h
    have h1 : (1 : ℝ) ≤ 3 ^ ((7 : ℝ) * ((S - a).toNat : ℝ) / 4) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (hτ a).le
    linarith [this.trans h]
  have hsum : ∑ l, α l * diffusiveTime M (s l) ≤
      ((r - 1 : ℕ) : ℝ) * (αp * (2 * diffusiveTime M S)) := by
    have h := Finset.sum_le_card_nsmul Finset.univ (fun l ↦ α l * diffusiveTime M (s l))
      (αp * (2 * diffusiveTime M S))
      fun l _ ↦ mul_le_mul (hα l).2 (hle _ (hsS l)) (hτ _).le hαp
    simpa using h
  have hr1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by
    rw [Nat.cast_sub hr, Nat.cast_one]
  have hrr : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : treeEnd M n s α + diffusiveTime M n ≤ 2 * r * (1 + αp) * diffusiveTime M S := by
    have hn := hle n hnS
    unfold treeEnd
    rw [hr1] at hsum ⊢
    nlinarith [mul_le_mul_of_nonneg_left hn (by linarith : (0 : ℝ) ≤ r),
      mul_nonneg hαp (hτ S).le]
  have h3k : (3 : ℝ) ^ k₀ ≤ 3 ^ ((7 : ℝ) * (k₀ : ℝ) / 4) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [(Nat.cast_nonneg k₀ : (0 : ℝ) ≤ k₀)])
  refine h1.trans (le_trans (mul_le_mul_of_nonneg_right ?_ (hτ S).le) (hup' S k₀))
  linarith

/-- **`ℙ[T° ≤ t_r + τ_n] → 0`** (`13:49`), for the multipliers `α_l ∈ [0, α₊]`, along any sequence
with `γ → 0`, `m − n → ∞` and `m − s_l → ∞`. -/
theorem lltree2_survival (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop) (r : ℕ) (hr : 1 ≤ r) (αp : ℝ) (hαp : 0 ≤ αp)
    (s : ℕ → Fin (r - 1) → ℤ) (hms : ∀ l, Tendsto (fun N ↦ m N - s N l) atTop atTop)
    (α : ℕ → Fin (r - 1) → ℝ) (hα : ∀ N l, α N l ∈ Set.Icc 0 αp) :
    Tendsto (fun N ↦ ∫⁻ p,
        (cutoffDiffusion hd (hγ N) ⟨(M N).nu, (M N).nu_pos⟩ (m N) p.1 p.2).toMeasure
        {w | ContinuousPath.exitTime (cube 0 (m N - 2)) w ≤
          ENNReal.ofReal (treeEnd (M N) (n N) (s N) (α N) + diffusiveTime (M N) (n N))}
        ∂treeStart (M N) (m N)) atTop (𝓝 0) := by
  obtain ⟨γe, hγe, -, ke, ε, hε, hex⟩ := lltree2_exit d hd cstar hcstar
  obtain ⟨_, -, hAZ⟩ := Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨γa, hγa, hAZ'⟩ := hAZ cstar hcstar.1
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (4 * (r : ℝ) * (1 + αp)) (by norm_num : (1 : ℝ) < 3)
  -- the largest scale and the half of its distance to `m`
  set S : ℕ → ℤ := fun N ↦ Finset.univ.fold max (n N) (s N) with hSdef
  have hnS : ∀ N, n N ≤ S N := fun N ↦ (Finset.le_fold_max _).2 (Or.inl le_rfl)
  have hsS : ∀ N l, s N l ≤ S N := fun N l ↦
    (Finset.le_fold_max _).2 (Or.inr ⟨l, Finset.mem_univ _, le_rfl⟩)
  have hmS : Tendsto (fun N ↦ m N - S N) atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [tendsto_atTop.1 hmn b, eventually_all.2 fun l ↦ tendsto_atTop.1 (hms l) b]
      with N h1 h2
    have : S N ≤ m N - b := Finset.fold_max_le _ |>.2 ⟨by omega, fun l _ ↦ by
      have := h2 l
      omega⟩
    omega
  set K : ℕ → ℕ := fun N ↦ ((m N - S N) / 2).toNat with hKdef
  have hK : Tendsto K atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [tendsto_atTop.1 hmS (2 * b)] with N hN
    simp only [hKdef]
    omega
  set i : ℕ → ℤ := fun N ↦ S N + k₀ + K N with hidef
  have hmi : Tendsto (fun N ↦ i N - (m N - 2)) atTop atBot := by
    refine tendsto_atBot.2 fun b ↦ ?_
    filter_upwards [tendsto_atTop.1 hmS (2 * ((k₀ : ℤ) + 2 - b)),
      tendsto_atTop.1 hmS 0] with N hN h0
    simp only [hidef, hKdef]
    omega
  have hq : Tendsto (fun N ↦ (3 : ℝ) ^ (i N - (m N - 2))) atTop (𝓝 0) := by
    simp_rw [← Real.rpow_intCast]
    exact (tendsto_rpow_atBot_of_base_gt_one 3 (by norm_num)).comp (tendsto_intCast_atBot_iff.2 hmi)
  have hlim : Tendsto (fun N ↦ ENNReal.ofReal (1 - (1 - (3 : ℝ) ^ (i N - (m N - 2))) ^ d) +
      ENNReal.ofReal (ε (K N))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N ↦ 1 - (1 - (3 : ℝ) ^ (i N - (m N - 2))) ^ d) atTop (𝓝 0) := by
      simpa using ((hq.const_sub 1).pow d).const_sub 1
    simpa using (ENNReal.tendsto_ofReal h1).add (ENNReal.tendsto_ofReal (hε.comp hK))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hγ0.eventually_le_const hγe, hγ0.eventually_le_const hγa.1,
    hK.eventually_ge_atTop ke, hmi.eventually_le_atBot 0,
    tendsto_atTop.1 hmS ((k₀ : ℤ) + 2)] with N hNe hNa hNK hNi hNS
  have hγ4 : γ N ≤ 1 / 4 := (hγ N).2.trans (by norm_num)
  have htimes := lltree2_times (M := M N) (γ := γ N) hγ4
    (fun l' l hl ↦ ((hAZ' (γ N) (M N) (hM N)).2 hNa l' l hl).2.1) (hnS N) (hsS N) (hα N) hr hαp
    hk₀.le
  have hile : i N ≤ m N - 2 := by omega
  have hik : i N - (K N : ℤ) = S N + k₀ := by simp only [hidef]; omega
  set G : Set (Vec d) := Set.univ.pi fun _ : Fin d ↦
    Set.Ioo (-(((3 : ℝ) ^ (m N - 2) - 3 ^ i N) / 2)) (((3 : ℝ) ^ (m N - 2) - 3 ^ i N) / 2) with hG
  have hGm : MeasurableSet G := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  set Ev : Set (ContinuousPath (Vec d)) :=
    {w | ContinuousPath.exitTime (cube 0 (m N - 2)) w ≤
      ENNReal.ofReal (treeEnd (M N) (n N) (s N) (α N) + diffusiveTime (M N) (n N))} with hEv
  have hEvm : MeasurableSet Ev :=
    measurableSet_le (ContinuousPath.measurable_exitTime _ (cube_isDomain (0 : Vec d) _).1)
      measurable_const
  have hcube := lltree2_isProbabilityMeasure_cond (d := d) (m N - 2)
  unfold treeStart
  rw [lintegral_prod_symm _ (lltree2_measurable_law_apply hd (hγ N) _ _ hEvm).aemeasurable]
  have hpt : ∀ x : Vec d, ∫⁻ ω,
      (cutoffDiffusion hd (hγ N) ⟨(M N).nu, (M N).nu_pos⟩ (m N) ω x).toMeasure
        Ev ∂(M N).P.toMeasure ≤ Gᶜ.indicator 1 x + ENNReal.ofReal (ε (K N)) := by
    intro x
    by_cases hx : x ∈ G
    swap
    · rw [Set.indicator_of_mem (Set.mem_compl hx)]
      refine le_trans ?_ le_self_add
      refine (lintegral_mono (g := fun _ ↦ 1) fun ω ↦ ?_).trans (by simp)
      have := (cutoffDiffusion hd (hγ N) ⟨(M N).nu, (M N).nu_pos⟩ (m N) ω x).2
      exact prob_le_one
    have hsub : cube x (i N) ⊆ cube (0 : Vec d) (m N - 2) := by
      intro y hy
      rw [TwoLevel.chain_cube_eq_pi] at hy
      rw [gndesc_strip_cube]
      intro j _
      have h1 := hx j (Set.mem_univ j)
      have h2 := hy j (Set.mem_univ j)
      rw [Set.mem_Ioo] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    refine le_trans ?_ le_add_self
    refine le_trans (lintegral_mono fun ω ↦ ?_)
      (hex (γ N) (hγ N) hNe (M N) (hM N) (hRot N) (m N) (i N) (K N) hNK (by omega) x x
        (subset_closure ?_))
    · refine measure_mono ((lltree2_exitTime_le_of_subset hsub _).trans fun w hw ↦ ?_)
      rw [hik]
      exact le_trans hw (ENNReal.ofReal_le_ofReal htimes)
    · rw [TwoLevel.chain_cube_eq_pi]
      exact fun j _ ↦ ⟨by linarith [zpow_pos (by norm_num : (0 : ℝ) < 3) (i N - 1)],
        by linarith [zpow_pos (by norm_num : (0 : ℝ) < 3) (i N - 1)]⟩
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_indicator_one hGm.compl]
  exact add_le_add (lltree2_boundary hile) le_rfl

end

end LagrangianIntermittency.Tree
