module

public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.structureFn
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.blockLength
import IntermittentField.Frozen.log_structureFn_sub_height_le
import IntermittentField.Frozen.structureFn_eq_structureFunction
import AnomalousScaling.Frozen.inner_smallest_scale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The second and fourth transpose moments in the small-disorder crossover. -/

public section

open Filter Topology Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- The block length diverges while its product with the disorder vanishes. -/
theorem equi_log_scale_limits {γ : ℕ → ℝ}
    (hγ : ∀ i, 0 < γ i) (hγ0 : Tendsto γ atTop (𝓝 0)) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun i ↦ (blockLength κ (γ i) : ℝ)) atTop atTop ∧
      Tendsto (fun i ↦ γ i * (blockLength κ (γ i) : ℝ)) atTop (𝓝 0) := by
  have hγ' : Tendsto γ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hγ0, Eventually.of_forall hγ⟩
  have hlog := (Real.tendsto_logb_nhdsGT_zero (b := 3) (by norm_num)).comp hγ'
  have habs : Tendsto (fun i ↦ |Real.logb 3 (γ i)|) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ neg_le_abs _) (tendsto_neg_atTop_iff.mpr hlog)
  have hsmall : Tendsto (fun i ↦ γ i * |Real.logb 3 (γ i)|) atTop (𝓝 0) := by
    have hmul := (tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one).comp hγ'
    simpa only [Real.logb, abs_div, abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 3)),
      Function.comp_apply, Real.rpow_one, abs_mul, abs_of_pos (hγ _), mul_comm, mul_div_assoc,
      abs_zero, zero_div] using hmul.abs.div_const (Real.log 3)
  refine ⟨tendsto_atTop_mono (fun i ↦ Int.le_ceil _) (Tendsto.const_mul_atTop hκ habs), ?_⟩
  refine squeeze_zero (g := fun i ↦ κ * (γ i * |Real.logb 3 (γ i)|) + γ i)
    (fun i ↦ mul_nonneg (hγ i).le ?_) (fun i ↦ ?_) ?_
  · exact (mul_nonneg hκ.le (abs_nonneg _)).trans (Int.le_ceil _)
  · calc
      γ i * (blockLength κ (γ i) : ℝ) ≤ γ i * (κ * |Real.logb 3 (γ i)| + 1) :=
        mul_le_mul_of_nonneg_left (Int.ceil_lt_add_one _).le (hγ i).le
      _ = κ * (γ i * |Real.logb 3 (γ i)|) + γ i := by ring
  · simpa only [mul_zero, zero_add] using (hsmall.const_mul κ).add hγ0

/-- The order-two transpose moment converges to the exponential of the height.
The order-four transpose moment stays bounded. -/
theorem tendsto_equi_structureFn_two {d : ℕ} (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {γ : ℕ → ℝ} (hγ : ∀ i, 0 < γ i)
    (hγ0 : Tendsto γ atTop (𝓝 0)) {M : ℕ → ABKModel d}
    (hM : ∀ i, IsShellModel (M i) (γ i) cstar) (hRot : ∀ i, IsRotationInvariant (M i))
    {m n : ℕ → ℤ} (hn : ∀ i, n i + 2 ≤ m i) {R : ℝ}
    (hϱ : ∀ i, molecularRatio (M i).nu (γ i) cstar (n i + 2) ≤ R) {lam : ℝ}
    (hlim : Tendsto (fun i ↦ height (M i).nu (γ i) cstar (m i) (n i)) atTop (𝓝 lam))
    (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    Tendsto (fun i ↦ structureFn (M i) e 2 (m i) (n i) (hn i)) atTop (𝓝 (ENNReal.ofReal (Real.exp lam))) ∧
    ∃ K : ℝ, ∀ᶠ i in atTop, structureFn (M i) e 4 (m i) (n i) (hn i) ≤ ENNReal.ofReal K := by
  let κ : ℝ := 3 / 4
  let h (i : ℕ) : ℝ := blockLength κ (γ i)
  let L (i : ℕ) := height (M i).nu (γ i) cstar (m i) (n i)
  let S (p : ℝ) (i : ℕ) := structureFn (M i) e p (m i) (n i) (hn i)
  let S₀ (i : ℕ) := structureFn (M i) e 2 (n i + 2) (n i) le_rfl
  have hR : 0 ≤ R := by
    apply le_trans _ (hϱ 0)
    unfold molecularRatio
    positivity [hcstar.1, hγ 0, (M 0).nu_pos]
  obtain ⟨c, δ, C, H, hc, _, hδ, hδ', hC, hH, hcross⟩ :=
    log_structureFn_sub_height_le d hd cstar hcstar κ (by norm_num [κ])
  obtain ⟨δ₀, C₀, hδ₀, _, _, hbase⟩ := (inner_smallest_scale d hd cstar hcstar).2
  obtain ⟨hh, hγh⟩ := equi_log_scale_limits hγ hγ0 (show 0 < κ by norm_num [κ])
  have hadm : ∀ᶠ i in atTop, H * (1 + R) ≤ h i ∧
      4 ≤ c * (γ i * h i) ^ (-(1 / 2 : ℝ)) ∧ 2 ≤ γ i ^ (-(1 / 2 : ℝ)) := by
    have hr (x : ℝ) (hx : 0 < x) (A b : ℝ) (hb : 0 < b) (hxb : x < (A / b) ^ 2)
        (hA : 0 < A) : b ≤ A * x ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
        le_div_iff₀ (Real.sqrt_pos.2 hx), ← le_div_iff₀' hb]
      exact (Real.sqrt_le_iff).2 ⟨(div_pos hA hb).le, hxb.le⟩
    filter_upwards [hh.eventually (eventually_ge_atTop (H * (1 + R))),
      hγh.eventually (gt_mem_nhds (show 0 < (c / 4) ^ 2 by positivity)),
      hγ0.eventually (gt_mem_nhds (show 0 < ((1 : ℝ) / 2) ^ 2 by norm_num))] with i hi hi' hi''
    have hp : 0 < h i := (mul_pos (zero_lt_one.trans_le hH) (by linarith)).trans_le hi
    exact ⟨hi, hr _ (mul_pos (hγ i) hp) c 4 (by norm_num) hi' hc,
      by simpa only [one_mul] using hr _ (hγ i) 1 2 (by norm_num) hi'' one_pos⟩
  have hevent : ∀ᶠ i in atTop,
      0 < S 2 i ∧ S 2 i < ⊤ ∧ 0 < S₀ i ∧ S₀ i < ⊤ ∧
      |Real.log (S 2 i).toReal - L i| ≤
        (C + C₀) * 2 * Real.sqrt (γ i) +
          (C / h i) * (L i + 1 / 2 * Real.log (1 + R)) ∧
      S 4 i ≤ ENNReal.ofReal (Real.exp
        (C * 4 * Real.sqrt (γ i) + 3 / 2 * growthExponent d 4 * L i)) := by
    filter_upwards [hadm, hγ0.eventually (gt_mem_nhds (lt_min hδ hδ₀))] with i hi hsmall
    have hsmall₁ := hsmall.le.trans (min_le_left δ δ₀)
    have hsmall₂ := hsmall.le.trans (min_le_right δ δ₀)
    have hp : 0 < h i := (mul_pos (zero_lt_one.trans_le hH) (by linarith)).trans_le hi.1
    have htwo : growthExponent d 2 = 1 := by
      unfold growthExponent
      have hd' : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      field_simp
      ring
    obtain ⟨hpos, hfin, herr, _⟩ := hcross R hR (γ i) (hγ i) hsmall₁ hi.1 (M i) (hM i)
      (hRot i) (n i) (hϱ i) 2 le_rfl ((by norm_num : (2 : ℝ) ≤ 4).trans hi.2.1) e he (m i) (hn i)
    rw [htwo, one_mul, mul_one] at herr
    obtain ⟨hpos₀, hfin₀, herr₀⟩ :=
      (hbase (γ i) (hγ i) hsmall₂ (M i) (hM i) (hRot i)).2 (n i) e e he he |>.2
        2 le_rfl hi.2.2
    have hbridge := structureFn_eq_structureFunction d hd cstar hcstar (γ i)
      ⟨hγ i, hsmall₁.trans hδ'⟩ (M i) (hM i) (hRot i) (n i) e e he he 2 le_rfl _ le_rfl
    change S₀ i = _ at hbridge
    rw [← hbridge] at hpos₀ hfin₀ herr₀
    change |Real.log ((S 2 i).toReal / (S₀ i).toReal) - L i| ≤ _ at herr
    rw [Real.log_div (ENNReal.toReal_pos hpos.ne' hfin.ne).ne'
      (ENNReal.toReal_pos hpos₀.ne' hfin₀.ne).ne'] at herr
    refine ⟨hpos, hfin, hpos₀, hfin₀, ?_, ?_⟩
    · calc
        _ ≤ |Real.log (S 2 i).toReal - Real.log (S₀ i).toReal - L i| +
              |Real.log (S₀ i).toReal| := by
          convert abs_add_le (Real.log (S 2 i).toReal - Real.log (S₀ i).toReal - L i)
            (Real.log (S₀ i).toReal) using 2; ring
        _ ≤ _ := by
          have hmin := mul_le_mul_of_nonneg_left
            (min_le_right ((1 + R) * L i) (L i + 1 / 2 * Real.log (1 + R)))
            (div_nonneg (zero_le_one.trans hC) hp.le)
          linarith only [herr, herr₀, hmin]
    · exact (hcross R hR (γ i) (hγ i) hsmall₁ hi.1 (M i) (hM i) (hRot i) (n i) (hϱ i)
        4 (by norm_num) hi.2.1 e he (m i) (hn i)).2.2.2
  have hrem : Tendsto (fun i ↦ (C + C₀) * 2 * Real.sqrt (γ i) +
      (C / h i) * (L i + 1 / 2 * Real.log (1 + R))) atTop (𝓝 0) := by
    have hinv := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hh
    simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero, zero_mul, add_zero, div_eq_mul_inv] using
      (hγ0.sqrt.const_mul ((C + C₀) * 2)).add
        ((hinv.const_mul C).mul (hlim.add_const (1 / 2 * Real.log (1 + R))))
  have hdiff : Tendsto (fun i ↦ Real.log (S 2 i).toReal - L i) atTop (𝓝 0) :=
    squeeze_zero_norm' (hevent.mono fun _ hi ↦ hi.2.2.2.2.1) hrem
  have hlog : Tendsto (fun i ↦ Real.log (S 2 i).toReal) atTop (𝓝 lam) := by
    change Tendsto L atTop (𝓝 lam) at hlim
    simpa only [sub_add_cancel, zero_add] using hdiff.add hlim
  refine ⟨?_, ⟨Real.exp (C * 4 + 3 / 2 * growthExponent d 4 * (lam + 1)), ?_⟩⟩
  · refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp hlog)).congr' ?_
    filter_upwards [hevent] with i hi
    simp only [Function.comp_apply,
      Real.exp_log (ENNReal.toReal_pos hi.1.ne' hi.2.1.ne), ENNReal.ofReal_toReal hi.2.1.ne]
    rfl
  · filter_upwards [hevent, hγ0.eventually (gt_mem_nhds zero_lt_one),
      hlim.eventually (gt_mem_nhds (show lam < lam + 1 by linarith))] with i hi hγi hLi
    refine hi.2.2.2.2.2.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    have hg : 0 ≤ growthExponent d 4 := by unfold growthExponent; positivity
    have hs : Real.sqrt (γ i) ≤ 1 := by simpa using Real.sqrt_le_sqrt hγi.le
    calc
      _ ≤ C * 4 * 1 + 3 / 2 * growthExponent d 4 * (lam + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left hs (by positivity))
          (mul_le_mul_of_nonneg_left hLi.le (by positivity))
      _ = _ := by ring

end IntermittentField
